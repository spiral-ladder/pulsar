module LeanVm.Sumcheck

/// Sumcheck rounds, proved to run `LeanVm.Spec.Sumcheck.sumcheck`: on success the challenges, the final claim and the
/// transcript are the spec program's; on failure the spec program fails too.
///
/// A round reads its scalars straight into the message buffer at offset 1, so the plain mode only moves the first one
/// to the front and the equality mode only fills in slot 0: no second buffer, as the Rust's `concat` makes.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Sponge
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Transcript

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module S64 = Hacl.Secret.UInt64
module R = Pulse.Lib.Reference

/// The largest round polynomial the verifier reads: the bus GKR's `2^4 + 1` coefficients.
let max_count : nat = 17

let opt (has_eq: bool) (r: e) : option e = if has_eq then Some r else None

/// `grinding_bits` at the sizes a round uses.
let grinding_bits_small (n: nat { n <= 18 })
  : Lemma (grinding_bits n == (if n <= 8 then 0 else if n <= 16 then 1 else 2))
  = assert_norm (grinding_bits 0 == 0 /\ grinding_bits 1 == 0 /\ grinding_bits 2 == 0 /\ grinding_bits 3 == 0 /\
                 grinding_bits 4 == 0 /\ grinding_bits 5 == 0 /\ grinding_bits 6 == 0 /\ grinding_bits 7 == 0 /\
                 grinding_bits 8 == 0 /\ grinding_bits 9 == 1 /\ grinding_bits 10 == 1 /\ grinding_bits 11 == 1 /\
                 grinding_bits 12 == 1 /\ grinding_bits 13 == 1 /\ grinding_bits 14 == 1 /\ grinding_bits 15 == 1 /\
                 grinding_bits 16 == 1 /\ grinding_bits 17 == 2 /\ grinding_bits 18 == 2)

let round_bits (n: SZ.t { SZ.v n <= 18 }) : r: U32.t { U32.v r == grinding_bits (SZ.v n) } =
  grinding_bits_small (SZ.v n);
  if SZ.lte n 8sz then 0ul else if SZ.lte n 16sz then 1ul else 2ul

/// {2 Sums and Horner's rule over the message buffer}

fn sum_range (msg: A.array e) (lo hi: SZ.t) (#pm: perm) (#vmsg: erased (Seq.seq e))
requires A.pts_to msg #pm vmsg ** pure (SZ.v lo <= SZ.v hi /\ SZ.v hi <= Seq.length vmsg)
returns acc: e
ensures A.pts_to msg #pm vmsg ** pure (SZ.v lo <= SZ.v hi /\ SZ.v hi <= Seq.length vmsg /\
                                       acc == sum_e (Seq.slice vmsg (SZ.v lo) (SZ.v hi)))
{
  let mut acc = zero;
  let mut i = lo;
  assert (pure (Seq.equal (Seq.slice vmsg (SZ.v lo) (SZ.v lo)) Seq.empty));
  while (let vi = !i; SZ.lt vi hi)
  invariant exists* (vi: SZ.t) (vacc: e).
    R.pts_to i vi ** R.pts_to acc vacc ** A.pts_to msg #pm vmsg **
    pure (SZ.v lo <= SZ.v vi /\ SZ.v vi <= SZ.v hi /\ vacc == sum_e (Seq.slice vmsg (SZ.v lo) (SZ.v vi)))
  decreases (SZ.v hi - SZ.v (!i))
  {
    let vi = !i;
    let x = A.(msg.(vi));
    let vacc = !acc;
    sum_from_snoc zero (Seq.slice vmsg (SZ.v lo) (SZ.v vi)) x;
    assert (pure (Seq.equal (Seq.slice vmsg (SZ.v lo) (SZ.v vi + 1))
                            (Seq.snoc (Seq.slice vmsg (SZ.v lo) (SZ.v vi)) x)));
    acc := eadd vacc x;
    i := SZ.add vi 1sz;
  };
  !acc
}

fn horner (msg: A.array e) (count: SZ.t) (x: e) (#pm: perm) (#vmsg: erased (Seq.seq e))
requires A.pts_to msg #pm vmsg ** pure (SZ.v count <= Seq.length vmsg)
returns acc: e
ensures A.pts_to msg #pm vmsg ** pure (SZ.v count <= Seq.length vmsg /\
                                       acc == poly_eval (Seq.slice vmsg 0 (SZ.v count)) x)
{
  let mut acc = zero;
  let mut i = count;
  assert (pure (Seq.equal (Seq.slice (Seq.slice vmsg 0 (SZ.v count)) (SZ.v count) (SZ.v count)) Seq.empty));
  while (let vi = !i; SZ.gt vi 0sz)
  invariant exists* (vi: SZ.t) (vacc: e).
    R.pts_to i vi ** R.pts_to acc vacc ** A.pts_to msg #pm vmsg **
    pure (SZ.v vi <= SZ.v count /\ SZ.v count <= Seq.length vmsg /\
          vacc == poly_eval (Seq.slice (Seq.slice vmsg 0 (SZ.v count)) (SZ.v vi) (SZ.v count)) x)
  decreases (SZ.v (!i))
  {
    let vi = !i;
    let k = SZ.sub vi 1sz;
    let c = A.(msg.(k));
    let vacc = !acc;
    poly_eval_suffix (Seq.slice vmsg 0 (SZ.v count)) x (SZ.v k);
    acc := eadd (emul vacc x) c;
    i := k;
  };
  assert (pure (Seq.equal (Seq.slice (Seq.slice vmsg 0 (SZ.v count)) 0 (SZ.v count)) (Seq.slice vmsg 0 (SZ.v count))));
  !acc
}

/// {2 One round's polynomial}

/// The message in the buffer: the scalars read sit at `1..count`, and the derived coefficient goes in where the round's
/// mode puts it.
let plain_message_buffer (claim acc: e) (xs: Seq.seq e { Seq.length xs >= 1 }) (vmsg: Seq.seq e) (count: nat)
  : Lemma (requires count >= 2 /\ count <= Seq.length vmsg /\ Seq.length xs == count - 1 /\
                    Seq.index vmsg 0 == Seq.head xs /\ Seq.index vmsg 1 == eadd claim acc /\
                    acc == sum_e (Seq.tail xs) /\
                    (forall (k: nat). 2 <= k /\ k < count ==> Seq.index vmsg k == Seq.index xs (k - 1)))
          (ensures Seq.slice vmsg 0 count == message_of claim None xs)
  = assert (Seq.equal (Seq.slice vmsg 0 count) (message_of claim None xs))

let eq_message_buffer (claim r acc: e) (xs: Seq.seq e) (vmsg: Seq.seq e) (count: nat)
  : Lemma (requires count >= 2 /\ count <= Seq.length vmsg /\ Seq.length xs == count - 1 /\
                    Seq.index vmsg 0 == eadd claim (emul r acc) /\ acc == sum_e xs /\
                    (forall (k: nat). 1 <= k /\ k < count ==> Seq.index vmsg k == Seq.index xs (k - 1)))
          (ensures Seq.slice vmsg 0 count == message_of claim (Some r) xs)
  = assert (Seq.equal (Seq.slice vmsg 0 count) (message_of claim (Some r) xs))

#push-options "--z3rlimit 100"
fn round_poly_impl (st: A.array S64.t) (meta: A.array U64.t) (stream: A.array e) (slen: SZ.t) (off: R.ref SZ.t)
                   (msg: A.array e) (count: SZ.t) (claim: e) (has_eq: bool) (eq_factor: e)
                   (#vst: erased (Seq.seq S64.t)) (#vmeta: erased (Seq.seq U64.t))
                   (#ps: perm) (#vs: erased (Seq.seq e)) (#voff: erased SZ.t) (#vmsg: erased (Seq.seq e))
                   (#s: erased pstate)
requires A.pts_to st vst ** A.pts_to meta vmeta ** A.pts_to stream #ps vs ** R.pts_to off voff ** A.pts_to msg vmsg **
         pure (pstate_rep vst vmeta vs (SZ.v voff) s /\ SZ.v slen == Seq.length vs /\
               2 <= SZ.v count /\ SZ.v count <= max_count /\ Seq.length vmsg == max_count)
returns ok: bool
ensures exists* vst' vmeta' voff' vmsg'.
  A.pts_to st vst' ** A.pts_to meta vmeta' ** A.pts_to stream #ps vs ** R.pts_to off voff' ** A.pts_to msg vmsg' **
  pure (2 <= SZ.v count /\ SZ.v count <= max_count /\ Seq.length vmsg' == max_count /\
        ran (round_poly (SZ.v count) claim (opt has_eq eq_factor)) s ok vst' vmeta' vs (SZ.v voff') /\
        (ok ==> Seq.slice vmsg' 0 (SZ.v count) ==
                fst (Some?.v (run (round_poly (SZ.v count) claim (opt has_eq eq_factor)) s))))
{
  A.pts_to_len msg;
  round_poly_unfold (SZ.v count) claim (opt has_eq eq_factor) s;
  run_read_scalars (SZ.v count - 1) s;
  let k = SZ.sub count 1sz;
  let ok1 = read_many st meta stream slen off msg 1sz k #_ #_ #_ #_ #_ #_ #s;
  if (not ok1) {
    false
  } else {
    with vmsg1. assert (A.pts_to msg vmsg1);
    let xs : erased (Seq.seq e) = hide (fst (Some?.v (run (read_scalars (SZ.v k)) s)));
    let s1 : erased pstate = hide (snd (Some?.v (run (read_scalars (SZ.v k)) s)));
    assert (pure (forall (j: nat). 1 <= j /\ j < SZ.v count ==> Seq.index vmsg1 j == Seq.index xs (j - 1)));
    if (has_eq) {
      let acc = sum_range msg 1sz count;
      assert (pure (Seq.equal (Seq.slice vmsg1 1 (SZ.v count)) xs));
      A.(msg.(0sz) <- eadd claim (emul eq_factor acc));
      with vmsg2. assert (A.pts_to msg vmsg2);
      eq_message_buffer claim eq_factor acc xs vmsg2 (SZ.v count);
      grind st meta stream slen off (round_bits count) #_ #_ #_ #_ #_ #s1
    } else {
      let first = A.(msg.(1sz));
      let acc = sum_range msg 2sz count;
      assert (pure (Seq.equal (Seq.slice vmsg1 2 (SZ.v count)) (Seq.tail xs)));
      A.(msg.(0sz) <- first);
      A.(msg.(1sz) <- eadd claim acc);
      with vmsg2. assert (A.pts_to msg vmsg2);
      plain_message_buffer claim acc xs vmsg2 (SZ.v count);
      grind st meta stream slen off (round_bits (SZ.sub count 1sz)) #_ #_ #_ #_ #_ #s1
    }
  }
}
#pop-options

/// {2 The rounds}

let eqs_of (flags: Seq.seq bool) (vals: Seq.seq e { Seq.length vals == Seq.length flags }) : Seq.seq (option e) =
  Seq.init (Seq.length flags) (fun i -> opt (Seq.index flags i) (Seq.index vals i))

/// The pieces of `rounds`, with defaults where it failed.
let r_point (r: option (Seq.seq e & e & pstate)) : Seq.seq e = match r with Some (pt, _, _) -> pt | None -> Seq.empty
let r_claim (r: option (Seq.seq e & e & pstate)) : e = match r with Some (_, c, _) -> c | None -> zero
let r_state (r: option (Seq.seq e & e & pstate)) (d: pstate) : pstate = match r with Some (_, _, s) -> s | None -> d

/// The loop's state after round `j`: the challenges so far are the point's first `j` entries.
let after_rounds (claim0: e) (count: nat { count >= 2 }) (eqs: Seq.seq (option e)) (s0: pstate)
                 (j: nat { j <= Seq.length eqs }) (vpoint: Seq.seq e) (claim: e)
                 (vst: Seq.seq S64.t) (vmeta: Seq.seq U64.t) (vs: Seq.seq e) (off: nat) : prop =
  let r = rounds claim0 count eqs s0 j in
  Some? r /\ j <= Seq.length vpoint /\ Seq.slice vpoint 0 j == r_point r /\ claim == r_claim r /\
  pstate_rep vst vmeta vs off (r_state r s0)

let rounds_step (claim0: e) (count: nat { count >= 2 }) (eqs: Seq.seq (option e)) (s0: pstate)
                (j: nat { j < Seq.length eqs })
  : Lemma (rounds claim0 count eqs s0 (j + 1) ==
           (match rounds claim0 count eqs s0 j with
            | None -> None
            | Some (pt, c, s1) ->
              match one_round count (Seq.index eqs j) c s1 with
              | None -> None
              | Some (ch, c', s2) -> Some (Seq.snoc pt ch, c', s2)))
  = ()

let point_snoc (vpoint: Seq.seq e) (pt: Seq.seq e) (j: nat) (ch: e)
  : Lemma (requires j < Seq.length vpoint /\ Seq.slice vpoint 0 j == pt)
          (ensures Seq.slice (Seq.upd vpoint j ch) 0 (j + 1) == Seq.snoc pt ch)
  = assert (Seq.equal (Seq.slice (Seq.upd vpoint j ch) 0 (j + 1)) (Seq.snoc pt ch))

/// Whether the rounds ran, and the final claim.
type result = { ok: bool; value: e }

#push-options "--z3rlimit 200"
/// `n` rounds of `count` coefficients each, round `i` in equality mode when `flags[i]`, with factor `vals[i]`. The
/// challenges go to `point[0, n)`; the final claim is returned.
fn sumcheck_impl (st: A.array S64.t) (meta: A.array U64.t) (stream: A.array e) (slen: SZ.t) (off: R.ref SZ.t)
                 (claim0: e) (count: SZ.t) (flags: A.array bool) (vals: A.array e) (n: SZ.t) (point: A.array e)
                 (#vst: erased (Seq.seq S64.t)) (#vmeta: erased (Seq.seq U64.t))
                 (#ps: perm) (#vs: erased (Seq.seq e)) (#voff: erased SZ.t)
                 (#pf: perm) (#vflags: erased (Seq.seq bool)) (#pv: perm) (#vvals: erased (Seq.seq e))
                 (#vpoint: erased (Seq.seq e)) (#s: erased pstate)
requires A.pts_to st vst ** A.pts_to meta vmeta ** A.pts_to stream #ps vs ** R.pts_to off voff **
         A.pts_to flags #pf vflags ** A.pts_to vals #pv vvals ** A.pts_to point vpoint **
         pure (pstate_rep vst vmeta vs (SZ.v voff) s /\ SZ.v slen == Seq.length vs /\
               2 <= SZ.v count /\ SZ.v count <= max_count /\
               Seq.length vflags == SZ.v n /\ Seq.length vvals == SZ.v n /\ Seq.length vpoint == SZ.v n)
returns r: result
ensures exists* vst' vmeta' voff' vpoint'.
  A.pts_to st vst' ** A.pts_to meta vmeta' ** A.pts_to stream #ps vs ** R.pts_to off voff' **
  A.pts_to flags #pf vflags ** A.pts_to vals #pv vvals ** A.pts_to point vpoint' **
  pure (2 <= SZ.v count /\ Seq.length vflags == SZ.v n /\ Seq.length vvals == SZ.v n /\
        ran (sumcheck claim0 (SZ.v count) (eqs_of vflags vvals)) s r.ok vst' vmeta' vs (SZ.v voff') /\
        (r.ok ==> (vpoint' == fst (fst (Some?.v (run (sumcheck claim0 (SZ.v count) (eqs_of vflags vvals)) s))) /\
                    r.value == snd (fst (Some?.v (run (sumcheck claim0 (SZ.v count) (eqs_of vflags vvals)) s))))))
{
  A.pts_to_len flags;
  A.pts_to_len vals;
  A.pts_to_len point;
  let eqs : erased (Seq.seq (option e)) = hide (eqs_of vflags vvals);
  let mut msg = [| zero; 17sz |];
  let mut claim = claim0;
  let mut j = 0sz;
  let mut ok = true;
  assert (pure (Seq.equal (Seq.slice vpoint 0 0) Seq.empty));
  while (let vok = !ok; let vj = !j; vok && SZ.lt vj n)
  invariant exists* (vok: bool) (vj: SZ.t) (vclaim: e) (vst1: Seq.seq S64.t) (vmeta1: Seq.seq U64.t) (voff1: SZ.t)
                    (vpoint1: Seq.seq e) (vmsg: Seq.seq e).
    R.pts_to ok vok ** R.pts_to j vj ** R.pts_to claim vclaim ** A.pts_to msg vmsg **
    A.pts_to st vst1 ** A.pts_to meta vmeta1 ** A.pts_to stream #ps vs ** R.pts_to off voff1 **
    A.pts_to flags #pf vflags ** A.pts_to vals #pv vvals ** A.pts_to point vpoint1 **
    pure (SZ.v vj <= SZ.v n /\ Seq.length vmsg == max_count /\ Seq.length vpoint1 == SZ.v n /\
          (vok ==> after_rounds claim0 (SZ.v count) eqs s (SZ.v vj) vpoint1 vclaim vst1 vmeta1 vs (SZ.v voff1)) /\
          (not vok ==> SZ.v vj < SZ.v n /\ rounds claim0 (SZ.v count) eqs s (SZ.v vj + 1) == None))
  decreases (SZ.v n - SZ.v (!j) + (if !ok then 1 else 0))
  {
    let vj = !j;
    let vclaim = !claim;
    let sj : erased pstate = hide (r_state (rounds claim0 (SZ.v count) eqs s (SZ.v vj)) s);
    let has_eq = A.(flags.(vj));
    let r = A.(vals.(vj));
    rounds_step claim0 (SZ.v count) eqs s (SZ.v vj);
    assert (pure (Seq.index eqs (SZ.v vj) == opt has_eq r));
    let ok1 = round_poly_impl st meta stream slen off msg count vclaim has_eq r #_ #_ #_ #_ #_ #_ #sj;
    if (ok1) {
      let s1 : erased pstate = hide (snd (Some?.v (run (round_poly (SZ.v count) vclaim (opt has_eq r)) sj)));
      with voff2. assert (R.pts_to off voff2);
      let c = sample st meta #_ #_ #vs #(hide (SZ.v voff2)) #s1;
      let next = horner msg count c;
      with vpoint1. assert (A.pts_to point vpoint1);
      point_snoc vpoint1 (r_point (rounds claim0 (SZ.v count) eqs s (SZ.v vj))) (SZ.v vj) c;
      A.(point.(vj) <- c);
      claim := next;
      j := SZ.add vj 1sz;
    } else {
      ok := false;
    }
  };
  let vok = !ok;
  let vclaim = !claim;
  with vj. assert (R.pts_to j vj);
  if (vok) {
    sumcheck_done claim0 (SZ.v count) eqs s;
    with vpoint1. assert (A.pts_to point vpoint1);
    assert (pure (Seq.equal (Seq.slice vpoint1 0 (SZ.v n)) vpoint1));
    Mkresult true vclaim
  } else {
    sumcheck_split claim0 (SZ.v count) eqs s (SZ.v vj + 1);
    Mkresult false vclaim
  }
}
#pop-options
