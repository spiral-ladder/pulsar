module LeanVm.Whir.Rounds

/// The transcript steps of a WHIR level, each proved against `run` of its `LeanVm.Spec.Whir` program:
/// `sample_challenges`, a fold round, a level's fold rounds, and `sample_queries`.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Sponge
open LeanVm.Spec.Program
open LeanVm.Spec.Whir
open LeanVm.Whir.World

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module MK = LeanVm.Merkle
module K = LeanVm.Whir.Kernels
module C = LeanVm.Whir.Chunk
module ML = LeanVm.Spec.Multilinear

/// {2 `sample_challenges`}

let sc_after (n: nat) (s: pstate) : Seq.seq e & pstate =
  match run (sample_challenges n) s with Some r -> r | None -> (Seq.empty, s)

let rec sc_total (n: nat) (s: pstate) : Lemma (ensures Some? (run (sample_challenges n) s)) (decreases n) =
  if n = 0 then sample_challenges_zero s
  else begin
    sample_challenges_unfold n s;
    run_sample s;
    sc_total (n - 1) (snd (Some?.v (run sample_challenge s)))
  end

let sc_step (n: pos) (s: pstate)
  : Lemma (Some? (run sample_challenge s) /\
           sc_after n s ==
           (let s1 = snd (Some?.v (run sample_challenge s)) in
            (Seq.cons (fst (Some?.v (run sample_challenge s))) (fst (sc_after (n - 1) s1)), snd (sc_after (n - 1) s1))))
  = sample_challenges_unfold n s;
    run_sample s;
    sc_total (n - 1) (snd (Some?.v (run sample_challenge s)))

let sc_snoc (vd: Seq.seq e) (lo j: nat) (c: e) (rest: Seq.seq e)
  : Lemma (requires lo + j < Seq.length vd)
          (ensures Seq.append (Seq.slice vd lo (lo + j)) (Seq.cons c rest) ==
                   Seq.append (Seq.slice (Seq.upd vd (lo + j) c) lo (lo + j + 1)) rest)
  = assert (Seq.equal (Seq.slice (Seq.upd vd (lo + j) c) lo (lo + j + 1)) (Seq.snoc (Seq.slice vd lo (lo + j)) c));
    assert (Seq.equal (Seq.append (Seq.slice vd lo (lo + j)) (Seq.cons c rest))
                      (Seq.append (Seq.snoc (Seq.slice vd lo (lo + j)) c) rest))

#push-options "--z3rlimit 80"
/// `sample_challenges n` into `dst[lo, lo + n)`; it always runs.
fn samples_impl (w: warr) (dst: A.array e) (lo n: SZ.t)
                (#pd: erased pdata) (#o: erased (option pstate)) (#vdst: erased (Seq.seq e))
requires world w pd o ** A.pts_to dst vdst **
         pure (Some? o /\ SZ.v lo + SZ.v n <= Seq.length vdst /\ SZ.fits (SZ.v lo + SZ.v n))
ensures exists* o' vdst'. world w pd o' ** A.pts_to dst vdst' **
  pure (Some? o /\ stepped (sample_challenges (SZ.v n)) (Some?.v o) true o' /\ nroots o' == nroots o /\
        Seq.length vdst' == Seq.length vdst /\ SZ.v lo + SZ.v n <= Seq.length vdst /\
        Seq.slice vdst' (SZ.v lo) (SZ.v lo + SZ.v n) == value_of (sample_challenges (SZ.v n)) (Some?.v o) /\
        (forall (k: nat). k < Seq.length vdst /\ (k < SZ.v lo \/ SZ.v lo + SZ.v n <= k) ==>
           Seq.index vdst' k == Seq.index vdst k))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  sc_total (SZ.v n) s0;
  A.pts_to_len dst;
  assert (pure (Seq.equal (Seq.append (Seq.slice vdst (SZ.v lo) (SZ.v lo)) (fst (sc_after (SZ.v n) s0)))
                          (fst (sc_after (SZ.v n) s0))));
  let mut j = 0sz;
  while (let vj = !j; SZ.lt vj n)
  invariant exists* (vj: SZ.t) (oj: option pstate) (vd1: Seq.seq e).
    R.pts_to j vj ** world w pd oj ** A.pts_to dst vd1 **
    pure (SZ.v vj <= SZ.v n /\ Some? oj /\ nroots oj == nroots o /\ Seq.length vd1 == Seq.length vdst /\
          sc_after (SZ.v n) s0 ==
          (Seq.append (Seq.slice vd1 (SZ.v lo) (SZ.v lo + SZ.v vj)) (fst (sc_after (SZ.v n - SZ.v vj) (Some?.v oj))),
           snd (sc_after (SZ.v n - SZ.v vj) (Some?.v oj))) /\
          (forall (k: nat). k < Seq.length vdst /\ (k < SZ.v lo \/ SZ.v lo + SZ.v vj <= k) ==>
             Seq.index vd1 k == Seq.index vdst k))
  decreases (SZ.v n - SZ.v (!j))
  {
    let vj = !j;
    with oj. assert (world w pd oj);
    with vd1. assert (A.pts_to dst vd1);
    sc_step (SZ.v n - SZ.v vj) (Some?.v oj);
    let c = w_sample w;
    with o1. assert (world w pd o1);
    sc_snoc vd1 (SZ.v lo) (SZ.v vj) c (fst (sc_after (SZ.v n - SZ.v vj - 1) (Some?.v o1)));
    A.(dst.(SZ.add lo vj) <- c);
    j := SZ.add vj 1sz;
  };
  with vj. assert (R.pts_to j vj);
  assert (pure (SZ.v vj == SZ.v n));
  with oj. assert (world w pd oj);
  sample_challenges_zero (Some?.v oj);
  with vd1. assert (A.pts_to dst vd1);
  assert (pure (Seq.equal (Seq.append (Seq.slice vd1 (SZ.v lo) (SZ.v lo + SZ.v n)) Seq.empty)
                          (Seq.slice vd1 (SZ.v lo) (SZ.v lo + SZ.v n))));
  ()
}
#pop-options

/// {2 One fold round}

/// What a fold round leaves, for the state `ws` and the claim, `alphas`, rounds in memory.
let round_out (ws ws': whir_state) (round: fold_round) (claim: e) (vpt: Seq.seq e) (nal: nat)
              (vra vrb: Seq.seq e) (r: nat) : prop =
  nal + 1 <= Seq.length vpt /\ r < Seq.length vra /\ r < Seq.length vrb /\
  ws'.claim == claim /\ ws'.alphas == Seq.slice vpt 0 (nal + 1) /\ ws'.glued == ws.glued /\
  round == { alpha = Seq.index vra r; beta = Seq.index vrb r }

let alphas_snoc (vpt: Seq.seq e) (nal: nat) (a: e)
  : Lemma (requires nal < Seq.length vpt)
          (ensures Seq.slice (Seq.upd vpt nal a) 0 (nal + 1) == Seq.snoc (Seq.slice vpt 0 nal) a)
  = assert (Seq.equal (Seq.slice (Seq.upd vpt nal a) 0 (nal + 1)) (Seq.snoc (Seq.slice vpt 0 nal) a))

#push-options "--z3rlimit 100"
/// `fold_round_prog ws`: four scalars, a grind, `α`, `β`; `α` goes to `pt[nal]` and the round to `(ra[r], rb[r])`.
fn fold_round_impl (w: warr) (pt ra rb: A.array e) (nal r: SZ.t) (claim: e)
                   (#pd: erased pdata) (#o: erased (option pstate)) (#ws: erased whir_state)
                   (#vpt #vra #vrb: erased (Seq.seq e))
requires world w pd o ** A.pts_to pt vpt ** A.pts_to ra vra ** A.pts_to rb vrb **
         pure (Some? o /\ ws.claim == claim /\ SZ.v nal < Seq.length vpt /\ ws.alphas == Seq.slice vpt 0 (SZ.v nal) /\
               SZ.v r < Seq.length vra /\ SZ.v r < Seq.length vrb)
returns res: rv
ensures exists* o' vpt' vra' vrb'. world w pd o' ** A.pts_to pt vpt' ** A.pts_to ra vra' ** A.pts_to rb vrb' **
  pure (Some? o /\ stepped (fold_round_prog ws) (Some?.v o) res.rok o' /\ (res.rok ==> nroots o' == nroots o) /\
        Seq.length vpt' == Seq.length vpt /\ Seq.length vra' == Seq.length vra /\ Seq.length vrb' == Seq.length vrb /\
        SZ.v nal < Seq.length vpt /\ SZ.v r < Seq.length vra /\ SZ.v r < Seq.length vrb /\
        (forall (k: nat). k < SZ.v nal ==> Seq.index vpt' k == Seq.index vpt k) /\
        (forall (k: nat). k < SZ.v r ==> Seq.index vra' k == Seq.index vra k /\ Seq.index vrb' k == Seq.index vrb k) /\
        (res.rok ==> round_out ws (fst (value_of (fold_round_prog ws) (Some?.v o)))
                               (snd (value_of (fold_round_prog ws) (Some?.v o))) res.rval vpt' (SZ.v nal)
                               vra' vrb' (SZ.v r)))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  fold_round_unfold ws s0;
  let u0 = w_read1 w;
  if (not u0.rok) {
    Mkrv false zero
  } else {
    let x1 = w_read1 w;
    if (not x1.rok) {
      Mkrv false zero
    } else {
      let c0 = w_read1 w;
      if (not c0.rok) {
        Mkrv false zero
      } else {
        let c1 = w_read1 w;
        if (not c1.rok) {
          Mkrv false zero
        } else {
          let g = w_grind w 7ul;
          if (not g) {
            Mkrv false zero
          } else {
            let alpha = w_sample w;
            let beta = w_sample w;
            alphas_snoc vpt (SZ.v nal) alpha;
            A.(pt.(nal) <- alpha);
            A.(ra.(r) <- alpha);
            A.(rb.(r) <- beta);
            let u = u0.rval;
            let wv = x1.rval;
            let a0 = c0.rval;
            let a1 = c1.rval;
            Mkrv true (eadd (eadd (eadd (eadd u (emul alpha (eadd u claim))) (emul (emul alpha alpha) wv))
                                    (emul beta a0))
                              (emul (emul alpha beta) (eadd a0 a1)))
          }
        }
      }
    }
  }
}
#pop-options

/// {2 A level's fold rounds}

/// The loop's state after `j` rounds.
let rounds_inv (ws: whir_state) (s0: pstate) (j: nat) (claim: e) (vpt: Seq.seq e) (nal: nat) (vra vrb: Seq.seq e)
               (o: option pstate) : prop =
  Some? (fold_upto ws s0 j) /\ Some? o /\
  (let (wsj, rsj, stj) = Some?.v (fold_upto ws s0 j) in
   stj == Some?.v o /\ wsj.claim == claim /\ nal + j <= Seq.length vpt /\ wsj.alphas == Seq.slice vpt 0 (nal + j) /\
   wsj.glued == ws.glued /\ K.rounds_rep vra vrb j rsj)

let rounds_inv_step (ws: whir_state) (s0: pstate) (j: nat) (claim claim': e) (vpt vpt': Seq.seq e) (nal: nat)
                    (vra vrb vra' vrb': Seq.seq e) (o o': option pstate) (ok: bool)
  : Lemma (requires rounds_inv ws s0 j claim vpt nal vra vrb o /\
                    (let (wsj, _, stj) = Some?.v (fold_upto ws s0 j) in
                     stepped (fold_round_prog wsj) stj ok o' /\
                     Seq.length vpt' == Seq.length vpt /\ Seq.length vra' == Seq.length vra /\
                     Seq.length vrb' == Seq.length vrb /\
                     (forall (k: nat). k < nal + j ==> Seq.index vpt' k == Seq.index vpt k) /\
                     (forall (k: nat). k < j ==> Seq.index vra' k == Seq.index vra k /\ Seq.index vrb' k == Seq.index vrb k) /\
                     (ok ==> round_out wsj (fst (value_of (fold_round_prog wsj) stj))
                                          (snd (value_of (fold_round_prog wsj) stj)) claim' vpt' (nal + j) vra' vrb' j)))
          (ensures (ok ==> rounds_inv ws s0 (j + 1) claim' vpt' nal vra' vrb' o') /\
                   (not ok ==> fold_upto ws s0 (j + 1) == None))
  = let (wsj, rsj, stj) = Some?.v (fold_upto ws s0 j) in
    if ok then begin
      let (ws1, round) = value_of (fold_round_prog wsj) stj in
      assert (Seq.equal (Seq.slice vpt' 0 (nal + j)) (Seq.slice vpt 0 (nal + j)));
      assert (Seq.length (Seq.snoc rsj round) == j + 1);
      assert (forall (k: nat). k < j ==> Seq.index (Seq.snoc rsj round) k == Seq.index rsj k)
    end

#push-options "--z3rlimit 100"
/// `fold_rounds n ws`: the rounds' `α` go to `pt[nal, nal + n)` and the rounds to `ra`, `rb`; the folded claim.
fn fold_rounds_impl (w: warr) (pt ra rb: A.array e) (nal n: SZ.t) (claim: e)
                    (#pd: erased pdata) (#o: erased (option pstate)) (#ws: erased whir_state)
                    (#vpt #vra #vrb: erased (Seq.seq e))
requires world w pd o ** A.pts_to pt vpt ** A.pts_to ra vra ** A.pts_to rb vrb **
         pure (Some? o /\ ws.claim == claim /\ SZ.v nal + SZ.v n <= Seq.length vpt /\
               ws.alphas == Seq.slice vpt 0 (SZ.v nal) /\ SZ.v n <= Seq.length vra /\ SZ.v n <= Seq.length vrb)
returns res: rv
ensures exists* o' vpt' vra' vrb'. world w pd o' ** A.pts_to pt vpt' ** A.pts_to ra vra' ** A.pts_to rb vrb' **
  pure (Some? o /\ stepped (fold_rounds (SZ.v n) ws) (Some?.v o) res.rok o' /\ (res.rok ==> nroots o' == nroots o) /\
        Seq.length vpt' == Seq.length vpt /\ Seq.length vra' == Seq.length vra /\ Seq.length vrb' == Seq.length vrb /\
        SZ.v nal + SZ.v n <= Seq.length vpt /\
        (forall (k: nat). k < SZ.v nal ==> Seq.index vpt' k == Seq.index vpt k) /\
        (res.rok ==> (let (ws', rs) = value_of (fold_rounds (SZ.v n) ws) (Some?.v o) in
                      ws'.claim == res.rval /\ ws'.alphas == Seq.slice vpt' 0 (SZ.v nal + SZ.v n) /\
                      ws'.glued == ws.glued /\ K.rounds_rep vra' vrb' (SZ.v n) rs)))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  A.pts_to_len pt;
  A.pts_to_len ra;
  A.pts_to_len rb;
  assert (pure (Seq.equal (Seq.slice vpt 0 (SZ.v nal + 0)) (Seq.slice vpt 0 (SZ.v nal))));
  assert (pure (K.rounds_rep vra vrb 0 Seq.empty));
  let mut c = claim;
  let mut j = 0sz;
  let mut ok = true;
  while (let vok = !ok; let vj = !j; vok && SZ.lt vj n)
  invariant exists* (vok: bool) (vj: SZ.t) (vc: e) (oj: option pstate) (vpt1 vra1 vrb1: Seq.seq e).
    R.pts_to ok vok ** R.pts_to j vj ** R.pts_to c vc ** world w pd oj **
    A.pts_to pt vpt1 ** A.pts_to ra vra1 ** A.pts_to rb vrb1 **
    pure (SZ.v vj <= SZ.v n /\ Seq.length vpt1 == Seq.length vpt /\ Seq.length vra1 == Seq.length vra /\
          Seq.length vrb1 == Seq.length vrb /\
          (forall (k: nat). k < SZ.v nal ==> Seq.index vpt1 k == Seq.index vpt k) /\
          (vok ==> rounds_inv ws s0 (SZ.v vj) vc vpt1 (SZ.v nal) vra1 vrb1 oj /\ nroots oj == nroots o) /\
          (not vok ==> SZ.v vj < SZ.v n /\ fold_upto ws s0 (SZ.v vj + 1) == None))
  decreases (SZ.v n - SZ.v (!j) + (if !ok then 1 else 0))
  {
    let vj = !j;
    let vc = !c;
    with oj vpt1 vra1 vrb1. assert (world w pd oj ** A.pts_to pt vpt1 ** A.pts_to ra vra1 ** A.pts_to rb vrb1);
    let wsj : erased whir_state = hide (let (x, _, _) = Some?.v (fold_upto ws s0 (SZ.v vj)) in x);
    let res = fold_round_impl w pt ra rb (SZ.add nal vj) vj vc #_ #_ #wsj;
    with o1 vpt2 vra2 vrb2. assert (world w pd o1 ** A.pts_to pt vpt2 ** A.pts_to ra vra2 ** A.pts_to rb vrb2);
    rounds_inv_step ws s0 (SZ.v vj) vc res.rval vpt1 vpt2 (SZ.v nal) vra1 vrb1 vra2 vrb2 oj o1 res.rok;
    if (res.rok) {
      c := res.rval;
      j := SZ.add vj 1sz;
    } else {
      ok := false;
    }
  };
  let vok = !ok;
  let vc = !c;
  with vj. assert (R.pts_to j vj);
  if (vok) {
    assert (pure (SZ.v vj == SZ.v n));
    fold_rounds_done (SZ.v n) ws s0;
    Mkrv true vc
  } else {
    fold_rounds_split (SZ.v n) ws s0 (SZ.v vj + 1);
    Mkrv false vc
  }
}
#pop-options

/// {2 `sample_queries`}

let prepend_q (pre: Seq.seq nat) (r: option (Seq.seq nat & pstate)) : option (Seq.seq nat & pstate) =
  match r with None -> None | Some (xs, s) -> Some (Seq.append pre xs, s)

/// Position `v` of the sample, for `v < n` and `n d <= 128`.
let chunk_sz (c: e) (v d n: SZ.t)
  : Pure U64.t (requires 0 < SZ.v d /\ SZ.v d < 64 /\ SZ.v v < SZ.v n /\ SZ.v n * SZ.v d <= 128)
               (ensures fun r -> U64.v r == C.qpos c (SZ.v d) (SZ.v v))
  = FStar.Math.Lemmas.lemma_mult_le_right (SZ.v d) (SZ.v v + 1) (SZ.v n);
    assert_norm (pow2 32 == 4294967296);
    C.chunk_at c (K.sz_u32 v) (K.sz_u32 d)

let chunk_upd (c: e) (d: nat) (vd: Seq.seq U64.t) (base v: nat) (x: U64.t)
  : Lemma (requires base + v < Seq.length vd /\ U64.v x == C.qpos c d v /\
                    (forall (t: nat). t < v ==> U64.v (Seq.index vd (base + t)) == C.qpos c d t))
          (ensures (forall (t: nat). t < v + 1 ==> U64.v (Seq.index (Seq.upd vd (base + v) x) (base + t)) == C.qpos c d t))
  = ()

#push-options "--z3rlimit 60"
/// `n` positions of one sample into `dst[base, base + n)`.
fn write_chunks (c: e) (d n: SZ.t) (dst: A.array U64.t) (base: SZ.t) (#vd: erased (Seq.seq U64.t))
requires A.pts_to dst vd **
         pure (0 < SZ.v d /\ SZ.v d < 64 /\ SZ.v n * SZ.v d <= 128 /\ SZ.v base + SZ.v n <= Seq.length vd /\
               SZ.fits (SZ.v base + SZ.v n))
ensures exists* vd'. A.pts_to dst vd' **
  pure (Seq.length vd' == Seq.length vd /\ SZ.v base + SZ.v n <= Seq.length vd /\
        (forall (ci: nat). ci < SZ.v n ==> U64.v (Seq.index vd' (SZ.v base + ci)) == C.qpos c (SZ.v d) ci) /\
        (forall (k: nat). k < Seq.length vd /\ (k < SZ.v base \/ SZ.v base + SZ.v n <= k) ==> Seq.index vd' k == Seq.index vd k))
{
  assert_norm (pow2 32 == 4294967296);
  let mut ci = 0sz;
  while (let v = !ci; SZ.lt v n)
  invariant exists* (v: SZ.t) (vd1: Seq.seq U64.t).
    R.pts_to ci v ** A.pts_to dst vd1 **
    pure (SZ.v v <= SZ.v n /\ Seq.length vd1 == Seq.length vd /\ SZ.v base + SZ.v n <= Seq.length vd /\
          (forall (t: nat). t < SZ.v v ==> U64.v (Seq.index vd1 (SZ.v base + t)) == C.qpos c (SZ.v d) t) /\
          (forall (k: nat). k < Seq.length vd /\ (k < SZ.v base \/ SZ.v base + SZ.v v <= k) ==> Seq.index vd1 k == Seq.index vd k))
  decreases (SZ.v n - SZ.v (!ci))
  {
    let v = !ci;
    let x = chunk_sz c v d n;
    with vd1. assert (A.pts_to dst vd1);
    chunk_upd c (SZ.v d) vd1 (SZ.v base) (SZ.v v) x;
    A.(dst.(SZ.add base v) <- x);
    ci := SZ.add v 1sz;
  };
  with v. assert (R.pts_to ci v);
  assert (pure (SZ.v v == SZ.v n));
  ()
}
#pop-options

#push-options "--z3rlimit 40"
let chunk_append (vd vd': Seq.seq U64.t) (lo j n: nat) (c: e) (d: nat)
  : Lemma (requires lo + j + n <= Seq.length vd /\ Seq.length vd' == Seq.length vd /\
                    (forall (ci: nat). ci < n ==> U64.v (Seq.index vd' (lo + j + ci)) == C.qpos c d ci) /\
                    (forall (k: nat). k < lo + j ==> Seq.index vd' k == Seq.index vd k))
          (ensures MK.positions_nat (Seq.slice vd' lo (lo + j + n)) ==
                   Seq.append (MK.positions_nat (Seq.slice vd lo (lo + j))) (query_chunk (e_to_nat c) d n))
  = let a = MK.positions_nat (Seq.slice vd' lo (lo + j + n)) in
    let b = Seq.append (MK.positions_nat (Seq.slice vd lo (lo + j))) (query_chunk (e_to_nat c) d n) in
    let aux (t: nat { t < j + n }) : Lemma (Seq.index a t == Seq.index b t) =
      if t < j then ()
      else begin
        C.qpos_def c d (t - j);
        assert (Seq.index a t == U64.v (Seq.index vd' (lo + j + (t - j))));
        assert (Seq.index (query_chunk (e_to_nat c) d n) (t - j) == C.chunk_val c ((t - j) * d) d)
      end
    in
    FStar.Classical.forall_intro aux;
    assert (Seq.equal a b)
#pop-options

let prepend_q_empty (r: option (Seq.seq nat & pstate)) : Lemma (prepend_q Seq.empty r == r) =
  match r with None -> () | Some (xs, _) -> assert (Seq.equal (Seq.append Seq.empty xs) xs)

let prepend_q_append (pre: Seq.seq nat) (chunk: Seq.seq nat) (r: option (Seq.seq nat & pstate))
  : Lemma (prepend_q pre (prepend_q chunk r) == prepend_q (Seq.append pre chunk) r)
  = match r with
    | None -> ()
    | Some (xs, _) -> Seq.append_assoc pre chunk xs

/// The loop's state: `j` positions written, `fuel` samples left in the spec's budget.
let queries_inv (d count: nat) (s0: pstate) (vd: Seq.seq U64.t) (lo j fuel: nat) (o: option pstate) : prop =
  Some? o /\ lo + j <= Seq.length vd /\ j <= count /\ count - j <= fuel /\
  run (sample_queries_aux d count count) s0 ==
  prepend_q (MK.positions_nat (Seq.slice vd lo (lo + j))) (run (sample_queries_aux d fuel (count - j)) (Some?.v o))

#push-options "--z3rlimit 100"
let queries_step (d count: nat) (s0: pstate) (vd vd': Seq.seq U64.t) (lo j fuel: nat) (o o': option pstate)
                 (c: e) (n: nat)
  : Lemma (requires queries_inv d count s0 vd lo j fuel o /\ 0 < d /\ d < 64 /\ j < count /\
                    stepped sample_challenge (Some?.v o) true o' /\ c == value_of sample_challenge (Some?.v o) /\
                    n == ML.min (ndiv 128 d) (count - j) /\ lo + j + n <= Seq.length vd /\
                    Seq.length vd' == Seq.length vd /\
                    (forall (ci: nat). ci < n ==> U64.v (Seq.index vd' (lo + j + ci)) == C.qpos c d ci) /\
                    (forall (k: nat). k < lo + j ==> Seq.index vd' k == Seq.index vd k))
          (ensures queries_inv d count s0 vd' lo (j + n) (fuel - 1) o' /\ n > 0)
  = sample_queries_unfold d fuel (count - j) (Some?.v o);
    chunk_append vd vd' lo j n c d;
    let r = run (sample_queries_aux d (fuel - 1) (sub (count - j) n)) (Some?.v o') in
    prepend_q_append (MK.positions_nat (Seq.slice vd lo (lo + j))) (query_chunk (e_to_nat c) d n) r
#pop-options

#push-options "--z3rlimit 100"
/// `sample_queries d count` into `dst[lo, lo + count)`; it always runs.
fn sample_queries_impl (w: warr) (d count: SZ.t) (dst: A.array U64.t) (lo: SZ.t)
                       (#pd: erased pdata) (#o: erased (option pstate)) (#vdst: erased (Seq.seq U64.t))
requires world w pd o ** A.pts_to dst vdst **
         pure (Some? o /\ 0 < SZ.v d /\ SZ.v d < 64 /\ SZ.v lo + SZ.v count <= Seq.length vdst /\
               SZ.fits (SZ.v lo + SZ.v count))
ensures exists* o' vdst'. world w pd o' ** A.pts_to dst vdst' **
  pure (Some? o /\ stepped (sample_queries (SZ.v d) (SZ.v count)) (Some?.v o) true o' /\ nroots o' == nroots o /\
        Seq.length vdst' == Seq.length vdst /\ SZ.v lo + SZ.v count <= Seq.length vdst /\
        MK.positions_nat (Seq.slice vdst' (SZ.v lo) (SZ.v lo + SZ.v count)) ==
        value_of (sample_queries (SZ.v d) (SZ.v count)) (Some?.v o) /\
        (forall (k: nat). k < Seq.length vdst /\ (k < SZ.v lo \/ SZ.v lo + SZ.v count <= k) ==>
           Seq.index vdst' k == Seq.index vdst k))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  A.pts_to_len dst;
  assert (pure (Seq.equal (MK.positions_nat (Seq.slice vdst (SZ.v lo) (SZ.v lo))) Seq.empty));
  prepend_q_empty (run (sample_queries_aux (SZ.v d) (SZ.v count) (SZ.v count)) s0);
  let per = SZ.div 128sz d;
  let mut j = 0sz;
  let mut fuel = count;
  while (let vj = !j; SZ.lt vj count)
  invariant exists* (vj vfuel: SZ.t) (oj: option pstate) (vd1: Seq.seq U64.t).
    R.pts_to j vj ** R.pts_to fuel vfuel ** world w pd oj ** A.pts_to dst vd1 **
    pure (Seq.length vd1 == Seq.length vdst /\ nroots oj == nroots o /\
          queries_inv (SZ.v d) (SZ.v count) s0 vd1 (SZ.v lo) (SZ.v vj) (SZ.v vfuel) oj /\
          (forall (k: nat). k < Seq.length vdst /\ (k < SZ.v lo \/ SZ.v lo + SZ.v vj <= k) ==>
             Seq.index vd1 k == Seq.index vdst k))
  decreases (SZ.v count - SZ.v (!j))
  {
    let vj = !j;
    let vfuel = !fuel;
    with oj vd1. assert (world w pd oj ** A.pts_to dst vd1);
    let c = w_sample w;
    with o1. assert (world w pd o1);
    let left = SZ.sub count vj;
    let n = (if SZ.lt per left then per else left);
    FStar.Math.Lemmas.lemma_div_le 128 128 (SZ.v d);
    assert (pure (SZ.v n * SZ.v d <= 128));
    write_chunks c d n dst (SZ.add lo vj);
    with vd2. assert (A.pts_to dst vd2);
    queries_step (SZ.v d) (SZ.v count) s0 vd1 vd2 (SZ.v lo) (SZ.v vj) (SZ.v vfuel) oj o1 c (SZ.v n);
    j := SZ.add vj n;
    fuel := SZ.sub vfuel 1sz;
  };
  with vj vfuel oj. assert (R.pts_to j vj ** R.pts_to fuel vfuel ** world w pd oj);
  assert (pure (SZ.v vj == SZ.v count));
  sample_queries_stop (SZ.v d) (SZ.v vfuel) 0 (Some?.v oj);
  with vd1. assert (A.pts_to dst vd1);
  assert (pure (Seq.equal (Seq.append (MK.positions_nat (Seq.slice vd1 (SZ.v lo) (SZ.v lo + SZ.v count))) Seq.empty)
                          (MK.positions_nat (Seq.slice vd1 (SZ.v lo) (SZ.v lo + SZ.v count)))));
  ()
}
#pop-options
