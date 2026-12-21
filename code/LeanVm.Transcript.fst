module LeanVm.Transcript

/// The duplex sponge in memory, each operation proved to compute its `LeanVm.Spec.Sponge` counterpart.
///
/// Flat arrays and a pure invariant over their contents, as hacl-pulse keeps its sponge state
/// (`Hacl.Hash.SHA3.Streaming`, `stream_ok`):
/// https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/code/hash/Hacl.Hash.SHA3.Streaming.fst#L49-L56
///
///   st    25 lanes of Keccak state
///   meta  4 words: the number of waiting scalars, whether a ground challenge waits, its two limbs
///
/// A waiting scalar is written straight into the rate lanes it will occupy at the next permutation, so a permutation
/// zeroes the lanes no scalar took and permutes in place. The Rust copies the state into a fresh input instead.
/// `sponge_rep` says the lanes at and above the waiting scalars' are the spec state's, and the ones below are the
/// waiting scalars'.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Sponge
open LeanVm.Spec.Program

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U64 = FStar.UInt64
module S64 = Hacl.Secret.UInt64
module D = Hacl.Secret.Declassify
module SHA3 = Spec.SHA3
module K = LeanVm.Keccak
module U32 = FStar.UInt32
module R = Pulse.Lib.Reference

let lane_rep (sp: sponge) (i: nat { i < 25 }) : S64.t =
  if i < 4 * Seq.length sp.pending then S64.classify (pending_lane sp.pending i) else Seq.index sp.state i

let ground_rep (vmeta: Seq.seq U64.t { Seq.length vmeta == 4 }) (g: option e) : prop =
  match g with
  | None -> Seq.index vmeta 1 == 0uL
  | Some c -> Seq.index vmeta 1 == 1uL /\ Seq.index vmeta 2 == c.c0 /\ Seq.index vmeta 3 == c.c1

let sponge_rep (vst: Seq.seq S64.t) (vmeta: Seq.seq U64.t) (sp: sponge) : prop =
  Seq.length vst == 25 /\ Seq.length vmeta == 4 /\
  U64.v (Seq.index vmeta 0) == Seq.length sp.pending /\
  (forall (i: nat). i < 25 ==> Seq.index vst i == lane_rep sp i) /\
  ground_rep vmeta sp.ground

/// {2 Permutation}

/// The state before the permutation is `duplex_input`.
let duplex_input_eq (vst: Seq.seq S64.t) (sp: sponge)
  : Lemma (requires Seq.length vst == 25 /\
                    (forall (i: nat). i < 25 ==>
                       Seq.index vst i == (if 4 * Seq.length sp.pending <= i && i < 16 then S64.zero
                                           else lane_rep sp i)))
          (ensures vst == duplex_input sp)
  = assert (Seq.equal vst (duplex_input sp))

#push-options "--z3rlimit 40"
fn duplex_impl (st: A.array S64.t) (meta: A.array U64.t)
               (#vst: erased (Seq.seq S64.t)) (#vmeta: erased (Seq.seq U64.t)) (#sp: erased sponge)
requires A.pts_to st vst ** A.pts_to meta vmeta ** pure (sponge_rep vst vmeta sp)
ensures exists* vst' vmeta'. A.pts_to st vst' ** A.pts_to meta vmeta' ** pure (sponge_rep vst' vmeta' (duplex sp))
{
  A.pts_to_len st;
  A.pts_to_len meta;
  let n = A.(meta.(0sz));
  let mut i = SZ.mul 4sz (SZ.uint64_to_sizet n);
  while (let vi = !i; SZ.lt vi 16sz)
  invariant exists* (vi: SZ.t) (vst1: Seq.seq S64.t).
    pts_to i vi ** A.pts_to st vst1 ** A.pts_to meta vmeta **
    pure (Seq.length vst1 == 25 /\ 4 * Seq.length sp.pending <= SZ.v vi /\ SZ.v vi <= 16 /\
          (forall (k: nat). k < 25 ==>
             Seq.index vst1 k == (if 4 * Seq.length sp.pending <= k && k < SZ.v vi then S64.zero else lane_rep sp k)))
  decreases (16 - SZ.v (!i))
  {
    let vi = !i;
    let z : S64.t = S64.zero;
    A.(st.(vi) <- z);
    i := SZ.add vi 1sz;
  };
  with vst1. assert (A.pts_to st vst1);
  duplex_input_eq vst1 sp;
  K.keccak_f st;
  A.(meta.(0sz) <- 0uL);
  with vst2 vmeta2. assert (A.pts_to st vst2 ** A.pts_to meta vmeta2);
  assert (pure (Seq.equal vmeta2 (Seq.upd vmeta 0 0uL)));
  ()
}
#pop-options

/// {2 Absorbing, squeezing, grinding}

/// A full queue is permuted before a fifth scalar is absorbed.
let full_then (sp: sponge) : sponge = if Seq.length sp.pending = rate_scalars then duplex sp else sp

fn duplex_if_full (st: A.array S64.t) (meta: A.array U64.t)
                  (#vst: erased (Seq.seq S64.t)) (#vmeta: erased (Seq.seq U64.t)) (#sp: erased sponge)
requires A.pts_to st vst ** A.pts_to meta vmeta ** pure (sponge_rep vst vmeta sp)
ensures exists* vst' vmeta'.
  A.pts_to st vst' ** A.pts_to meta vmeta' ** pure (sponge_rep vst' vmeta' (full_then sp))
{
  A.pts_to_len meta;
  let n = A.(meta.(0sz));
  if (n = 4uL) {
    duplex_impl st meta #_ #_ #sp;
  } else {
    ()
  }
}

/// Lanes of a scalar written at the next free slot are `pending_lane` of the longer queue.
#push-options "--z3rlimit 40"
let absorb_lanes (sp: sponge) (x: e) (tag: U64.t) (vst: Seq.seq S64.t)
  : Lemma (requires Seq.length sp.pending < rate_scalars /\ Seq.length vst == 25 /\
                    (forall (i: nat). i < 25 ==>
                       Seq.index vst i ==
                         (let b = 4 * Seq.length sp.pending in
                          if i = b then S64.classify x.c0
                          else if i = b + 1 then S64.classify x.c1
                          else if i = b + 2 then S64.classify 0uL
                          else if i = b + 3 then S64.classify tag
                          else lane_rep sp i)))
          (ensures (forall (i: nat). i < 25 ==>
                      Seq.index vst i == lane_rep { sp with pending = Seq.snoc sp.pending (x, tag) } i))
  = let sp' = { sp with pending = Seq.snoc sp.pending (x, tag) } in
    let n = Seq.length sp.pending in
    let aux (i: nat { i < 25 }) : Lemma (Seq.index vst i == lane_rep sp' i) =
      FStar.Math.Lemmas.euclidean_division_definition i 4;
      FStar.Math.Lemmas.lemma_mod_lt i 4;
      if i < 4 * n then begin
        assert (i / 4 < n);
        assert (Seq.index sp'.pending (i / 4) == Seq.index sp.pending (i / 4))
      end
      else if i < 4 * n + 4 then begin
        assert (i / 4 == n);
        assert (i % 4 == i - 4 * n);
        assert (Seq.index sp'.pending (i / 4) == (x, tag))
      end
    in
    FStar.Classical.forall_intro aux
#pop-options

#push-options "--z3rlimit 60"
fn absorb_impl (st: A.array S64.t) (meta: A.array U64.t) (x: e) (tag: U64.t)
               (#vst: erased (Seq.seq S64.t)) (#vmeta: erased (Seq.seq U64.t)) (#sp: erased sponge)
requires A.pts_to st vst ** A.pts_to meta vmeta ** pure (sponge_rep vst vmeta sp)
ensures exists* vst' vmeta'.
  A.pts_to st vst' ** A.pts_to meta vmeta' ** pure (sponge_rep vst' vmeta' (absorb sp x tag))
{
  duplex_if_full st meta #_ #_ #sp;
  with vst1 vmeta1. assert (A.pts_to st vst1 ** A.pts_to meta vmeta1);
  A.pts_to_len st;
  A.pts_to_len meta;
  let n = A.(meta.(0sz));
  let b = SZ.mul 4sz (SZ.uint64_to_sizet n);
  A.(st.(b) <- S64.classify x.c0);
  A.(st.(SZ.add b 1sz) <- S64.classify x.c1);
  A.(st.(SZ.add b 2sz) <- S64.classify 0uL);
  A.(st.(SZ.add b 3sz) <- S64.classify tag);
  A.(meta.(0sz) <- U64.add n 1uL);
  with vst2 vmeta2. assert (A.pts_to st vst2 ** A.pts_to meta vmeta2);
  absorb_lanes (full_then sp) x tag vst2;
  ()
}
#pop-options

fn squeeze_impl (st: A.array S64.t) (meta: A.array U64.t)
                (#vst: erased (Seq.seq S64.t)) (#vmeta: erased (Seq.seq U64.t)) (#sp: erased sponge)
requires A.pts_to st vst ** A.pts_to meta vmeta ** pure (sponge_rep vst vmeta sp)
returns c: e
ensures exists* vst' vmeta'.
  A.pts_to st vst' ** A.pts_to meta vmeta' **
  pure (c == fst (squeeze sp) /\ sponge_rep vst' vmeta' (snd (squeeze sp)))
{
  A.pts_to_len meta;
  let g = A.(meta.(1sz));
  if (g = 1uL) {
    let c0 = A.(meta.(2sz));
    let c1 = A.(meta.(3sz));
    A.(meta.(1sz) <- 0uL);
    ({ c0; c1 } <: e)
  } else {
    duplex_impl st meta #_ #_ #sp;
    A.pts_to_len st;
    let l0 = A.(st.(0sz));
    let l1 = A.(st.(1sz));
    ({ c0 = D.u64 l0; c1 = D.u64 l1 } <: e)
  }
}

#push-options "--z3rlimit 40"
fn absorb_nonce_impl (st: A.array S64.t) (meta: A.array U64.t) (nonce: e)
                     (#vst: erased (Seq.seq S64.t)) (#vmeta: erased (Seq.seq U64.t)) (#sp: erased sponge)
requires A.pts_to st vst ** A.pts_to meta vmeta ** pure (sponge_rep vst vmeta sp)
returns pow: U64.t
ensures exists* vst' vmeta'.
  A.pts_to st vst' ** A.pts_to meta vmeta' **
  pure (pow == fst (absorb_nonce sp nonce) /\ sponge_rep vst' vmeta' (snd (absorb_nonce sp nonce)))
{
  absorb_impl st meta nonce ds_pow_nonce #_ #_ #sp;
  duplex_impl st meta #_ #_ #(hide (absorb sp nonce ds_pow_nonce));
  A.pts_to_len st;
  A.pts_to_len meta;
  let l0 = A.(st.(0sz));
  let l1 = A.(st.(1sz));
  let l2 = A.(st.(2sz));
  A.(meta.(1sz) <- 1uL);
  A.(meta.(2sz) <- D.u64 l0);
  A.(meta.(3sz) <- D.u64 l1);
  D.u64 l2
}
#pop-options

/// {2 The proof stream}
///
/// The scalars of the proof, read-only, and how many have been read. `pstate_rep` ties them and the sponge to the
/// interpreter's state: the stream not yet read is the array from the offset on.

let pstate_rep (vst: Seq.seq S64.t) (vmeta: Seq.seq U64.t) (vs: Seq.seq e) (off: nat) (s: pstate) : prop =
  sponge_rep vst vmeta s.sponge /\ off <= Seq.length vs /\ s.stream == Seq.slice vs off (Seq.length vs)

/// What a step proves about a program `p` run from `s`: `ok` says whether the run succeeds, and on success the
/// memory represents the state it ends in.
let ran (#a: Type) (p: prog a) (s: pstate) (ok: bool) (vst: Seq.seq S64.t) (vmeta: Seq.seq U64.t) (vs: Seq.seq e)
        (off: nat) : prop =
  ok == Some? (run p s) /\ (ok ==> pstate_rep vst vmeta vs off (snd (Some?.v (run p s))))

#push-options "--z3rlimit 80"
/// Read `n` scalars into `dst[lo, lo + n)`.
fn read_many (st: A.array S64.t) (meta: A.array U64.t) (stream: A.array e) (slen: SZ.t) (off: R.ref SZ.t)
             (dst: A.array e) (lo: SZ.t) (n: SZ.t)
             (#vst: erased (Seq.seq S64.t)) (#vmeta: erased (Seq.seq U64.t))
             (#ps: perm) (#vs: erased (Seq.seq e)) (#voff: erased SZ.t) (#vdst: erased (Seq.seq e))
             (#s: erased pstate)
requires A.pts_to st vst ** A.pts_to meta vmeta ** A.pts_to stream #ps vs ** R.pts_to off voff ** A.pts_to dst vdst **
         pure (pstate_rep vst vmeta vs (SZ.v voff) s /\ SZ.v slen == Seq.length vs /\
               SZ.v lo + SZ.v n <= Seq.length vdst /\ SZ.fits (SZ.v lo + SZ.v n))
returns ok: bool
ensures exists* vst' vmeta' voff' vdst'.
  A.pts_to st vst' ** A.pts_to meta vmeta' ** A.pts_to stream #ps vs ** R.pts_to off voff' ** A.pts_to dst vdst' **
  pure (ran (read_scalars (SZ.v n)) s ok vst' vmeta' vs (SZ.v voff') /\ Seq.length vdst' == Seq.length vdst /\
        SZ.v lo + SZ.v n <= Seq.length vdst' /\
        (ok ==> Seq.slice vdst' (SZ.v lo) (SZ.v lo + SZ.v n) == fst (Some?.v (run (read_scalars (SZ.v n)) s))) /\
        (forall (k: nat). k < Seq.length vdst /\ (k < SZ.v lo \/ SZ.v lo + SZ.v n <= k) ==>
           Seq.index vdst' k == Seq.index vdst k))
{
  A.pts_to_len meta;
  A.pts_to_len stream;
  A.pts_to_len dst;
  run_read_scalars (SZ.v n) s;
  let o = !off;
  let g = A.(meta.(1sz));
  if (n = 0sz) {
    assert (pure (Seq.equal (Seq.slice vdst (SZ.v lo) (SZ.v lo)) Seq.empty));
    true
  } else if (g = 1uL || SZ.gt n (SZ.sub slen o)) {
    false
  } else {
    let mut j = 0sz;
    while (let vj = !j; SZ.lt vj n)
    invariant exists* (vj: SZ.t) (vst1: Seq.seq S64.t) (vmeta1: Seq.seq U64.t) (vdst1: Seq.seq e).
      R.pts_to j vj ** A.pts_to st vst1 ** A.pts_to meta vmeta1 ** A.pts_to stream #ps vs ** R.pts_to off o **
      A.pts_to dst vdst1 **
      pure (SZ.v vj <= SZ.v n /\ SZ.v o + SZ.v n <= Seq.length vs /\
            sponge_rep vst1 vmeta1 (absorbed s (SZ.v vj)).sponge /\
            Seq.length vdst1 == Seq.length vdst /\
            (forall (k: nat). k < SZ.v vj ==> Seq.index vdst1 (SZ.v lo + k) == Seq.index vs (SZ.v o + k)) /\
            (forall (k: nat). k < Seq.length vdst /\ (k < SZ.v lo \/ SZ.v lo + SZ.v vj <= k) ==>
               Seq.index vdst1 k == Seq.index vdst k))
    decreases (SZ.v n - SZ.v (!j))
    {
      let vj = !j;
      let x = A.(stream.(SZ.add o vj));
      absorbed_step s (SZ.v vj);
      absorb_impl st meta x ds_observe #_ #_ #(hide (absorbed s (SZ.v vj)).sponge);
      A.(dst.(SZ.add lo vj) <- x);
      j := SZ.add vj 1sz;
    };
    off := SZ.add o n;
    with vdst1. assert (A.pts_to dst vdst1);
    assert (pure (Seq.equal (Seq.slice vdst1 (SZ.v lo) (SZ.v lo + SZ.v n)) (Seq.slice s.stream 0 (SZ.v n))));
    assert (pure (Seq.equal (absorbed s (SZ.v n)).stream (Seq.slice vs (SZ.v o + SZ.v n) (Seq.length vs))));
    true
  }
}
#pop-options

/// The proof-of-work test: the low `bits` bits of `pow` are zero.
#push-options "--z3rlimit 40"
let pow_check (pow: U64.t) (bits: U32.t { U32.v bits > 0 }) : r: bool { r == pow_ok (U32.v bits) pow } =
  if U32.lt bits 64ul then begin
    FStar.UInt.shift_left_value_lemma #64 1 (U32.v bits);
    FStar.Math.Lemmas.pow2_lt_compat 64 (U32.v bits);
    FStar.Math.Lemmas.small_mod (pow2 (U32.v bits)) (pow2 64);
    let mask = U64.sub (U64.shift_left 1uL bits) 1uL in
    assert (U64.v mask == pow2 (U32.v bits) - 1);
    FStar.UInt.logand_mask #64 (U64.v pow) (U32.v bits);
    let m = U64.logand pow mask in
    assert (U64.v m == U64.v pow % pow2 (U32.v bits));
    U64.eq m 0uL
  end else begin
    FStar.Math.Lemmas.pow2_le_compat (U32.v bits) 64;
    FStar.Math.Lemmas.small_mod (U64.v pow) (pow2 (U32.v bits));
    U64.eq pow 0uL
  end
#pop-options

#push-options "--z3rlimit 60"
/// Check a proof of work of `bits` bits: read the nonce, absorb it with its own tag, permute, test the third lane.
fn grind (st: A.array S64.t) (meta: A.array U64.t) (stream: A.array e) (slen: SZ.t) (off: R.ref SZ.t)
         (bits: U32.t)
         (#vst: erased (Seq.seq S64.t)) (#vmeta: erased (Seq.seq U64.t))
         (#ps: perm) (#vs: erased (Seq.seq e)) (#voff: erased SZ.t) (#s: erased pstate)
requires A.pts_to st vst ** A.pts_to meta vmeta ** A.pts_to stream #ps vs ** R.pts_to off voff **
         pure (pstate_rep vst vmeta vs (SZ.v voff) s /\ SZ.v slen == Seq.length vs)
returns ok: bool
ensures exists* vst' vmeta' voff'.
  A.pts_to st vst' ** A.pts_to meta vmeta' ** A.pts_to stream #ps vs ** R.pts_to off voff' **
  pure (ran (grind_pow (U32.v bits)) s ok vst' vmeta' vs (SZ.v voff'))
{
  A.pts_to_len meta;
  A.pts_to_len stream;
  run_grind (U32.v bits) s;
  if (bits = 0ul) {
    true
  } else {
    let o = !off;
    let g = A.(meta.(1sz));
    if (g = 1uL || SZ.gte o slen) {
      false
    } else {
      let nonce = A.(stream.(o));
      let pow = absorb_nonce_impl st meta nonce #_ #_ #(hide s.sponge);
      off := SZ.add o 1sz;
      assert (pure (Seq.equal (Seq.tail s.stream) (Seq.slice vs (SZ.v o + 1) (Seq.length vs))));
      pow_check pow bits
    }
  }
}
#pop-options

/// Sample a challenge.
fn sample (st: A.array S64.t) (meta: A.array U64.t)
          (#vst: erased (Seq.seq S64.t)) (#vmeta: erased (Seq.seq U64.t))
          (#vs: erased (Seq.seq e)) (#off: erased nat) (#s: erased pstate)
requires A.pts_to st vst ** A.pts_to meta vmeta ** pure (pstate_rep vst vmeta vs off s)
returns c: e
ensures exists* vst' vmeta'.
  A.pts_to st vst' ** A.pts_to meta vmeta' **
  pure (run sample_challenge s == Some (c, snd (Some?.v (run sample_challenge s))) /\
        pstate_rep vst' vmeta' vs off (snd (Some?.v (run sample_challenge s))))
{
  run_sample s;
  squeeze_impl st meta #_ #_ #(hide s.sponge)
}

/// {2 The initial sponge}

#push-options "--z3rlimit 60"
/// One permutation of the IV's four words and the public input's four words, the other lanes zero.
fn init (st: A.array S64.t) (meta: A.array U64.t) (iv: A.array U64.t) (public_input: A.array U64.t)
        (#vst: erased (Seq.seq S64.t)) (#vmeta: erased (Seq.seq U64.t))
        (#piv: perm) (#viv: erased (Seq.seq U64.t)) (#ppub: perm) (#vpub: erased (Seq.seq U64.t))
requires A.pts_to st vst ** A.pts_to meta vmeta ** A.pts_to iv #piv viv ** A.pts_to public_input #ppub vpub **
         pure (Seq.length vst == 25 /\ Seq.length vmeta == 4 /\ Seq.length viv == 4 /\ Seq.length vpub == 4)
ensures exists* vst' vmeta'.
  A.pts_to st vst' ** A.pts_to meta vmeta' ** A.pts_to iv #piv viv ** A.pts_to public_input #ppub vpub **
  pure (Seq.length viv == 4 /\ Seq.length vpub == 4 /\ sponge_rep vst' vmeta' (initial viv vpub))
{
  A.pts_to_len st;
  A.pts_to_len meta;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi 25sz)
  invariant exists* (vi: SZ.t) (vst1: Seq.seq S64.t).
    R.pts_to i vi ** A.pts_to st vst1 ** A.pts_to meta vmeta ** A.pts_to iv #piv viv **
    A.pts_to public_input #ppub vpub **
    pure (SZ.v vi <= 25 /\ Seq.length vst1 == 25 /\
          (forall (k: nat). k < SZ.v vi ==> Seq.index vst1 k == Seq.index (seed_input viv vpub) k))
  decreases (25 - SZ.v (!i))
  {
    let vi = !i;
    A.pts_to_len iv;
    A.pts_to_len public_input;
    let w : S64.t =
      if (SZ.lt vi 4sz) {
        let x = A.(iv.(vi));
        S64.classify x
      } else if (SZ.lt vi 8sz) {
        let x = A.(public_input.(SZ.sub vi 4sz));
        S64.classify x
      } else {
        S64.zero
      };
    A.(st.(vi) <- w);
    i := SZ.add vi 1sz;
  };
  with vst1. assert (A.pts_to st vst1);
  assert (pure (Seq.equal vst1 (seed_input viv vpub)));
  K.keccak_f st;
  A.(meta.(0sz) <- 0uL);
  A.(meta.(1sz) <- 0uL);
  A.(meta.(2sz) <- 0uL);
  A.(meta.(3sz) <- 0uL);
  ()
}
#pop-options
