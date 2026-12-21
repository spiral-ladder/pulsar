module LeanVm.KeccakGkr.First

/// The start of `verifyKeccak`: the grind (of zero bits), the segment and lane challenges, the committed outputs'
/// claim, and the first claim (`keccakFirstClaim`) in memory; proved to continue as `after_committed`.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.RingSwitch
open LeanVm.Spec.Multilinear
open LeanVm.Spec.KeccakGkr
open LeanVm.Whir.World
open LeanVm.Bus.Steps
open LeanVm.KeccakGkr.Kernels
open LeanVm.KeccakGkr.Unfold
open LeanVm.KeccakGkr.Layer

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module SC = LeanVm.Sumcheck
module MI = LeanVm.Multilinear
module Ly = LeanVm.Spec.Layout
module W = LeanVm.Wire

/// The first claim's arrays: the segment (1), the lane point (5), its eq table (32), the instance's first four
/// coordinates (4).
noeq type fbuf = {
  sg: A.array e;
  lp: A.array e;
  lanes: A.array e;
  p4: A.array e;
}

let fscratch (b: fbuf) : slprop =
  exists* (vsg vlp vlanes vp4: Seq.seq e).
    A.pts_to b.sg vsg ** A.pts_to b.lp vlp ** A.pts_to b.lanes vlanes ** A.pts_to b.p4 vp4 **
    pure (Seq.length vsg == 1 /\ Seq.length vlp == 5 /\ Seq.length vlanes == 32 /\ Seq.length vp4 == 4)

/// What the start returns: whether it ran, the first claim's value, the committed outputs' claim and the segment.
type cres = { cok: bool; cvalue: e; ccm: e; cseg: e }

inline_for_extraction
let fail_c : cres = Mkcres false zero zero zero

/// The segment and the lane point a run samples from `s`.
let seg_of (s: pstate) : Seq.seq e = fst (samples s 1)
let lp_of (s: pstate) : Seq.seq e = fst (samples (snd (samples s 1)) 5)

/// {2 Facts}

#push-options "--fuel 2 --ifuel 1"
/// A one-coordinate eq table.
let eq_kernel_one (q: Seq.seq e)
  : Lemma (requires Seq.length q == 1)
          (ensures get_d (eq_kernel q) 0 == emul one (eadd one (Seq.index q 0)) /\
                   get_d (eq_kernel q) 1 == emul one (Seq.index q 0))
  = let k1 = eq_kernel_n q 1 in
    assert (k1 == kernel_step (Seq.create 1 one) (Seq.index q 0));
    assert (Seq.length k1 == 2)
#pop-options

let first_claim_eq (inst seg lp output: Seq.seq e) (committed: e) (vlanes vmu vpt vw: Seq.seq e) (value: e)
  : Lemma (requires 4 <= Seq.length inst /\ Seq.length seg == 1 /\ Seq.length output == 25 /\
                    vlanes == eq_kernel lp /\ Seq.length vlanes == 32 /\
                    vmu == eq_kernel (take inst 4) /\ vpt == Seq.append (drop inst 4) seg /\
                    vw == Seq.init keccak_bits (first_weight vlanes) /\
                    value == eadd committed (emul (emul one (Seq.index seg 0)) (dot_n vlanes output 25)))
          (ensures claim_of value vmu vpt vw == keccak_first_claim inst seg lp output committed)
  = keccak_constants ();
    eq_kernel_one seg;
    dot_n_prefix vlanes (take vlanes 25) output 25

let point_append (inst seg vpt: Seq.seq e) (pb: nat)
  : Lemma (requires Seq.length inst == pb + 4 /\ Seq.length seg == 1 /\ Seq.length vpt == pb + 1 /\
                    Seq.slice vpt 0 pb == Seq.slice inst 4 (pb + 4) /\ Seq.index vpt pb == Seq.index seg 0)
          (ensures vpt == Seq.append (drop inst 4) seg)
  = assert (Seq.equal vpt (Seq.append (drop inst 4) seg))

let take4 (inst vp4: Seq.seq e)
  : Lemma (requires 4 <= Seq.length inst /\ Seq.length vp4 == 4 /\ Seq.slice vp4 0 4 == Seq.slice inst 0 4)
          (ensures vp4 == take inst 4)
  = assert (Seq.equal vp4 (Seq.slice vp4 0 4))

let all_samples (v: Seq.seq e) (s: Seq.seq e) (n: nat)
  : Lemma (requires Seq.length v == n /\ Seq.slice v 0 n == s) (ensures v == s)
  = assert (Seq.equal v (Seq.slice v 0 n))

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// The challenges, the committed outputs' claim and the first claim: its value returned, its instance weights in
/// `mu`, its point in `pt`, its weights in `cw` and `fw`.
fn first_impl (w: warr) (b: fbuf) (inst output mu pt cw fw: A.array e) (log_steps np: SZ.t)
              (#pd: erased pdata) (#o: erased (option pstate)) (#pi #po: perm)
              (#vinst #vout #vmu #vpt #vcw #vfw: erased (Seq.seq e))
requires world w pd o ** fscratch b ** A.pts_to inst #pi vinst ** A.pts_to output #po vout **
         A.pts_to mu vmu ** A.pts_to pt vpt ** A.pts_to cw vcw ** A.pts_to fw vfw **
         pure (Some? o /\ 4 <= SZ.v log_steps /\ SZ.v log_steps <= 30 /\ SZ.v np == SZ.v log_steps - 3 /\
               Seq.length vinst == SZ.v log_steps /\ Seq.length vout == 25 /\ Seq.length vmu == 16 /\
               Seq.length vpt == SZ.v np /\ Seq.length vcw == 1600 /\ Seq.length vfw == 1600)
returns r: cres
ensures exists* o' vmu' vpt' vcw' vfw'.
  world w pd o' ** fscratch b ** A.pts_to inst #pi vinst ** A.pts_to output #po vout **
  A.pts_to mu vmu' ** A.pts_to pt vpt' ** A.pts_to cw vcw' ** A.pts_to fw vfw' **
  pure (Some? o /\ Seq.length vmu' == 16 /\ Seq.length vpt' == SZ.v np /\ Seq.length vcw' == 1600 /\
        Seq.length vfw' == 1600 /\ Seq.length (seg_of (Some?.v o)) == 1 /\
        continues (verify_keccak (SZ.v log_steps) vinst vout) (Some?.v o) r.cok
                  (after_committed (SZ.v log_steps) vinst vout (seg_of (Some?.v o)) (lp_of (Some?.v o)) r.ccm) o' /\
        (r.cok ==> nroots o' == nroots o /\ r.cseg == Seq.index (seg_of (Some?.v o)) 0 /\ vfw' == vcw' /\
                   claim_of r.cvalue vmu' vpt' vcw' ==
                   keccak_first_claim vinst (seg_of (Some?.v o)) (lp_of (Some?.v o)) vout r.ccm))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  run_verify_keccak_front (SZ.v log_steps) vinst vout s0;
  samples_length s0 1;
  unfold (fscratch b);
  A.pts_to_len b.sg;
  A.pts_to_len b.lp;
  A.pts_to_len b.lanes;
  A.pts_to_len b.p4;
  w_samples w b.sg 0sz 1sz;
  with vsg. assert (A.pts_to b.sg vsg);
  A.pts_to_len b.sg;
  all_samples vsg (fst (samples s0 1)) 1;
  w_samples w b.lp 0sz 5sz;
  with vlp. assert (A.pts_to b.lp vlp);
  A.pts_to_len b.lp;
  with o2. assert (world w pd o2);
  all_samples vlp (fst (samples (snd (samples s0 1)) 5)) 5;
  let rc = w_read1 w;
  if (not rc.rok) {
    fold (fscratch b);
    fail_c
  } else {
    let cm = rc.rval;
    assert_norm (pow2 5 == 32);
    MI.eq_kernel_impl b.lp 5sz b.lanes;
    with vlanes. assert (A.pts_to b.lanes vlanes);
    A.pts_to_len b.lanes;
    first_weights_impl b.lanes cw;
    with vcw1. assert (A.pts_to cw vcw1);
    A.pts_to_len cw;
    A.pts_to_len fw;
    W.copy_into fw 0sz cw 0sz 1600sz;
    with vfw1. assert (A.pts_to fw vfw1);
    full_slice vfw1 1600;
    full_slice vcw1 1600;
    let d = MI.dot_impl b.lanes output 25sz;
    let seg = A.(b.sg.(0sz));
    let value = eadd cm (emul (emul one seg) d);
    A.pts_to_len inst;
    W.copy_into b.p4 0sz inst 0sz 4sz;
    with vp4. assert (A.pts_to b.p4 vp4);
    take4 vinst vp4;
    assert_norm (pow2 4 == 16);
    A.pts_to_len mu;
    MI.eq_kernel_impl b.p4 4sz mu;
    A.pts_to_len mu;
    A.pts_to_len pt;
    let pb = SZ.sub log_steps 4sz;
    W.copy_into pt 0sz inst 4sz pb;
    A.(pt.(pb) <- seg);
    with vpt1. assert (A.pts_to pt vpt1);
    point_append vinst vsg vpt1 (SZ.v pb);
    with vmu1. assert (A.pts_to mu vmu1);
    first_claim_eq vinst vsg vlp vout cm vlanes vmu1 vpt1 vcw1 value;
    fold (fscratch b);
    Mkcres true value cm seg
  }
}
#pop-options
