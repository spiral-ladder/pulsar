module LeanVm.KeccakGkr

/// The Keccak GKR step of the leanVM verifier (`verifyKeccak`, `LeanVmVerifier.lean`; `verify_keccak`,
/// `crates/verifier/src/keccak.rs`), proved against `run` of `LeanVm.Spec.KeccakGkr.verify_keccak`:
/// `verify_keccak_impl` succeeds exactly when the run does, ends in the run's state, and leaves the run's results in
/// memory. The parts are proved in `LeanVm.KeccakGkr.First` (the challenges and the first claim), `.Layer` (one
/// layer), `.Steps` (the twelve layers and the two openings) and the kernels beneath them.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.RingSwitch
open LeanVm.Spec.KeccakGkr
open LeanVm.Whir.World
open LeanVm.Bus.Steps
open LeanVm.KeccakGkr.Unfold
open LeanVm.KeccakGkr.Layer
open LeanVm.KeccakGkr.Open
open LeanVm.KeccakGkr.First
open LeanVm.KeccakGkr.Steps

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module Ly = LeanVm.Spec.Layout

/// Every array the step uses besides the world, the instance, the output lanes and the results: the layers', the
/// openings', the first claim's and the input opening's scratch, the current claim (`mu` 16, `pt` and `npt`
/// `log_steps - 3`, `cw` 1600) and the first claim's weights (`fw` 1600).
noeq type kbuf = {
  lb: lbuf;
  ob: obuf;
  fb: fbuf;
  ib: ibuf;
  mu: A.array e;
  pt: A.array e;
  cw: A.array e;
  npt: A.array e;
  fw: A.array e;
}

let kscratch (k: kbuf) (np: nat) : slprop =
  exists* (vmu vpt vcw vnpt vfw vt vslot: Seq.seq e).
    lscratch k.lb np ** oscratch k.ob ** fscratch k.fb ** iscratch k.ib **
    A.pts_to k.mu vmu ** A.pts_to k.pt vpt ** A.pts_to k.cw vcw ** A.pts_to k.npt vnpt ** A.pts_to k.fw vfw **
    A.pts_to k.ob.tab vt ** A.pts_to k.ob.slot vslot **
    pure (Seq.length vmu == 16 /\ Seq.length vpt == np /\ Seq.length vcw == 1600 /\ Seq.length vnpt == np /\
          Seq.length vfw == 1600 /\ Seq.length vt == 4096 /\ Seq.length vslot == 6)

/// The run's result from memory: the output claim at `vop` with `word`, the input point `vip`, the slices `vsl`.
let result_of (vop vip vsl: Seq.seq e) (word: e) : keccak_result = (out_claim vop word, vip, vsl)

/// Whether the step ran, and the committed outputs' word.
type kres = { kok: bool; kword: e }

inline_for_extraction
let fail_k : kres = Mkkres false zero

let first_point (inst seg: Seq.seq e) (pb: nat)
  : Lemma (requires Seq.length inst == pb + 4 /\ Seq.length seg == 1)
          (ensures Seq.length (Seq.append (drop inst 4) seg) == pb + 1 /\
                   Seq.index (Seq.append (drop inst 4) seg) pb == Seq.index seg 0)
  = ()

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// `verifyKeccak log_steps inst output`, `inst` the `KECCAK` table's point and `output` its 25 output lanes. On
/// success the output claim's point is in `outp` (`log_steps + 6`) and its word returned, the input point is in
/// `inp` (`log_steps + 6`) and the slices in `sl` (64).
fn verify_keccak_impl (w: warr) (k: kbuf) (inst output outp inp sl: A.array e) (log_steps: SZ.t)
                      (#pd: erased pdata) (#o: erased (option pstate)) (#pi #po: perm)
                      (#vinst #vout #vop #vip #vsl: erased (Seq.seq e))
requires world w pd o ** kscratch k (Ly.sub (SZ.v log_steps) 3) ** A.pts_to inst #pi vinst ** A.pts_to output #po vout **
         A.pts_to outp vop ** A.pts_to inp vip ** A.pts_to sl vsl **
         pure (Some? o /\ 4 <= SZ.v log_steps /\ SZ.v log_steps <= 30 /\ Seq.length vinst == SZ.v log_steps /\
               Seq.length vout == 25 /\ Seq.length vop == SZ.v log_steps + 6 /\
               Seq.length vip == SZ.v log_steps + 6 /\ Seq.length vsl == 64)
returns r: kres
ensures exists* o' vop' vip' vsl'. world w pd o' ** kscratch k (Ly.sub (SZ.v log_steps) 3) ** A.pts_to inst #pi vinst **
  A.pts_to output #po vout ** A.pts_to outp vop' ** A.pts_to inp vip' ** A.pts_to sl vsl' **
  pure (Some? o /\ Seq.length vop' == SZ.v log_steps + 6 /\ Seq.length vip' == SZ.v log_steps + 6 /\
        Seq.length vsl' == 64 /\
        ran_to (verify_keccak (SZ.v log_steps) vinst vout) (Some?.v o) r.kok (result_of vop' vip' vsl' r.kword) o' /\
        (r.kok ==> nroots o' == nroots o))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  let np = SZ.sub log_steps 3sz;
  unfold (kscratch k (Ly.sub (SZ.v log_steps) 3));
  rewrite (lscratch k.lb (Ly.sub (SZ.v log_steps) 3)) as (lscratch k.lb (SZ.v np));
  let f = first_impl w k.fb inst output k.mu k.pt k.cw k.fw log_steps np;
  if (not f.cok) {
    rewrite (lscratch k.lb (SZ.v np)) as (lscratch k.lb (Ly.sub (SZ.v log_steps) 3));
    fold (kscratch k (Ly.sub (SZ.v log_steps) 3));
    fail_k
  } else {
    with o3. assert (world w pd o3);
    let first : erased keccak_claim = hide (keccak_first_claim vinst (seg_of s0) (lp_of s0) vout f.ccm);
    run_after_committed (SZ.v log_steps) vinst vout (seg_of s0) (lp_of s0) f.ccm (Some?.v o3);
    first_point vinst (seg_of s0) (SZ.v log_steps - 4);
    let r1 = layers_impl w k.lb k.mu k.pt k.cw k.npt log_steps np f.cvalue;
    if (not r1.ok) {
      rewrite (lscratch k.lb (SZ.v np)) as (lscratch k.lb (Ly.sub (SZ.v log_steps) 3));
      fold (kscratch k (Ly.sub (SZ.v log_steps) 3));
      fail_k
    } else {
      with o4 vmu4 vpt4 vw4. assert (world w pd o4 ** A.pts_to k.mu vmu4 ** A.pts_to k.pt vpt4 ** A.pts_to k.cw vw4);
      let rw = output_impl w k.ob k.fw inst outp log_steps f.cseg f.ccm first;
      if (not rw.wok) {
        rewrite (lscratch k.lb (SZ.v np)) as (lscratch k.lb (Ly.sub (SZ.v log_steps) 3));
        fold (kscratch k (Ly.sub (SZ.v log_steps) 3));
        fail_k
      } else {
        with o5 vop5. assert (world w pd o5 ** A.pts_to outp vop5);
        let ok = input_impl w k.ob k.ib k.mu k.pt k.cw inp sl log_steps np r1.value
                   (hide (out_claim vop5 rw.wword));
        rewrite (lscratch k.lb (SZ.v np)) as (lscratch k.lb (Ly.sub (SZ.v log_steps) 3));
        fold (kscratch k (Ly.sub (SZ.v log_steps) 3));
        Mkkres ok rw.wword
      }
    }
  }
}
#pop-options
