module LeanVm.KeccakGkr.Open

/// `keccakOpen`, proved against `run` of the spec program: the slot sumcheck, then the claim's slot weights folded by
/// its challenges (`LeanVm.KeccakGkr.Table`).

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
open LeanVm.KeccakGkr.Table
open LeanVm.KeccakGkr.Unfold

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module SC = LeanVm.Sumcheck
module Ly = LeanVm.Spec.Layout

/// The opening's arrays: the table (4096), the slot point (6), its flags (6, all clear) and unused factors (6).
noeq type obuf = {
  tab: A.array e;
  slot: A.array e;
  ofl: A.array bool;
  ovl: A.array e;
}

let oscratch (b: obuf) : slprop =
  exists* (vfl: Seq.seq bool) (vvl: Seq.seq e). A.pts_to b.ofl vfl ** A.pts_to b.ovl vvl **
    pure (Seq.length vfl == 6 /\ (forall (i: nat). i < 6 ==> Seq.index vfl i == false) /\ Seq.length vvl == 6)

/// The segments' weights of a claim.
let segs_of_claim (log_steps: nat) (c: keccak_claim) : Seq.seq e = eq_kernel (drop c.point (Ly.sub log_steps 4))

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// `keccakOpen log_steps c first count value`, with `c`'s weights in `wt` and its segments' weights `seg0`, `seg1`.
/// On success the slot is in `slot` and the row in `tab[0, 64)`.
fn open_impl (w: warr) (b: obuf) (wt: A.array e) (seg0 seg1: e) (first count: SZ.t) (value: e)
             (log_steps: erased nat) (c: erased keccak_claim)
             (#pd: erased pdata) (#o: erased (option pstate)) (#pw: perm) (#vw #vt #vslot: erased (Seq.seq e))
requires world w pd o ** A.pts_to b.tab vt ** A.pts_to b.slot vslot ** oscratch b ** A.pts_to wt #pw vw **
         pure (Some? o /\ Seq.length vt == 4096 /\ Seq.length vslot == 6 /\ Seq.length vw == 1600 /\
               SZ.v first + SZ.v count <= 2 /\ (reveal c).weights == reveal vw /\
               get_d (segs_of_claim log_steps c) 0 == seg0 /\ get_d (segs_of_claim log_steps c) 1 == seg1)
returns r: SC.result
ensures exists* o' vt' vslot'. world w pd o' ** A.pts_to b.tab vt' ** A.pts_to b.slot vslot' ** oscratch b **
  A.pts_to wt #pw vw **
  pure (Some? o /\ Seq.length vt' == 4096 /\ Seq.length vslot' == 6 /\
        ran_to (keccak_open log_steps c (SZ.v first) (SZ.v count) value) (Some?.v o) r.ok
               (vslot', Seq.slice vt' 0 64, r.value) o' /\
        (r.ok ==> nroots o' == nroots o))
{
  let s : erased pstate = hide (Some?.v (reveal o));
  run_keccak_open log_steps c (SZ.v first) (SZ.v count) value s;
  keccak_constants ();
  unfold (oscratch b);
  A.pts_to_len b.slot;
  with vfl. assert (A.pts_to b.ofl vfl);
  A.pts_to_len b.ofl;
  A.pts_to_len b.ovl;
  let r = w_sumcheck_plain w value 3sz b.ofl b.ovl 6sz b.slot;
  fold (oscratch b);
  if (not r.ok) {
    r
  } else {
    with vslot1. assert (A.pts_to b.slot vslot1);
    slot_table_impl wt b.tab seg0 seg1 first count #_ #_ #_ #(hide (segs_of_claim log_steps c));
    slot_rows_spec log_steps c (SZ.v first) (SZ.v count);
    fold_all b.tab b.slot #_ #_ #_ #(hide (keccak_slot_weights log_steps c (SZ.v first) (SZ.v count)));
    with vt2. assert (A.pts_to b.tab vt2);
    row0 vt2 (fold_rows_n (keccak_slot_weights log_steps c (SZ.v first) (SZ.v count)) vslot1 6);
    open_result_def log_steps c (SZ.v first) (SZ.v count) (reveal vslot1, r.value);
    r
  }
}
#pop-options
