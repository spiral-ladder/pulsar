module LeanVm.Bus

/// The bus phase and the table sumcheck in Pulse, proved against `LeanVm.Spec.Bus` over the generated table set.
///
/// - `verify_bus_balance_impl`: `verify_bus_balance 6 padding_of (require_of computed_bytecode_value) lay`, the
///   deployed verifier's bus. It succeeds exactly when the run does, ends in the run's state, and the arrays hold the
///   run's result: the reads (`reads_of`), the totals, and the forms as `forms_rep` of the selectors.
/// - `LeanVm.Bus.Reads.bus_reads_impl` and `LeanVm.Bus.Totals.bus_tail_impl` are the two halves, for a caller with
///   another bytecode check (an aggregate's `claimedBytecodeValue`): `run_verify_bus_balance` composes them.
/// - `LeanVm.Bus.TableRun.table_sumcheck_impl`: `table_sumcheck tables heights forms ...`, given the forms by
///   `forms_rep`.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.Bus
open LeanVm.Whir.World
open LeanVm.Bus.Steps
open LeanVm.Bus.Forms
open LeanVm.Bus.Side
open LeanVm.Bus.Share
open LeanVm.Bus.Reads
open LeanVm.Bus.Totals
open LeanVm.Bus.TableRun

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module G = LeanVm.Bus.Gkr
module BC = LeanVm.Spec.Bytecode
module BI = LeanVm.Bytecode
module Sub = Hacl.Impl.Sub

#set-options "--using_facts_from '* -LeanVm.Spec.Layout -LeanVm.Spec.LayoutData.term_a -LeanVm.Spec.LayoutData.term_b -LeanVm.Spec.LayoutData.term_c'"

#push-options "--z3rlimit 60"
/// The bytecode's point `pt[0, lb) ++ slot[0, 4)` into `sp[0, lb + 4)`.
fn share_point_impl (pt slot sp: A.array e) (lb: SZ.t) (#pp: perm) (#vpt: erased (Seq.seq e)) (#ps: perm)
                    (#vslot: erased (Seq.seq e)) (#vsp: erased (Seq.seq e))
requires A.pts_to pt #pp vpt ** A.pts_to slot #ps vslot ** A.pts_to sp vsp **
         pure (Seq.length vpt == 63 /\ SZ.v lb <= 30 /\ Seq.length vslot == 4 /\ Seq.length vsp == 34)
ensures exists* vsp'. A.pts_to pt #pp vpt ** A.pts_to slot #ps vslot ** A.pts_to sp vsp' **
  pure (Seq.length vsp' == 34 /\ SZ.v lb <= 30 /\ Seq.length vpt == 63 /\
        Seq.slice vsp' 0 (SZ.v lb + 4) == Seq.append (Seq.slice vpt 0 (SZ.v lb)) vslot)
{
  A.pts_to_len sp;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi lb)
  invariant exists* (vi: SZ.t) (v1: Seq.seq e).
    R.pts_to i vi ** A.pts_to pt #pp vpt ** A.pts_to sp v1 **
    pure (SZ.v vi <= SZ.v lb /\ Seq.length v1 == 34 /\
          (forall (k: nat). k < SZ.v vi ==> Seq.index v1 k == Seq.index vpt k))
  decreases (SZ.v lb - SZ.v (!i))
  {
    let vi = !i;
    let x = A.(pt.(vi));
    A.(sp.(vi) <- x);
    i := SZ.add vi 1sz;
  };
  let mut j = 0sz;
  while (let vj = !j; SZ.lt vj 4sz)
  invariant exists* (vj: SZ.t) (v1: Seq.seq e).
    R.pts_to j vj ** A.pts_to slot #ps vslot ** A.pts_to sp v1 **
    pure (SZ.v vj <= 4 /\ Seq.length v1 == 34 /\
          (forall (k: nat). k < SZ.v lb ==> Seq.index v1 k == Seq.index vpt k) /\
          (forall (k: nat). k < SZ.v vj ==> Seq.index v1 (SZ.v lb + k) == Seq.index vslot k))
  decreases (4 - SZ.v (!j))
  {
    let vj = !j;
    let x = A.(slot.(vj));
    A.(sp.(SZ.add lb vj) <- x);
    j := SZ.add vj 1sz;
  };
  with v1. assert (A.pts_to sp v1);
  assert (pure (Seq.equal (Seq.slice v1 0 (SZ.v lb + 4)) (Seq.append (Seq.slice vpt 0 (SZ.v lb)) vslot)));
  ()
}
#pop-options

/// The bus's layout: `buildLayout`'s at the code's sizes and bytecode.
let bus_lay (lm lb: U32.t) (vwords: Seq.seq U64.t) (vh: Seq.seq U32.t) (vr: Seq.seq U64.t) : layout =
  lay_of (U32.v lm) (U32.v lb) vwords vh vr

let take_point (vpt: Seq.seq e) (d lb: nat)
  : Lemma (requires lb <= d /\ d <= Seq.length vpt) (ensures take_s (G.gsl vpt d) lb == Seq.slice vpt 0 lb)
  = assert (Seq.equal (take_s (G.gsl vpt d) lb) (Seq.slice vpt 0 lb))

let bus_lay_fields (lm lb: U32.t) (vwords: Seq.seq U64.t) (vh: Seq.seq U32.t) (vr: Seq.seq U64.t)
  : Lemma ((bus_lay lm lb vwords vh vr).log_bytecode == U32.v lb /\ (bus_lay lm lb vwords vh vr).bytecode == vwords)
  = ()

#push-options "--z3rlimit 200 --using_facts_from '* -LeanVm.Spec.Layout -LeanVm.Spec.LayoutData -LeanVm.Layout'"
/// `verify_bus_balance 6 padding_of (require_of computed_bytecode_value) lay`. `words` is the bytecode, `2^(lb + 4)`
/// words; `cur` and `sp` are scratch.
fn verify_bus_balance_impl (w: warr) (rb: rbuf) (tb: tbuf) (lm lb: U32.t) (heights: A.array U32.t)
                           (rows: A.array U64.t) (words: A.array U64.t) (wlen: SZ.t) (cur sp sel tot: A.array e)
                           (#pd: erased pdata) (#o: erased (option pstate)) (#ph: perm) (#vh: erased (Seq.seq U32.t))
                           (#pr: perm) (#vr: erased (Seq.seq U64.t)) (#pw: perm) (#vwords: erased (Seq.seq U64.t))
                           (#vtv #vpt #vw #vmem #vslot #vcur #vsp #vsel #vtot: erased (Seq.seq e))
requires world w pd o ** A.pts_to heights #ph vh ** A.pts_to rows #pr vr ** A.pts_to words #pw vwords **
         A.pts_to rb.g.vals vtv ** A.pts_to rb.g.pt vpt ** A.pts_to rb.wts vw ** A.pts_to rb.mem vmem **
         A.pts_to rb.slot vslot ** rscratch rb ** tscratch tb ** A.pts_to cur vcur ** A.pts_to sp vsp **
         A.pts_to sel vsel ** A.pts_to tot vtot **
         pure (Some? o /\ sizes_ok lm lb vh /\ Seq.length vr == 6 /\ Seq.length vtv == 3 /\
               Seq.length vpt == 63 /\ Seq.length vw == 16 /\ Seq.length vmem == 2 /\ Seq.length vslot == 4 /\
               SZ.v wlen == Seq.length vwords /\ Seq.length vwords == pow2 (U32.v lb + 4) /\
               Seq.length vcur == SZ.v wlen / 2 /\ Seq.length vsp == 34 /\ Seq.length vsel == 153 /\
               Seq.length vtot == 3)
returns r: rres
ensures exists* o' vtv' vpt' vw' vmem' vslot' vcur' vsp' vsel' vtot'.
  world w pd o' ** A.pts_to heights #ph vh ** A.pts_to rows #pr vr ** A.pts_to words #pw vwords **
  A.pts_to rb.g.vals vtv' ** A.pts_to rb.g.pt vpt' ** A.pts_to rb.wts vw' ** A.pts_to rb.mem vmem' **
  A.pts_to rb.slot vslot' ** rscratch rb ** tscratch tb ** A.pts_to cur vcur' ** A.pts_to sp vsp' **
  A.pts_to sel vsel' ** A.pts_to tot vtot' **
  pure (Some? o /\ Seq.length vtv' == 3 /\ Seq.length vpt' == 63 /\ Seq.length vw' == 16 /\
        Seq.length vmem' == 2 /\ Seq.length vslot' == 4 /\ Seq.length vsp' == 34 /\ Seq.length vsel' == 153 /\
        (let lay = bus_lay lm lb vwords vh vr in
         let res = bus_tail 6 padding_of lay (reads_of (U32.v lb) vw' vpt' vtv' vmem' vslot' r) in
         ran_to (verify_bus_balance 6 padding_of (require_of BC.computed_bytecode_value) lay) (Some?.v o) r.bok
                res o' /\
         (r.bok ==> nroots o' == nroots o /\ U32.v r.bdepth <= 63 /\ U32.v r.bdepth == (push_layout lay).depth /\
                    vtot' == res.totals /\ forms_rep res.forms vw' r.bbeta vsel')))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  run_verify_bus_balance 6 padding_of BC.computed_bytecode_value (bus_lay lm lb vwords vh vr) s0;
  bus_lay_fields lm lb vwords vh vr;
  let r = bus_reads_impl w rb lm lb heights vwords vr;
  if (not r.bok) {
    r
  } else {
    LeanVm.Bus.Depth.push_depth_ge (bus_lay lm lb vwords vh vr);
    with vpt1. assert (A.pts_to rb.g.pt vpt1);
    with vslot1. assert (A.pts_to rb.slot vslot1);
    with vtv1. assert (A.pts_to rb.g.vals vtv1);
    with vw1. assert (A.pts_to rb.wts vw1);
    with vmem1. assert (A.pts_to rb.mem vmem1);
    take_point vpt1 (U32.v r.bdepth) (U32.v lb);
    let lbz = SZ.uint32_to_sizet lb;
    share_point_impl rb.g.pt rb.slot sp lbz;
    A.pts_to_len sp;
    let n = SZ.add lbz 4sz;
    let spp = Sub.sub sp 0sz n;
    let chk = BI.computed_bytecode_value_impl words wlen spp n cur r.bvalue;
    Sub.unsub_id sp 0 (SZ.v n) spp;
    if (not chk) {
      Mkrres false r.bdepth r.bbeta r.bcount r.bmf r.bbf r.bshare r.bvalue
    } else {
      bus_tail_impl lm lb r.bdepth heights rows rb.g.pt rb.g.vals rb.wts rb.mem r.bbeta r.bmf r.bbf r.bshare sel tot tb
        vwords (reads_of (U32.v lb) vw1 vpt1 vtv1 vmem1 vslot1 r);
      r
    }
  }
}
#pop-options
