module LeanVm.Bus.Reads

/// What `verifyBusBalance` reads (`LeanVm.Spec.Bus.bus_reads`): the push depth's check and grind, the slot weights and
/// `beta`, the GKR, the count root's check, the framework columns and the bytecode's share. Proved against `run` of
/// the program: `bus_front` up to the GKR, `bus_back` the rest (`reads_after_gkr`).

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.Bus
open LeanVm.Whir.World
open LeanVm.Bus.Steps
open LeanVm.Bus.Gkr
open LeanVm.Bus.Side

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module SC = LeanVm.Sumcheck
module RS = LeanVm.Spec.RingSwitch
module ML = LeanVm.Spec.Multilinear
module MI = LeanVm.Multilinear
module BL = LeanVm.Bus.Laws
module BF = LeanVm.Bus.Forms

open LeanVm.Bus.Unfold
open LeanVm.Bus.Share

/// After the three reads, the run is the share's and then the result.
let back_tail (lay: layout) (vw: Seq.seq e) (beta: e) (g: e & Seq.seq e & Seq.seq e) (s4 s7: pstate)
              (mem: Seq.seq e) (mf bf: e) (s5 s6: pstate)
  : Lemma (requires gkr_count g <> zero /\ run (read_scalars 2) s4 == Some (mem, s5) /\
                    run read_scalar s5 == Some (mf, s6) /\ run read_scalar s6 == Some (bf, s7))
          (ensures run (reads_after_gkr lay vw beta g) s4 ==
                   (match run (bytecode_share vw (take_s (gkr_point g) lay.log_bytecode)) s7 with
                    | None -> None
                    | Some (bs, s8) -> run (reads_done vw beta g mem mf bf bs) s8))
  = run_reads_back lay vw beta g s4

#push-options "--z3rlimit 200 --using_facts_from '* -LeanVm.Spec.Layout -LeanVm.Spec.LayoutData'"
/// Everything after the GKR: `reads_after_gkr`.
fn bus_back (w: warr) (b: rbuf) (lay: erased layout) (lb depth: U32.t) (beta count: e)
            (#pd: erased pdata) (#o: erased (option pstate)) (#vw #vpt #vtv #vmem #vslot: erased (Seq.seq e))
requires world w pd o ** A.pts_to b.g.vals vtv ** A.pts_to b.g.pt vpt ** A.pts_to b.wts vw ** A.pts_to b.mem vmem **
         A.pts_to b.slot vslot ** rscratch b **
         pure (Some? o /\ U32.v depth <= 63 /\ U32.v lb == lay.log_bytecode /\ Seq.length vtv == 3 /\
               Seq.length vpt == 63 /\ Seq.length vw == 16 /\ Seq.length vmem == 2 /\ Seq.length vslot == 4)
returns r: rres
ensures exists* o' vmem' vslot'. world w pd o' ** A.pts_to b.g.vals vtv ** A.pts_to b.g.pt vpt **
  A.pts_to b.wts vw ** A.pts_to b.mem vmem' ** A.pts_to b.slot vslot' ** rscratch b **
  pure (Some? o /\ Seq.length vmem' == 2 /\ Seq.length vslot' == 4 /\
        ran_to (reads_after_gkr lay vw beta (count, gsl vpt (U32.v depth), vtv)) (Some?.v o) r.bok
               (reads_of (U32.v lb) vw vpt vtv vmem' vslot' r) o' /\
        (r.bok ==> nroots o' == nroots o /\ r.bdepth == depth /\ r.bbeta == beta /\ r.bcount == count))
{
  let s4 : erased pstate = hide (Some?.v (reveal o));
  let g : erased (e & Seq.seq e & Seq.seq e) = hide (count, gsl (reveal vpt) (U32.v depth), reveal vtv);
  run_reads_back lay vw beta g s4;
  A.pts_to_len b.mem;
  if (e_eq count zero) {
    fail_res
  } else {
    let okm = w_read w b.mem 0sz 2sz;
    if (not okm) {
      fail_res
    } else {
      with o5. assert (world w pd o5);
      with vmem1. assert (A.pts_to b.mem vmem1);
      assert (pure (Seq.equal (Seq.slice vmem1 0 2) vmem1));
      let r1 = w_read1 w;
      if (not r1.rok) {
        fail_res
      } else {
        with o6. assert (world w pd o6);
        let r2 = w_read1 w;
        if (not r2.rok) {
          fail_res
        } else {
          with o7. assert (world w pd o7);
          back_tail lay vw beta g s4 (st_of o7 s4) vmem1 r1.rval r2.rval (st_of o5 s4) (st_of o6 s4);
          let sh = share_impl w b (take_s (gsl vpt (U32.v depth)) (U32.v lb));
          if (sh.sok) {
            Mkrres true depth beta count r1.rval r2.rval sh.sshare sh.svalue
          } else {
            fail_res
          }
        }
      }
    }
  }
}
#pop-options

let gkr_samples (s1: pstate) : Lemma (run (RS.sample_challenges 16) s1 == Some (RS.samples s1 16)) =
  RS.run_sample_challenges 16 s1

#push-options "--z3rlimit 200 --using_facts_from '* -LeanVm.Spec.Layout -LeanVm.Spec.LayoutData'"
/// `bus_reads lay`, `lay` the layout of `lm`, `lb`, the heights and the rows: the weights, the GKR point and
/// values, the memory image and the slot point into the arrays.
fn bus_reads_impl (w: warr) (b: rbuf) (lm lb: U32.t) (heights: A.array U32.t)
                  (bc: erased (Seq.seq k)) (vr: erased (Seq.seq U64.t))
                  (#pd: erased pdata) (#o: erased (option pstate)) (#ph: perm) (#vh: erased (Seq.seq U32.t))
                  (#vw #vpt #vtv #vmem #vslot: erased (Seq.seq e))
requires world w pd o ** A.pts_to heights #ph vh ** A.pts_to b.g.vals vtv ** A.pts_to b.g.pt vpt **
         A.pts_to b.wts vw ** A.pts_to b.mem vmem ** A.pts_to b.slot vslot ** rscratch b **
         pure (Some? o /\ sizes_ok lm lb vh /\ Seq.length vtv == 3 /\ Seq.length vpt == 63 /\
               Seq.length vw == 16 /\ Seq.length vmem == 2 /\ Seq.length vslot == 4)
returns r: rres
ensures exists* o' vtv' vpt' vw' vmem' vslot'. world w pd o' ** A.pts_to heights #ph vh **
  A.pts_to b.g.vals vtv' ** A.pts_to b.g.pt vpt' ** A.pts_to b.wts vw' ** A.pts_to b.mem vmem' **
  A.pts_to b.slot vslot' ** rscratch b **
  pure (Some? o /\ Seq.length vtv' == 3 /\ Seq.length vpt' == 63 /\ Seq.length vw' == 16 /\
        Seq.length vmem' == 2 /\ Seq.length vslot' == 4 /\
        ran_to (bus_reads (lay_of (U32.v lm) (U32.v lb) bc vh vr)) (Some?.v o) r.bok
               (reads_of (U32.v lb) vw' vpt' vtv' vmem' vslot' r) o' /\
        (r.bok ==> nroots o' == nroots o /\ U32.v r.bdepth <= 63 /\
                   U32.v r.bdepth == (push_layout (lay_of (U32.v lm) (U32.v lb) bc vh vr)).depth))
{
  let lay : erased layout = hide (lay_of (U32.v lm) (U32.v lb) bc vh vr);
  let s0 : erased pstate = hide (Some?.v (reveal o));
  run_reads_front lay s0;
  push_depth lay;
  unfold (rscratch b);
  let d = side_layout_impl 0sz lm lb heights b.sizes b.offs bc vr;
  if (U32.gte d 64ul) {
    fold (rscratch b);
    fail_res
  } else {
    BL.bus_grinding_bits_closed (U32.v d);
    let bits = (if U32.lte d 3ul then 0ul else U32.sub d 3ul);
    let okg = w_grind w bits;
    if (not okg) {
      fold (rscratch b);
      fail_res
    } else {
      with o1. assert (world w pd o1);
      gkr_samples (st_of o1 s0);
      w_samples w b.wts 0sz 16sz;
      with vw1. assert (A.pts_to b.wts vw1);
      A.pts_to_len b.wts;
      assert (pure (Seq.equal (Seq.slice vw1 0 16) vw1));
      let beta = w_sample w;
      let gr = gkr_impl w b.g (SZ.uint32_to_sizet d);
      if (not gr.gok) {
        fold (rscratch b);
        fail_res
      } else {
        fold (rscratch b);
        with vtv1. assert (A.pts_to b.g.vals vtv1);
        with vpt1. assert (A.pts_to b.g.pt vpt1);
        let r = bus_back w b lay lb d beta gr.gcount;
        r
      }
    }
  }
}
#pop-options
