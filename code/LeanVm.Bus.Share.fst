module LeanVm.Bus.Share

/// The reads' buffers, and the bytecode's share (`bytecodeShare`), proved against `run` of `LeanVm.Spec.Bus.bytecode_share`.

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


/// {2 Buffers and results}

/// The reads' arrays: the push side's sizes and offsets (54 each), the GKR's, the slot weights (16), the memory
/// image (2), the slot point (4), the slot sumcheck's flags (4, clear) and factors (4), the slot kernel (16).
noeq type rbuf = {
  sizes: A.array U32.t;
  offs: A.array U64.t;
  g: gbuf;
  wts: A.array e;
  mem: A.array e;
  slot: A.array e;
  sfl: A.array bool;
  svl: A.array e;
  kern: A.array e;
}

let all_false (v: Seq.seq bool) : prop = forall (i: nat). i < Seq.length v ==> Seq.index v i == false

let rscratch (b: rbuf) : slprop =
  exists* (vs: Seq.seq U32.t) (vo: Seq.seq U64.t) (vfl: Seq.seq bool) (vvl vk: Seq.seq e).
    A.pts_to b.sizes vs ** A.pts_to b.offs vo ** A.pts_to b.sfl vfl ** A.pts_to b.svl vvl ** A.pts_to b.kern vk **
    gscratch b.g **
    pure (Seq.length vs == 54 /\ Seq.length vo == 54 /\ Seq.length vfl == 4 /\ all_false vfl /\
          Seq.length vvl == 4 /\ Seq.length vk == 16)

/// What the reads return besides the arrays.
type rres = { bok: bool; bdepth: U32.t; bbeta: e; bcount: e; bmf: e; bbf: e; bshare: e; bvalue: e }

/// The reads' result, from the arrays: the weights, the point `pt[0, depth)`, the trees' values, the memory image,
/// the slot point.
let reads_of (lb: nat) (vw vpt vtv vmem vslot: Seq.seq e) (r: rres) : bus_reads_result =
  { weights = vw; beta = r.bbeta; count_root = r.bcount; point = gsl vpt (U32.v r.bdepth); tree_values = vtv;
    memory = vmem; memory_final = r.bmf; bytecode_final = r.bbf; share = r.bshare;
    share_point = Seq.append (take_s (gsl vpt (U32.v r.bdepth)) lb) vslot; share_value = r.bvalue }

inline_for_extraction
let fail_res : rres = Mkrres false 0ul zero zero zero zero zero zero

/// What `share_impl` returns.
type sres = { sok: bool; sshare: e; svalue: e }

let share_head_unfold (vw low: Seq.seq e) (s: pstate)
  : Lemma (run (bytecode_share vw low) s ==
           (match run read_scalar s with
            | None -> None
            | Some (share, s1) ->
              match run (sumcheck share 3 (Seq.create bus_bits None)) s1 with
              | None -> None
              | Some (sc, s2) -> run (share_after_sumcheck vw low share sc) s2))
  = run_bind read_scalar (share_after_share vw low) s;
    match run read_scalar s with
    | None -> ()
    | Some (share, s1) -> run_bind (sumcheck share 3 (Seq.create bus_bits None)) (share_after_sumcheck vw low share) s1

let share_tail_unfold (vw low: Seq.seq e) (share: e) (sc: Seq.seq e & e) (s: pstate)
  : Lemma (run (share_after_sumcheck vw low share sc) s ==
           (match run read_scalar s with
            | None -> None
            | Some (value, s3) ->
              if snd sc = emul (ML.dot (ML.eq_kernel (fst sc)) vw) value
              then Some ((share, Seq.append low (fst sc), value), s3) else None))
  = run_bind read_scalar (share_after_value vw low share sc) s;
    match run read_scalar s with
    | None -> ()
    | Some (value, s3) ->
      run_bind (require (snd sc = emul (ML.dot (ML.eq_kernel (fst sc)) vw) value)) (share_result low share sc value) s3

let kernel_dot (vk vw slot: Seq.seq e)
  : Lemma (requires vk == ML.eq_kernel slot /\ Seq.length vk == 16 /\ Seq.length vw == 16)
          (ensures ML.dot (ML.eq_kernel slot) vw == ML.dot_n vk vw 16)
  = ()

#push-options "--z3rlimit 100 --fuel 0 --ifuel 1 --using_facts_from '* -LeanVm.Spec.Layout -LeanVm.Spec.LayoutData'"
/// After the slot sumcheck: the value, and the sumcheck's end checked (`share_after_sumcheck`).
fn share_tail (w: warr) (b: rbuf) (low: erased (Seq.seq e)) (share claim: e)
              (#pd: erased pdata) (#o: erased (option pstate)) (#vw #vslot: erased (Seq.seq e))
requires world w pd o ** A.pts_to b.wts vw ** A.pts_to b.slot vslot ** rscratch b **
         pure (Some? o /\ Seq.length vw == 16 /\ Seq.length vslot == 4)
returns r: sres
ensures exists* o'. world w pd o' ** A.pts_to b.wts vw ** A.pts_to b.slot vslot ** rscratch b **
  pure (Some? o /\
        ran_to (share_after_sumcheck vw low share (reveal vslot, claim)) (Some?.v o) r.sok
               (r.sshare, Seq.append low vslot, r.svalue) o' /\
        (r.sok ==> nroots o' == nroots o))
{
  share_tail_unfold vw low share (reveal vslot, claim) (Some?.v o);
  unfold (rscratch b);
  A.pts_to_len b.slot;
  A.pts_to_len b.kern;
  A.pts_to_len b.wts;
  let r4 = w_read1 w;
  if (not r4.rok) {
    fold (rscratch b);
    Mksres false zero zero
  } else {
    assert_norm (pow2 4 == 16);
    MI.eq_kernel_impl b.slot 4sz b.kern;
    A.pts_to_len b.kern;
    let d = MI.dot_impl b.kern b.wts 16sz;
    with vk. assert (A.pts_to b.kern vk);
    kernel_dot vk vw vslot;
    fold (rscratch b);
    if (e_eq claim (emul d r4.rval)) {
      Mksres true share r4.rval
    } else {
      Mksres false zero zero
    }
  }
}
#pop-options

#push-options "--z3rlimit 100 --using_facts_from '* -LeanVm.Spec.Layout -LeanVm.Spec.LayoutData'"
/// `bytecode_share vw low`: the share, the slot point into `slot`, the value.
fn share_impl (w: warr) (b: rbuf) (low: erased (Seq.seq e))
              (#pd: erased pdata) (#o: erased (option pstate)) (#vw #vslot: erased (Seq.seq e))
requires world w pd o ** A.pts_to b.wts vw ** A.pts_to b.slot vslot ** rscratch b **
         pure (Some? o /\ Seq.length vw == 16 /\ Seq.length vslot == 4)
returns r: sres
ensures exists* o' vslot'. world w pd o' ** A.pts_to b.wts vw ** A.pts_to b.slot vslot' ** rscratch b **
  pure (Some? o /\ Seq.length vslot' == 4 /\
        ran_to (bytecode_share vw low) (Some?.v o) r.sok (r.sshare, Seq.append low vslot', r.svalue) o' /\
        (r.sok ==> nroots o' == nroots o))
{
  share_head_unfold vw low (Some?.v o);
  let r3 = w_read1 w;
  if (not r3.rok) {
    Mksres false zero zero
  } else {
    unfold (rscratch b);
    let sc = w_sumcheck_plain w r3.rval 3sz b.sfl b.svl 4sz b.slot;
    fold (rscratch b);
    if (not sc.ok) {
      Mksres false zero zero
    } else {
      share_tail w b low r3.rval sc.value
    }
  }
}
#pop-options
