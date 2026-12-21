module LeanVm.Bus.Side

/// A side's bus layout (`busLayout`): its entries' log-sizes, gathered from the framework and the generated blocks
/// at the tables' heights, and their stack offsets (`LeanVm.Layout.stack_offsets_impl`).

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Bus
open LeanVm.Bus.Forms

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module LY = LeanVm.Spec.Layout
module LD = LeanVm.Spec.LayoutData
module L = LeanVm.Layout
module D = LeanVm.Bus.Data
module Sub = Hacl.Impl.Sub

/// The layout `buildLayout` gives, from the code's arrays.
let lay_of (lm lb: nat) (bc: Seq.seq k) (vh: Seq.seq U32.t) (vr: Seq.seq U64.t) : layout =
  layout_of lm lb bc (L.nats32 vh) (L.nats64 vr)

/// A side's framework log-sizes and blocks.
let side_fw (lay: layout) (side: nat) : Seq.seq nat = if side < 2 then framework_log_rows lay else Seq.empty
let side_blocks (lay: layout) (side: nat) : Seq.seq bus_block =
  if side = 0 then lay.push else if side = 1 then lay.pull else lay.count

let side_layout_def (lay: layout) (side: nat)
  : Lemma (side_layout lay side == bus_layout_of (side_fw lay side) (side_blocks lay side))
  = ()

/// The heights fit `buildLayout`'s window.
let sizes_ok (lm lb: U32.t) (vh: Seq.seq U32.t) : prop =
  U32.v lm <= 30 /\ U32.v lb <= 30 /\ Seq.length vh == 6 /\ (forall (i: nat). i < 6 ==> U32.v (Seq.index vh i) <= 30)

let n_entries_values (side: nat) : Lemma (requires side < 3) (ensures n_entries side <= 54 /\
  (side < 2 ==> n_entries side == 54) /\ (side == 2 ==> n_entries side == 45))
  = LD.n_blocks_values ()

let nats32_get (vh: Seq.seq U32.t) (o: nat)
  : Lemma (get_d (L.nats32 vh) o 0 == (if o < Seq.length vh then U32.v (Seq.index vh o) else 0))
  = ()

/// The block entries written so far: entry `nf + k` is block `k`'s owner's height.
let blocks_written (v1: Seq.seq U32.t) (nf vb side: nat) (vh: Seq.seq U32.t) : prop =
  forall (k: nat). k < vb ==> nf + k < Seq.length v1 /\
    U32.v (Seq.index v1 (nf + k)) == get_d (L.nats32 vh) (LD.lu32 (LD.owners side) k) 0

let blocks_written_step (v1: Seq.seq U32.t) (nf vb side: nat) (vh: Seq.seq U32.t) (h: U32.t)
  : Lemma (requires blocks_written v1 nf vb side vh /\ nf + vb < Seq.length v1 /\
                    U32.v h == get_d (L.nats32 vh) (LD.lu32 (LD.owners side) vb) 0)
          (ensures blocks_written (Seq.upd v1 (nf + vb) h) nf (vb + 1) side vh)
  = ()

let fw_at (lm lb: U32.t) (i: SZ.t) : r: U32.t { U32.v r == (if SZ.v i = 0 then 0 else if SZ.v i = 1 then U32.v lm else U32.v lb) } =
  if i = 0sz then 0ul else if i = 1sz then lm else lb

#push-options "--z3rlimit 100"
/// The side's entries' log-sizes into `sizes[0, n_entries side)`.
fn side_sizes (side: SZ.t) (lm lb: U32.t) (heights: A.array U32.t) (sizes: A.array U32.t)
              (bc: erased (Seq.seq k)) (vr: erased (Seq.seq U64.t))
              (#ph: perm) (#vh: erased (Seq.seq U32.t)) (#vs: erased (Seq.seq U32.t))
requires A.pts_to heights #ph vh ** A.pts_to sizes vs **
         pure (SZ.v side < 3 /\ sizes_ok lm lb vh /\ Seq.length vs == 54)
ensures exists* vs'. A.pts_to heights #ph vh ** A.pts_to sizes vs' **
  pure (Seq.length vs' == 54 /\ n_entries (SZ.v side) <= 54 /\
        L.nats32 (Seq.slice vs' 0 (n_entries (SZ.v side))) ==
          layout_sizes (side_fw (lay_of (U32.v lm) (U32.v lb) bc vh vr) (SZ.v side))
                       (side_blocks (lay_of (U32.v lm) (U32.v lb) bc vh vr) (SZ.v side)) /\
        (forall (i: nat). i < n_entries (SZ.v side) ==> U32.v (Seq.index vs' i) <= 30))
{
  let lay : erased layout = hide (lay_of (U32.v lm) (U32.v lb) bc vh vr);
  n_entries_values (SZ.v side);
  LD.n_blocks_values ();
  A.pts_to_len sizes;
  A.pts_to_len heights;
  let nf = (if side = 2sz then 0sz else 3sz);
  let nb = (if side = 2sz then 45sz else 51sz);
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi nf)
  invariant exists* (vi: SZ.t) (v1: Seq.seq U32.t).
    R.pts_to i vi ** A.pts_to sizes v1 **
    pure (SZ.v vi <= SZ.v nf /\ Seq.length v1 == 54 /\
          (forall (k: nat). k < SZ.v vi ==>
             U32.v (Seq.index v1 k) == Seq.index (side_fw lay (SZ.v side)) k /\ U32.v (Seq.index v1 k) <= 30))
  decreases (SZ.v nf - SZ.v (!i))
  {
    let vi = !i;
    A.(sizes.(vi) <- fw_at lm lb vi);
    i := SZ.add vi 1sz;
  };
  let mut b = 0sz;
  while (let vb = !b; SZ.lt vb nb)
  invariant exists* (vb: SZ.t) (v1: Seq.seq U32.t).
    R.pts_to b vb ** A.pts_to sizes v1 ** A.pts_to heights #ph vh **
    pure (SZ.v vb <= SZ.v nb /\ Seq.length v1 == 54 /\
          (forall (k: nat). k < SZ.v nf ==>
             U32.v (Seq.index v1 k) == Seq.index (side_fw lay (SZ.v side)) k /\ U32.v (Seq.index v1 k) <= 30) /\
          blocks_written v1 (SZ.v nf) (SZ.v vb) (SZ.v side) vh /\
          (forall (k: nat). k < SZ.v nf + SZ.v vb ==> U32.v (Seq.index v1 k) <= 30))
  decreases (SZ.v nb - SZ.v (!b))
  {
    let vb = !b;
    let o = D.owner side vb;
    let h = (if U32.lt o 6ul then A.(heights.(SZ.uint32_to_sizet o)) else 0ul);
    nats32_get vh (U32.v o);
    with v1. assert (A.pts_to sizes v1);
    blocks_written_step v1 (SZ.v nf) (SZ.v vb) (SZ.v side) vh h;
    A.(sizes.(SZ.add nf vb) <- h);
    b := SZ.add vb 1sz;
  };
  with v1. assert (A.pts_to sizes v1);
  assert (pure (Seq.equal (L.nats32 (Seq.slice v1 0 (n_entries (SZ.v side))))
                          (layout_sizes (side_fw lay (SZ.v side)) (side_blocks lay (SZ.v side)))));
  ()
}
#pop-options

/// A side's stack offsets and depth.
let side_offsets_spec (lay: layout) (side: nat) : Seq.seq nat & nat =
  LY.stack_offsets (layout_sizes (side_fw lay side) (side_blocks lay side))

#push-options "--z3rlimit 100"
/// A side's layout: the sizes into `sizes`, the offsets into `offs`, both `n_entries side` long; the depth.
fn side_layout_impl (side: SZ.t) (lm lb: U32.t) (heights: A.array U32.t) (sizes: A.array U32.t)
                    (offs: A.array U64.t) (bc: erased (Seq.seq k)) (vr: erased (Seq.seq U64.t))
                    (#ph: perm) (#vh: erased (Seq.seq U32.t)) (#vs: erased (Seq.seq U32.t))
                    (#vo: erased (Seq.seq U64.t))
requires A.pts_to heights #ph vh ** A.pts_to sizes vs ** A.pts_to offs vo **
         pure (SZ.v side < 3 /\ sizes_ok lm lb vh /\ Seq.length vs == 54 /\ Seq.length vo == 54)
returns depth: U32.t
ensures exists* vs' vo'. A.pts_to heights #ph vh ** A.pts_to sizes vs' ** A.pts_to offs vo' **
  pure (Seq.length vs' == 54 /\ Seq.length vo' == 54 /\ n_entries (SZ.v side) <= 54 /\
        L.nats32 (Seq.slice vs' 0 (n_entries (SZ.v side))) ==
          layout_sizes (side_fw (lay_of (U32.v lm) (U32.v lb) bc vh vr) (SZ.v side))
                       (side_blocks (lay_of (U32.v lm) (U32.v lb) bc vh vr) (SZ.v side)) /\
        side_offsets_spec (lay_of (U32.v lm) (U32.v lb) bc vh vr) (SZ.v side) ==
          (L.nats64 (Seq.slice vo' 0 (n_entries (SZ.v side))), U32.v depth) /\
        (forall (i: nat). i < n_entries (SZ.v side) ==> U32.v (Seq.index vs' i) <= 30))
{
  n_entries_values (SZ.v side);
  side_sizes side lm lb heights sizes bc vr;
  A.pts_to_len sizes;
  A.pts_to_len offs;
  let n = (if side = 2sz then 45sz else 54sz);
  assert_norm (54 * pow2 31 <= pow2 64);
  let ss = Sub.sub sizes 0sz n;
  let so = Sub.sub offs 0sz n;
  let d = L.stack_offsets_impl ss n 30ul so;
  Sub.unsub_id sizes 0 (SZ.v n) ss;
  with vso. assert (A.pts_to so vso);
  Sub.unsub offs 0 (SZ.v n) so;
  with vo1. assert (A.pts_to offs vo1);
  assert (pure (Seq.equal (Seq.slice vo1 0 (SZ.v n)) vso));
  d
}
#pop-options
