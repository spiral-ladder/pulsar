module LeanVm.Bus.Tail

/// The pure tail of `verifyBusBalance` (`LeanVm.Spec.Bus.bus_tail`): every side's entries' selectors at the GKR
/// point, the fingerprints, and the three sides' totals. The forms are not built: `forms_rep` of the selector array
/// says what they evaluate to, which is all the table sumcheck reads of them.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.Bus
open LeanVm.Bus.Laws
open LeanVm.Bus.Forms
open LeanVm.Bus.Side
open LeanVm.Bus.TailSpec
open LeanVm.Bus.Eval

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module ML = LeanVm.Spec.Multilinear
module MI = LeanVm.Multilinear
module LY = LeanVm.Spec.Layout
module LD = LeanVm.Spec.LayoutData
module L = LeanVm.Layout
module D = LeanVm.Bus.Data
module SC = LeanVm.Sumcheck
module RS = LeanVm.Spec.RingSwitch
module Sub = Hacl.Impl.Sub

#set-options "--using_facts_from '* -LeanVm.Spec.Layout.sort_order -LeanVm.Spec.Layout.insert -LeanVm.Spec.Layout.stack_offsets -LeanVm.Spec.LayoutData.term_a -LeanVm.Spec.LayoutData.term_b -LeanVm.Spec.LayoutData.term_c'"

/// The GKR point: the first `n` entries, or all (`LeanVm.Bus.Gkr.gsl`).
let gsl (s: Seq.seq e) (n: nat) : Seq.seq e = LeanVm.Bus.Gkr.gsl s n

/// {2 Selectors}

let placement_index (lay: layout) (side: nat) (vs: Seq.seq U32.t) (vo: Seq.seq U64.t) (i: nat)
  : Lemma (requires side < 3 /\ Seq.length vs == 54 /\ Seq.length vo == 54 /\ n_entries side <= 54 /\
                    L.nats32 (Seq.slice vs 0 (n_entries side)) == layout_sizes (side_fw lay side) (side_blocks lay side) /\
                    fst (side_offsets_spec lay side) == L.nats64 (Seq.slice vo 0 (n_entries side)) /\
                    i < n_entries side)
          (ensures Seq.length (side_placements lay side) == n_entries side /\
                   Seq.index (side_placements lay side) i ==
                   { LY.variable_count = U32.v (Seq.index vs i); LY.index = U64.v (Seq.index vo i) })
  = ()

let side_sels_intro (vsel: Seq.seq e) (lay: layout) (point: Seq.seq e) (side: nat)
  : Lemma (requires side < 3 /\ Seq.length vsel == 153 /\ Seq.length (side_placements lay side) == n_entries side /\
                    sbase side + n_entries side <= 153 /\
                    (forall (k: nat). k < n_entries side ==>
                       Seq.index vsel (sbase side + k) == LY.eq_above (Seq.index (side_placements lay side) k) point))
          (ensures side_sels_ok vsel lay point side)
  = ()

/// An entry's selector: `eq_above` of its placement at the point, `one` for an entry wider than the point.
fn selector_impl (pt: A.array e) (depth variables: U32.t) (index: U64.t) (#p: perm) (#vp: erased (Seq.seq e))
requires A.pts_to pt #p vp ** pure (Seq.length vp == U32.v depth /\ U32.v depth <= 63)
returns r: e
ensures A.pts_to pt #p vp ** pure (r == LY.eq_above { LY.variable_count = U32.v variables; LY.index = U64.v index } vp)
{
  if (U32.gt variables depth) {
    eq_above_wide { LY.variable_count = U32.v variables; LY.index = U64.v index } vp;
    one
  } else {
    L.eq_above pt depth variables index
  }
}

/// The first `k` entries' selectors written.
let sels_written (v: Seq.seq e) (base k: nat) (pl: Seq.seq LY.placement) (point: Seq.seq e) : prop =
  forall (j: nat). j < k ==> base + j < Seq.length v /\ j < Seq.length pl /\
    Seq.index v (base + j) == LY.eq_above (Seq.index pl j) point

let sels_written_step (v: Seq.seq e) (base k: nat) (pl: Seq.seq LY.placement) (point: Seq.seq e) (x: e)
  : Lemma (requires sels_written v base k pl point /\ base + k < Seq.length v /\ k < Seq.length pl /\
                    x == LY.eq_above (Seq.index pl k) point)
          (ensures sels_written (Seq.upd v (base + k) x) base (k + 1) pl point)
  = ()

/// The selectors of other sides, kept.
let sels_frame (v v': Seq.seq e) (lo hi: nat) : prop =
  Seq.length v' == Seq.length v /\ (forall (k: nat). k < Seq.length v /\ (k < lo \/ hi <= k) ==> Seq.index v' k == Seq.index v k)

let frame_conv (v v1: Seq.seq e) (b b' n n': nat)
  : Lemma (requires sels_frame v v1 b (b + n) /\ b == b' /\ n == n') (ensures sels_frame v v1 b' (b' + n'))
  = ()

/// The placements as the code holds them: entry `i` is `sizes[i]` at `offs[i]`.
let pl_ok (vs: Seq.seq U32.t) (vo: Seq.seq U64.t) (pl: Seq.seq LY.placement) (ne: nat) : prop =
  Seq.length pl == ne /\ ne <= Seq.length vs /\ ne <= Seq.length vo /\
  (forall (i: nat). i < ne ==> Seq.index pl i == { LY.variable_count = U32.v (Seq.index vs i);
                                                   LY.index = U64.v (Seq.index vo i) })

#push-options "--z3rlimit 100"
/// The selectors of `ne` entries into `sel[base, base + ne)`.
fn sels_loop (sizes: A.array U32.t) (offs: A.array U64.t) (pt: A.array e) (depth: U32.t) (sel: A.array e)
             (base ne: SZ.t) (pl: erased (Seq.seq LY.placement))
             (#ps: perm) (#vs: erased (Seq.seq U32.t)) (#po: perm) (#vo: erased (Seq.seq U64.t))
             (#pp: perm) (#vpt: erased (Seq.seq e)) (#vsel: erased (Seq.seq e))
requires A.pts_to sizes #ps vs ** A.pts_to offs #po vo ** A.pts_to pt #pp vpt ** A.pts_to sel vsel **
         pure (pl_ok vs vo pl (SZ.v ne) /\ Seq.length vpt == 63 /\ U32.v depth <= 63 /\
               SZ.v base + SZ.v ne <= Seq.length vsel)
ensures exists* vsel'. A.pts_to sizes #ps vs ** A.pts_to offs #po vo ** A.pts_to pt #pp vpt ** A.pts_to sel vsel' **
  pure (sels_frame vsel vsel' (SZ.v base) (SZ.v base + SZ.v ne) /\
        sels_written vsel' (SZ.v base) (SZ.v ne) pl (gsl vpt (U32.v depth)))
{
  A.pts_to_len pt;
  A.pts_to_len sel;
  let dz = SZ.uint32_to_sizet depth;
  let p = Sub.sub pt 0sz dz;
  assert (pure (gsl vpt (U32.v depth) == Seq.slice vpt 0 (SZ.v dz)));
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi ne)
  invariant exists* (vi: SZ.t) (vsel1: Seq.seq e).
    R.pts_to i vi ** A.pts_to sel vsel1 ** A.pts_to sizes #ps vs ** A.pts_to offs #po vo **
    A.pts_to p #pp (Seq.slice vpt 0 (SZ.v dz)) **
    pure (SZ.v vi <= SZ.v ne /\ sels_frame vsel vsel1 (SZ.v base) (SZ.v base + SZ.v vi) /\
          sels_written vsel1 (SZ.v base) (SZ.v vi) pl (gsl vpt (U32.v depth)))
  decreases (SZ.v ne - SZ.v (!i))
  {
    let vi = !i;
    let v = A.(sizes.(vi));
    let x = A.(offs.(vi));
    let s = selector_impl p depth v x;
    with vsel1. assert (A.pts_to sel vsel1);
    sels_written_step vsel1 (SZ.v base) (SZ.v vi) pl (gsl vpt (U32.v depth)) s;
    A.(sel.(SZ.add base vi) <- s);
    i := SZ.add vi 1sz;
  };
  Sub.unsub_id pt 0 (SZ.v dz) p;
  ()
}
#pop-options

let pl_of (lay: layout) (side: nat) (vs: Seq.seq U32.t) (vo: Seq.seq U64.t) (d: nat)
  : Lemma (requires side < 3 /\ Seq.length vs == 54 /\ Seq.length vo == 54 /\ n_entries side <= 54 /\
                    L.nats32 (Seq.slice vs 0 (n_entries side)) == layout_sizes (side_fw lay side) (side_blocks lay side) /\
                    side_offsets_spec lay side == (L.nats64 (Seq.slice vo 0 (n_entries side)), d))
          (ensures pl_ok vs vo (side_placements lay side) (n_entries side))
  = n_entries_values side;
    let aux (i: nat) : Lemma (i < n_entries side ==>
                               Seq.index (side_placements lay side) i ==
                               { LY.variable_count = U32.v (Seq.index vs i); LY.index = U64.v (Seq.index vo i) }) =
      if i < n_entries side then placement_index lay side vs vo i
    in
    FStar.Classical.forall_intro aux;
    placement_index lay side vs vo 0

let sbase_bound (side: nat) : Lemma (requires side < 3) (ensures sbase side + n_entries side <= 153) =
  n_entries_values side

let sels_done (v v1: Seq.seq e) (lay: layout) (point: Seq.seq e) (side: nat) (b n: nat)
  : Lemma (requires side < 3 /\ Seq.length v == 153 /\ Seq.length (side_placements lay side) == n_entries side /\
                    b == sbase side /\ n == n_entries side /\
                    sels_frame v v1 b (b + n) /\ sels_written v1 b n (side_placements lay side) point)
          (ensures side_sels_ok v1 lay point side /\ sels_frame v v1 (sbase side) (sbase side + n_entries side))
  = sbase_bound side;
    side_sels_intro v1 lay point side

// The layouts' definitions are not needed here, only the lemmas' conclusions: kept out of the solver's context.
#push-options "--z3rlimit 100 --using_facts_from '* -LeanVm.Spec.Bus -LeanVm.Spec.Layout -LeanVm.Spec.LayoutData -LeanVm.Layout'"
/// Side `side`'s layout and its entries' selectors into `sel[sbase side, sbase side + n_entries side)`.
fn side_sels (side: SZ.t) (lm lb: U32.t) (heights: A.array U32.t) (sizes: A.array U32.t) (offs: A.array U64.t)
             (pt: A.array e) (depth: U32.t) (sel: A.array e) (bc: erased (Seq.seq k)) (vr: erased (Seq.seq U64.t))
             (#ph: perm) (#vh: erased (Seq.seq U32.t)) (#vs: erased (Seq.seq U32.t)) (#vo: erased (Seq.seq U64.t))
             (#pp: perm) (#vpt: erased (Seq.seq e)) (#vsel: erased (Seq.seq e))
requires A.pts_to heights #ph vh ** A.pts_to sizes vs ** A.pts_to offs vo ** A.pts_to pt #pp vpt ** A.pts_to sel vsel **
         pure (SZ.v side < 3 /\ sizes_ok lm lb vh /\ Seq.length vs == 54 /\ Seq.length vo == 54 /\
               Seq.length vpt == 63 /\ U32.v depth <= 63 /\ Seq.length vsel == 153)
ensures exists* vs' vo' vsel'. A.pts_to heights #ph vh ** A.pts_to sizes vs' ** A.pts_to offs vo' **
  A.pts_to pt #pp vpt ** A.pts_to sel vsel' **
  pure (Seq.length vs' == 54 /\ Seq.length vo' == 54 /\ Seq.length vsel' == 153 /\
        side_sels_ok vsel' (lay_of (U32.v lm) (U32.v lb) bc vh vr) (gsl vpt (U32.v depth)) (SZ.v side) /\
        sels_frame vsel vsel' (sbase (SZ.v side)) (sbase (SZ.v side) + n_entries (SZ.v side)))
{
  n_entries_values (SZ.v side);
  let d = side_layout_impl side lm lb heights sizes offs bc vr;
  with vs1. assert (A.pts_to sizes vs1);
  with vo1. assert (A.pts_to offs vo1);
  pl_of (lay_of (U32.v lm) (U32.v lb) bc vh vr) (SZ.v side) vs1 vo1 (U32.v d);
  let ne = (if side = 2sz then 45sz else 54sz);
  assert (pure (SZ.v ne == n_entries (SZ.v side)));
  let base = (if side = 0sz then 0sz else if side = 1sz then 54sz else 108sz);
  assert (pure (SZ.v base == sbase (SZ.v side)));
  sels_loop sizes offs pt depth sel base ne (side_placements (lay_of (U32.v lm) (U32.v lb) bc vh vr) (SZ.v side));
  with vsel1. assert (A.pts_to sel vsel1);
  sels_done vsel vsel1 (lay_of (U32.v lm) (U32.v lb) bc vh vr) (gsl vpt (U32.v depth)) (SZ.v side) (SZ.v base) (SZ.v ne);
  ()
}
#pop-options

/// {2 Fingerprints}

inline_for_extraction
let gen_v : (g: e { g == gen }) = RS.gen

#push-options "--z3rlimit 40"
/// `gpow (2^lb - 1)` by squaring and multiplying: `lb` steps.
fn pc_final (lb: U32.t)
requires pure (U32.v lb <= 30)
returns r: e
ensures pure (r == gpow (pow2 (U32.v lb) - 1))
{
  let mut acc = one;
  let mut k = 0ul;
  while (let vk = !k; U32.lt vk lb)
  invariant exists* (vk: U32.t) (vacc: e).
    R.pts_to k vk ** R.pts_to acc vacc ** pure (U32.v vk <= U32.v lb /\ vacc == gpow (pow2 (U32.v vk) - 1))
  decreases (U32.v lb - U32.v (!k))
  {
    let vk = !k;
    let vacc = !acc;
    gpow_chain_step (U32.v vk);
    acc := emul (emul vacc vacc) gen_v;
    k := U32.add vk 1ul;
  };
  !acc
}
#pop-options

let min32 (a b: U32.t) : r: U32.t { U32.v r == (if U32.v a <= U32.v b then U32.v a else U32.v b) } =
  if U32.lte a b then a else b

let take_gsl (vpt: Seq.seq e) (d h: nat)
  : Lemma (requires d <= Seq.length vpt)
          (ensures take_s (gsl vpt d) h == Seq.slice vpt 0 (if h <= d then h else d))
  = if h <= d then assert (Seq.equal (take_s (gsl vpt d) h) (Seq.slice vpt 0 h))

/// `index_mle (take_s point n)`, the point `pt[0, depth)`.
fn index_mle_prefix (pt: A.array e) (depth n: U32.t) (#p: perm) (#vpt: erased (Seq.seq e))
requires A.pts_to pt #p vpt ** pure (Seq.length vpt == 63 /\ U32.v depth <= 63)
returns r: e
ensures A.pts_to pt #p vpt ** pure (r == index_mle (take_s (gsl vpt (U32.v depth)) (U32.v n)))
{
  A.pts_to_len pt;
  let m = SZ.uint32_to_sizet (min32 n depth);
  take_gsl vpt (U32.v depth) (U32.v n);
  let q = Sub.sub pt 0sz m;
  let r = MI.index_mle_impl q m gen_v;
  Sub.unsub_id pt 0 (SZ.v m) q;
  r
}

/// The fingerprints of side 0 or 1 into `fp`.
let fps_of (lay: layout) (r: bus_reads_result) (side: nat) : Seq.seq e =
  if side = 0 then fp_of lay r (gpow 0) one one
  else fp_of lay r (gpow (pow2 lay.log_bytecode - 1)) r.memory_final r.bytecode_final

#push-options "--z3rlimit 100"
fn fingerprints_impl (side: SZ.t) (lm lb depth: U32.t) (pt wts mem fp: A.array e) (mf bf share: e)
                     (lay: erased layout) (r: erased bus_reads_result)
                     (#pp: perm) (#vpt: erased (Seq.seq e)) (#pw: perm) (#vw: erased (Seq.seq e))
                     (#pm: perm) (#vmem: erased (Seq.seq e)) (#vfp: erased (Seq.seq e))
requires A.pts_to pt #pp vpt ** A.pts_to wts #pw vw ** A.pts_to mem #pm vmem ** A.pts_to fp vfp **
         pure (SZ.v side < 2 /\ Seq.length vpt == 63 /\ U32.v depth <= 63 /\ Seq.length vw == 16 /\
               Seq.length vmem == 2 /\ Seq.length vfp == 3 /\ U32.v lb <= 30 /\
               lay.log_memory == U32.v lm /\ lay.log_bytecode == U32.v lb /\
               r.weights == reveal vw /\ r.memory == reveal vmem /\ r.point == gsl vpt (U32.v depth) /\
               r.memory_final == mf /\ r.bytecode_final == bf /\ r.share == share)
ensures exists* vfp'. A.pts_to pt #pp vpt ** A.pts_to wts #pw vw ** A.pts_to mem #pm vmem ** A.pts_to fp vfp' **
  pure (vfp' == fps_of lay r (SZ.v side))
{
  let im = index_mle_prefix pt depth lm;
  let ib = index_mle_prefix pt depth lb;
  A.pts_to_len wts;
  A.pts_to_len mem;
  let w0 = A.(wts.(0sz));
  let w1 = A.(wts.(1sz));
  let w2 = A.(wts.(2sz));
  let w3 = A.(wts.(3sz));
  let w4 = A.(wts.(4sz));
  let m0 = A.(mem.(0sz));
  let m1 = A.(mem.(1sz));
  let pc = (if side = 0sz then one else pc_final lb);
  let mc = (if side = 0sz then one else mf);
  let bcnt = (if side = 0sz then one else bf);
  fingerprints_eq vw vmem (take_s (gsl vpt (U32.v depth)) (U32.v lm)) (take_s (gsl vpt (U32.v depth)) (U32.v lb))
    share pc mc bcnt;
  let f0 = eadd (eadd (eadd zero (emul w0 one)) (emul w1 pc)) (emul w2 one);
  let f1 = eadd (eadd (eadd (eadd (eadd zero (emul w0 gen_v)) (emul w1 im)) (emul w2 mc)) (emul w3 m0)) (emul w4 m1);
  let f2 = eadd (eadd (eadd (eadd zero (emul w0 (emul gen_v gen_v))) (emul w1 ib)) (emul w2 bcnt)) share;
  A.pts_to_len fp;
  A.(fp.(0sz) <- f0);
  A.(fp.(1sz) <- f1);
  A.(fp.(2sz) <- f2);
  with vfp1. assert (A.pts_to fp vfp1);
  assert (pure (Seq.equal vfp1 (fps_of lay r (SZ.v side))));
  ()
}
#pop-options
