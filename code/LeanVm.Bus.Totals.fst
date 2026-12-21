module LeanVm.Bus.Totals

/// The three sides' totals (`accumulateSide`'s second result), and `bus_tail_impl`: `bus_tail` from the reads, its
/// totals exactly and its forms as `forms_rep` of the selectors.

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
open LeanVm.Bus.Tail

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
module Sub = Hacl.Impl.Sub

#set-options "--using_facts_from '* -LeanVm.Spec.Layout.sort_order -LeanVm.Spec.Layout.insert -LeanVm.Spec.Layout.stack_offsets -LeanVm.Spec.LayoutData.term_a -LeanVm.Spec.LayoutData.term_b -LeanVm.Spec.LayoutData.term_c'"

/// {2 Padding rows}

#push-options "--z3rlimit 60 --fuel 1 --ifuel 1"
/// Table `o`'s padding row into `prow[0, width)`; its width.
fn load_padding (o: SZ.t) (prow: A.array e) (#vp: erased (Seq.seq e))
requires A.pts_to prow vp ** pure (SZ.v o < 6 /\ Seq.length vp == 92)
returns wd: SZ.t
ensures exists* vp'. A.pts_to prow vp' **
  pure (Seq.length vp' == 92 /\ SZ.v wd <= 92 /\ Seq.slice vp' 0 (SZ.v wd) == padding_of (SZ.v o))
{
  let mut t = 0sz;
  let mut base = 0sz;
  while (let vt = !t; SZ.lt vt o)
  invariant exists* (vt vb: SZ.t).
    R.pts_to t vt ** R.pts_to base vb ** pure (SZ.v vt <= SZ.v o /\ SZ.v vb == LD.padding_base (SZ.v vt))
  decreases (SZ.v o - SZ.v (!t))
  {
    let vt = !t;
    let vb = !base;
    LD.padding_fits (SZ.v vt);
    let w = D.width vt;
    base := SZ.add vb (SZ.uint32_to_sizet w);
    t := SZ.add vt 1sz;
  };
  let b = !base;
  LD.padding_fits (SZ.v o);
  let wd = SZ.uint32_to_sizet (D.width o);
  A.pts_to_len prow;
  let mut j = 0sz;
  while (let vj = !j; SZ.lt vj wd)
  invariant exists* (vj: SZ.t) (vp1: Seq.seq e).
    R.pts_to j vj ** A.pts_to prow vp1 **
    pure (SZ.v vj <= SZ.v wd /\ Seq.length vp1 == 92 /\
          (forall (k: nat). k < SZ.v vj ==> Seq.index vp1 k == LD.le LD.padding (SZ.v b + k)))
  decreases (SZ.v wd - SZ.v (!j))
  {
    let vj = !j;
    let x = D.padding (SZ.add b vj);
    A.(prow.(vj) <- x);
    j := SZ.add vj 1sz;
  };
  with vp1. assert (A.pts_to prow vp1);
  assert (pure (Seq.equal (Seq.slice vp1 0 (SZ.v wd)) (padding_of (SZ.v o))));
  wd
}
#pop-options

let nats64_get (vr: Seq.seq U64.t) (o: nat)
  : Lemma (get_d (L.nats64 vr) o 0 == (if o < Seq.length vr then U64.v (Seq.index vr o) else 0))
  = ()

let colf_padding (vp: Seq.seq e) (wd: nat) (o: nat)
  : Lemma (requires wd <= Seq.length vp /\ Seq.slice vp 0 wd == padding_of o)
          (ensures colf vp wd == col_of (padding_of o))
  = assert (colf vp wd == col_of (Seq.slice vp 0 wd))
      by (FStar.Tactics.V2.norm [delta_only [`%colf]; iota; zeta; primops]; FStar.Tactics.V2.smt ())

/// The selectors of a side's table blocks, as `tsel`, from the array.
let tsel_index (vsel: Seq.seq e) (side b: nat)
  : Lemma (requires side < 3 /\ Seq.length vsel == 153 /\ b < LD.n_blocks side)
          (ensures Seq.length (tsel vsel side) == LD.n_blocks side /\
                   Seq.index (tsel vsel side) b == Seq.index vsel (sbase side + nfw side + b))
  = LD.n_blocks_values ()

#push-options "--z3rlimit 150"
/// One block's padding term.
fn pad_term (side b: SZ.t) (heights: A.array U32.t) (rows: A.array U64.t) (pt wts: A.array e) (beta: e)
            (prow: A.array e) (depth: U32.t) (sel: e)
            (#ph: perm) (#vh: erased (Seq.seq U32.t)) (#pr: perm) (#vr: erased (Seq.seq U64.t))
            (#pp: perm) (#vpt: erased (Seq.seq e)) (#pw: perm) (#vw: erased (Seq.seq e))
            (#vprow: erased (Seq.seq e))
requires A.pts_to heights #ph vh ** A.pts_to rows #pr vr ** A.pts_to pt #pp vpt ** A.pts_to wts #pw vw **
         A.pts_to prow vprow **
         pure (SZ.v side < 3 /\ Seq.length vh == 6 /\ Seq.length vr == 6 /\ Seq.length vpt == 63 /\
               U32.v depth <= 63 /\ Seq.length vw == 16 /\ Seq.length vprow == 92 /\
               (forall (i: nat). i < 6 ==> U32.v (Seq.index vh i) <= 30))
returns r: e
ensures exists* vprow'. A.pts_to heights #ph vh ** A.pts_to rows #pr vr ** A.pts_to pt #pp vpt **
  A.pts_to wts #pw vw ** A.pts_to prow vprow' **
  pure (Seq.length vprow' == 92 /\
        (let o = LD.lu32 (LD.owners (SZ.v side)) (SZ.v b) in
         r == emul (emul sel (ML.padding_weight (take_s (gsl vpt (U32.v depth)) (get_d (L.nats32 vh) o 0))
                                                (get_d (L.nats64 vr) o 0)))
                   (eadd (block_value (SZ.v side) (SZ.v b) (side_w vw (SZ.v side)) (side_b beta (SZ.v side))
                                      (col_of (padding_of o))) one)))
{
  LD.side_le (SZ.v side) (SZ.v b);
  let o = SZ.uint32_to_sizet (D.owner side b);
  A.pts_to_len heights;
  A.pts_to_len rows;
  A.pts_to_len pt;
  let h = A.(heights.(o));
  let rws = A.(rows.(o));
  nats32_get vh (SZ.v o);
  nats64_get vr (SZ.v o);
  let hl = SZ.uint32_to_sizet (min32 h depth);
  take_gsl vpt (U32.v depth) (U32.v h);
  let q = Sub.sub pt 0sz hl;
  let pwv = MI.padding_weight_impl q hl rws;
  Sub.unsub_id pt 0 (SZ.v hl) q;
  let wd = load_padding o prow;
  with vp1. assert (A.pts_to prow vp1);
  colf_padding vp1 (SZ.v wd) (SZ.v o);
  let bv = block_value_impl wts beta side b prow wd;
  emul (emul sel pwv) (eadd bv one)
}
#pop-options

#push-options "--z3rlimit 150"
/// The padding rows' share of side `side`'s total: `pad_val` from block 0.
fn pad_impl (side: SZ.t) (heights: A.array U32.t) (rows: A.array U64.t) (pt wts: A.array e) (beta: e)
            (sel prow: A.array e) (depth: U32.t)
            (#ph: perm) (#vh: erased (Seq.seq U32.t)) (#pr: perm) (#vr: erased (Seq.seq U64.t))
            (#pp: perm) (#vpt: erased (Seq.seq e)) (#pw: perm) (#vw: erased (Seq.seq e))
            (#ps: perm) (#vsel: erased (Seq.seq e)) (#vprow: erased (Seq.seq e))
requires A.pts_to heights #ph vh ** A.pts_to rows #pr vr ** A.pts_to pt #pp vpt ** A.pts_to wts #pw vw **
         A.pts_to sel #ps vsel ** A.pts_to prow vprow **
         pure (SZ.v side < 3 /\ Seq.length vh == 6 /\ Seq.length vr == 6 /\ Seq.length vpt == 63 /\
               U32.v depth <= 63 /\ Seq.length vw == 16 /\ Seq.length vprow == 92 /\ Seq.length vsel == 153 /\
               (forall (i: nat). i < 6 ==> U32.v (Seq.index vh i) <= 30))
returns r: e
ensures exists* vprow'. A.pts_to heights #ph vh ** A.pts_to rows #pr vr ** A.pts_to pt #pp vpt **
  A.pts_to wts #pw vw ** A.pts_to sel #ps vsel ** A.pts_to prow vprow' **
  pure (Seq.length vprow' == 92 /\
        r == pad_val (SZ.v side) (L.nats32 vh) (L.nats64 vr) (tsel vsel (SZ.v side)) (side_w vw (SZ.v side))
                     (side_b beta (SZ.v side)) (gsl vpt (U32.v depth)) 0 zero)
{
  LD.n_blocks_values ();
  let nb = (if side = 2sz then 45sz else 51sz);
  let lo = (if side = 0sz then 3sz else if side = 1sz then 57sz else 108sz);
  A.pts_to_len sel;
  let mut acc = zero;
  let mut b = 0sz;
  while (let vb = !b; SZ.lt vb nb)
  invariant exists* (vb: SZ.t) (vacc: e) (vp1: Seq.seq e).
    R.pts_to b vb ** R.pts_to acc vacc ** A.pts_to prow vp1 **
    A.pts_to heights #ph vh ** A.pts_to rows #pr vr ** A.pts_to pt #pp vpt ** A.pts_to wts #pw vw **
    A.pts_to sel #ps vsel **
    pure (SZ.v vb <= SZ.v nb /\ Seq.length vp1 == 92 /\
          pad_val (SZ.v side) (L.nats32 vh) (L.nats64 vr) (tsel vsel (SZ.v side)) (side_w vw (SZ.v side))
                  (side_b beta (SZ.v side)) (gsl vpt (U32.v depth)) 0 zero ==
          pad_val (SZ.v side) (L.nats32 vh) (L.nats64 vr) (tsel vsel (SZ.v side)) (side_w vw (SZ.v side))
                  (side_b beta (SZ.v side)) (gsl vpt (U32.v depth)) (SZ.v vb) vacc)
  decreases (SZ.v nb - SZ.v (!b))
  {
    let vb = !b;
    tsel_index vsel (SZ.v side) (SZ.v vb);
    let s = A.(sel.(SZ.add lo vb));
    let t = pad_term side vb heights rows pt wts beta prow depth s;
    let vacc = !acc;
    acc := eadd vacc t;
    b := SZ.add vb 1sz;
  };
  with vb. assert (R.pts_to b vb);
  tsel_index vsel (SZ.v side) 0;
  !acc
}
#pop-options

/// {2 A side's total}

/// The framework fingerprints a side's total uses: none on the count side.
let fps_side (vfp: Seq.seq e) (side: nat) : Seq.seq e = if side < 2 then vfp else Seq.empty

#push-options "--z3rlimit 60"
/// `dot` of the framework selectors `sel[base, base + nf)` and `sb + fp[i]`.
fn known_impl (sel fp: A.array e) (base nf: SZ.t) (sb: e)
              (#ps: perm) (#vsel: erased (Seq.seq e)) (#pf: perm) (#vfp: erased (Seq.seq e))
requires A.pts_to sel #ps vsel ** A.pts_to fp #pf vfp **
         pure (SZ.v base + SZ.v nf <= Seq.length vsel /\ SZ.v nf <= Seq.length vfp /\ Seq.length vsel == 153)
returns r: e
ensures A.pts_to sel #ps vsel ** A.pts_to fp #pf vfp **
  pure (SZ.v base + SZ.v nf <= Seq.length vsel /\ SZ.v nf <= Seq.length vfp /\
        r == ML.dot (Seq.slice vsel (SZ.v base) (SZ.v base + SZ.v nf))
                    (Seq.init (SZ.v nf) (shifted_at sb (Seq.slice vfp 0 (SZ.v nf)))))
{
  let fws : erased (Seq.seq e) = hide (Seq.slice vsel (SZ.v base) (SZ.v base + SZ.v nf));
  let xs : erased (Seq.seq e) = hide (Seq.init (SZ.v nf) (shifted_at sb (Seq.slice vfp 0 (SZ.v nf))));
  let mut acc = zero;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi nf)
  invariant exists* (vi: SZ.t) (vacc: e).
    R.pts_to i vi ** R.pts_to acc vacc ** A.pts_to sel #ps vsel ** A.pts_to fp #pf vfp **
    pure (SZ.v vi <= SZ.v nf /\ vacc == ML.dot_n fws xs (SZ.v vi))
  decreases (SZ.v nf - SZ.v (!i))
  {
    let vi = !i;
    let lim = 153sz;
    SZ.fits_lte (SZ.v base + SZ.v vi) (SZ.v lim);
    let s = A.(sel.(SZ.add base vi));
    let f = A.(fp.(vi));
    let vacc = !acc;
    acc := eadd vacc (emul s (eadd sb f));
    i := SZ.add vi 1sz;
  };
  with vi. assert (R.pts_to i vi);
  assert (pure (SZ.v vi == SZ.v nf));
  !acc
}
#pop-options

let total_eq (lay: layout) (hh rr: Seq.seq nat) (side: nat) (vfp: Seq.seq e) (sw: Seq.seq e) (sb: e)
             (point: Seq.seq e) (tv: e) (vsel: Seq.seq e) (known ones pad: e)
  : Lemma (requires side < 3 /\ Seq.length vfp == 3 /\ side_sels_ok vsel lay point side /\
                    known == ML.dot (Seq.slice vsel (sbase side) (sbase side + nfw side))
                                    (Seq.init (nfw side) (shifted_at sb (Seq.slice vfp 0 (nfw side)))) /\
                    ones == sum_e (Seq.slice vsel (sbase side) (sbase side + n_entries side)) /\
                    pad == pad_val side hh rr (tsel vsel side) sw sb point 0 zero)
          (ensures eadd (eadd (eadd tv known) (eadd ones one)) pad ==
                   total_formula lay hh rr side (fps_side vfp side) sw sb point tv)
  = fw_sels_eq vsel lay point side;
    table_sels_eq vsel lay point side;
    assert (Seq.equal (Seq.slice vfp 0 (nfw side)) (fps_side vfp side))

#push-options "--z3rlimit 150"
/// Side `side`'s total: `total_formula`, the fingerprints in `fp` (side 0 or 1).
fn side_total_impl (side: SZ.t) (heights: A.array U32.t) (rows: A.array U64.t) (pt vals wts: A.array e) (beta: e)
                   (sel fp prow: A.array e) (depth: U32.t) (lay: erased layout)
                   (#ph: perm) (#vh: erased (Seq.seq U32.t)) (#pr: perm) (#vr: erased (Seq.seq U64.t))
                   (#pp: perm) (#vpt: erased (Seq.seq e)) (#pv: perm) (#vtv: erased (Seq.seq e))
                   (#pw: perm) (#vw: erased (Seq.seq e)) (#vsel: erased (Seq.seq e)) (#vfp: erased (Seq.seq e))
                   (#vprow: erased (Seq.seq e))
requires A.pts_to heights #ph vh ** A.pts_to rows #pr vr ** A.pts_to pt #pp vpt ** A.pts_to vals #pv vtv **
         A.pts_to wts #pw vw ** A.pts_to sel vsel ** A.pts_to fp vfp ** A.pts_to prow vprow **
         pure (SZ.v side < 3 /\ Seq.length vh == 6 /\ Seq.length vr == 6 /\ Seq.length vpt == 63 /\
               U32.v depth <= 63 /\ Seq.length vtv == 3 /\ Seq.length vw == 16 /\ Seq.length vprow == 92 /\
               Seq.length vsel == 153 /\ Seq.length vfp == 3 /\
               (forall (i: nat). i < 6 ==> U32.v (Seq.index vh i) <= 30) /\
               side_sels_ok vsel lay (gsl vpt (U32.v depth)) (SZ.v side))
returns res: e
ensures exists* vprow'. A.pts_to heights #ph vh ** A.pts_to rows #pr vr ** A.pts_to pt #pp vpt **
  A.pts_to vals #pv vtv ** A.pts_to wts #pw vw ** A.pts_to sel vsel ** A.pts_to fp vfp ** A.pts_to prow vprow' **
  pure (Seq.length vprow' == 92 /\ Seq.length vtv == 3 /\ SZ.v side < 3 /\
        res == total_formula lay (L.nats32 vh) (L.nats64 vr) (SZ.v side) (fps_side vfp (SZ.v side))
                   (side_w vw (SZ.v side)) (side_b beta (SZ.v side)) (gsl vpt (U32.v depth)) (Seq.index vtv (SZ.v side)))
{
  n_entries_values (SZ.v side);
  let sb = (if side = 2sz then zero else beta);
  let nf = (if side = 2sz then 0sz else 3sz);
  let base = (if side = 0sz then 0sz else if side = 1sz then 54sz else 108sz);
  let ne = (if side = 2sz then 45sz else 54sz);
  A.pts_to_len vals;
  A.pts_to_len fp;
  A.pts_to_len sel;
  let tv = A.(vals.(side));
  let known = known_impl sel fp base nf sb;
  let ones = SC.sum_range sel base (SZ.add base ne);
  let pad = pad_impl side heights rows pt wts beta sel prow depth;
  total_eq lay (L.nats32 vh) (L.nats64 vr) (SZ.v side) vfp (side_w vw (SZ.v side)) (side_b beta (SZ.v side))
    (gsl vpt (U32.v depth)) tv vsel known ones pad;
  eadd (eadd (eadd tv known) (eadd ones one)) pad
}
#pop-options

/// {2 The tail}

/// The tail's scratch: a side's sizes and offsets (54 each), the fingerprints (3), a padding row (92).
noeq type tbuf = {
  tsizes: A.array U32.t;
  toffs: A.array U64.t;
  fp: A.array e;
  prow: A.array e;
}

let tscratch (b: tbuf) : slprop =
  exists* (vs: Seq.seq U32.t) (vo: Seq.seq U64.t) (vfp vprow: Seq.seq e).
    A.pts_to b.tsizes vs ** A.pts_to b.toffs vo ** A.pts_to b.fp vfp ** A.pts_to b.prow vprow **
    pure (Seq.length vs == 54 /\ Seq.length vo == 54 /\ Seq.length vfp == 3 /\ Seq.length vprow == 92)

let sels_keep (v v': Seq.seq e) (lay: layout) (point: Seq.seq e) (side: nat) (lo hi: nat)
  : Lemma (requires side_sels_ok v lay point side /\ sels_frame v v' lo hi /\
                    (hi <= sbase side \/ sbase side + n_entries side <= lo))
          (ensures side_sels_ok v' lay point side)
  = ()

/// What the tail needs of the reads.
let reads_match (r: bus_reads_result) (vw vpt vtv vmem: Seq.seq e) (depth: nat) (beta mf bf share: e) : prop =
  r.weights == vw /\ r.beta == beta /\ r.point == gsl vpt depth /\ r.tree_values == vtv /\ r.memory == vmem /\
  r.memory_final == mf /\ r.bytecode_final == bf /\ r.share == share

#push-options "--z3rlimit 100 --using_facts_from '* -LeanVm.Spec.Bus -LeanVm.Spec.Layout -LeanVm.Spec.LayoutData -LeanVm.Layout -LeanVm.Bus.Side'"
/// Every side's selectors: `sels_ok`.
fn all_sels (lm lb depth: U32.t) (heights: A.array U32.t) (pt sel: A.array e) (b: tbuf)
            (bc: erased (Seq.seq k)) (vr: erased (Seq.seq U64.t))
            (#ph: perm) (#vh: erased (Seq.seq U32.t)) (#pp: perm) (#vpt: erased (Seq.seq e))
            (#vsel: erased (Seq.seq e))
requires A.pts_to heights #ph vh ** A.pts_to pt #pp vpt ** A.pts_to sel vsel ** tscratch b **
         pure (sizes_ok lm lb vh /\ Seq.length vpt == 63 /\ U32.v depth <= 63 /\ Seq.length vsel == 153)
ensures exists* vsel'. A.pts_to heights #ph vh ** A.pts_to pt #pp vpt ** A.pts_to sel vsel' ** tscratch b **
  pure (Seq.length vsel' == 153 /\ sels_ok vsel' (lay_of (U32.v lm) (U32.v lb) bc vh vr) (gsl vpt (U32.v depth)))
{
  unfold (tscratch b);
  side_sels 0sz lm lb heights b.tsizes b.toffs pt depth sel bc vr;
  with v0. assert (A.pts_to sel v0);
  side_sels 1sz lm lb heights b.tsizes b.toffs pt depth sel bc vr;
  with v1. assert (A.pts_to sel v1);
  side_sels 2sz lm lb heights b.tsizes b.toffs pt depth sel bc vr;
  with v2. assert (A.pts_to sel v2);
  n_entries_values 0; n_entries_values 1; n_entries_values 2;
  sels_keep v0 v1 (lay_of (U32.v lm) (U32.v lb) bc vh vr) (gsl vpt (U32.v depth)) 0 54 108;
  sels_keep v1 v2 (lay_of (U32.v lm) (U32.v lb) bc vh vr) (gsl vpt (U32.v depth)) 0 108 153;
  sels_keep v1 v2 (lay_of (U32.v lm) (U32.v lb) bc vh vr) (gsl vpt (U32.v depth)) 1 108 153;
  fold (tscratch b);
  ()
}
#pop-options

let sizes_ok_elim (lm lb: U32.t) (vh: Seq.seq U32.t)
  : Lemma (requires sizes_ok lm lb vh)
          (ensures U32.v lm <= 30 /\ U32.v lb <= 30 /\ Seq.length vh == 6 /\
                   (forall (i: nat). i < 6 ==> U32.v (Seq.index vh i) <= 30))
  = ()

let lay_fields (lm lb: nat) (bc: Seq.seq k) (vh: Seq.seq U32.t) (vr: Seq.seq U64.t)
  : Lemma ((lay_of lm lb bc vh vr).log_memory == lm /\ (lay_of lm lb bc vh vr).log_bytecode == lb /\
           lay_of lm lb bc vh vr == layout_of lm lb bc (L.nats32 vh) (L.nats64 vr))
  = ()

#push-options "--z3rlimit 200 --using_facts_from '* -LeanVm.Spec.Layout -LeanVm.Spec.LayoutData -LeanVm.Layout -LeanVm.Bus.Side'"
/// `bus_tail 6 padding_of lay r`: the totals into `tot`, and the forms as `forms_rep` of the selectors in `sel`.
fn bus_tail_impl (lm lb depth: U32.t) (heights: A.array U32.t) (rows: A.array U64.t) (pt vals wts mem: A.array e)
                 (beta mf bf share: e) (sel tot: A.array e) (b: tbuf)
                 (bc: erased (Seq.seq k)) (r: erased bus_reads_result)
                 (#ph: perm) (#vh: erased (Seq.seq U32.t)) (#pr: perm) (#vr: erased (Seq.seq U64.t))
                 (#pp: perm) (#vpt: erased (Seq.seq e)) (#pv: perm) (#vtv: erased (Seq.seq e))
                 (#pw: perm) (#vw: erased (Seq.seq e)) (#pm: perm) (#vmem: erased (Seq.seq e))
                 (#vsel: erased (Seq.seq e)) (#vtot: erased (Seq.seq e))
requires A.pts_to heights #ph vh ** A.pts_to rows #pr vr ** A.pts_to pt #pp vpt ** A.pts_to vals #pv vtv **
         A.pts_to wts #pw vw ** A.pts_to mem #pm vmem ** A.pts_to sel vsel ** A.pts_to tot vtot ** tscratch b **
         pure (sizes_ok lm lb vh /\ Seq.length vr == 6 /\ Seq.length vpt == 63 /\ U32.v depth <= 63 /\
               Seq.length vtv == 3 /\ Seq.length vw == 16 /\ Seq.length vmem == 2 /\ Seq.length vsel == 153 /\
               Seq.length vtot == 3 /\ reads_match r vw vpt vtv vmem (U32.v depth) beta mf bf share)
ensures exists* vsel' vtot'. A.pts_to heights #ph vh ** A.pts_to rows #pr vr ** A.pts_to pt #pp vpt **
  A.pts_to vals #pv vtv ** A.pts_to wts #pw vw ** A.pts_to mem #pm vmem ** A.pts_to sel vsel' **
  A.pts_to tot vtot' ** tscratch b **
  pure (Seq.length vsel' == 153 /\
        vtot' == (bus_tail 6 padding_of (lay_of (U32.v lm) (U32.v lb) bc vh vr) r).totals /\
        forms_rep (bus_tail 6 padding_of (lay_of (U32.v lm) (U32.v lb) bc vh vr) r).forms vw beta vsel')
{
  let point : erased (Seq.seq e) = hide (gsl vpt (U32.v depth));
  all_sels lm lb depth heights pt sel b bc vr;
  with v2. assert (A.pts_to sel v2);
  unfold (tscratch b);
  lay_fields (U32.v lm) (U32.v lb) bc vh vr;
  sizes_ok_elim lm lb vh;
  fingerprints_impl 0sz lm lb depth pt wts mem b.fp mf bf share (lay_of (U32.v lm) (U32.v lb) bc vh vr) r;
  let t0 = side_total_impl 0sz heights rows pt vals wts beta sel b.fp b.prow depth (lay_of (U32.v lm) (U32.v lb) bc vh vr);
  fingerprints_impl 1sz lm lb depth pt wts mem b.fp mf bf share (lay_of (U32.v lm) (U32.v lb) bc vh vr) r;
  let t1 = side_total_impl 1sz heights rows pt vals wts beta sel b.fp b.prow depth (lay_of (U32.v lm) (U32.v lb) bc vh vr);
  let t2 = side_total_impl 2sz heights rows pt vals wts beta sel b.fp b.prow depth (lay_of (U32.v lm) (U32.v lb) bc vh vr);
  tail_totals (U32.v lm) (U32.v lb) bc (L.nats32 vh) (L.nats64 vr) r;
  bus_forms_rep (U32.v lm) (U32.v lb) bc (L.nats32 vh) (L.nats64 vr) r v2;
  A.pts_to_len tot;
  A.(tot.(0sz) <- t0);
  A.(tot.(1sz) <- t1);
  A.(tot.(2sz) <- t2);
  with vt. assert (A.pts_to tot vt);
  assert (pure (Seq.equal vt (three t0 t1 t2)));
  fold (tscratch b);
  ()
}
#pop-options
