module LeanVm.Bus.TailSpec

/// `bus_tail` in the shape `LeanVm.Bus.Tail` computes it: the selectors of every side's entries in one array
/// (`sels_ok`), the forms as `forms_rep` of it, each side's total as `total_formula`, and the fingerprints' small
/// dot products in closed form.

open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.Bus
open LeanVm.Bus.Laws
open LeanVm.Bus.Forms
open LeanVm.Bus.Side

module Seq = FStar.Seq
module ML = LeanVm.Spec.Multilinear
module LY = LeanVm.Spec.Layout
module LD = LeanVm.Spec.LayoutData

// Neither the layouts' sorting nor the generated lists are needed: kept out of the solver's context.
#set-options "--using_facts_from '* -LeanVm.Spec.Layout.sort_order -LeanVm.Spec.Layout.insert -LeanVm.Spec.Layout.stack_offsets -LeanVm.Spec.LayoutData.term_a -LeanVm.Spec.LayoutData.term_b -LeanVm.Spec.LayoutData.term_c'"

/// {2 Selectors}

/// A side's placements, in entry order.
let side_placements (lay: layout) (side: nat) : Seq.seq LY.placement =
  let sizes = layout_sizes (side_fw lay side) (side_blocks lay side) in
  let offsets = fst (LY.stack_offsets sizes) in
  Seq.init (ML.min (Seq.length sizes) (Seq.length offsets)) (placement_at sizes offsets)

let side_layout_parts (lay: layout) (side: nat)
  : Lemma ((side_layout lay side).framework == take_s (side_placements lay side) (Seq.length (side_fw lay side)) /\
           (side_layout lay side).tables == drop_s (side_placements lay side) (Seq.length (side_fw lay side)))
  = side_layout_def lay side

let fw_length (lay: layout) (side: nat) : Lemma (requires side < 3) (ensures Seq.length (side_fw lay side) == nfw side) =
  ()

/// Side `side`'s entries' selectors sit at `sbase side`.
let side_sels_ok (vsel: Seq.seq e) (lay: layout) (point: Seq.seq e) (side: nat) : prop =
  Seq.length vsel == 153 /\ Seq.length (side_placements lay side) == n_entries side /\
  sbase side + n_entries side <= 153 /\
  (forall (i: nat). i < n_entries side ==>
     Seq.index vsel (sbase side + i) == LY.eq_above (Seq.index (side_placements lay side) i) point)

let sels_ok (vsel: Seq.seq e) (lay: layout) (point: Seq.seq e) : prop =
  side_sels_ok vsel lay point 0 /\ side_sels_ok vsel lay point 1 /\ side_sels_ok vsel lay point 2

let table_sels_eq (vsel: Seq.seq e) (lay: layout) (point: Seq.seq e) (side: nat)
  : Lemma (requires side < 3 /\ side_sels_ok vsel lay point side)
          (ensures table_sels lay side point == tsel vsel side)
  = side_layout_parts lay side;
    fw_length lay side;
    LD.n_blocks_values ();
    let pl = side_placements lay side in
    let tb = (side_layout lay side).tables in
    assert (tb == Seq.slice pl (nfw side) (n_entries side));
    let ts = table_sels lay side point in
    let tv = tsel vsel side in
    assert (Seq.length ts == LD.n_blocks side);
    assert (Seq.length tv == LD.n_blocks side);
    let aux (i: nat { i < LD.n_blocks side }) : Lemma (Seq.index ts i == Seq.index tv i) =
      assert (Seq.index ts i == LY.eq_above (Seq.index tb i) point);
      assert (Seq.index tb i == Seq.index pl (nfw side + i));
      assert (Seq.index tv i == Seq.index vsel (sbase side + (nfw side + i)))
    in
    FStar.Classical.forall_intro aux;
    assert (Seq.equal ts tv)

/// The framework entries' selectors.
let fw_sels (lay: layout) (side: nat) (point: Seq.seq e) : Seq.seq e =
  Seq.init (Seq.length (side_layout lay side).framework) (selector_at (side_layout lay side).framework point)

let fw_sels_eq (vsel: Seq.seq e) (lay: layout) (point: Seq.seq e) (side: nat)
  : Lemma (requires side < 3 /\ side_sels_ok vsel lay point side)
          (ensures fw_sels lay side point == Seq.slice vsel (sbase side) (sbase side + nfw side) /\
                   Seq.append (fw_sels lay side point) (table_sels lay side point) ==
                   Seq.slice vsel (sbase side) (sbase side + n_entries side))
  = side_layout_parts lay side;
    fw_length lay side;
    LD.n_blocks_values ();
    let pl = side_placements lay side in
    let fw = (side_layout lay side).framework in
    assert (fw == Seq.slice pl 0 (nfw side));
    let fs = fw_sels lay side point in
    let aux (i: nat { i < nfw side }) : Lemma (Seq.index fs i == Seq.index vsel (sbase side + i)) =
      assert (Seq.index fs i == LY.eq_above (Seq.index fw i) point);
      assert (Seq.index fw i == Seq.index pl i)
    in
    FStar.Classical.forall_intro aux;
    assert (Seq.equal (fw_sels lay side point) (Seq.slice vsel (sbase side) (sbase side + nfw side)));
    table_sels_eq vsel lay point side;
    assert (Seq.equal (Seq.append (fw_sels lay side point) (table_sels lay side point))
                      (Seq.slice vsel (sbase side) (sbase side + n_entries side)))

/// An entry wider than the point: no coordinates above it.
let eq_above_wide (p: LY.placement) (point: Seq.seq e)
  : Lemma (requires p.LY.variable_count > Seq.length point) (ensures LY.eq_above p point == one)
  = ()

/// {2 Forms}

let side_weights (r: bus_reads_result) (side: nat) : Seq.seq e = if side = 2 then Seq.create 1 one else r.weights
let side_beta (r: bus_reads_result) (side: nat) : e = if side = 2 then zero else r.beta

#push-options "--z3rlimit 40"
let bus_forms_at (lm lb: nat) (bc: Seq.seq k) (hh rr: Seq.seq nat) (r: bus_reads_result) (vsel: Seq.seq e)
                 (t s: nat) (col: nat -> e)
  : Lemma (requires sels_ok vsel (layout_of lm lb bc hh rr) r.point /\ t < 6 /\ s < 3)
          (ensures (let bf = (bus_tail 6 padding_of (layout_of lm lb bc hh rr) r).forms in
                    Seq.length bf == 6 /\ Seq.length (Seq.index bf t) == 3 /\
                    form_evaluate (Seq.index (Seq.index bf t) s) col ==
                    fv s t (side_w r.weights s) (side_b r.beta s) (tsel vsel s) col 0 zero))
  = let lay = layout_of lm lb bc hh rr in
    let point = r.point in
    tail_forms lay r;
    table_sels_eq vsel lay point 0;
    table_sels_eq vsel lay point 1;
    table_sels_eq vsel lay point 2;
    let f0 = Seq.create 6 (Seq.create 3 form_zero) in
    forms0_entry t s;
    let f1 = forms_after lay r 0 in
    let f2 = forms_after lay r 1 in
    let f3 = forms_after lay r 2 in
    assert (f1 == fst (accumulate_blocks padding_of 0 (blocks hh rr 0) (table_sels lay 0 point) r.weights r.beta
                         point 0 f0 zero));
    acc_eval hh rr 0 (table_sels lay 0 point) r.weights r.beta point 0 f0 zero t s col;
    assert (f2 == fst (accumulate_blocks padding_of 1 (blocks hh rr 1) (table_sels lay 1 point) r.weights r.beta
                         point 0 f1 zero));
    acc_eval hh rr 1 (table_sels lay 1 point) r.weights r.beta point 0 f1 zero t s col;
    assert (f3 == fst (accumulate_blocks padding_of 2 (blocks hh rr 2) (table_sels lay 2 point) (Seq.create 1 one)
                         zero point 0 f2 zero));
    acc_eval hh rr 2 (table_sels lay 2 point) (Seq.create 1 one) zero point 0 f2 zero t s col;
    form_zero_eval col
#pop-options

let bus_forms_rep (lm lb: nat) (bc: Seq.seq k) (hh rr: Seq.seq nat) (r: bus_reads_result) (vsel: Seq.seq e)
  : Lemma (requires sels_ok vsel (layout_of lm lb bc hh rr) r.point)
          (ensures forms_rep (bus_tail 6 padding_of (layout_of lm lb bc hh rr) r).forms r.weights r.beta vsel)
  = let bf = (bus_tail 6 padding_of (layout_of lm lb bc hh rr) r).forms in
    let aux (t s: nat) (col: nat -> e)
      : Lemma (t < 6 /\ s < 3 ==>
               Seq.length bf == 6 /\ Seq.length (Seq.index bf t) == 3 /\
               form_evaluate (Seq.index (Seq.index bf t) s) col ==
               fv s t (side_w r.weights s) (side_b r.beta s) (tsel vsel s) col 0 zero)
      = if t < 6 && s < 3 then bus_forms_at lm lb bc hh rr r vsel t s col
    in
    FStar.Classical.forall_intro_3 aux;
    bus_forms_at lm lb bc hh rr r vsel 0 0 (fun _ -> zero);
    let len_aux (t: nat) : Lemma (t < 6 ==> Seq.length (Seq.index bf t) == 3) =
      if t < 6 then bus_forms_at lm lb bc hh rr r vsel t 0 (fun _ -> zero)
    in
    FStar.Classical.forall_intro len_aux

/// {2 Totals}

/// A side's total as `accumulateSide` computes it, the padding rows folded by `pad_val`.
let total_formula (lay: layout) (hh rr: Seq.seq nat) (side: nat) (fps sw: Seq.seq e) (sb: e) (point: Seq.seq e)
                  (tv: e) : e =
  let tss = table_sels lay side point in
  let fws = fw_sels lay side point in
  eadd (eadd (eadd tv (ML.dot fws (Seq.init (Seq.length fps) (shifted_at sb fps)))) (eadd (sum_e (Seq.append fws tss)) one))
       (pad_val side hh rr tss sw sb point 0 zero)

let side_total (lay: layout) (hh rr: Seq.seq nat) (forms: Seq.seq (Seq.seq form)) (side: nat) (fps sw: Seq.seq e)
               (sb: e) (point: Seq.seq e) (tv: e)
  : Lemma (requires side < 3 /\ side_blocks lay side == blocks hh rr side)
          (ensures snd (accumulate_side padding_of forms side (side_blocks lay side) (side_layout lay side) fps sw sb point tv) ==
                   total_formula lay hh rr side fps sw sb point tv)
  = pad_eval hh rr side (table_sels lay side point) sw sb point 0 forms zero

let tail_totals (lm lb: nat) (bc: Seq.seq k) (hh rr: Seq.seq nat) (r: bus_reads_result)
  : Lemma (let lay = layout_of lm lb bc hh rr in
           let fp = fp_of lay r in
           (bus_tail 6 padding_of lay r).totals ==
           three (total_formula lay hh rr 0 (fp (gpow 0) one one) r.weights r.beta r.point (get_d r.tree_values 0 zero))
                 (total_formula lay hh rr 1 (fp (gpow (pow2 lb - 1)) r.memory_final r.bytecode_final) r.weights
                    r.beta r.point (get_d r.tree_values 1 zero))
                 (total_formula lay hh rr 2 Seq.empty (Seq.create 1 one) zero r.point (get_d r.tree_values 2 zero)))
  = let lay = layout_of lm lb bc hh rr in
    let fp = fp_of lay r in
    let f0 = Seq.create 6 (Seq.create 3 form_zero) in
    side_total lay hh rr f0 0 (fp (gpow 0) one one) r.weights r.beta r.point (get_d r.tree_values 0 zero);
    side_total lay hh rr (forms_after lay r 0) 1 (fp (gpow (pow2 lb - 1)) r.memory_final r.bytecode_final) r.weights
      r.beta r.point (get_d r.tree_values 1 zero);
    side_total lay hh rr (forms_after lay r 1) 2 Seq.empty (Seq.create 1 one) zero r.point (get_d r.tree_values 2 zero)

/// {2 Fingerprints}

let dot3 (w: Seq.seq e { Seq.length w == 16 }) (a b c: e) : e =
  eadd (eadd (eadd zero (emul (Seq.index w 0) a)) (emul (Seq.index w 1) b)) (emul (Seq.index w 2) c)

let dot5 (w: Seq.seq e { Seq.length w == 16 }) (a b c d f: e) : e =
  eadd (eadd (eadd (eadd (eadd zero (emul (Seq.index w 0) a)) (emul (Seq.index w 1) b)) (emul (Seq.index w 2) c))
             (emul (Seq.index w 3) d)) (emul (Seq.index w 4) f)

#push-options "--fuel 6 --ifuel 1 --z3rlimit 40"
let dot3_eq (w: Seq.seq e { Seq.length w == 16 }) (a b c: e)
  : Lemma (ML.dot (take_s w 3) (three a b c) == dot3 w a b c)
  = let l = take_s w 3 in
    let r = three a b c in
    assert (Seq.index l 0 == Seq.index w 0 /\ Seq.index l 1 == Seq.index w 1 /\ Seq.index l 2 == Seq.index w 2);
    assert (Seq.index r 0 == a /\ Seq.index r 1 == b /\ Seq.index r 2 == c);
    assert (ML.dot l r == ML.dot_n l r 3)

let dot5_eq (w: Seq.seq e { Seq.length w == 16 }) (a b c: e) (mem: Seq.seq e { Seq.length mem == 2 })
  : Lemma (ML.dot (take_s w 5) (Seq.append (three a b c) mem) ==
           dot5 w a b c (Seq.index mem 0) (Seq.index mem 1))
  = let l = take_s w 5 in
    let x = Seq.append (three a b c) mem in
    assert (Seq.index l 0 == Seq.index w 0 /\ Seq.index l 1 == Seq.index w 1 /\ Seq.index l 2 == Seq.index w 2 /\
            Seq.index l 3 == Seq.index w 3 /\ Seq.index l 4 == Seq.index w 4);
    assert (Seq.index x 0 == a /\ Seq.index x 1 == b /\ Seq.index x 2 == c /\ Seq.index x 3 == Seq.index mem 0 /\
            Seq.index x 4 == Seq.index mem 1);
    assert (ML.dot l x == ML.dot_n l x 5)
#pop-options

/// The three fingerprints of a side, in closed form.
let fingerprints_eq (w: Seq.seq e { Seq.length w == 16 }) (memory memory_low bytecode_low: Seq.seq e) (share pc mc bcnt: e)
  : Lemma (requires Seq.length memory == 2)
          (ensures fingerprints w memory memory_low bytecode_low share pc mc bcnt ==
                   three (dot3 w sep_state pc (gpow 0))
                         (dot5 w sep_mem (index_mle memory_low) mc (Seq.index memory 0) (Seq.index memory 1))
                         (eadd (dot3 w sep_bytecode (index_mle bytecode_low) bcnt) share))
  = dot3_eq w sep_state pc (gpow 0);
    dot5_eq w sep_mem (index_mle memory_low) mc memory;
    dot3_eq w sep_bytecode (index_mle bytecode_low) bcnt
