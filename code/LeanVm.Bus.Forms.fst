module LeanVm.Bus.Forms

/// The leaf decomposition's forms and padding rows as folds over the generated data, the shape the code computes
/// them in: a table's form on a side is never built, only evaluated, and its value is the fold `fv` of its blocks'
/// selectors times their forms' values (`form_add_scaled_eval`). `forms_rep` is what the bus hands the table
/// sumcheck in place of the forms.

open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.Bus
open LeanVm.Bus.Laws

module Seq = FStar.Seq
module ML = LeanVm.Spec.Multilinear
module LY = LeanVm.Spec.Layout
module LD = LeanVm.Spec.LayoutData

/// {2 Sides}

/// A side's framework entries, where its selectors start in the 153-entry selector array, and its entries.
let nfw (side: nat) : nat = if side = 2 then 0 else 3
let sbase (side: nat) : nat = if side = 0 then 0 else if side = 1 then 54 else 108
let n_entries (side: nat) : nat = nfw side + LD.n_blocks side

/// A side's slot weights and `beta`.
let side_w (vw: Seq.seq e) (side: nat) : Seq.seq e = if side = 2 then Seq.create 1 one else vw
let side_b (beta: e) (side: nat) : e = if side = 2 then zero else beta

/// The selectors of a side's table blocks, from the selector array.
let tsel (vsel: Seq.seq e) (side: nat) : Seq.seq e =
  let lo = sbase side + nfw side in
  let hi = lo + LD.n_blocks side in
  if hi <= Seq.length vsel then Seq.slice vsel lo hi else Seq.empty

/// {2 Blocks}

/// Block `b`'s form at `col`.
let block_value (side b: nat) (sw: Seq.seq e) (sb: e) (col: nat -> e) : e =
  block_eval_n (coords side b) sw sb col (LD.lu32 (LD.counts side) b)

let block_at_form (hh rr: Seq.seq nat) (side b: nat) (sw: Seq.seq e) (sb: e) (col: nat -> e)
  : Lemma (form_evaluate (block_form (block_at hh rr side b) sw sb) col == block_value side b sw sb col)
  = block_form_eval (coords side b) sw sb col (LD.lu32 (LD.counts side) b)

/// Coordinate `j` of block `b` is form `first + j`.
let coord_index (side b j: nat)
  : Lemma (requires j < LD.lu32 (LD.counts side) b)
          (ensures Seq.index (coords side b) j == form_of (LD.lu32 (LD.firsts side) b + j))
  = ()

/// A table's form on a side, evaluated: the blocks it owns from `i` on, each its selector times its form.
let rec fv (side t: nat) (sw: Seq.seq e) (sb: e) (sels: Seq.seq e) (col: nat -> e) (i: nat) (v: e)
  : Tot e (decreases (LD.n_blocks side - i)) =
  if i < LD.n_blocks side && i < Seq.length sels then
    fv side t sw sb sels col (i + 1)
      (if LD.lu32 (LD.owners side) i = t then eadd v (emul (Seq.index sels i) (block_value side i sw sb col)) else v)
  else v

/// The padding rows' share of a side's total, from block `i` on.
let rec pad_val (side: nat) (hh rr: Seq.seq nat) (sels: Seq.seq e) (sw: Seq.seq e) (sb: e) (point: Seq.seq e)
                (i: nat) (pr: e)
  : Tot e (decreases (LD.n_blocks side - i)) =
  if i < LD.n_blocks side && i < Seq.length sels then
    let o = LD.lu32 (LD.owners side) i in
    pad_val side hh rr sels sw sb point (i + 1)
      (eadd pr (emul (emul (Seq.index sels i) (ML.padding_weight (take_s point (get_d hh o 0)) (get_d rr o 0)))
                     (eadd (block_value side i sw sb (col_of (padding_of o))) one)))
  else pr

let blocks_length (hh rr: Seq.seq nat) (side: nat) : Lemma (Seq.length (blocks hh rr side) == LD.n_blocks side) = ()

/// The fold of `accumulateSide`, one table's entry at a time.
let rec acc_eval (hh rr: Seq.seq nat) (side: nat) (sels sw: Seq.seq e) (sb: e) (point: Seq.seq e) (i: nat)
                 (forms: Seq.seq (Seq.seq form)) (pr: e) (t s: nat) (col: nat -> e)
  : Lemma (requires t < Seq.length forms /\ s < Seq.length (Seq.index forms t))
          (ensures (let forms' = fst (accumulate_blocks padding_of side (blocks hh rr side) sels sw sb point i forms pr) in
                    Seq.length forms' == Seq.length forms /\
                    Seq.length (Seq.index forms' t) == Seq.length (Seq.index forms t) /\
                    (s <> side ==> Seq.index (Seq.index forms' t) s == Seq.index (Seq.index forms t) s) /\
                    (s == side ==>
                       form_evaluate (Seq.index (Seq.index forms' t) s) col ==
                       fv side t sw sb sels col i (form_evaluate (Seq.index (Seq.index forms t) s) col))))
          (decreases (LD.n_blocks side - i))
  = blocks_length hh rr side;
    if i < LD.n_blocks side && i < Seq.length sels then begin
      let selector = Seq.index sels i in
      let block = Seq.index (blocks hh rr side) i in
      let fm = block_form block sw sb in
      let forms1 = modify_s forms block.owner (add_to_row side fm selector) in
      let pr1 = eadd pr (emul (emul selector (ML.padding_weight (take_s point block.log_rows) block.rows))
                              (eadd (form_evaluate fm (col_of (padding_of block.owner))) one)) in
      assert (fst (accumulate_blocks padding_of side (blocks hh rr side) sels sw sb point i forms pr) ==
              fst (accumulate_blocks padding_of side (blocks hh rr side) sels sw sb point (i + 1) forms1 pr1));
      let row = Seq.index forms t in
      let row1 = Seq.index forms1 t in
      if block.owner = t then begin
        assert (row1 == modify_s row side (add_form fm selector));
        if s = side then begin
          form_add_scaled_eval (Seq.index row s) fm selector col;
          block_at_form hh rr side i sw sb col
        end
      end else assert (row1 == row);
      acc_eval hh rr side sels sw sb point (i + 1) forms1 pr1 t s col
    end

/// The padding rows, folded.
let rec pad_eval (hh rr: Seq.seq nat) (side: nat) (sels sw: Seq.seq e) (sb: e) (point: Seq.seq e) (i: nat)
                 (forms: Seq.seq (Seq.seq form)) (pr: e)
  : Lemma (ensures snd (accumulate_blocks padding_of side (blocks hh rr side) sels sw sb point i forms pr) ==
                   pad_val side hh rr sels sw sb point i pr)
          (decreases (LD.n_blocks side - i))
  = blocks_length hh rr side;
    if i < LD.n_blocks side && i < Seq.length sels then begin
      let selector = Seq.index sels i in
      let block = Seq.index (blocks hh rr side) i in
      let fm = block_form block sw sb in
      let forms1 = modify_s forms block.owner (add_to_row side fm selector) in
      let pr1 = eadd pr (emul (emul selector (ML.padding_weight (take_s point block.log_rows) block.rows))
                              (eadd (form_evaluate fm (col_of (padding_of block.owner))) one)) in
      block_at_form hh rr side i sw sb (col_of (padding_of block.owner));
      pad_eval hh rr side sels sw sb point (i + 1) forms1 pr1
    end

/// {2 The bus's forms}

/// A side's layout.
let side_layout (lay: layout) (side: nat) : bus_layout =
  if side = 0 then push_layout lay else if side = 1 then pull_layout lay else count_layout lay

/// The selectors of a side's table blocks, as `accumulateSide` takes them.
let table_sels (lay: layout) (side: nat) (point: Seq.seq e) : Seq.seq e =
  Seq.init (Seq.length (side_layout lay side).tables) (selector_at (side_layout lay side).tables point)

/// The forms the bus leaves: each table's on each side is `fv` of the code's arrays.
let forms_rep (bf: Seq.seq (Seq.seq form)) (vw: Seq.seq e) (beta: e) (vsel: Seq.seq e) : prop =
  Seq.length bf == 6 /\ Seq.length vsel == 153 /\
  (forall (t: nat). t < 6 ==> Seq.length (Seq.index bf t) == 3) /\
  (forall (t s: nat) (col: nat -> e). t < 6 /\ s < 3 ==>
     form_evaluate (Seq.index (Seq.index bf t) s) col == fv s t (side_w vw s) (side_b beta s) (tsel vsel s) col 0 zero)

let forms0_entry (t s: nat)
  : Lemma (requires t < 6 /\ s < 3)
          (ensures Seq.length (Seq.create 6 (Seq.create 3 form_zero)) == 6 /\
                   Seq.length (Seq.index (Seq.create 6 (Seq.create 3 form_zero)) t) == 3 /\
                   Seq.index (Seq.index (Seq.create 6 (Seq.create 3 form_zero)) t) s == form_zero)
  = ()

/// The pieces of `bus_tail`, named.
let fp_of (lay: layout) (r: bus_reads_result) : e -> e -> e -> Seq.seq e =
  fingerprints r.weights r.memory (take_s r.point lay.log_memory) (take_s r.point lay.log_bytecode) r.share

let forms_after (lay: layout) (r: bus_reads_result) (side: nat) : Seq.seq (Seq.seq form) =
  let forms0 = Seq.create 6 (Seq.create 3 form_zero) in
  let fp = fp_of lay r in
  let pc_final = gpow (pow2 lay.log_bytecode - 1) in
  let forms1 = fst (accumulate_side padding_of forms0 0 lay.push (push_layout lay) (fp (gpow 0) one one)
                     r.weights r.beta r.point (get_d r.tree_values 0 zero)) in
  if side = 0 then forms1
  else
    let forms2 = fst (accumulate_side padding_of forms1 1 lay.pull (pull_layout lay)
                       (fp pc_final r.memory_final r.bytecode_final) r.weights r.beta r.point
                       (get_d r.tree_values 1 zero)) in
    if side = 1 then forms2
    else fst (accumulate_side padding_of forms2 2 lay.count (count_layout lay) Seq.empty
                (Seq.create 1 one) zero r.point (get_d r.tree_values 2 zero))

let tail_forms (lay: layout) (r: bus_reads_result) : Lemma ((bus_tail 6 padding_of lay r).forms == forms_after lay r 2) =
  ()
