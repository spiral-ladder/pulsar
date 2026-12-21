module LeanVm.Spec.Bus

/// The bus phase and the table sumcheck, transcribed from the Lean statement
/// (`formal/Statement/LeanVmVerifier.lean`, "The bus phase" and "The table sumcheck"; `crates/verifier/src/bus.rs`).
///
/// The Lean's lists are `Seq.seq` here, and a left fold is a recursion on the prefix or one that carries the fold's
/// accumulator. Continuations are named functions rather than lambdas, so that the unfolding lemmas an implementation
/// needs can name the same terms (NOTES.md, "The solver could not unfold a spec program's lambdas").
///
/// `verifyBusBalance` is written as its reads (`bus_reads`) followed by the bytecode check and the pure leaf
/// decomposition (`bus_tail`): the Lean's `do` block re-associated, the same steps in the same order, so `run` gives
/// the same result (`run_bind`).
///
/// The bus phase and the table sumcheck are stated for any table set; the section "The table set" at the end
/// instantiates them with the generated one (`LeanVm.Spec.LayoutData`).

open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck

module Seq = FStar.Seq
module ML = LeanVm.Spec.Multilinear
module LY = LeanVm.Spec.Layout
module RS = LeanVm.Spec.RingSwitch
module U32 = FStar.UInt32

/// {2 Helpers}

/// `busBits` (`BUS_BITS`, `layout.rs`): bus tuples hold `2^busBits` field elements.
let bus_bits : nat = 4

/// `List.getD`: the entry at `i`, `d` past the end.
let get_d (#a: Type) (xs: Seq.seq a) (i: nat) (d: a) : a = if i < Seq.length xs then Seq.index xs i else d

/// `(xs.getD · 0)`: a column function reading a row.
let col_of (xs: Seq.seq e) (c: nat) : e = get_d xs c zero

/// `List.drop`.
let drop_s (#a: Type) (xs: Seq.seq a) (n: nat) : Seq.seq a =
  if n >= Seq.length xs then Seq.empty else Seq.slice xs n (Seq.length xs)

/// `List.take`.
let take_s (#a: Type) (xs: Seq.seq a) (n: nat) : Seq.seq a = if n >= Seq.length xs then xs else Seq.slice xs 0 n

/// `List.reverse`.
let reverse_s (#a: Type) (xs: Seq.seq a) : Seq.seq a =
  Seq.init (Seq.length xs) (fun i -> Seq.index xs (Seq.length xs - 1 - i))

/// `List.modify`.
let modify_s (#a: Type) (xs: Seq.seq a) (i: nat) (f: a -> a) : Seq.seq a =
  if i < Seq.length xs then Seq.upd xs i (f (Seq.index xs i)) else xs

/// The list literal `[a, b, c]`.
let three (#a: Type) (x y z: a) : Seq.seq a = Seq.upd (Seq.upd (Seq.create 3 x) 1 y) 2 z

/// `gen` (`E::new(2, 0)`), shared with ring switching.
let gen : e = RS.gen

/// `gpow index`: `gen ^ index`.
let rec gpow (index: nat) : Tot e (decreases index) = if index = 0 then one else emul (gpow (index - 1)) gen

/// {2 The bus phase: the GKR walk}

/// `nTrees` (`N_TREES`, `bus.rs`): push, pull and count.
let n_trees : nat = 3

/// `busGrindingBits` (`bus_grinding_bits`, `bus.rs`): the grind before the fingerprint, `mu` the push depth.
let bus_grinding_bits (mu: nat) : nat = grinding_bits (pow2 mu)

/// `GkrState`: the push, pull and count trees' values at `point`.
noeq type gkr_state = {
  values: Seq.seq e;
  point: Seq.seq e;
}

let some_at (point: Seq.seq e) (i: nat { i < Seq.length point }) : option e = Some (Seq.index point i)

/// `point.map some`: every sumcheck round in equality mode.
let as_equalities (point: Seq.seq e) : Seq.seq (option e) = Seq.init (Seq.length point) (some_at point)

/// `children.map prodE`.
let products (c0 c1 c2: Seq.seq e) : Seq.seq e = three (ML.prod_e c0) (ML.prod_e c1) (ML.prod_e c2)

/// `children.map (multilinearEval · y)`.
let child_values (c0 c1 c2 y: Seq.seq e) : Seq.seq e =
  three (ML.multilinear_eval c0 y) (ML.multilinear_eval c1 y) (ML.multilinear_eval c2 y)

/// `gkrStep` (`bus.rs`, the body of `verify_gkr_grand_products`' layer loop): a grind and the combiner, the
/// sumcheck, the three trees' children, the product check, a grind for degree `step` in `y` (doubled on the
/// `last` layer), then `y`. One named function per step of the Lean's `do` block.
let gkr_close (x c0 c1 c2: Seq.seq e) (y: Seq.seq e) : prog gkr_state =
  Ret ({ values = child_values c0 c1 c2 y; point = Seq.append y x })

let gkr_after_grind_y (step: nat) (x c0 c1 c2: Seq.seq e) (_: unit) : prog gkr_state =
  bind (RS.sample_challenges step) (gkr_close x c0 c1 c2)

let gkr_after_check (step: nat) (last: bool) (x c0 c1 c2: Seq.seq e) (_: unit) : prog gkr_state =
  bind (grind_pow (grinding_bits (if last then 2 * step else step))) (gkr_after_grind_y step x c0 c1 c2)

let gkr_after_child2 (step: nat) (last: bool) (combiner: e) (xc: Seq.seq e & e) (c0 c1 c2: Seq.seq e)
  : prog gkr_state =
  bind (require (snd xc = poly_eval (products c0 c1 c2) combiner)) (gkr_after_check step last (fst xc) c0 c1 c2)

let gkr_after_child1 (step: nat) (last: bool) (combiner: e) (xc: Seq.seq e & e) (c0 c1: Seq.seq e)
  : prog gkr_state =
  bind (read_scalars (pow2 step)) (gkr_after_child2 step last combiner xc c0 c1)

let gkr_after_child0 (step: nat) (last: bool) (combiner: e) (xc: Seq.seq e & e) (c0: Seq.seq e) : prog gkr_state =
  bind (read_scalars (pow2 step)) (gkr_after_child1 step last combiner xc c0)

let gkr_after_sumcheck (step: nat) (last: bool) (combiner: e) (xc: Seq.seq e & e) : prog gkr_state =
  bind (read_scalars (pow2 step)) (gkr_after_child0 step last combiner xc)

let gkr_after_combiner (step: nat) (last: bool) (state: gkr_state) (combiner: e) : prog gkr_state =
  bind (sumcheck (poly_eval state.values combiner) (pow2 step + 1) (as_equalities state.point))
    (gkr_after_sumcheck step last combiner)

let gkr_after_grind (step: nat) (last: bool) (state: gkr_state) (_: unit) : prog gkr_state =
  bind sample_challenge (gkr_after_combiner step last state)

let gkr_step (step: nat) (last: bool) (state: gkr_state) : prog gkr_state =
  bind (grind_pow (grinding_bits (n_trees - 1))) (gkr_after_grind step last state)

/// `gkrLayers` (the `while layer > 0` loop, `bus.rs`): one level when the remaining depth is odd, two otherwise;
/// the step that ends the walk is the last. `n + 2` with `n % 2 = 1` is an odd `n + 2 >= 3`.
let rec gkr_layers (n: nat) (s: gkr_state) : Tot (prog gkr_state) (decreases %[n; 0]) =
  if n = 0 then Ret s
  else if n = 1 then bind (gkr_step 1 true s) (gkr_next 0)
  else if (n - 2) % 2 = 1 then bind (gkr_step 1 false s) (gkr_next (n - 1))
  else bind (gkr_step 2 (n = 2) s) (gkr_next (n - 2))

/// The walk's continuation: `gkrLayers m`, named so that unfolding one layer stops here.
and gkr_next (m: nat) (s: gkr_state) : Tot (prog gkr_state) (decreases %[m; 1]) = gkr_layers m s

let gkr_init (shared count: e) : gkr_state = { values = three shared shared count; point = Seq.empty }

let gkr_result (count: e) (s: gkr_state) : prog (e & Seq.seq e & Seq.seq e) = Ret (count, s.point, s.values)

let gkr_after_count (depth: nat) (shared count: e) : prog (e & Seq.seq e & Seq.seq e) =
  bind (gkr_layers depth (gkr_init shared count)) (gkr_result count)

let gkr_after_shared (depth: nat) (shared: e) : prog (e & Seq.seq e & Seq.seq e) =
  bind read_scalar (gkr_after_count depth shared)

/// `verifyGkrGrandProducts` (`verify_gkr_grand_products`, `bus.rs`): the count root, the GKR point, and the three
/// trees' values there.
let verify_gkr_grand_products (depth: nat) : prog (e & Seq.seq e & Seq.seq e) =
  bind read_scalar (gkr_after_shared depth)

/// {2 The bytecode's share}

let share_result (bytecode_low: Seq.seq e) (share: e) (sc: Seq.seq e & e) (value: e) (_: unit)
  : prog (e & Seq.seq e & e) =
  Ret (share, Seq.append bytecode_low (fst sc), value)

let share_after_value (weights bytecode_low: Seq.seq e) (share: e) (sc: Seq.seq e & e) (value: e)
  : prog (e & Seq.seq e & e) =
  bind (require (snd sc = emul (ML.dot (ML.eq_kernel (fst sc)) weights) value))
    (share_result bytecode_low share sc value)

let share_after_sumcheck (weights bytecode_low: Seq.seq e) (share: e) (sc: Seq.seq e & e)
  : prog (e & Seq.seq e & e) =
  bind read_scalar (share_after_value weights bytecode_low share sc)

let share_after_share (weights bytecode_low: Seq.seq e) (share: e) : prog (e & Seq.seq e & e) =
  bind (sumcheck share 3 (Seq.create bus_bits None)) (share_after_sumcheck weights bytecode_low share)

/// `bytecodeShare` (`bus.rs`, the bytecode sumcheck of `verify_bus_balance`): the share, a plain sumcheck over the
/// slot, the value of the stacked bytecode, and the sumcheck's end checked; the share, the point
/// `(bytecode_low, slot point)` and the value.
let bytecode_share (weights bytecode_low: Seq.seq e) : prog (e & Seq.seq e & e) =
  bind read_scalar (share_after_share weights bytecode_low)

/// {2 Forms}

/// `Form`: monomials (sorted column indices) with their coefficients, in insertion order.
noeq type form = { terms: Seq.seq (list nat & e) }

/// `addTerm`: add `c` into the coefficient of `m`, appending the monomial if it is new.
let rec add_term (ts: Seq.seq (list nat & e)) (m: list nat) (c: e)
  : Tot (Seq.seq (list nat & e)) (decreases Seq.length ts) =
  if Seq.length ts = 0 then Seq.create 1 (m, eadd zero c)
  else
    let (m', c') = Seq.head ts in
    if m' = m then Seq.cons (m', eadd c' c) (Seq.tail ts)
    else Seq.cons (m', c') (add_term (Seq.tail ts) m c)

/// The `foldl` of `Form.addScaled` over the first `k` terms of `other`.
let rec add_scaled_n (acc other: Seq.seq (list nat & e)) (weight: e) (k: nat { k <= Seq.length other })
  : Tot (Seq.seq (list nat & e)) (decreases k) =
  if k = 0 then acc
  else
    let (m, c) = Seq.index other (k - 1) in
    add_term (add_scaled_n acc other weight (k - 1)) m (emul weight c)

/// `Form.addScaled`: add `weight · other`.
let form_add_scaled (f other: form) (weight: e) : form =
  { terms = add_scaled_n f.terms other.terms weight (Seq.length other.terms) }

/// `Form.const`.
let form_const (value: e) : form = { terms = Seq.create 1 ([], value) }

/// `{}`: the zero form.
let form_zero : form = { terms = Seq.empty }

/// `t.1.foldl (fun acc i ↦ acc * column i) t.2`.
let rec mono_fold (column: nat -> e) (acc: e) (m: list nat) : Tot e (decreases m) =
  match m with
  | [] -> acc
  | i :: rest -> mono_fold column (emul acc (column i)) rest

let term_value_at (f: form) (column: nat -> e) (i: nat { i < Seq.length f.terms }) : e =
  let (m, c) = Seq.index f.terms i in mono_fold column c m

/// `Form.evaluate`: `Σ c · Π column(i)` over the terms.
let form_evaluate (f: form) (column: nat -> e) : e =
  sum_e (Seq.init (Seq.length f.terms) (term_value_at f column))

/// {2 The table sumcheck}

/// `Table`, cut to what the table sumcheck reads: the column count (`columns.length`) and the constraints.
noeq type table = {
  width: nat;
  constraints: Seq.seq e -> Seq.seq e;
}

/// `Table.nConstraints`: the number of constraints, read off the zero row.
let n_constraints (t: table) : nat = Seq.length (t.constraints (Seq.create t.width zero))

let weight_factor (heights: Seq.seq nat) (weights: Seq.seq e) (coord: nat) (equality challenge: e)
                  (i: nat { i < ML.min (Seq.length weights) (Seq.length heights) }) : e =
  emul (Seq.index weights i) (if coord < Seq.index heights i then equality else challenge)

/// One coordinate of `tableWeights`: `zipWith` of the weights and heights, a table taller than `coord` scaled by
/// `equality`, the others by `challenge`.
let table_weights_step (heights: Seq.seq nat) (weights: Seq.seq e) (coord: nat) (equality challenge: e)
  : Seq.seq e =
  Seq.init (ML.min (Seq.length weights) (Seq.length heights)) (weight_factor heights weights coord equality challenge)

/// The `foldl` of `tableWeights` from coordinate `coord` on.
let rec table_weights_from (heights: Seq.seq nat) (equality_point point: Seq.seq e) (coord: nat)
                           (weights: Seq.seq e)
  : Tot (Seq.seq e) (decreases (Seq.length point - coord))
  = if coord >= Seq.length point then weights
    else
      let challenge = Seq.index point coord in
      let equality = eadd (eadd one (get_d equality_point coord zero)) challenge in
      table_weights_from heights equality_point point (coord + 1)
        (table_weights_step heights weights coord equality challenge)

/// `tableWeights` (`bus.rs`, in `table_sumcheck`): coordinate `v` contributes `1 + equality_point[v] + r_v` to a
/// table taller than `v`, and `r_v` to the others.
let table_weights (heights: Seq.seq nat) (equality_point point: Seq.seq e) : Seq.seq e =
  table_weights_from heights equality_point point 0 (Seq.create (Seq.length heights) one)

let form_value_at (forms: Seq.seq form) (evaluations: Seq.seq e) (i: nat { i < Seq.length forms }) : e =
  form_evaluate (Seq.index forms i) (col_of evaluations)

/// A table's term of the terminal sum: `final + weight (summand + dot formPowers formValues)`.
let table_final (constraint_powers form_powers: Seq.seq e) (tbl: table) (forms: Seq.seq form) (weight: e)
                (cursor: nat) (final: e) (evaluations: Seq.seq e) : e =
  let summand = ML.dot (take_s (drop_s constraint_powers cursor) (n_constraints tbl))
                       (tbl.constraints evaluations) in
  let form_values = Seq.init (Seq.length forms) (form_value_at forms evaluations) in
  eadd final (emul weight (eadd summand (ML.dot form_powers form_values)))

let table_prepend (point: Seq.seq e) (height: nat) (evaluations: Seq.seq e) (fr: e & list (Seq.seq e & Seq.seq e))
  : prog (e & list (Seq.seq e & Seq.seq e)) =
  Ret (fst fr, (take_s point height, evaluations) :: snd fr)

/// `tableTerms` (the per-table loops of `table_sumcheck`, `bus.rs`): read each table's row evaluations, add its
/// weighted terms to `final`, and collect its point and evaluations.
let rec table_terms (constraint_powers form_powers point: Seq.seq e)
                    (rows: list (table & nat & Seq.seq form & e)) (cursor: nat) (final: e)
  : Tot (prog (e & list (Seq.seq e & Seq.seq e))) (decreases %[rows; 1])
  = match rows with
    | [] -> Ret (final, [])
    | (tbl, height, forms, weight) :: rest ->
      bind (read_scalars tbl.width)
        (table_after_read constraint_powers form_powers point tbl height forms weight rest cursor final)

and table_after_read (constraint_powers form_powers point: Seq.seq e) (tbl: table) (height: nat)
                     (forms: Seq.seq form) (weight: e) (rest: list (table & nat & Seq.seq form & e))
                     (cursor: nat) (final: e) (evaluations: Seq.seq e)
  : Tot (prog (e & list (Seq.seq e & Seq.seq e))) (decreases %[rest; 2])
  = bind (table_terms constraint_powers form_powers point rest (cursor + n_constraints tbl)
           (table_final constraint_powers form_powers tbl forms weight cursor final evaluations))
      (table_prepend point height evaluations)

/// `List.zip tables (List.zip heights (List.zip busForms weights))`, from index `i` on.
let rec table_rows (tables: Seq.seq table) (heights: Seq.seq nat) (bus_forms: Seq.seq (Seq.seq form))
                   (weights: Seq.seq e) (i: nat)
  : Tot (list (table & nat & Seq.seq form & e)) (decreases (Seq.length tables - i))
  = if i < Seq.length tables && i < Seq.length heights && i < Seq.length bus_forms && i < Seq.length weights
    then (Seq.index tables i, Seq.index heights i, Seq.index bus_forms i, Seq.index weights i)
         :: table_rows tables heights bus_forms weights (i + 1)
    else []

/// `heights.foldl max 0`.
let rec max_from (acc: nat) (hs: Seq.seq nat) : Tot nat (decreases Seq.length hs) =
  if Seq.length hs = 0 then acc else max_from (if acc >= Seq.head hs then acc else Seq.head hs) (Seq.tail hs)

let table_after_terms (claim: e) (fe: e & list (Seq.seq e & Seq.seq e)) : prog (list (Seq.seq e & Seq.seq e)) =
  bind (require (fst fe = claim)) (ret_after (snd fe))

let table_after_sumcheck (tables: Seq.seq table) (heights: Seq.seq nat) (bus_forms: Seq.seq (Seq.seq form))
                         (constraint_powers form_powers equality_point: Seq.seq e) (cc: Seq.seq e & e)
  : prog (list (Seq.seq e & Seq.seq e)) =
  let point = reverse_s (fst cc) in
  let weights = table_weights heights equality_point point in
  let rows = table_rows tables heights bus_forms weights 0 in
  bind (table_terms constraint_powers form_powers point rows 0 zero) (table_after_terms (snd cc))

/// `tableSumcheck` (`table_sumcheck`, `bus.rs`): each table's point and its columns' evaluations there. The Lean
/// reads the global `tables`; here they are a parameter.
let table_sumcheck (tables: Seq.seq table) (heights: Seq.seq nat) (bus_forms: Seq.seq (Seq.seq form))
                   (constraint_powers form_powers equality_point: Seq.seq e) (target: e)
  : prog (list (Seq.seq e & Seq.seq e)) =
  bind (sumcheck target 4 (Seq.create (max_from 0 heights) None))
    (table_after_sumcheck tables heights bus_forms constraint_powers form_powers equality_point)

/// {2 The leaf decomposition}

/// `sepState`, `sepMem`, `sepBytecode`: the tuple separators.
let sep_state : e = one
let sep_mem : e = gen
let sep_bytecode : e = emul gen gen

/// `indexMle point`.
let index_mle (point: Seq.seq e) : e = ML.index_mle_from gen point one

/// `BusBlock`: one block of a bus side, owned by a table.
noeq type bus_block = {
  log_rows: nat;
  rows: nat;
  coordinates: Seq.seq form;
  owner: nat;
}

/// `BusLayout`: a side's leaf cube depth and its framework and table blocks' placements.
type bus_layout = {
  depth: nat;
  framework: Seq.seq LY.placement;
  tables: Seq.seq LY.placement;
}

let log_rows_at (blocks: Seq.seq bus_block) (i: nat { i < Seq.length blocks }) : nat = (Seq.index blocks i).log_rows

/// `frameworkLogRows ++ blocks.map (·.logRows)`.
let layout_sizes (framework_log_rows: Seq.seq nat) (blocks: Seq.seq bus_block) : Seq.seq nat =
  Seq.append framework_log_rows (Seq.init (Seq.length blocks) (log_rows_at blocks))

let placement_at (sizes offsets: Seq.seq nat) (i: nat { i < ML.min (Seq.length sizes) (Seq.length offsets) })
  : LY.placement =
  { LY.variable_count = Seq.index sizes i; LY.index = Seq.index offsets i }

/// `busLayout` (`bus_layout`, `bus.rs`).
let bus_layout_of (framework_log_rows: Seq.seq nat) (blocks: Seq.seq bus_block) : bus_layout =
  let sizes = layout_sizes framework_log_rows blocks in
  let (offsets, depth) = LY.stack_offsets sizes in
  let placements = Seq.init (ML.min (Seq.length sizes) (Seq.length offsets)) (placement_at sizes offsets) in
  { depth = depth; framework = take_s placements (Seq.length framework_log_rows);
    tables = drop_s placements (Seq.length framework_log_rows) }

/// `fingerprints` (`framework`, `bus.rs`): the boundary state, the memory cell and the bytecode tuple, each
/// weighted by the slot weights.
let fingerprints (weights memory memory_low bytecode_low: Seq.seq e) (bytecode_share: e)
                 (pc memory_count bytecode_count: e) : Seq.seq e =
  three
    (ML.dot (take_s weights 3) (three sep_state pc (gpow 0)))
    (ML.dot (take_s weights 5) (Seq.append (three sep_mem (index_mle memory_low) memory_count) memory))
    (eadd (ML.dot (take_s weights 3) (three sep_bytecode (index_mle bytecode_low) bytecode_count)) bytecode_share)

/// The `foldl` of `blockForm` over the first `k` tuple slots.
let rec block_form_n (coordinates: Seq.seq form) (side_weights: Seq.seq e) (side_beta: e)
                     (k: nat { k <= Seq.length coordinates })
  : Tot form (decreases k) =
  if k = 0 then form_const side_beta
  else form_add_scaled (block_form_n coordinates side_weights side_beta (k - 1)) (Seq.index coordinates (k - 1))
         (get_d side_weights (k - 1) zero)

/// `blockForm` (`bus.rs`): `side_beta` plus the block's fingerprint, one tuple slot at a time.
let block_form (block: bus_block) (side_weights: Seq.seq e) (side_beta: e) : form =
  block_form_n block.coordinates side_weights side_beta (Seq.length block.coordinates)

let add_form (fm: form) (selector: e) (f: form) : form = form_add_scaled f fm selector

let add_to_row (side: nat) (fm: form) (selector: e) (row: Seq.seq form) : Seq.seq form =
  modify_s row side (add_form fm selector)

/// The `foldl` of `accumulateSide` over `List.zip tableSelectors blocks`, from index `i` on.
let rec accumulate_blocks (padding_of: nat -> Seq.seq e) (side: nat) (blocks: Seq.seq bus_block)
                          (table_selectors: Seq.seq e) (side_weights: Seq.seq e) (side_beta: e)
                          (point: Seq.seq e) (i: nat) (forms: Seq.seq (Seq.seq form)) (padding_rows: e)
  : Tot (Seq.seq (Seq.seq form) & e) (decreases (Seq.length blocks - i))
  = if i < Seq.length blocks && i < Seq.length table_selectors then
      let selector = Seq.index table_selectors i in
      let block = Seq.index blocks i in
      let fm = block_form block side_weights side_beta in
      let padding = padding_of block.owner in
      let forms' = modify_s forms block.owner (add_to_row side fm selector) in
      let padding_rows' =
        eadd padding_rows
          (emul (emul selector (ML.padding_weight (take_s point block.log_rows) block.rows))
                (eadd (form_evaluate fm (col_of padding)) one)) in
      accumulate_blocks padding_of side blocks table_selectors side_weights side_beta point (i + 1) forms' padding_rows'
    else (forms, padding_rows)

let selector_at (placements: Seq.seq LY.placement) (point: Seq.seq e) (i: nat { i < Seq.length placements }) : e =
  LY.eq_above (Seq.index placements i) point

let shifted_at (beta: e) (fps: Seq.seq e) (i: nat { i < Seq.length fps }) : e = eadd beta (Seq.index fps i)

/// `accumulateSide` (`bus.rs`): the forms with the side's table blocks added, and the side's total. The Lean reads
/// the owner's padding from the global `tables`; here it is `padding_of`.
let accumulate_side (padding_of: nat -> Seq.seq e) (forms: Seq.seq (Seq.seq form)) (side: nat)
                    (blocks: Seq.seq bus_block) (side_layout: bus_layout)
                    (framework_fingerprints side_weights: Seq.seq e) (side_beta: e) (point: Seq.seq e)
                    (tree_value: e) : Seq.seq (Seq.seq form) & e =
  let framework_selectors = Seq.init (Seq.length side_layout.framework) (selector_at side_layout.framework point) in
  let table_selectors = Seq.init (Seq.length side_layout.tables) (selector_at side_layout.tables point) in
  let known = ML.dot framework_selectors
                (Seq.init (Seq.length framework_fingerprints) (shifted_at side_beta framework_fingerprints)) in
  let (forms, padding_rows) =
    accumulate_blocks padding_of side blocks table_selectors side_weights side_beta point 0 forms zero in
  let ones_padding = eadd (sum_e (Seq.append framework_selectors table_selectors)) one in
  (forms, eadd (eadd (eadd tree_value known) ones_padding) padding_rows)

/// {2 The bus balance}

/// `memory0`, `memory1`, `memoryFinalCounters`, `bytecodeFinalCounters`: global column ids.
let memory0 : nat = 0
let memory1 : nat = 1
let memory_final_counters : nat = 2
let bytecode_final_counters : nat = 3

/// `ColumnClaim` (`bus.rs`): the global column's multilinear extension at `point` is `value`.
noeq type column_claim = { column: nat; cpoint: Seq.seq e; value: e }

/// `Layout`, cut to the fields `verifyBusBalance` reads.
noeq type layout = {
  log_memory: nat;
  log_bytecode: nat;
  bytecode: Seq.seq k;
  push: Seq.seq bus_block;
  pull: Seq.seq bus_block;
  count: Seq.seq bus_block;
}

/// `BusResult` (`bus.rs`): the framework columns' claims, the bytecode's point, the GKR point, each table's form
/// per side, and the three sides' totals.
noeq type bus_result = {
  claims: Seq.seq column_claim;
  bytecode_point: Seq.seq e;
  gkr_point: Seq.seq e;
  forms: Seq.seq (Seq.seq form);
  totals: Seq.seq e;
}

/// The three layouts.
let framework_log_rows (lay: layout) : Seq.seq nat = three 0 lay.log_memory lay.log_bytecode
let push_layout (lay: layout) : bus_layout = bus_layout_of (framework_log_rows lay) lay.push
let pull_layout (lay: layout) : bus_layout = bus_layout_of (framework_log_rows lay) lay.pull
let count_layout (lay: layout) : bus_layout = bus_layout_of Seq.empty lay.count

/// What `verifyBusBalance` reads from the transcript, in order.
noeq type bus_reads_result = {
  weights: Seq.seq e;
  beta: e;
  count_root: e;
  point: Seq.seq e;
  tree_values: Seq.seq e;
  memory: Seq.seq e;
  memory_final: e;
  bytecode_final: e;
  share: e;
  share_point: Seq.seq e;
  share_value: e;
}

let gkr_count (g: e & Seq.seq e & Seq.seq e) : e = let (c, _, _) = g in c
let gkr_point (g: e & Seq.seq e & Seq.seq e) : Seq.seq e = let (_, p, _) = g in p
let gkr_values (g: e & Seq.seq e & Seq.seq e) : Seq.seq e = let (_, _, v) = g in v

let share_of (bs: e & Seq.seq e & e) : e = let (s, _, _) = bs in s
let share_point_of (bs: e & Seq.seq e & e) : Seq.seq e = let (_, p, _) = bs in p
let share_value_of (bs: e & Seq.seq e & e) : e = let (_, _, v) = bs in v

let reads_done (weights: Seq.seq e) (beta: e) (g: e & Seq.seq e & Seq.seq e) (memory: Seq.seq e)
               (memory_final bytecode_final: e) (bs: e & Seq.seq e & e) : prog bus_reads_result =
  Ret ({ weights = weights; beta = beta; count_root = gkr_count g; point = gkr_point g; tree_values = gkr_values g;
         memory = memory; memory_final = memory_final; bytecode_final = bytecode_final; share = share_of bs;
         share_point = share_point_of bs; share_value = share_value_of bs })

let reads_after_bytecode_final (lay: layout) (weights: Seq.seq e) (beta: e) (g: e & Seq.seq e & Seq.seq e)
                               (memory: Seq.seq e) (memory_final bytecode_final: e) : prog bus_reads_result =
  bind (bytecode_share weights (take_s (gkr_point g) lay.log_bytecode))
    (reads_done weights beta g memory memory_final bytecode_final)

let reads_after_memory_final (lay: layout) (weights: Seq.seq e) (beta: e) (g: e & Seq.seq e & Seq.seq e)
                             (memory: Seq.seq e) (memory_final: e) : prog bus_reads_result =
  bind read_scalar (reads_after_bytecode_final lay weights beta g memory memory_final)

let reads_after_memory (lay: layout) (weights: Seq.seq e) (beta: e) (g: e & Seq.seq e & Seq.seq e)
                       (memory: Seq.seq e) : prog bus_reads_result =
  bind read_scalar (reads_after_memory_final lay weights beta g memory)

let reads_after_root_check (lay: layout) (weights: Seq.seq e) (beta: e) (g: e & Seq.seq e & Seq.seq e) (_: unit)
  : prog bus_reads_result =
  bind (read_scalars 2) (reads_after_memory lay weights beta g)

let reads_after_gkr (lay: layout) (weights: Seq.seq e) (beta: e) (g: e & Seq.seq e & Seq.seq e)
  : prog bus_reads_result =
  bind (require (gkr_count g <> zero)) (reads_after_root_check lay weights beta g)

let reads_after_beta (lay: layout) (weights: Seq.seq e) (beta: e) : prog bus_reads_result =
  bind (verify_gkr_grand_products (push_layout lay).depth) (reads_after_gkr lay weights beta)

let reads_after_weights (lay: layout) (weights: Seq.seq e) : prog bus_reads_result =
  bind sample_challenge (reads_after_beta lay weights)

let reads_after_grind (lay: layout) (_: unit) : prog bus_reads_result =
  bind (RS.sample_challenges (pow2 bus_bits)) (reads_after_weights lay)

let reads_after_depth_check (lay: layout) (_: unit) : prog bus_reads_result =
  bind (grind_pow (bus_grinding_bits (push_layout lay).depth)) (reads_after_grind lay)

/// `verifyBusBalance` up to the bytecode check: the depth check, the grind, the fingerprint, the GKR, the count
/// root's check, the framework columns and the bytecode's share.
let bus_reads (lay: layout) : prog bus_reads_result =
  bind (require ((push_layout lay).depth < 64)) (reads_after_depth_check lay)

let claim_at (memory_low: Seq.seq e) (memory: Seq.seq e) (i: nat { i < ML.min 2 (Seq.length memory) })
  : column_claim =
  { column = (if i = 0 then memory0 else memory1); cpoint = memory_low; value = Seq.index memory i }

/// The framework columns' claims: the memory image on push, then each array's final count on pull.
let bus_claims (memory_low bytecode_low memory: Seq.seq e) (memory_final bytecode_final: e) : Seq.seq column_claim =
  Seq.append (Seq.init (ML.min 2 (Seq.length memory)) (claim_at memory_low memory))
    (Seq.append (Seq.create 1 ({ column = memory_final_counters; cpoint = memory_low; value = memory_final }))
                (Seq.create 1 ({ column = bytecode_final_counters; cpoint = bytecode_low; value = bytecode_final })))

/// The pure tail of `verifyBusBalance`: the claims, the fingerprints and the three sides of the leaf decomposition.
let bus_tail (n_tables: nat) (padding_of: nat -> Seq.seq e) (lay: layout) (r: bus_reads_result) : bus_result =
  let point = r.point in
  let memory_low = take_s point lay.log_memory in
  let bytecode_low = take_s point lay.log_bytecode in
  let claims = bus_claims memory_low bytecode_low r.memory r.memory_final r.bytecode_final in
  let fp = fingerprints r.weights r.memory memory_low bytecode_low r.share in
  let pc_final = gpow (pow2 lay.log_bytecode - 1) in
  let forms0 = Seq.create n_tables (Seq.create 3 form_zero) in
  let (forms1, total0) = accumulate_side padding_of forms0 0 lay.push (push_layout lay) (fp (gpow 0) one one)
                           r.weights r.beta point (get_d r.tree_values 0 zero) in
  let (forms2, total1) = accumulate_side padding_of forms1 1 lay.pull (pull_layout lay)
                           (fp pc_final r.memory_final r.bytecode_final) r.weights r.beta point
                           (get_d r.tree_values 1 zero) in
  let (forms3, total2) = accumulate_side padding_of forms2 2 lay.count (count_layout lay) Seq.empty
                           (Seq.create 1 one) zero point (get_d r.tree_values 2 zero) in
  { claims = claims; bytecode_point = r.share_point; gkr_point = point; forms = forms3;
    totals = three total0 total1 total2 }

let bus_finish (n_tables: nat) (padding_of: nat -> Seq.seq e)
               (bytecode_value: Seq.seq k -> Seq.seq e -> e -> prog unit) (lay: layout) (r: bus_reads_result)
  : prog bus_result =
  bind (bytecode_value lay.bytecode r.share_point r.share_value) (ret_after (bus_tail n_tables padding_of lay r))

/// `verifyBusBalance` (`verify_bus_balance`, `bus.rs`). The Lean reads the global `tables` for their count and
/// padding; here they are `n_tables` and `padding_of`.
let verify_bus_balance (n_tables: nat) (padding_of: nat -> Seq.seq e)
                       (bytecode_value: Seq.seq k -> Seq.seq e -> e -> prog unit) (lay: layout)
  : prog bus_result =
  bind (bus_reads lay) (bus_finish n_tables padding_of bytecode_value lay)

/// Both of the Lean's bytecode checks (`computedBytecodeValue`, `claimedBytecodeValue`) are a `require` of a
/// condition on the bytecode, the point and the value.
let require_of (check: Seq.seq k -> Seq.seq e -> e -> bool) (bytecode: Seq.seq k) (point: Seq.seq e) (value: e)
  : prog unit =
  require (check bytecode point value)

/// The bus balance with such a check is its reads, the check, and the tail.
let run_verify_bus_balance (n_tables: nat) (padding_of: nat -> Seq.seq e)
                           (check: Seq.seq k -> Seq.seq e -> e -> bool) (lay: layout) (s: pstate)
  : Lemma (run (verify_bus_balance n_tables padding_of (require_of check) lay) s ==
           (match run (bus_reads lay) s with
            | None -> None
            | Some (r, s1) ->
              if check lay.bytecode r.share_point r.share_value
              then Some (bus_tail n_tables padding_of lay r, s1) else None))
  = run_bind (bus_reads lay) (bus_finish n_tables padding_of (require_of check) lay) s;
    match run (bus_reads lay) s with
    | None -> ()
    | Some (r, s1) ->
      run_bind (require_of check lay.bytecode r.share_point r.share_value)
        (ret_after (bus_tail n_tables padding_of lay r)) s1

/// {2 Unfolding, for an implementation}

/// The grinds of the GKR walk are all zero bits.
let gkr_grinds (step: nat { step == 1 \/ step == 2 }) (last: bool)
  : Lemma (grinding_bits (n_trees - 1) == 0 /\ grinding_bits (if last then 2 * step else step) == 0)
  = assert_norm (grinding_bits 1 == 0 /\ grinding_bits 2 == 0 /\ grinding_bits 4 == 0)

/// A layer's three children, read.
let read3 (w: nat) (s: pstate) : option ((Seq.seq e & Seq.seq e & Seq.seq e) & pstate) =
  match run (read_scalars w) s with
  | None -> None
  | Some (c0, s4) ->
    match run (read_scalars w) s4 with
    | None -> None
    | Some (c1, s5) ->
      match run (read_scalars w) s5 with
      | None -> None
      | Some (c2, s6) -> Some ((c0, c1, c2), s6)

let ch0 (c: Seq.seq e & Seq.seq e & Seq.seq e) : Seq.seq e = let (x, _, _) = c in x
let ch1 (c: Seq.seq e & Seq.seq e & Seq.seq e) : Seq.seq e = let (_, x, _) = c in x
let ch2 (c: Seq.seq e & Seq.seq e & Seq.seq e) : Seq.seq e = let (_, _, x) = c in x

/// One GKR step, run: the combiner, the sumcheck, the children, the check, `y`.
#push-options "--z3rlimit 40"
let run_gkr_step (step: nat { step == 1 \/ step == 2 }) (last: bool) (st: gkr_state) (s: pstate)
  : Lemma (run (gkr_step step last st) s ==
           (let (comb, sp) = LeanVm.Spec.Sponge.squeeze s.sponge in
            let s2 = { s with sponge = sp } in
            match run (sumcheck (poly_eval st.values comb) (pow2 step + 1) (as_equalities st.point)) s2 with
            | None -> None
            | Some (xc, s3) ->
              match read3 (pow2 step) s3 with
              | None -> None
              | Some (c, s6) ->
                if snd xc = poly_eval (products (ch0 c) (ch1 c) (ch2 c)) comb then
                  let (y, s8) = RS.samples s6 step in
                  Some ({ values = child_values (ch0 c) (ch1 c) (ch2 c) y; point = Seq.append y (fst xc) }, s8)
                else None))
  = gkr_grinds step last;
    run_bind (grind_pow (grinding_bits (n_trees - 1))) (gkr_after_grind step last st) s;
    run_bind sample_challenge (gkr_after_combiner step last st) s;
    let (comb, sp) = LeanVm.Spec.Sponge.squeeze s.sponge in
    let s2 = { s with sponge = sp } in
    let sc = sumcheck (poly_eval st.values comb) (pow2 step + 1) (as_equalities st.point) in
    run_bind sc (gkr_after_sumcheck step last comb) s2;
    match run sc s2 with
    | None -> ()
    | Some (xc, s3) ->
      run_bind (read_scalars (pow2 step)) (gkr_after_child0 step last comb xc) s3;
      match run (read_scalars (pow2 step)) s3 with
      | None -> ()
      | Some (c0, s4) ->
        run_bind (read_scalars (pow2 step)) (gkr_after_child1 step last comb xc c0) s4;
        match run (read_scalars (pow2 step)) s4 with
        | None -> ()
        | Some (c1, s5) ->
          run_bind (read_scalars (pow2 step)) (gkr_after_child2 step last comb xc c0 c1) s5;
          match run (read_scalars (pow2 step)) s5 with
          | None -> ()
          | Some (c2, s6) ->
            run_bind (require (snd xc = poly_eval (products c0 c1 c2) comb))
              (gkr_after_check step last (fst xc) c0 c1 c2) s6;
            if snd xc = poly_eval (products c0 c1 c2) comb then begin
              run_bind (grind_pow (grinding_bits (if last then 2 * step else step)))
                (gkr_after_grind_y step (fst xc) c0 c1 c2) s6;
              run_bind (RS.sample_challenges step) (gkr_close (fst xc) c0 c1 c2) s6;
              RS.run_sample_challenges step s6
            end
#pop-options

/// The step `gkrLayers` takes at remaining depth `n > 0`, and whether it is the last.
let layer_step (n: pos) : nat = if n % 2 = 1 then 1 else 2

let layer_last (n: pos) : bool = n = layer_step n

let gkr_layers_unfold (n: pos) (st: gkr_state) (s: pstate)
  : Lemma (run (gkr_layers n st) s ==
           (match run (gkr_step (layer_step n) (layer_last n) st) s with
            | None -> None
            | Some (st', s') -> run (gkr_layers (n - layer_step n) st') s'))
  = assert (gkr_layers n st == bind (gkr_step (layer_step n) (layer_last n) st) (gkr_next (n - layer_step n)))
      by (FStar.Tactics.V2.norm [delta_only [`%gkr_layers; `%layer_step; `%layer_last]; zeta; iota; primops];
          FStar.Tactics.V2.smt ());
    run_bind (gkr_step (layer_step n) (layer_last n) st) (gkr_next (n - layer_step n)) s;
    match run (gkr_step (layer_step n) (layer_last n) st) s with
    | None -> ()
    | Some (st', s') ->
      assert (gkr_next (n - layer_step n) st' == gkr_layers (n - layer_step n) st')
        by (FStar.Tactics.V2.norm [delta_only [`%gkr_next]; zeta; iota; primops]; FStar.Tactics.V2.smt ())

/// The GKR, run: the two roots, then the layers.
let run_verify_gkr (depth: nat) (s: pstate)
  : Lemma (run (verify_gkr_grand_products depth) s ==
           (match run read_scalar s with
            | None -> None
            | Some (shared, s1) ->
              match run read_scalar s1 with
              | None -> None
              | Some (count, s2) ->
                match run (gkr_layers depth (gkr_init shared count)) s2 with
                | None -> None
                | Some (st, s3) -> Some ((count, st.point, st.values), s3)))
  = run_bind read_scalar (gkr_after_shared depth) s;
    match run read_scalar s with
    | None -> ()
    | Some (shared, s1) ->
      run_bind read_scalar (gkr_after_count depth shared) s1;
      match run read_scalar s1 with
      | None -> ()
      | Some (count, s2) -> run_bind (gkr_layers depth (gkr_init shared count)) (gkr_result count) s2

/// The walk from remaining depth `n` down to `m`: the state there, if every step on the way succeeds and `m` is on
/// the way.
let rec gkr_walk (n m: nat) (st: gkr_state) (s: pstate) : Tot (option (gkr_state & pstate)) (decreases n) =
  if n <= m then (if n = m then Some (st, s) else None)
  else
    match run (gkr_step (layer_step n) (layer_last n) st) s with
    | None -> None
    | Some (st', s') -> gkr_walk (n - layer_step n) m st' s'

/// The remaining depths the walk from `n` passes: `n`, then the even ones below it.
let on_walk (n m: nat) : prop = m == n \/ (m % 2 == 0 /\ m < n)

/// The walk goes on past `n` towards `m`.
let on_walk_next (n m: nat)
  : Lemma (requires on_walk n m /\ n <> m)
          (ensures n > 0 /\ on_walk (n - layer_step n) m /\ n - layer_step n >= m)
  = FStar.Math.Lemmas.euclidean_division_definition n 2;
    FStar.Math.Lemmas.euclidean_division_definition m 2;
    FStar.Math.Lemmas.lemma_mod_lt n 2;
    let k = n - layer_step n in
    FStar.Math.Lemmas.euclidean_division_definition k 2;
    FStar.Math.Lemmas.lemma_mod_lt k 2;
    if n % 2 = 1 then assert (k % 2 = 0) else assert (k % 2 = 0)

let rec gkr_walk_split (n m: nat) (st: gkr_state) (s: pstate)
  : Lemma (requires on_walk n m)
          (ensures run (gkr_layers n st) s ==
                   (match gkr_walk n m st s with None -> None | Some (st', s') -> run (gkr_layers m st') s'))
          (decreases n)
  = if n = m then ()
    else begin
      on_walk_next n m;
      gkr_layers_unfold n st s;
      match run (gkr_step (layer_step n) (layer_last n) st) s with
      | None -> ()
      | Some (st', s') -> gkr_walk_split (n - layer_step n) m st' s'
    end

let rec gkr_walk_step (n l: nat) (st: gkr_state) (s: pstate)
  : Lemma (requires on_walk n l /\ l > 0)
          (ensures on_walk n (l - layer_step l) /\
                   gkr_walk n (l - layer_step l) st s ==
                   (match gkr_walk n l st s with
                    | None -> None
                    | Some (st', s') -> run (gkr_step (layer_step l) (layer_last l) st') s'))
          (decreases n)
  = on_walk_next l (l - layer_step l);
    if n = l then ()
    else begin
      on_walk_next n l;
      match run (gkr_step (layer_step n) (layer_last n) st) s with
      | None -> ()
      | Some (st', s') -> gkr_walk_step (n - layer_step n) l st' s'
    end

/// The bytecode's share, run.
let run_bytecode_share (weights low: Seq.seq e) (s: pstate)
  : Lemma (run (bytecode_share weights low) s ==
           (match run read_scalar s with
            | None -> None
            | Some (share, s1) ->
              match run (sumcheck share 3 (Seq.create bus_bits None)) s1 with
              | None -> None
              | Some (sc, s2) ->
                match run read_scalar s2 with
                | None -> None
                | Some (value, s3) ->
                  if snd sc = emul (ML.dot (ML.eq_kernel (fst sc)) weights) value
                  then Some ((share, Seq.append low (fst sc), value), s3) else None))
  = run_bind read_scalar (share_after_share weights low) s;
    match run read_scalar s with
    | None -> ()
    | Some (share, s1) ->
      run_bind (sumcheck share 3 (Seq.create bus_bits None)) (share_after_sumcheck weights low share) s1;
      match run (sumcheck share 3 (Seq.create bus_bits None)) s1 with
      | None -> ()
      | Some (sc, s2) ->
        run_bind read_scalar (share_after_value weights low share sc) s2;
        match run read_scalar s2 with
        | None -> ()
        | Some (value, s3) ->
          run_bind (require (snd sc = emul (ML.dot (ML.eq_kernel (fst sc)) weights) value))
            (share_result low share sc value) s3

/// {2 Forms, unfolded}

let rec add_term_length (ts: Seq.seq (list nat & e)) (m: list nat) (c: e)
  : Lemma (ensures Seq.length (add_term ts m c) <= Seq.length ts + 1) (decreases Seq.length ts)
  = if Seq.length ts = 0 then () else add_term_length (Seq.tail ts) m c

/// `add_term` where `m` is first found at `j`: that coefficient grows by `c`.
let rec add_term_found (ts: Seq.seq (list nat & e)) (m: list nat) (c: e) (j: nat { j < Seq.length ts })
  : Lemma (requires fst (Seq.index ts j) = m /\ (forall (i: nat). i < j ==> fst (Seq.index ts i) <> m))
          (ensures add_term ts m c == Seq.upd ts j (m, eadd (snd (Seq.index ts j)) c))
          (decreases Seq.length ts)
  = let (m', c') = Seq.head ts in
    if m' = m then begin
      assert (j == 0);
      assert (Seq.equal (Seq.cons (m', eadd c' c) (Seq.tail ts)) (Seq.upd ts j (m, eadd (snd (Seq.index ts j)) c)))
    end else begin
      add_term_found (Seq.tail ts) m c (j - 1);
      assert (Seq.equal (Seq.cons (m', c') (Seq.upd (Seq.tail ts) (j - 1) (m, eadd (snd (Seq.index ts j)) c)))
                        (Seq.upd ts j (m, eadd (snd (Seq.index ts j)) c)))
    end

/// `add_term` of a new monomial appends it.
let rec add_term_new (ts: Seq.seq (list nat & e)) (m: list nat) (c: e)
  : Lemma (requires forall (i: nat). i < Seq.length ts ==> fst (Seq.index ts i) <> m)
          (ensures add_term ts m c == Seq.snoc ts (m, eadd zero c))
          (decreases Seq.length ts)
  = if Seq.length ts = 0 then assert (Seq.equal (Seq.create 1 (m, eadd zero c)) (Seq.snoc ts (m, eadd zero c)))
    else begin
      add_term_new (Seq.tail ts) m c;
      assert (Seq.equal (Seq.cons (Seq.head ts) (Seq.snoc (Seq.tail ts) (m, eadd zero c))) (Seq.snoc ts (m, eadd zero c)))
    end

let rec add_scaled_n_length (acc other: Seq.seq (list nat & e)) (weight: e) (k: nat { k <= Seq.length other })
  : Lemma (ensures Seq.length (add_scaled_n acc other weight k) <= Seq.length acc + k) (decreases k)
  = if k = 0 then ()
    else begin
      add_scaled_n_length acc other weight (k - 1);
      let (m, c) = Seq.index other (k - 1) in
      add_term_length (add_scaled_n acc other weight (k - 1)) m (emul weight c)
    end

/// The terms of the first `k` coordinates.
let rec coord_terms_n (coordinates: Seq.seq form) (k: nat { k <= Seq.length coordinates }) : Tot nat (decreases k) =
  if k = 0 then 0 else coord_terms_n coordinates (k - 1) + Seq.length (Seq.index coordinates (k - 1)).terms

let rec block_form_n_length (coordinates: Seq.seq form) (side_weights: Seq.seq e) (side_beta: e)
                            (k: nat { k <= Seq.length coordinates })
  : Lemma (ensures Seq.length (block_form_n coordinates side_weights side_beta k).terms <=
                   1 + coord_terms_n coordinates k)
          (decreases k)
  = if k = 0 then ()
    else begin
      block_form_n_length coordinates side_weights side_beta (k - 1);
      let f = block_form_n coordinates side_weights side_beta (k - 1) in
      let o = Seq.index coordinates (k - 1) in
      add_scaled_n_length f.terms o.terms (get_d side_weights (k - 1) zero) (Seq.length o.terms)
    end

/// {2 The table set}
///
/// The Lean's global `tables` and `busBlocks`, from the data `gen-bus/` copies out of the Rust verifier
/// (`LeanVm.Spec.LayoutData`):
///
/// - Form `f` is terms `form_start[f]` to `form_start[f + 1]`; term `k` is `term_c[k]` times the columns `term_a[k]`
///   and `term_b[k]` that are below 255 (`mono_of`). These are the Rust's `Form`s, terms in its order (by monomial);
///   the Lean builds the same polynomials with terms in insertion order. The two agree as polynomials, not as lists:
///   that is the generator's check (each copied form against `Form::evaluate` at random points), not proved here.
/// - Side `side` (push, pull, count) has blocks in the Rust's order; block `b` is owned by table `owner[b]`, and its
///   coordinate `j` is form `first[b] + j`, for `j < count[b]`. Its rows are its owner's (`busBlocks`).
/// - Table `t` has `table_width[t]` columns, and its padding row is the next `table_width[t]` entries of `padding`.
///   Its constraints are the Lean's: none, but `jumpConstraints` for `JUMP` (table 4).

module LD = LeanVm.Spec.LayoutData
module LT = FStar.List.Tot
open LeanVm.Spec.LayoutData

/// A monomial from its two factors, 255 for none.
let mono_of (a b: nat) : list nat = if a >= 255 then [] else if b >= 255 then [a] else [a; b]

let term_of (k: nat) : list nat & e = (mono_of (lu32 LD.term_a k) (lu32 LD.term_b k), le LD.term_c k)

let term_from (base: nat) (j: nat) : list nat & e = term_of (base + j)

/// Form `f`.
let form_of (f: nat) : form = { terms = Seq.init (n_terms_of f) (term_from (fstart f)) }

let coord_at (side b: nat) (j: nat) : form = form_of (lu32 (firsts side) b + j)

/// Block `b`'s coordinates.
let coords (side b: nat) : Seq.seq form = Seq.init (lu32 (counts side) b) (coord_at side b)

let block_at (heights rows: Seq.seq nat) (side: nat) (b: nat) : bus_block =
  let o = lu32 (owners side) b in
  { log_rows = get_d heights o 0; rows = get_d rows o 0; coordinates = coords side b; owner = o }

/// A side's blocks (`busBlocks`), at the tables' log-heights and row counts.
let blocks (heights rows: Seq.seq nat) (side: nat) : Seq.seq bus_block =
  Seq.init (n_blocks side) (block_at heights rows side)

let no_constraints (_: Seq.seq e) : Seq.seq e = Seq.empty

/// `jumpConstraints` (`jump_constraints`, `layout.rs`): `b + cond w` and `cond (b + 1)`, the columns `v_cond`, `w`
/// and `b` of `JUMP_COLUMNS` being 5, 12 and 13.
let jump_constraints (columns: Seq.seq e) : Seq.seq e =
  let condition = col_of columns 5 in
  let inverse = col_of columns 12 in
  let flag = col_of columns 13 in
  Seq.upd (Seq.create 2 (eadd flag (emul condition inverse))) 1 (emul condition (eadd flag one))

let table_at (t: nat) : table =
  { width = width_of t; constraints = (if t = 4 then jump_constraints else no_constraints) }

/// `tables`.
let tables : Seq.seq table = Seq.init 6 table_at

let padding_entry (base: nat) (j: nat) : e = le LD.padding (base + j)

/// `(tables.getD owner default).padding`: the empty row past the tables, as the default table has no columns.
let padding_of (o: nat) : Seq.seq e =
  if o < 6 then Seq.init (width_of o) (padding_entry (padding_base o)) else Seq.empty

/// The layout `buildLayout` gives, at the tables' log-heights and row counts.
let layout_of (log_memory log_bytecode: nat) (bytecode: Seq.seq k) (heights rows: Seq.seq nat) : layout =
  { log_memory = log_memory; log_bytecode = log_bytecode; bytecode = bytecode;
    push = blocks heights rows 0; pull = blocks heights rows 1; count = blocks heights rows 2 }

