module LeanVm.Spec.Verifier

/// The leanVM verifier's frame, transcribed from the Lean statement (`formal/Statement/LeanVmVerifier.lean`, "The
/// leanVM verifier" and "The sizes a proof announces"; `crates/verifier/src/lib.rs`, `verify_execution` and `walk`).
///
/// The sub-phases (bus, table sumcheck, WHIR commit and opening, Keccak GKR, ring switch, layout, the multilinear
/// evaluation) are transcribed in their own modules; here they are fields of `phases`, so the frame stands alone.
/// The Lean's global constants (`tables`, `nTrees`, `globalColumnBases`, the column ids, the WHIR stack bounds) are
/// fields too. The seed (`spongeSeedWith`, `fiatShamirIvWith`), `verifyWith` and `runProof` need the hash and the
/// proof type, and are not transcribed here.

open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.Multilinear

module Seq = FStar.Seq
module U64 = FStar.UInt64

/// `ofK`: a base-field element as an extension element.
let of_k (x: k) : e = { c0 = x; c1 = 0uL }

/// `kToNat`.
let k_to_nat (x: k) : nat = U64.v x

/// `ColumnClaim`: a claimed value of a column at a point.
noeq type column_claim = { column: nat; point: Seq.seq e; value: e }

/// `StackClaim`: a weight on the stack's points and the claimed weighted sum.
let stack_claim = (Seq.seq e -> e) & e

/// `List.all`.
let rec seq_all (#a: Type) (f: a -> bool) (xs: Seq.seq a) : Tot bool (decreases Seq.length xs) =
  if Seq.length xs = 0 then true else f (Seq.head xs) && seq_all f (Seq.tail xs)

/// List equality on `E`.
let rec seq_eq (xs ys: Seq.seq e) : Tot bool (decreases Seq.length xs) =
  if Seq.length xs = 0 then Seq.length ys = 0
  else Seq.length ys > 0 && Seq.head xs = Seq.head ys && seq_eq (Seq.tail xs) (Seq.tail ys)

/// `List.map`.
let rec seq_map (#a #b: Type) (f: a -> b) (xs: Seq.seq a) : Tot (Seq.seq b) (decreases Seq.length xs) =
  if Seq.length xs = 0 then Seq.empty else Seq.cons (f (Seq.head xs)) (seq_map f (Seq.tail xs))

/// `List.filterMap`.
let rec seq_filter_map (#a #b: Type) (f: a -> option b) (xs: Seq.seq a) : Tot (Seq.seq b) (decreases Seq.length xs) =
  if Seq.length xs = 0 then Seq.empty
  else match f (Seq.head xs) with
    | Some y -> Seq.cons y (seq_filter_map f (Seq.tail xs))
    | None -> seq_filter_map f (Seq.tail xs)

/// `List.getD`.
let get_d (#a: Type) (xs: Seq.seq a) (i: nat) (d: a) : a = if i < Seq.length xs then Seq.index xs i else d

/// `List.getLastD`.
let get_last_d (#a: Type) (xs: Seq.seq a) (d: a) : a =
  if Seq.length xs = 0 then d else Seq.index xs (Seq.length xs - 1)

/// `(xs.drop i).take n`.
let drop_take (#a: Type) (xs: Seq.seq a) (i n: nat) : Seq.seq a =
  let lo = if i <= Seq.length xs then i else Seq.length xs in
  let hi = if lo + n <= Seq.length xs then lo + n else Seq.length xs in
  Seq.slice xs lo hi

/// `List.take`.
let take (#a: Type) (xs: Seq.seq a) (n: nat) : Seq.seq a = drop_take xs 0 n

/// `List.drop`.
let drop (#a: Type) (xs: Seq.seq a) (n: nat) : Seq.seq a =
  if n <= Seq.length xs then Seq.slice xs n (Seq.length xs) else Seq.empty

/// `liftOption`: fail on `None`.
let lift_option (#a: Type) (o: option a) : prog a = match o with Some x -> Ret x | None -> Fail

/// `BusResult` (`verifyBusBalance`'s result): the bus point, the forms' totals, the forms and the bus's column
/// claims. The forms' type belongs to the bus module.
noeq type bus_result (fm: Type) = {
  bus_point: Seq.seq e;
  totals: Seq.seq e;
  forms: fm;
  bus_claims: Seq.seq column_claim;
}

/// The bytecode's value check (`bytecodeValue`): the bytecode words, the point, the claimed value.
let bytecode_value_check = Seq.seq k -> Seq.seq e -> e -> prog unit

/// The sub-phases and constants the frame takes as given. `layout` and `forms` are the layout and bus modules'
/// types.
noeq type phases (layout: Type) (forms: Type) = {
  /// `tables.length`.
  n_tables: nat;
  /// `(tables.map Table.nConstraints).sum`.
  n_constraints: nat;
  /// `nTrees`.
  n_trees: nat;
  /// `globalColumnBases`, one per table.
  global_column_bases: Seq.seq nat;
  /// `opKeccak`, `keccakOut`.
  op_keccak: nat;
  keccak_out: nat;
  /// `memory0`, `memory1`, `qkeccak`: column ids.
  memory0: nat;
  memory1: nat;
  qkeccak: nat;
  /// `Whir.minLogStack`, `Whir.maxLogStack`.
  min_log_stack: nat;
  max_log_stack: nat;
  /// `buildLayout bytecode logMemory tableRows`.
  build_layout: Seq.seq k -> nat -> Seq.seq nat -> option layout;
  /// `Layout.stackLog`, `Layout.tableLogHeights`.
  stack_log: layout -> nat;
  table_log_heights: layout -> Seq.seq nat;
  /// `(layout.placement column).variableCount` and `(layout.placement column).eqAbove x`.
  variable_count: layout -> nat -> nat;
  eq_above: layout -> nat -> Seq.seq e -> e;
  /// `ColumnClaim.onStack layout`.
  on_stack: layout -> column_claim -> option stack_claim;
  /// `multilinearEval`.
  multilinear_eval: Seq.seq e -> Seq.seq e -> e;
  /// `digestHalves publicInput`, each half as its two limbs.
  digest_halves: Seq.seq k -> (k & k) & (k & k);
  /// `commitStack stackLog logInverseRate`.
  commit_stack: nat -> nat -> prog unit;
  /// `readOod stackLog`.
  read_ood: nat -> prog stack_claim;
  /// `verifyBusBalance bytecodeValue layout`.
  verify_bus_balance: bytecode_value_check -> layout -> prog (bus_result forms);
  /// `tableSumcheck logHeights forms constraintPowers formPowers point target`.
  table_sumcheck: Seq.seq nat -> forms -> Seq.seq e -> Seq.seq e -> Seq.seq e -> e
                  -> prog (Seq.seq (Seq.seq e & Seq.seq e));
  /// `verifyKeccak logHeight point outputs`: column claims, and the point and slices for ring switching.
  verify_keccak: nat -> Seq.seq e -> Seq.seq e -> prog (Seq.seq column_claim & (Seq.seq e & Seq.seq e));
  /// `ringSwitch point slices`: the target and the weight.
  ring_switch: Seq.seq e -> Seq.seq e -> prog (e & (Seq.seq e -> e));
  /// `verifyStackedOpening stackLog logInverseRate claims`.
  verify_stacked_opening: nat -> nat -> Seq.seq stack_claim -> prog unit;
}

/// `readAnnouncedSizes` (`lib.rs`, step 1): the announced sizes, read and checked; the layout and the WHIR rate
/// exponent.
let read_announced_sizes (#l #f: Type) (ph: phases l f) (bytecode: Seq.seq k) : prog (l & nat) =
  bind (read_scalars (2 + ph.n_tables)) (fun announced ->
  bind (require (seq_all (fun (v: e) -> v.c1 = 0uL) announced)) (fun () ->
  let log_memory = k_to_nat (get_d announced 0 zero).c0 in
  let table_rows = seq_map (fun (v: e) -> k_to_nat v.c0) (drop_take announced 1 ph.n_tables) in
  let log_inverse_rate = k_to_nat (get_last_d announced zero).c0 in
  bind (require (1 <= log_inverse_rate && log_inverse_rate <= 4)) (fun () ->
  bind (lift_option (ph.build_layout bytecode log_memory table_rows)) (fun layout ->
  bind (require (ph.min_log_stack <= ph.stack_log layout && ph.stack_log layout <= ph.max_log_stack)) (fun () ->
  Ret (layout, log_inverse_rate))))))

/// `tablePhase` (`lib.rs`, step 4): a grind for the batch's degree in `xi`, then `xi`; the table sumcheck at the
/// bus point, each table's point and evaluations.
let table_phase (#l #f: Type) (ph: phases l f) (layout: l) (bus: bus_result f)
  : prog (Seq.seq (Seq.seq e & Seq.seq e)) =
  let n_powers = ph.n_constraints + ph.n_trees in
  bind (grind_pow (grinding_bits (if n_powers >= 1 then n_powers - 1 else 0))) (fun () ->
  bind sample_challenge (fun xi ->
  let xi_powers = powers xi n_powers in
  let constraint_powers = take xi_powers ph.n_constraints in
  let form_powers = drop xi_powers ph.n_constraints in
  let target = dot form_powers bus.totals in
  ph.table_sumcheck (ph.table_log_heights layout) bus.forms constraint_powers form_powers bus.bus_point target))

/// `zipIdx` from `i`, mapped to column claims at `base + column`.
let rec values_claims (base: nat) (point: Seq.seq e) (values: Seq.seq e) (column: nat)
  : Tot (Seq.seq column_claim) (decreases Seq.length values) =
  if Seq.length values = 0 then Seq.empty
  else Seq.cons ({ column = base + column; point = point; value = Seq.head values })
                (values_claims base point (Seq.tail values) (column + 1))

/// `(globalColumnBases.zip evaluations).flatMap`.
let rec zip_claims (bases: Seq.seq nat) (evaluations: Seq.seq (Seq.seq e & Seq.seq e))
  : Tot (Seq.seq column_claim) (decreases Seq.length bases) =
  if Seq.length bases = 0 || Seq.length evaluations = 0 then Seq.empty
  else let (point, values) = Seq.head evaluations in
       Seq.append (values_claims (Seq.head bases) point values 0) (zip_claims (Seq.tail bases) (Seq.tail evaluations))

/// `tableColumnClaims` (`lib.rs`): each table's evaluations at its point, on the table's global columns.
let table_column_claims (#l #f: Type) (ph: phases l f) (evaluations: Seq.seq (Seq.seq e & Seq.seq e))
  : Seq.seq column_claim =
  zip_claims ph.global_column_bases evaluations

/// `publicInputPhase` (`lib.rs`, step 5): a challenge with no grind, and claims on the two memory columns at
/// `(challenge, 0, ..., 0)`, each limb's value the line through that limb of the public input's halves.
let public_input_phase (#l #f: Type) (ph: phases l f) (layout: l) (public_input: Seq.seq k)
  : prog (Seq.seq column_claim) =
  bind sample_challenge (fun public_challenge ->
  let ((h1_0, h1_1), (h2_0, h2_1)) = ph.digest_halves public_input in
  let limb (a b: k) : e = ph.multilinear_eval (Seq.cons (of_k a) (Seq.create 1 (of_k b))) (Seq.create 1 public_challenge) in
  let vc = ph.variable_count layout ph.memory0 in
  let public_point = Seq.cons public_challenge (Seq.create (if vc >= 1 then vc - 1 else 0) zero) in
  Ret (Seq.cons ({ column = ph.memory0; point = public_point; value = limb h1_0 h2_0 })
               (Seq.create 1 ({ column = ph.memory1; point = public_point; value = limb h1_1 h2_1 }))))

/// `keccakPhase` (`lib.rs`, step 6): the `KECCAK` table's point and its output lanes' evaluations are the Keccak
/// reduction's claim on the permutation's output.
let keccak_phase (#l #f: Type) (ph: phases l f) (layout: l) (evaluations: Seq.seq (Seq.seq e & Seq.seq e))
  : prog (Seq.seq column_claim & (Seq.seq e & Seq.seq e)) =
  let (point, values) = get_d evaluations ph.op_keccak (Seq.empty, Seq.empty) in
  ph.verify_keccak (get_d (ph.table_log_heights layout) ph.op_keccak 0) point
    (Seq.init 25 (fun lane -> get_d values (ph.keccak_out + lane) zero))

/// `ringSwitchClaim` (`lib.rs`, step 7): supported on `q_keccak`'s region, the weight carries the placement's
/// selector.
let ring_switch_claim (#l #f: Type) (ph: phases l f) (layout: l) (target: e) (weight: Seq.seq e -> e)
  : stack_claim =
  ((fun x -> emul (ph.eq_above layout ph.qkeccak x) (weight (take x (ph.variable_count layout ph.qkeccak)))), target)

/// `verifyExecution` (`verify_execution` without `finish`, `walk`, `lib.rs`): the stacked opening's claims are the
/// ring-switched one, every column claim with a placement, then the out-of-domain claim.
let verify_execution (#l #f: Type) (ph: phases l f) (bytecode_value: bytecode_value_check) (bytecode: Seq.seq k)
                     (public_input: Seq.seq k) : prog unit =
  bind (read_announced_sizes ph bytecode) (fun (layout, log_inverse_rate) ->
  bind (ph.commit_stack (ph.stack_log layout) log_inverse_rate) (fun () ->
  bind (ph.read_ood (ph.stack_log layout)) (fun ood ->
  bind (ph.verify_bus_balance bytecode_value layout) (fun bus ->
  bind (table_phase ph layout bus) (fun evaluations ->
  let claims = Seq.append bus.bus_claims (table_column_claims ph evaluations) in
  bind (public_input_phase ph layout public_input) (fun public_claims ->
  let claims = Seq.append claims public_claims in
  bind (keccak_phase ph layout evaluations) (fun (outputs, (keccak_point, keccak_slices)) ->
  let claims = Seq.append claims outputs in
  bind (ph.ring_switch keccak_point keccak_slices) (fun (ring_target, ring_weight) ->
  ph.verify_stacked_opening (ph.stack_log layout) log_inverse_rate
    (Seq.cons (ring_switch_claim ph layout ring_target ring_weight)
              (Seq.snoc (seq_filter_map (ph.on_stack layout) claims) ood))))))))))

/// `computedBytecodeValue` (`BytecodeValue`, `bus.rs`; `Bytecode::evaluate`, `bytecode.rs`): the fixed polynomial
/// evaluated at the point equals the claimed value.
let computed_bytecode_value (#l #f: Type) (ph: phases l f) : bytecode_value_check =
  fun words point value -> require (ph.multilinear_eval (seq_map of_k words) point = value)

/// `BytecodeClaim` (`Summary`, `lib.rs`): the bytecode's point and claimed value.
noeq type bytecode_claim = { bytecode_point: Seq.seq e; bytecode_value: e }

/// `claimedBytecodeValue`: the point and value the bytecode sumcheck leaves must be the claim's.
let claimed_bytecode_value (claim: bytecode_claim) : bytecode_value_check =
  fun _ point value -> require (seq_eq point claim.bytecode_point && value = claim.bytecode_value)

/// `BytecodeClaim.Holds`: the claim's value is the bytecode's multilinear extension at its point.
let bytecode_claim_holds (#l #f: Type) (ph: phases l f) (bytecode: Seq.seq k) (claim: bytecode_claim) : prop =
  ph.multilinear_eval (seq_map of_k bytecode) claim.bytecode_point == claim.bytecode_value

/// `leanVmVerifierProgram` (`verify_execution`, `lib.rs`): accepts where the Rust returns `Ok`.
let lean_vm_verifier_program (#l #f: Type) (ph: phases l f) (bytecode public_input: Seq.seq k) : prog bool =
  bind (verify_execution ph (computed_bytecode_value ph) bytecode public_input) (fun () -> Ret true)

/// `deferringVerifierProgram` (`verify_sub`, `lib.rs`): the fixed polynomial's point and value held to `claim`.
let deferring_verifier_program (#l #f: Type) (ph: phases l f) (claim: bytecode_claim)
                               (bytecode public_input: Seq.seq k) : prog bool =
  bind (verify_execution ph (claimed_bytecode_value claim) bytecode public_input) (fun () -> Ret true)

/// `announcedLayoutAndRate` ("The sizes a proof announces"): the layout and rate exponent a stream announces, read
/// by `read_announced_sizes`. The Lean runs it by `runPure` from `⟨default, [], none⟩` with every permutation
/// answered by `default`; `run` here has one sponge, so the start is a parameter with no waiting ground challenge.
/// Reads only absorb, so the value read does not depend on it.
let announced_layout_and_rate (#l #f: Type) (ph: phases l f) (bytecode: Seq.seq k)
                              (start: LeanVm.Spec.Sponge.sponge { None? start.ground }) (stream: Seq.seq e)
  : option (l & nat) =
  match run (read_announced_sizes ph bytecode) { sponge = start; stream = stream; openings = Seq.empty; roots = Seq.empty } with
  | Some (x, _) -> Some x
  | None -> None
