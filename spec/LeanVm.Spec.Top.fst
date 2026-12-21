module LeanVm.Spec.Top

/// The leanVM verifier as one specification: `LeanVm.Spec.Verifier`'s frame with its phases instantiated by the
/// modules' spec programs (`ph`), the seed and `runProof` (`spongeSeedWith`, `verifyWith`, `runProof`,
/// `LeanVmVerifier.lean`), and the wire decoding in front (`verify_bytes`).
///
/// The frame's steps are written with lambdas. An implementation composes them through `run_bind`, which needs each
/// continuation as a term it can name, so the first section restates the frame with named continuations and proves
/// the two equal by unfolding (`ve_eq` and its siblings).

open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.Multilinear
open LeanVm.Spec.Verifier

module Seq = FStar.Seq
module U8 = FStar.UInt8
module U64 = FStar.UInt64
module T = FStar.Tactics.V2
module ML = LeanVm.Spec.Multilinear
module LY = LeanVm.Spec.Layout
module SB = LeanVm.Spec.Bus
module SW = LeanVm.Spec.Whir
module SK = LeanVm.Spec.KeccakGkr
module RS = LeanVm.Spec.RingSwitch
module BC = LeanVm.Spec.Bytecode
module W = LeanVm.Spec.Wire
module SP = LeanVm.Spec.Sponge
module MK = LeanVm.Spec.Merkle

/// {2 The frame with named continuations}

let high_zero (v: e) : bool = v.c1 = 0uL
let low_nat (v: e) : nat = k_to_nat v.c0

let ras5 (#l: Type) (layout: l) (lir: nat) (_: unit) : prog (l & nat) = Ret (layout, lir)

let ras4 (#l #f: Type) (ph: phases l f) (lir: nat) (layout: l) : prog (l & nat) =
  bind (require (ph.min_log_stack <= ph.stack_log layout && ph.stack_log layout <= ph.max_log_stack)) (ras5 layout lir)

let ras3 (#l #f: Type) (ph: phases l f) (bytecode: Seq.seq k) (log_memory: nat) (table_rows: Seq.seq nat) (lir: nat)
         (_: unit) : prog (l & nat) =
  bind (lift_option (ph.build_layout bytecode log_memory table_rows)) (ras4 ph lir)

let ras2 (#l #f: Type) (ph: phases l f) (bytecode: Seq.seq k) (announced: Seq.seq e) (_: unit) : prog (l & nat) =
  let log_memory = k_to_nat (get_d announced 0 zero).c0 in
  let table_rows = seq_map low_nat (drop_take announced 1 ph.n_tables) in
  let log_inverse_rate = k_to_nat (get_last_d announced zero).c0 in
  bind (require (1 <= log_inverse_rate && log_inverse_rate <= 4)) (ras3 ph bytecode log_memory table_rows log_inverse_rate)

let ras1 (#l #f: Type) (ph: phases l f) (bytecode: Seq.seq k) (announced: Seq.seq e) : prog (l & nat) =
  bind (require (seq_all high_zero announced)) (ras2 ph bytecode announced)

let ras (#l #f: Type) (ph: phases l f) (bytecode: Seq.seq k) : prog (l & nat) =
  bind (read_scalars (2 + ph.n_tables)) (ras1 ph bytecode)

let ras_eq (#l #f: Type) (ph: phases l f) (bytecode: Seq.seq k)
  : Lemma (read_announced_sizes ph bytecode == ras ph bytecode)
  = assert (read_announced_sizes ph bytecode == ras ph bytecode)
      by (T.norm [delta_only [`%read_announced_sizes; `%ras; `%ras1; `%ras2; `%ras3; `%ras4; `%ras5; `%high_zero;
                              `%low_nat]];
          T.trefl ())

let tp2 (#l #f: Type) (ph: phases l f) (layout: l) (bus: bus_result f) (n_powers: nat) (xi: e)
  : prog (Seq.seq (Seq.seq e & Seq.seq e)) =
  let xi_powers = powers xi n_powers in
  let constraint_powers = take xi_powers ph.n_constraints in
  let form_powers = drop xi_powers ph.n_constraints in
  let target = dot form_powers bus.totals in
  ph.table_sumcheck (ph.table_log_heights layout) bus.forms constraint_powers form_powers bus.bus_point target

let tp1 (#l #f: Type) (ph: phases l f) (layout: l) (bus: bus_result f) (n_powers: nat) (_: unit)
  : prog (Seq.seq (Seq.seq e & Seq.seq e)) =
  bind sample_challenge (tp2 ph layout bus n_powers)

let tp (#l #f: Type) (ph: phases l f) (layout: l) (bus: bus_result f) : prog (Seq.seq (Seq.seq e & Seq.seq e)) =
  let n_powers = ph.n_constraints + ph.n_trees in
  bind (grind_pow (grinding_bits (if n_powers >= 1 then n_powers - 1 else 0))) (tp1 ph layout bus n_powers)

let tp_eq (#l #f: Type) (ph: phases l f) (layout: l) (bus: bus_result f)
  : Lemma (table_phase ph layout bus == tp ph layout bus)
  = assert (table_phase ph layout bus == tp ph layout bus)
      by (T.norm [delta_only [`%table_phase; `%tp; `%tp1; `%tp2]]; T.trefl ())

/// `publicInputPhase` after its challenge.
let pip1 (#l #f: Type) (ph: phases l f) (layout: l) (public_input: Seq.seq k) (public_challenge: e)
  : prog (Seq.seq column_claim) =
  let ((h1_0, h1_1), (h2_0, h2_1)) = ph.digest_halves public_input in
  let limb (a b: k) : e = ph.multilinear_eval (Seq.cons (of_k a) (Seq.create 1 (of_k b))) (Seq.create 1 public_challenge) in
  let vc = ph.variable_count layout ph.memory0 in
  let public_point = Seq.cons public_challenge (Seq.create (if vc >= 1 then vc - 1 else 0) zero) in
  Ret (Seq.cons ({ column = ph.memory0; point = public_point; value = limb h1_0 h2_0 })
               (Seq.create 1 ({ column = ph.memory1; point = public_point; value = limb h1_1 h2_1 })))

let pip (#l #f: Type) (ph: phases l f) (layout: l) (public_input: Seq.seq k) : prog (Seq.seq column_claim) =
  bind sample_challenge (pip1 ph layout public_input)

let pip_eq (#l #f: Type) (ph: phases l f) (layout: l) (public_input: Seq.seq k)
  : Lemma (public_input_phase ph layout public_input == pip ph layout public_input)
  = assert (public_input_phase ph layout public_input == pip ph layout public_input)
      by (T.norm [delta_only [`%public_input_phase; `%pip; `%pip1]]; T.trefl ())

/// The output lanes' values, `values[keccakOut + lane]`.
let lane_value (#l #f: Type) (ph: phases l f) (values: Seq.seq e) (lane: nat { lane < 25 }) : e =
  get_d values (ph.keccak_out + lane) zero

let kp (#l #f: Type) (ph: phases l f) (layout: l) (evaluations: Seq.seq (Seq.seq e & Seq.seq e))
  : prog (Seq.seq column_claim & (Seq.seq e & Seq.seq e)) =
  let (point, values) = get_d evaluations ph.op_keccak (Seq.empty, Seq.empty) in
  ph.verify_keccak (get_d (ph.table_log_heights layout) ph.op_keccak 0) point (Seq.init 25 (lane_value ph values))

let kp_eq (#l #f: Type) (ph: phases l f) (layout: l) (evaluations: Seq.seq (Seq.seq e & Seq.seq e))
  : Lemma (keccak_phase ph layout evaluations == kp ph layout evaluations)
  = assert (keccak_phase ph layout evaluations == kp ph layout evaluations)
      by (T.norm [delta_only [`%keccak_phase; `%kp; `%lane_value]]; T.trefl ())

/// The ring-switched claim's weight at `x`.
let rs_weight (#l #f: Type) (ph: phases l f) (layout: l) (weight: Seq.seq e -> e) (x: Seq.seq e) : e =
  emul (ph.eq_above layout ph.qkeccak x) (weight (take x (ph.variable_count layout ph.qkeccak)))

let rsc_eq (#l #f: Type) (ph: phases l f) (layout: l) (target: e) (weight: Seq.seq e -> e)
  : Lemma (ring_switch_claim ph layout target weight == (rs_weight ph layout weight, target))
  = assert (ring_switch_claim ph layout target weight == (rs_weight ph layout weight, target))
      by (T.norm [delta_only [`%ring_switch_claim; `%rs_weight]]; T.trefl ())

/// The stacked opening's claims.
let stacked_claims (#l #f: Type) (ph: phases l f) (layout: l) (ring_target: e) (ring_weight: Seq.seq e -> e)
                   (claims: Seq.seq column_claim) (ood: stack_claim) : Seq.seq stack_claim =
  Seq.cons (ring_switch_claim ph layout ring_target ring_weight) (Seq.snoc (seq_filter_map (ph.on_stack layout) claims) ood)

let ve8 (#l #f: Type) (ph: phases l f) (layout: l) (rate: nat) (ood: stack_claim) (claims: Seq.seq column_claim)
        (rr: e & (Seq.seq e -> e)) : prog unit =
  let (ring_target, ring_weight) = rr in
  ph.verify_stacked_opening (ph.stack_log layout) rate
    (Seq.cons (ring_switch_claim ph layout ring_target ring_weight)
              (Seq.snoc (seq_filter_map (ph.on_stack layout) claims) ood))

let ve7 (#l #f: Type) (ph: phases l f) (layout: l) (rate: nat) (ood: stack_claim) (claims: Seq.seq column_claim)
        (kr: Seq.seq column_claim & (Seq.seq e & Seq.seq e)) : prog unit =
  let (outputs, (keccak_point, keccak_slices)) = kr in
  let claims = Seq.append claims outputs in
  bind (ph.ring_switch keccak_point keccak_slices) (ve8 ph layout rate ood claims)

let ve6 (#l #f: Type) (ph: phases l f) (layout: l) (rate: nat) (ood: stack_claim)
        (evaluations: Seq.seq (Seq.seq e & Seq.seq e)) (claims: Seq.seq column_claim)
        (public_claims: Seq.seq column_claim) : prog unit =
  let claims = Seq.append claims public_claims in
  bind (keccak_phase ph layout evaluations) (ve7 ph layout rate ood claims)

let ve5 (#l #f: Type) (ph: phases l f) (public_input: Seq.seq k) (layout: l) (rate: nat) (ood: stack_claim)
        (bus: bus_result f) (evaluations: Seq.seq (Seq.seq e & Seq.seq e)) : prog unit =
  let claims = Seq.append bus.bus_claims (table_column_claims ph evaluations) in
  bind (public_input_phase ph layout public_input) (ve6 ph layout rate ood evaluations claims)

let ve4 (#l #f: Type) (ph: phases l f) (public_input: Seq.seq k) (layout: l) (rate: nat) (ood: stack_claim)
        (bus: bus_result f) : prog unit =
  bind (table_phase ph layout bus) (ve5 ph public_input layout rate ood bus)

let ve3 (#l #f: Type) (ph: phases l f) (bytecode_value: bytecode_value_check) (public_input: Seq.seq k)
        (layout: l) (rate: nat) (ood: stack_claim) : prog unit =
  bind (ph.verify_bus_balance bytecode_value layout) (ve4 ph public_input layout rate ood)

let ve2 (#l #f: Type) (ph: phases l f) (bytecode_value: bytecode_value_check) (public_input: Seq.seq k)
        (layout: l) (rate: nat) (_: unit) : prog unit =
  bind (ph.read_ood (ph.stack_log layout)) (ve3 ph bytecode_value public_input layout rate)

let ve1 (#l #f: Type) (ph: phases l f) (bytecode_value: bytecode_value_check) (public_input: Seq.seq k)
        (lr: l & nat) : prog unit =
  let (layout, log_inverse_rate) = lr in
  bind (ph.commit_stack (ph.stack_log layout) log_inverse_rate) (ve2 ph bytecode_value public_input layout log_inverse_rate)

let ve (#l #f: Type) (ph: phases l f) (bytecode_value: bytecode_value_check) (bytecode: Seq.seq k)
       (public_input: Seq.seq k) : prog unit =
  bind (read_announced_sizes ph bytecode) (ve1 ph bytecode_value public_input)

let ve_eq (#l #f: Type) (ph: phases l f) (bv: bytecode_value_check) (bytecode public_input: Seq.seq k)
  : Lemma (verify_execution ph bv bytecode public_input == ve ph bv bytecode public_input)
  = assert (verify_execution ph bv bytecode public_input == ve ph bv bytecode public_input)
      by (T.norm [delta_only [`%verify_execution; `%ve; `%ve1; `%ve2; `%ve3; `%ve4; `%ve5; `%ve6; `%ve7; `%ve8]];
          T.trefl ())

let ret_true (_: unit) : prog bool = Ret true

let program_eq (#l #f: Type) (ph: phases l f) (bytecode public_input: Seq.seq k)
  : Lemma (lean_vm_verifier_program ph bytecode public_input ==
           bind (ve ph (computed_bytecode_value ph) bytecode public_input) ret_true)
  = ve_eq ph (computed_bytecode_value ph) bytecode public_input;
    assert (lean_vm_verifier_program ph bytecode public_input ==
            bind (verify_execution ph (computed_bytecode_value ph) bytecode public_input) ret_true)
      by (T.norm [delta_only [`%lean_vm_verifier_program; `%ret_true]]; T.trefl ())

/// {2 The layout}

/// `Layout`: the bus's view (`LeanVm.Spec.Bus.layout`: the sizes, the bytecode, the three sides' blocks), every
/// column's placement, the stack's log-size and the tables' log-heights.
noeq type vlayout = {
  vbus: SB.layout;
  vplacements: Seq.seq (option LY.placement);
  vstack_log: nat;
  vheights: Seq.seq nat;
}

/// `tableLogFloors`: `KECCAK` (table 5) at least `keccakMinStepsLog`.
let table_log_floor (t: nat) : nat = if t = 5 then 9 else 0

/// `max (log2Ceil rows) floor`, table `t`.
let height_at (rows: Seq.seq nat) (t: nat { t < ML.min (Seq.length rows) 6 }) : nat =
  let h = ML.log2_ceil (Seq.index rows t) in
  let fl = table_log_floor t in
  if h >= fl then h else fl

/// `List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) tableRows tableLogFloors`.
let heights_of (rows: Seq.seq nat) : Seq.seq nat = Seq.init (ML.min (Seq.length rows) 6) (height_at rows)

let row_ok (r: nat) : bool = r <= pow2 30

/// `buildLayout bytecode logMemory tableRows`.
let build_layout (bytecode: Seq.seq k) (log_memory: nat) (rows: Seq.seq nat) : option vlayout =
  match ML.log2_strict (Seq.length bytecode) with
  | None -> None
  | Some ll ->
    if SB.bus_bits <= ll && 1 <= log_memory && log_memory <= 30 && seq_all row_ok rows && ll - SB.bus_bits <= 30 &&
       Seq.length rows = 6
    then
      let lb = ll - SB.bus_bits in
      let heights = heights_of rows in
      let pl = LY.placements_of (Seq.seq_of_list (LY.column_kappas log_memory lb (Seq.seq_to_list heights))) in
      Some { vbus = SB.layout_of log_memory lb bytecode heights rows; vplacements = fst pl; vstack_log = snd pl;
             vheights = heights }
    else None

let no_placement : LY.placement = { LY.variable_count = 0; LY.index = 0 }

/// `Layout.placement`: the column's placement, `default` if it has none.
let placement_of (lay: vlayout) (column: nat) : LY.placement =
  match get_d lay.vplacements column None with Some p -> p | None -> no_placement

/// `ColumnClaim.onStack`.
let on_stack (lay: vlayout) (c: column_claim) : option stack_claim =
  match get_d lay.vplacements c.column None with
  | Some p -> Some (ML.eq_eval (LY.stack_point p c.point lay.vstack_log), c.value)
  | None -> None

/// `digestHalves`, each half as its two limbs.
let digest_halves (d: Seq.seq k) : (k & k) & (k & k) =
  ((get_d d 0 0uL, get_d d 1 0uL), (get_d d 2 0uL, get_d d 3 0uL))

/// {2 The phases}

type forms_t = Seq.seq (Seq.seq SB.form)

let bus_claim_conv (c: SB.column_claim) : column_claim = { column = c.SB.column; point = c.SB.cpoint; value = c.SB.value }

let bus_conv (r: SB.bus_result) : prog (bus_result forms_t) =
  Ret ({ bus_point = r.SB.gkr_point; totals = r.SB.totals; forms = r.SB.forms;
         bus_claims = seq_map bus_claim_conv r.SB.claims } <: bus_result forms_t)

/// `verifyBusBalance`: the bus module's, over the generated tables.
let inst_bus (bv: bytecode_value_check) (lay: vlayout) : prog (bus_result forms_t) =
  bind (SB.verify_bus_balance 6 SB.padding_of bv lay.vbus) bus_conv

let rows_seq (l: list (Seq.seq e & Seq.seq e)) : prog (Seq.seq (Seq.seq e & Seq.seq e)) = Ret (Seq.seq_of_list l)

/// `tableSumcheck` over the generated tables.
let inst_tables (heights: Seq.seq nat) (forms: forms_t) (cp fp point: Seq.seq e) (target: e)
  : prog (Seq.seq (Seq.seq e & Seq.seq e)) =
  bind (SB.table_sumcheck SB.tables heights forms cp fp point target) rows_seq

let keccak_claim_conv (c: SK.column_claim) : column_claim = { column = c.SK.column; point = c.SK.point; value = c.SK.value }

let keccak_conv (r: SK.keccak_result) : prog (Seq.seq column_claim & (Seq.seq e & Seq.seq e)) =
  let (cs, p, sl) = r in Ret (seq_map keccak_claim_conv cs, (p, sl))

let inst_keccak (log_steps: nat) (point outputs: Seq.seq e) : prog (Seq.seq column_claim & (Seq.seq e & Seq.seq e)) =
  bind (SK.verify_keccak log_steps point outputs) keccak_conv

let inst_variable_count (lay: vlayout) (c: nat) : nat = (placement_of lay c).LY.variable_count
let inst_eq_above (lay: vlayout) (c: nat) (x: Seq.seq e) : e = LY.eq_above (placement_of lay c) x
let inst_stack_log (lay: vlayout) : nat = lay.vstack_log
let inst_heights (lay: vlayout) : Seq.seq nat = lay.vheights

/// `(tables.map Table.nConstraints).sum` over the generated tables.
let n_constraints_sum : nat =
  SB.n_constraints (SB.table_at 0) + SB.n_constraints (SB.table_at 1) + SB.n_constraints (SB.table_at 2) +
  SB.n_constraints (SB.table_at 3) + SB.n_constraints (SB.table_at 4) + SB.n_constraints (SB.table_at 5)

/// The frame's phases, instantiated.
let ph : phases vlayout forms_t = {
  n_tables = 6;
  n_constraints = n_constraints_sum;
  n_trees = SB.n_trees;
  global_column_bases = Seq.seq_of_list LY.global_column_bases;
  op_keccak = LY.op_keccak;
  keccak_out = LY.keccak_out;
  memory0 = SB.memory0;
  memory1 = SB.memory1;
  qkeccak = LY.qkeccak;
  min_log_stack = LY.min_log_stack;
  max_log_stack = 30;
  build_layout = build_layout;
  stack_log = inst_stack_log;
  table_log_heights = inst_heights;
  variable_count = inst_variable_count;
  eq_above = inst_eq_above;
  on_stack = on_stack;
  multilinear_eval = ML.multilinear_eval;
  digest_halves = digest_halves;
  commit_stack = SW.commit_stack;
  read_ood = SW.read_ood;
  verify_bus_balance = inst_bus;
  table_sumcheck = inst_tables;
  verify_keccak = inst_keccak;
  ring_switch = RS.ring_switch;
  verify_stacked_opening = SW.verify_stacked_opening;
}

/// {2 The seed, the run and the bytes}

/// The little-endian value of `d[o, o + k)`.
let rec le_val (d: Seq.seq U8.t) (o: nat) (k: nat { o + k <= Seq.length d }) : Tot nat (decreases k) =
  if k = 0 then 0 else U8.v (Seq.index d (o + k - 1)) * pow2 (8 * (k - 1)) + le_val d o (k - 1)

let rec le_val_lt (d: Seq.seq U8.t) (o: nat) (k: nat { o + k <= Seq.length d })
  : Lemma (ensures le_val d o k < pow2 (8 * k)) (decreases k)
  = if k = 0 then ()
    else begin
      le_val_lt d o (k - 1);
      FStar.Math.Lemmas.pow2_plus (8 * (k - 1)) 8;
      assert (U8.v (Seq.index d (o + k - 1)) * pow2 (8 * (k - 1)) <= 255 * pow2 (8 * (k - 1)))
    end

/// Word `i` of a digest: its bytes `8i` to `8i + 7`, little-endian.
let digest_word (d: MK.digest) (i: nat { i < 4 }) : U64.t =
  le_val_lt d (8 * i) 8;
  U64.uint_to_t (le_val d (8 * i) 8)

/// A digest's four words (`Digest`, `Keccak.lean`: the words whose little-endian bytes the digest is).
let digest_words (d: MK.digest) : Seq.lseq U64.t 4 = Seq.init 4 (digest_word d)

/// `spongeSeedWith bytecode publicInput` over Keccak-f[1600]: the sponge from the IV's and the public input's words.
let seed (bytecode: Seq.seq k) (public_input: Seq.lseq U64.t 4) : SP.sponge =
  SP.initial (digest_words (BC.fiat_shamir_iv bytecode)) public_input

/// `runProof`: the program run on the proof from the seed, accepted when it returns `true` with the stream and the
/// openings consumed.
let run_proof (p: prog bool) (sp: SP.sponge) (pf: W.proof) : bool =
  match run p { sponge = sp; stream = pf.W.stream; openings = pf.W.openings; roots = Seq.empty } with
  | Some (true, s) -> Seq.length s.stream = 0 && Seq.length s.openings = 0
  | _ -> false

/// `verifyWith bytecode publicInput proof` over Keccak-f[1600].
let verify_with (bytecode: Seq.seq k) (public_input: Seq.lseq U64.t 4) (pf: W.proof) : bool =
  run_proof (lean_vm_verifier_program ph bytecode public_input) (seed bytecode public_input) pf

/// The verifier on the proof's bytes: refused unless `Proof.fromBytes` decodes them.
let verify_bytes (bytecode: Seq.seq k) (public_input: Seq.lseq U64.t 4) (b: W.bytes) : bool =
  match W.from_bytes b with
  | Some pf -> verify_with bytecode public_input pf
  | None -> false
