module LeanVm.KeccakGkr.Unfold

/// The Keccak GKR programs unfolded: each run as the runs of its steps in turn, through the spec's named
/// continuations, for the Pulse code in `LeanVm.KeccakGkr.Layer`, `.Open` and `LeanVm.KeccakGkr`.

open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.RingSwitch
open LeanVm.Spec.Multilinear
open LeanVm.Spec.KeccakGkr

module Seq = FStar.Seq
module Ly = LeanVm.Spec.Layout

#set-options "--fuel 1 --ifuel 1"

/// {2 A layer}

/// A layer up to its first sumcheck's end.
let run_layer_front (log_steps step: nat) (claim: keccak_claim) (s: pstate)
  : Lemma (run (verify_keccak_layer log_steps step claim) s ==
           (match run (read_scalars product_bits) s with
            | None -> None
            | Some (product, s1) ->
              if not (product_ok log_steps step claim product) then None
              else
                match run (grind_pow 3) s1 with
                | None -> None
                | Some (_, s2) ->
                  match run sample_challenge s2 with
                  | None -> None
                  | Some (sv, s3) ->
                    match run (sumcheck (poly_eval product sv) 3 (some_point claim.point)) s3 with
                    | None -> None
                    | Some (pv, s4) -> run (layer_after_point claim (keccak_instance_weights sv) pv) s4))
  = keccak_constants ();
    run_bind (read_scalars product_bits) (layer_after_product log_steps step claim) s;
    match run (read_scalars product_bits) s with
    | None -> ()
    | Some (product, s1) ->
      run_bind (require (product_ok log_steps step claim product)) (layer_after_check claim product) s1;
      if not (product_ok log_steps step claim product) then ()
      else begin
        run_bind (grind_pow (grinding_bits (product_bits - 1))) (layer_after_grind claim product) s1;
        match run (grind_pow 3) s1 with
        | None -> ()
        | Some (_, s2) ->
          run_bind sample_challenge (layer_after_s claim product) s2;
          match run sample_challenge s2 with
          | None -> ()
          | Some (sv, s3) ->
            run_bind (sumcheck (poly_eval product sv) 3 (some_point claim.point))
              (layer_after_point claim (keccak_instance_weights sv)) s3
      end

/// The rest of a layer.
let run_layer_back (claim: keccak_claim) (mu: Seq.seq e) (pv: Seq.seq e & e) (s4: pstate)
  : Lemma (run (layer_after_point claim mu pv) s4 ==
           (match run (sumcheck (snd pv) 4 (Seq.create keccak_local_bits None)) s4 with
            | None -> None
            | Some (lv, s5) ->
              match run (read_scalars 3) s5 with
              | None -> None
              | Some (t, s6) ->
                if not (local_ok claim (sum_e mu) (eq_kernel (fst lv)) (snd lv) t) then None
                else
                  match run sample_challenge s6 with
                  | None -> None
                  | Some (beta, s7) -> run (layer_finish mu (fst pv) (eq_kernel (fst lv)) t beta) s7))
  = keccak_constants ();
    run_bind (sumcheck (snd pv) 4 (Seq.create keccak_local_bits None)) (layer_after_local claim mu (fst pv)) s4;
    match run (sumcheck (snd pv) 4 (Seq.create keccak_local_bits None)) s4 with
    | None -> ()
    | Some (lv, s5) ->
      run_bind (read_scalars 3) (layer_after_t claim mu (fst pv) lv) s5;
      match run (read_scalars 3) s5 with
      | None -> ()
      | Some (t, s6) ->
        let eq = eq_kernel (fst lv) in
        run_bind (require (local_ok claim (sum_e mu) eq (snd lv) t)) (layer_after_local_check mu (fst pv) eq t) s6;
        if not (local_ok claim (sum_e mu) eq (snd lv) t) then ()
        else begin
          run_bind (grind_pow (grinding_bits 2)) (layer_after_grind2 mu (fst pv) eq t) s6;
          run_bind sample_challenge (layer_finish mu (fst pv) eq t) s6;
          ()
        end

/// The next claim.
let run_layer_finish (mu point eq t: Seq.seq e) (beta: e) (s: pstate)
  : Lemma (run (layer_finish mu point eq t beta) s == Some (next_claim mu point eq t beta, s))
  = ()

/// {2 The layers}

let range_step (i: nat) : Lemma (requires i < keccak_depth) (ensures range_upto i keccak_depth == i :: range_upto (i + 1) keccak_depth)
  = ()

let range_done () : Lemma (range_upto keccak_depth keccak_depth == []) = ()

let run_layers_step (log_steps i: nat) (claim: keccak_claim) (s: pstate)
  : Lemma (requires i < keccak_depth)
          (ensures run (keccak_layers log_steps (range_upto i keccak_depth) claim) s ==
                   (match run (verify_keccak_layer log_steps i claim) s with
                    | None -> None
                    | Some (c', s') -> run (keccak_layers log_steps (range_upto (i + 1) keccak_depth) c') s'))
  = range_step i;
    let rest = range_upto (i + 1) keccak_depth in
    assert (keccak_layers log_steps (i :: rest) claim ==
            bind (verify_keccak_layer log_steps i claim) (keccak_layers log_steps rest))
      by (FStar.Tactics.V2.norm [delta_only [`%keccak_layers]; zeta; iota; primops]; FStar.Tactics.V2.smt ());
    run_bind (verify_keccak_layer log_steps i claim) (keccak_layers log_steps rest) s

let run_layers_done (log_steps: nat) (claim: keccak_claim) (s: pstate)
  : Lemma (run (keccak_layers log_steps (range_upto keccak_depth keccak_depth) claim) s == Some (claim, s))
  = range_done ()

/// {2 Opening `q_keccak`}

/// What `keccakOpen` returns once its sumcheck has run. Opaque, so that the solver does not unroll the table.
[@@"opaque_to_smt"]
let open_result (log_steps: nat) (claim: keccak_claim) (first count: nat) (sv: Seq.seq e & e)
  : Seq.seq e & Seq.seq e & e =
  (fst sv, row_d (fold_rows_n (keccak_slot_weights log_steps claim first count) (fst sv) (Seq.length (fst sv))) 0, snd sv)

let open_result_def (log_steps: nat) (claim: keccak_claim) (first count: nat) (sv: Seq.seq e & e)
  : Lemma (open_result log_steps claim first count sv ==
           (fst sv, row_d (fold_rows_n (keccak_slot_weights log_steps claim first count) (fst sv) (Seq.length (fst sv))) 0,
            snd sv))
  = reveal_opaque (`%open_result) (open_result log_steps claim first count sv)

let run_keccak_open (log_steps: nat) (claim: keccak_claim) (first count: nat) (value: e) (s: pstate)
  : Lemma (run (keccak_open log_steps claim first count value) s ==
           (match run (sumcheck value 3 (Seq.create qkeccak_slot_bits None)) s with
            | None -> None
            | Some (sv, s1) -> Some (open_result log_steps claim first count sv, s1)))
  = run_bind (sumcheck value 3 (Seq.create qkeccak_slot_bits None)) (open_finish log_steps claim first count) s;
    match run (sumcheck value 3 (Seq.create qkeccak_slot_bits None)) s with
    | None -> ()
    | Some (sv, s1) ->
      open_result_def log_steps claim first count sv;
      assert (open_finish log_steps claim first count sv == Ret (open_result log_steps claim first count sv))

/// The committed outputs' opening.
let run_output_opening (log_steps: nat) (inst: Seq.seq e) (first: keccak_claim) (committed: e) (s: pstate)
  : Lemma (run (output_opening log_steps inst first committed) s ==
           (match run (keccak_open log_steps first 1 1 committed) s with
            | None -> None
            | Some ((slot, weights, value), s1) ->
              match run read_scalar s1 with
              | None -> None
              | Some (word, s2) ->
                if emul (get_d weights 0) word = value then Some (output_claim inst slot word, s2) else None))
  = keccak_constants ();
    run_bind (keccak_open log_steps first 1 (keccak_segments - 1) committed) (output_after_open inst) s;
    match run (keccak_open log_steps first 1 1 committed) s with
    | None -> ()
    | Some ((slot, weights, value), s1) ->
      run_bind read_scalar (output_after_word inst slot weights value) s1;
      match run read_scalar s1 with
      | None -> ()
      | Some (word, s2) ->
        run_bind (require (emul (get_d weights 0) word = value)) (output_finish inst slot word) s2

/// The committed inputs' opening.
let run_input_opening (log_steps: nat) (claim: keccak_claim) (outputs: Seq.seq column_claim) (s: pstate)
  : Lemma (run (input_opening log_steps claim outputs) s ==
           (match run (sumcheck claim.value 3 (Seq.create 4 None)) s with
            | None -> None
            | Some (lv, s1) ->
              match run (keccak_open log_steps claim 0 2 (snd lv)) s1 with
              | None -> None
              | Some ((slot, weights, value), s2) ->
                match run (read_scalars 64) s2 with
                | None -> None
                | Some (slices, s3) ->
                  if emul (multilinear_eval claim.mu (fst lv)) (dot weights slices) = value
                  then Some ((outputs, Seq.append (fst lv) (Seq.append (take claim.point (Ly.sub log_steps 4)) slot),
                              slices), s3)
                  else None))
  = keccak_constants ();
    run_bind (sumcheck claim.value 3 (Seq.create 4 None)) (input_after_low log_steps claim outputs) s;
    match run (sumcheck claim.value 3 (Seq.create 4 None)) s with
    | None -> ()
    | Some (lv, s1) ->
      run_bind (keccak_open log_steps claim 0 keccak_segments (snd lv)) (input_after_open log_steps claim outputs (fst lv)) s1;
      match run (keccak_open log_steps claim 0 2 (snd lv)) s1 with
      | None -> ()
      | Some ((slot, weights, value), s2) ->
        run_bind (read_scalars k_bits) (input_after_slices log_steps claim outputs (fst lv) slot weights value) s2;
        match run (read_scalars 64) s2 with
        | None -> ()
        | Some (slices, s3) ->
          run_bind (require (emul (multilinear_eval claim.mu (fst lv)) (dot weights slices) = value))
            (input_finish log_steps claim outputs (fst lv) slot slices) s3

/// {2 The whole reduction}

let run_verify_keccak_front (log_steps: nat) (inst output: Seq.seq e) (s: pstate)
  : Lemma (run (verify_keccak log_steps inst output) s ==
           (match run (sample_challenges 1) s with
            | None -> None
            | Some (segment, s1) ->
              match run (sample_challenges 5) s1 with
              | None -> None
              | Some (lane_point, s2) ->
                match run read_scalar s2 with
                | None -> None
                | Some (committed, s3) -> run (after_committed log_steps inst output segment lane_point committed) s3))
  = keccak_constants ();
    run_bind (grind_pow 0) (after_grind log_steps inst output) s;
    run_bind (sample_challenges keccak_segment_bits) (after_segment log_steps inst output) s;
    match run (sample_challenges 1) s with
    | None -> ()
    | Some (segment, s1) ->
      run_bind (sample_challenges keccak_lane_bits) (after_lanes log_steps inst output segment) s1;
      match run (sample_challenges 5) s1 with
      | None -> ()
      | Some (lane_point, s2) ->
        run_bind read_scalar (after_committed log_steps inst output segment lane_point) s2

let run_after_committed (log_steps: nat) (inst output segment lane_point: Seq.seq e) (committed: e) (s: pstate)
  : Lemma (run (after_committed log_steps inst output segment lane_point committed) s ==
           (let first = keccak_first_claim inst segment lane_point output committed in
            match run (keccak_layers log_steps (range_upto 0 keccak_depth) first) s with
            | None -> None
            | Some (claim, s4) ->
              match run (output_opening log_steps inst first committed) s4 with
              | None -> None
              | Some (outputs, s5) -> run (input_opening log_steps claim outputs) s5))
  = let first = keccak_first_claim inst segment lane_point output committed in
    run_bind (keccak_layers log_steps (range_upto 0 keccak_depth) first) (after_layers log_steps inst first committed) s;
    match run (keccak_layers log_steps (range_upto 0 keccak_depth) first) s with
    | None -> ()
    | Some (claim, s4) ->
      run_bind (output_opening log_steps inst first committed) (input_opening log_steps claim) s4
