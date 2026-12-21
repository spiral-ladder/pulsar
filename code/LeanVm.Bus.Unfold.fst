module LeanVm.Bus.Unfold

/// `bus_reads`, unfolded: its run as the runs of its steps in turn, for `LeanVm.Bus.Reads`.

open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.Bus
open LeanVm.Bus.Side

module Seq = FStar.Seq
module RS = LeanVm.Spec.RingSwitch

// The layouts' sorting and the generated lists are not needed here; without them in the context the solver does not
// unroll them.
#push-options "--using_facts_from '* -LeanVm.Spec.Layout -LeanVm.Spec.LayoutData -LeanVm.Spec.Multilinear'"

/// {2 The program, unfolded}

let run_reads_front (lay: layout) (s: pstate)
  : Lemma (run (bus_reads lay) s ==
           (let d = (push_layout lay).depth in
            if d < 64 then
              match run (grind_pow (bus_grinding_bits d)) s with
              | None -> None
              | Some (_, s1) ->
                let (vw, s2) = RS.samples s1 16 in
                let (beta, sp) = LeanVm.Spec.Sponge.squeeze s2.sponge in
                match run (verify_gkr_grand_products d) { s2 with sponge = sp } with
                | None -> None
                | Some (g, s4) -> run (reads_after_gkr lay vw beta g) s4
            else None))
  = let d = (push_layout lay).depth in
    assert_norm (pow2 bus_bits == 16);
    run_bind (require (d < 64)) (reads_after_depth_check lay) s;
    if d < 64 then begin
      run_bind (grind_pow (bus_grinding_bits d)) (reads_after_grind lay) s;
      match run (grind_pow (bus_grinding_bits d)) s with
      | None -> ()
      | Some (_, s1) ->
        run_bind (RS.sample_challenges (pow2 bus_bits)) (reads_after_weights lay) s1;
        RS.run_sample_challenges 16 s1;
        let (vw, s2) = RS.samples s1 16 in
        run_bind sample_challenge (reads_after_beta lay vw) s2;
        let (beta, sp) = LeanVm.Spec.Sponge.squeeze s2.sponge in
        run_bind (verify_gkr_grand_products d) (reads_after_gkr lay vw beta) { s2 with sponge = sp }
    end

let run_reads_back (lay: layout) (vw: Seq.seq e) (beta: e) (g: e & Seq.seq e & Seq.seq e) (s4: pstate)
  : Lemma (run (reads_after_gkr lay vw beta g) s4 ==
           (if gkr_count g <> zero then
              match run (read_scalars 2) s4 with
              | None -> None
              | Some (mem, s5) ->
                match run read_scalar s5 with
                | None -> None
                | Some (mf, s6) ->
                  match run read_scalar s6 with
                  | None -> None
                  | Some (bf, s7) ->
                    match run (bytecode_share vw (take_s (gkr_point g) lay.log_bytecode)) s7 with
                    | None -> None
                    | Some (bs, s8) -> run (reads_done vw beta g mem mf bf bs) s8
            else None))
  = run_bind (require (gkr_count g <> zero)) (reads_after_root_check lay vw beta g) s4;
    if gkr_count g <> zero then begin
      run_bind (read_scalars 2) (reads_after_memory lay vw beta g) s4;
      match run (read_scalars 2) s4 with
      | None -> ()
      | Some (mem, s5) ->
        run_bind read_scalar (reads_after_memory_final lay vw beta g mem) s5;
        match run read_scalar s5 with
        | None -> ()
        | Some (mf, s6) ->
          run_bind read_scalar (reads_after_bytecode_final lay vw beta g mem mf) s6;
          match run read_scalar s6 with
          | None -> ()
          | Some (bf, s7) ->
            run_bind (bytecode_share vw (take_s (gkr_point g) lay.log_bytecode)) (reads_done vw beta g mem mf bf) s7
    end

let push_depth (lay: layout) : Lemma ((push_layout lay).depth == snd (side_offsets_spec lay 0)) = ()


#pop-options
