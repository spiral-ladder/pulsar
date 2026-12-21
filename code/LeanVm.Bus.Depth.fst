module LeanVm.Bus.Depth

/// The push side's depth is at least every entry's log-size, the memory's and the bytecode's among them: the stack's
/// total is at least each entry's block. So the bytecode's point (`bytecode_low` and the slot point) has
/// `log_bytecode + 4` coordinates.

open LeanVm.Field
open LeanVm.Spec.Bus
open LeanVm.Bus.Side

module Seq = FStar.Seq
module LY = LeanVm.Spec.Layout
module ML = LeanVm.Spec.Multilinear

let rec weight_count (sizes: Seq.seq nat) (l: list nat) (y: nat)
  : Lemma (requires LY.count y l > 0) (ensures LY.weight sizes l >= pow2 (LY.size_of sizes y))
  = match l with
    | h :: t -> if h = y then () else weight_count sizes t y

let rec bit_length_ge (x k: nat)
  : Lemma (requires k >= 1 /\ x >= pow2 (k - 1)) (ensures ML.bit_length x >= k) (decreases k)
  = if k = 1 then ()
    else begin
      FStar.Math.Lemmas.pow2_double_mult (k - 2);
      bit_length_ge (x / 2) (k - 1)
    end

/// The depth `stack_offsets` returns is at least every size.
let depth_ge (sizes: Seq.seq nat) (y: nat)
  : Lemma (requires y < Seq.length sizes) (ensures snd (LY.stack_offsets sizes) >= Seq.index sizes y)
  = let n = Seq.length sizes in
    let l = LY.sort_order sizes (LY.range_from 0 n) in
    LY.sort_order_sorted sizes (LY.range_from 0 n);
    LY.count_range 0 n y;
    LY.fold_place sizes (Seq.create n 0) 0 l;
    weight_count sizes l y;
    let s = Seq.index sizes y in
    let run = snd (FStar.List.Tot.fold_left (LY.place sizes) (Seq.create n 0, 0) l) in
    FStar.Math.Lemmas.pow2_le_compat s 0;
    if s > 0 then begin
      FStar.Math.Lemmas.pow2_double_mult (s - 1);
      bit_length_ge (run - 1) s
    end

/// The push depth covers the memory and the bytecode.
let push_depth_ge (lay: layout)
  : Lemma ((push_layout lay).depth >= lay.log_memory /\ (push_layout lay).depth >= lay.log_bytecode)
  = let sizes = layout_sizes (framework_log_rows lay) lay.push in
    assert (Seq.index sizes 1 == lay.log_memory);
    assert (Seq.index sizes 2 == lay.log_bytecode);
    depth_ge sizes 1;
    depth_ge sizes 2
