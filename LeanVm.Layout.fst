module LeanVm.Layout

/// Where every committed column sits in the stack, from the announced sizes.
/// Ported from leanVM `crates/verifier/src/layout.rs` (`build_layout`, `stack`) and `multilinear.rs` (`Placement`,
/// `stack_offsets`) at c5ee9d239. The static part is `LeanVm.LayoutData`.

module B = LowStar.Buffer
module IB = LowStar.ImmutableBuffer
module HS = FStar.HyperStack
module ST = FStar.HyperStack.ST
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module Cast = FStar.Int.Cast

open FStar.HyperStack.ST
open LowStar.BufferOps
open FStar.Mul
open LeanVm.Field
open LeanVm.Transcript
open LeanVm.LayoutData

inline_for_extraction noextract let n_tables = 6ul
inline_for_extraction noextract let bus_bits = 4ul
inline_for_extraction noextract let max_table_log = 30ul
inline_for_extraction noextract let min_log_memory = 1uL
inline_for_extraction noextract let max_log_memory = 30uL
inline_for_extraction noextract let max_log_bytecode = 30ul
inline_for_extraction noextract let min_stacked_log = 16ul
/// The Keccak reduction's least block of steps, as a log, which floors the KECCAK table's height.
inline_for_extraction noextract let keccak_min_steps_log = 9ul
/// `log2_ceil(25 * 24 / 12)`: the slots of q_keccak a step's committed states take, as a log.
inline_for_extraction noextract let keccak_slot_bits = 6ul
/// The largest log size a column can have: a KECCAK height of 30 plus its slot bits.
inline_for_extraction noextract let max_kappa = 36ul

/// Each table's height, the least power of two holding its rows, floored for KECCAK; checks the announced sizes.
let table_heights (log_bytecode: U32.t) (log_memory: U64.t) (rows: B.lbuffer U64.t 6) (heights: B.lbuffer U32.t 6)
: Stack status
  (requires fun h -> B.live h rows /\ B.live h heights /\ B.disjoint rows heights)
  (ensures fun h0 r h1 -> B.modifies (B.loc_buffer heights) h0 h1)
=
  let r0 = rows.(0ul) in
  let r1 = rows.(1ul) in
  let r2 = rows.(2ul) in
  let r3 = rows.(3ul) in
  let r4 = rows.(4ul) in
  let r5 = rows.(5ul) in
  let cap = 0x40000000uL in
  let ok_rows = U64.lte r0 cap && U64.lte r1 cap && U64.lte r2 cap && U64.lte r3 cap && U64.lte r4 cap && U64.lte r5 cap in
  if not (U64.gte log_memory min_log_memory && U64.lte log_memory max_log_memory && ok_rows &&
    U32.gte log_bytecode bus_bits && U32.lte log_bytecode (U32.add max_log_bytecode bus_bits))
  then AnnouncedTableSizes
  else begin
    let h0 = ST.get () in
    C.Loops.for 0ul n_tables (fun h _ -> B.live h rows /\ B.live h heights /\ B.modifies (B.loc_buffer heights) h0 h)
      (fun t ->
        let log = LeanVm.Multilinear.log2_ceil rows.(t) in
        let floor = if t = 5ul then keccak_min_steps_log else 0ul in
        heights.(t) <- (if U32.lt log floor then floor else log));
    Success
  end

/// A column's log size: the memory's, the bytecode's, q_keccak's or its table's height.
let kappa (column: U32.t{U32.v column < 158}) (log_memory log_bytecode: U32.t) (heights: B.lbuffer U32.t 6) : Stack U32.t
  (requires fun h -> B.live h heights)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  IB.recall column_source;
  let source = column_source.(column) in
  if source = 0uy then log_memory
  else if source = 1uy then log_bytecode
  else if source = 2uy then U32.add_mod heights.(5ul) keccak_slot_bits
  else if U8.lt source 9uy then heights.(U32.sub (Cast.uint8_to_uint32 source) 3ul)
  else 0ul

/// The blocks of `size` in column order, from `offset`: each its offset. Returns the offset after them.
let rec place_size (log_memory log_bytecode: U32.t) (heights: B.lbuffer U32.t 6) (offsets: B.lbuffer U64.t 158)
  (size: U32.t{U32.v size <= 36}) (column: U32.t{U32.v column <= 158}) (offset: U64.t{U64.v offset < pow2 50})
: Stack (r:U64.t{U64.v r < pow2 50})
  (requires fun h -> B.live h heights /\ B.live h offsets /\ B.disjoint heights offsets /\
    U64.v offset + (158 - U32.v column) * pow2 36 < pow2 50)
  (ensures fun h0 r h1 -> B.modifies (B.loc_buffer offsets) h0 h1 /\
    U64.v r <= U64.v offset + (158 - U32.v column) * pow2 36)
  (decreases (158 - U32.v column))
=
  if column = 158ul then offset
  else begin
    IB.recall column_kind;
    let kind = column_kind.(column) in
    let k = kappa column log_memory log_bytecode heights in
    let block = kind = 0uy && k = size in
    FStar.Math.Lemmas.pow2_le_compat 36 (U32.v size);
    FStar.Math.Lemmas.pow2_lt_compat 64 36;
    assert_norm (pow2 36 == 68719476736);
    assert_norm (pow2 50 == 1125899906842624);
    assert_norm (pow2 64 == 18446744073709551616);
    FStar.UInt.shift_left_value_lemma #64 1 (U32.v size);
    FStar.Math.Lemmas.small_mod (pow2 (U32.v size)) (pow2 64);
    if block then begin
      offsets.(column) <- offset;
      place_size log_memory log_bytecode heights offsets size (U32.add column 1ul) (U64.add offset (U64.shift_left 1uL size))
    end else
      place_size log_memory log_bytecode heights offsets size (U32.add column 1ul) offset
  end

/// Every size's blocks from `size` down to 0, largest first, ties by column: `stack_offsets`. Returns the total.
let rec place_sizes (log_memory log_bytecode: U32.t) (heights: B.lbuffer U32.t 6) (offsets: B.lbuffer U64.t 158)
  (size: U32.t{U32.v size <= 36}) (offset: U64.t{U64.v offset <= (36 - U32.v size) * 158 * pow2 36})
: Stack (r:U64.t{U64.v r < pow2 50})
  (requires fun h -> B.live h heights /\ B.live h offsets /\ B.disjoint heights offsets)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer offsets) h0 h1)
  (decreases (U32.v size))
=
  assert_norm (pow2 36 == 68719476736);
  assert_norm (pow2 50 == 1125899906842624);
  let placed = place_size log_memory log_bytecode heights offsets size 0ul offset in
  if size = 0ul then placed else place_sizes log_memory log_bytecode heights offsets (U32.sub size 1ul) placed

/// A committed column's placement: its log size, and the index of its first entry in the stack.
noeq type placements = {
  committed: B.lbuffer U8.t 158;
  variables: B.lbuffer U32.t 158;
  index: B.lbuffer U64.t 158;
}

let placements_live (h: HS.mem) (pl: placements) =
  B.live h pl.committed /\ B.live h pl.variables /\ B.live h pl.index /\
  B.all_disjoint [B.loc_buffer pl.committed; B.loc_buffer pl.variables; B.loc_buffer pl.index]

let placements_loc (pl: placements) : GTot B.loc =
  B.loc_union (B.loc_buffer pl.committed) (B.loc_union (B.loc_buffer pl.variables) (B.loc_buffer pl.index))

let set_placement (pl: placements) (column: U32.t{U32.v column < 158}) (committed: U8.t) (variables: U32.t)
  (index: U64.t)
: Stack unit
  (requires fun h -> placements_live h pl)
  (ensures fun h0 _ h1 -> B.modifies (placements_loc pl) h0 h1)
=
  pl.committed.(column) <- committed;
  pl.variables.(column) <- variables;
  pl.index.(column) <- index

/// The stack of every committed column, `offsets` scratch: each column's placement, and the stack's log size, floored
/// at the PCS minimum. A slot of q_keccak sits in q_keccak's block at `slot << size`.
let build_placements (log_memory log_bytecode: U32.t) (heights: B.lbuffer U32.t 6) (offsets: B.lbuffer U64.t 158)
  (pl: placements)
: Stack U32.t
  (requires fun h -> B.live h heights /\ B.live h offsets /\ placements_live h pl /\
    B.loc_disjoint (B.loc_union (B.loc_buffer heights) (B.loc_buffer offsets)) (placements_loc pl) /\
    B.disjoint heights offsets)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer offsets) (placements_loc pl)) h0 h1)
=
  assert_norm ((36 - 36) * 158 * pow2 36 == 0);
  let placed = place_sizes log_memory log_bytecode heights offsets 36ul 0uL in
  let h0 = ST.get () in
  let l = B.loc_union (B.loc_buffer offsets) (placements_loc pl) in
  C.Loops.for 0ul n_columns (fun h _ -> B.live h heights /\ B.live h offsets /\ placements_live h pl /\ B.modifies l h0 h)
    (fun column ->
      IB.recall column_kind;
      IB.recall column_slot;
      let kind = column_kind.(column) in
      let slot = column_slot.(column) in
      let k = kappa column log_memory log_bytecode heights in
      if kind = 0uy then set_placement pl column 1uy k offsets.(column)
      else if kind = 1uy && U32.lt slot 64ul && U32.lte k 36ul then
        set_placement pl column 1uy k (U64.add_mod offsets.(4ul) (U64.shift_left (Cast.uint32_to_uint64 slot) k))
      else set_placement pl column 0uy 0ul 0uL);
  let log = LeanVm.Multilinear.log2_ceil placed in
  if U32.lt log min_stacked_log then min_stacked_log else log

/// The coordinates above a placement's window, `index >> variables` bit by bit, against `point[variables..]`.
let rec eq_above_from (n: U32.t{U32.v n <= 64}) (point: B.lbuffer e (U32.v n)) (variables: U32.t) (selector: U64.t)
  (k: U32.t{U32.v variables + U32.v k <= U32.v n}) (product: e)
: Stack e
  (requires fun h -> B.live h point)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v n - U32.v variables - U32.v k))
=
  if U32.add variables k = n then product
  else begin
    let bit = { c0 = U64.logand (U64.shift_right selector k) 1uL; c1 = 0uL } in
    let x = point.(U32.add variables k) in
    eq_above_from n point variables selector (U32.add k 1ul) (e_mul product (e_add one (e_add bit x)))
  end

/// The eq weight of the coordinates above a placement's window: `eq(bits of index >> variables, point[variables..])`.
let eq_above (n: U32.t{U32.v n <= 64}) (point: B.lbuffer e (U32.v n)) (variables: U32.t{U32.v variables <= U32.v n})
  (index: U64.t)
: Stack e
  (requires fun h -> B.live h point)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  let selector = if U32.lt variables 64ul then U64.shift_right index variables else 0uL in
  eq_above_from n point variables selector 0ul one

/// A claim's point placed in the stack: the point in the low `variables` coordinates, the bits of
/// `index >> variables` above it.
let stack_point (variables: U32.t{U32.v variables <= 64}) (point: B.lbuffer e (U32.v variables)) (index: U64.t)
  (stack_log: U32.t{U32.v variables <= U32.v stack_log /\ U32.v stack_log <= 64}) (out: B.lbuffer e (U32.v stack_log))
: Stack unit
  (requires fun h -> B.live h point /\ B.live h out /\ B.disjoint point out)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer out) h0 h1)
=
  B.blit point 0ul out 0ul variables;
  let selector = if U32.lt variables 64ul then U64.shift_right index variables else 0uL in
  let h0 = ST.get () in
  C.Loops.for variables stack_log (fun h _ -> B.live h out /\ B.modifies (B.loc_buffer out) h0 h) (fun k ->
    let bit = U32.sub k variables in
    out.(k) <- { c0 = U64.logand (U64.shift_right selector bit) 1uL; c1 = 0uL })
