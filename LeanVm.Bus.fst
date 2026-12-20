module LeanVm.Bus

/// Bus balance and decomposition, then the table sumcheck.
/// Ported from leanVM `crates/verifier/src/bus.rs` at c5ee9d239.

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

/// The trees the bus GKR batches, in its order: push, pull, then the count tree.
inline_for_extraction noextract let n_trees = 3ul
/// The deepest bus tree, below the Rust's own cap of 64.
inline_for_extraction noextract let max_depth = 63ul

// E arena: the tuple weights, beta, the GKR point zeta, the trees' values, a sumcheck's point, the children, y, the
// round polynomial, a point being built, the framework columns, the bytecode share's slot point and value, each side's
// block selectors, the totals, the framework fingerprints, the table point, its evaluations and weights, the table
// sumcheck's challenges, and xi's powers.
inline_for_extraction noextract let be_len = 700ul
inline_for_extraction noextract let o_weights = 0ul
inline_for_extraction noextract let o_beta = 16ul
inline_for_extraction noextract let o_zeta = 17ul
inline_for_extraction noextract let o_values = 81ul
inline_for_extraction noextract let o_x = 84ul
inline_for_extraction noextract let o_children = 148ul
inline_for_extraction noextract let o_y = 160ul
inline_for_extraction noextract let o_poly = 162ul
inline_for_extraction noextract let o_next = 167ul
inline_for_extraction noextract let o_memory = 231ul
inline_for_extraction noextract let o_memory_final = 233ul
inline_for_extraction noextract let o_bytecode_final = 234ul
inline_for_extraction noextract let o_share = 235ul
inline_for_extraction noextract let o_slot = 236ul
inline_for_extraction noextract let o_bytecode_value = 240ul
inline_for_extraction noextract let o_selectors = 241ul
inline_for_extraction noextract let o_totals = 391ul
inline_for_extraction noextract let o_fingerprints = 394ul
inline_for_extraction noextract let o_table_point = 400ul
inline_for_extraction noextract let o_evaluations = 432ul
inline_for_extraction noextract let o_table_weights = 585ul
inline_for_extraction noextract let o_challenges = 591ul
inline_for_extraction noextract let o_xi = 623ul
inline_for_extraction noextract let o_count = 628ul

type be_t = B.lbuffer e 700

let bus_inv (h: HS.mem) (ts: transcript) (p: proof) (be: be_t) =
  ts_inv h ts p /\ B.live h be /\ B.disjoint ts be /\
  B.loc_disjoint (B.loc_buffer be) (LeanVm.Whir.proof_loc p) /\ B.loc_disjoint (B.loc_buffer ts) (LeanVm.Whir.proof_loc p)

let bus_foot (ts: transcript) (be: be_t) : GTot B.loc = B.loc_union (B.loc_buffer ts) (B.loc_buffer be)

let bus_inv_frame (ts: transcript) (p: proof) (be: be_t) (h0 h1: HS.mem) : Lemma
  (requires bus_inv h0 ts p be /\ B.modifies (bus_foot ts be) h0 h1)
  (ensures bus_inv h1 ts p be)
=
  ()

#push-options "--z3rlimit 80 --split_queries always"

let rec product_from (n: U32.t) (values: B.lbuffer e (U32.v n)) (i: U32.t{U32.v i <= U32.v n}) (acc: e) : Stack e
  (requires fun h -> B.live h values)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v n - U32.v i))
=
  if i = n then acc else product_from n values (U32.add i 1ul) (e_mul acc values.(i))

/// One GKR step's children and their check: each tree's `2^step` children, and, when checks run, the claim against
/// the products' combination.
let read_children (ts: transcript) (p: proof) (be: be_t) (step: U32.t{U32.v step == 1 \/ U32.v step == 2})
  (combiner claim: e)
: Stack status
  (requires fun h -> bus_inv h ts p be)
  (ensures fun h0 _ h1 -> B.modifies (bus_foot ts be) h0 h1 /\ bus_inv h1 ts p be)
=
  let h0 = ST.get () in
  let width = if step = 1ul then 2ul else 4ul in
  let s0 = next_scalars ts p width (B.sub be o_children (FStar.Ghost.hide width)) in
  let s1 = if s0 = Success then next_scalars ts p width (B.sub be (U32.add o_children 4ul) (FStar.Ghost.hide width)) else s0 in
  let s2 = if s1 = Success then next_scalars ts p width (B.sub be (U32.add o_children 8ul) (FStar.Ghost.hide width)) else s1 in
  let h1 = ST.get () in
  bus_inv_frame ts p be h0 h1;
  if s2 <> Success then s2
  else if checked ts then begin
    let p0 = product_from width (B.sub be o_children (FStar.Ghost.hide width)) 0ul one in
    let p1 = product_from width (B.sub be (U32.add o_children 4ul) (FStar.Ghost.hide width)) 0ul one in
    let p2 = product_from width (B.sub be (U32.add o_children 8ul) (FStar.Ghost.hide width)) 0ul one in
    // `poly_eval([p0, p1, p2], combiner)`.
    if e_add p0 (e_mul combiner (e_add p1 (e_mul combiner p2))) = claim then Success else GkrLayer
  end else Success

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

/// A layer's combiner, its sumcheck over the current point, and its children: returns the combiner.
let gkr_round (ts: transcript) (p: proof) (be: be_t) (step: U32.t{U32.v step == 1 \/ U32.v step == 2})
  (plen: U32.t{U32.v plen <= 63})
: Stack result_e
  (requires fun h -> bus_inv h ts p be)
  (ensures fun h0 _ h1 -> B.modifies (bus_foot ts be) h0 h1 /\ bus_inv h1 ts p be)
=
  let h0 = ST.get () in
  let st = grind_check ts p (grinding_bits 2uL) in
  if st <> Success then { status = st; value = zero }
  else begin
    let combiner = sample ts in
    let v0 = be.(o_values) in
    let v1 = be.(U32.add o_values 1ul) in
    let v2 = be.(U32.add o_values 2ul) in
    let claim = e_add v0 (e_mul combiner (e_add v1 (e_mul combiner v2))) in
    let count = if step = 1ul then 3ul else 5ul in
    let r = sumcheck ts p claim count plen true (B.sub be o_zeta (FStar.Ghost.hide plen))
      (B.sub be o_x (FStar.Ghost.hide plen)) (B.sub be o_poly (FStar.Ghost.hide count)) in
    let h1 = ST.get () in
    bus_inv_frame ts p be h0 h1;
    if r.status <> Success then { status = r.status; value = zero }
    else begin
      let st = read_children ts p be step combiner r.value in
      { status = st; value = combiner }
    end
  end

/// A child's multilinear at `y`, one or two variables.
inline_for_extraction noextract
let fold_child (be: be_t) (tree: U32.t{U32.v tree < 3}) (step: U32.t{U32.v step == 1 \/ U32.v step == 2}) : Stack e
  (requires fun h -> B.live h be)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  let base = U32.add o_children (U32.mul 4ul tree) in
  let y0 = be.(o_y) in
  let c0 = be.(base) in
  let c1 = be.(U32.add base 1ul) in
  let a = e_add c0 (e_mul y0 (e_add c0 c1)) in
  if step = 1ul then a
  else begin
    let y1 = be.(U32.add o_y 1ul) in
    let c2 = be.(U32.add base 2ul) in
    let c3 = be.(U32.add base 3ul) in
    let b = e_add c2 (e_mul y0 (e_add c2 c3)) in
    e_add a (e_mul y1 (e_add a b))
  end

let set_values (be: be_t) (v0 v1 v2: e) : Stack unit
  (requires fun h -> B.live h be)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer be) h0 h1)
=
  be.(o_values) <- v0;
  be.(U32.add o_values 1ul) <- v1;
  be.(U32.add o_values 2ul) <- v2

/// The layer's `y`: each tree's value at it, and the point `y || x`.
let gkr_close (ts: transcript) (p: proof) (be: be_t) (step: U32.t{U32.v step == 1 \/ U32.v step == 2}) (last: bool)
  (plen: U32.t{U32.v plen + U32.v step <= 63})
: Stack status
  (requires fun h -> bus_inv h ts p be)
  (ensures fun h0 _ h1 -> B.modifies (bus_foot ts be) h0 h1 /\ bus_inv h1 ts p be)
=
  let h0 = ST.get () in
  let st = grind_check ts p (grinding_bits (Cast.uint32_to_uint64 (if last then U32.mul 2ul step else step))) in
  if st <> Success then st
  else begin
    samples ts step (B.sub be o_y (FStar.Ghost.hide step));
    let v0 = fold_child be 0ul step in
    let v1 = fold_child be 1ul step in
    let v2 = fold_child be 2ul step in
    set_values be v0 v1 v2;
    B.blit be o_y be o_next step;
    B.blit be o_x be (U32.add o_next step) plen;
    B.blit be o_next be o_zeta (U32.add plen step);
    let h1 = ST.get () in
    bus_inv_frame ts p be h0 h1;
    Success
  end

let rec gkr_layers (ts: transcript) (p: proof) (be: be_t) (depth: U32.t{U32.v depth <= 63})
  (layer: U32.t{U32.v layer <= U32.v depth})
: Stack status
  (requires fun h -> bus_inv h ts p be)
  (ensures fun h0 _ h1 -> B.modifies (bus_foot ts be) h0 h1)
  (decreases (U32.v layer))
=
  if layer = 0ul then Success
  else begin
    // Two levels a step. An odd depth starts with one.
    let step = if U32.rem layer 2ul = 1ul then 1ul else 2ul in
    let plen = U32.sub depth layer in
    let r = gkr_round ts p be step plen in
    if r.status <> Success then r.status
    else begin
      let st = gkr_close ts p be step (layer = step) plen in
      if st <> Success then st else gkr_layers ts p be depth (U32.sub layer step)
    end
  end

/// The batched GKR over the three trees: the push and pull trees' shared root, then the count root, then each layer
/// from the root down. Leaves the point zeta in the arena, `depth` long, and the trees' leaf values; returns the count
/// root.
let verify_gkr (ts: transcript) (p: proof) (be: be_t) (depth: U32.t{U32.v depth <= 63}) : Stack result_e
  (requires fun h -> bus_inv h ts p be)
  (ensures fun h0 _ h1 -> B.modifies (bus_foot ts be) h0 h1)
=
  let h0 = ST.get () in
  let shared = next_scalar ts p in
  if shared.status <> Success then shared
  else begin
    let count = next_scalar ts p in
    if count.status <> Success then count
    else begin
      set_values be shared.value shared.value count.value;
      let h1 = ST.get () in
      bus_inv_frame ts p be h0 h1;
      let st = gkr_layers ts p be depth depth in
      { status = st; value = count.value }
    end
  end

#pop-options

(* The bus layouts: where each side's blocks sit in its stacked leaf cube. *)

/// A side's entries: push and pull have the three framework blocks (state, memory, bytecode) then their table blocks,
/// count only its table blocks. Entry sizes and indices sit in a u64 arena, `side * 108` on: 54 sizes, then 54 indices.
type bu_t = B.lbuffer U64.t 324

inline_for_extraction noextract
let side_blocks (side: U32.t{U32.v side < 3}) : U32.t =
  if side = 0ul then LeanVm.LayoutData.n_push_blocks
  else if side = 1ul then LeanVm.LayoutData.n_pull_blocks
  else LeanVm.LayoutData.n_count_blocks

inline_for_extraction noextract
let side_framework (side: U32.t{U32.v side < 3}) : U32.t = if side = 2ul then 0ul else 3ul

let block_owner (side: U32.t{U32.v side < 3}) (b: U32.t) : Stack U32.t
  (requires fun _ -> True)
  (ensures fun h0 r h1 -> h0 == h1 /\ U32.v r < 6)
=
  let owner =
    if side = 0ul then (if U32.lt b 51ul then (IB.recall LeanVm.LayoutData.push_owner; LeanVm.LayoutData.push_owner.(b)) else 0ul)
    else if side = 1ul then (if U32.lt b 51ul then (IB.recall LeanVm.LayoutData.pull_owner; LeanVm.LayoutData.pull_owner.(b)) else 0ul)
    else (if U32.lt b 45ul then (IB.recall LeanVm.LayoutData.count_owner; LeanVm.LayoutData.count_owner.(b)) else 0ul)
  in
  if U32.lt owner 6ul then owner else 0ul

/// Entry `i`'s log size: the framework's `0, log_memory, log_bytecode`, then each block's owner's height.
let entry_size (side: U32.t{U32.v side < 3}) (i: U32.t) (log_memory log_bytecode: U32.t) (heights: B.lbuffer U32.t 6)
: Stack U32.t
  (requires fun h -> B.live h heights)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  let framework = side_framework side in
  if U32.lt i framework then (if i = 0ul then 0ul else if i = 1ul then log_memory else log_bytecode)
  else heights.(block_owner side (U32.sub i framework))

let rec place_entries (side: U32.t{U32.v side < 3}) (log_memory log_bytecode: U32.t) (heights: B.lbuffer U32.t 6)
  (bu: bu_t) (n: U32.t{U32.v n <= 54}) (size: U32.t{U32.v size <= 30}) (i: U32.t{U32.v i <= U32.v n})
  (offset: U64.t{U64.v offset <= 2 * 54 * pow2 30})
: Stack (r:U64.t{U64.v r <= 2 * 54 * pow2 30 + (U32.v n - U32.v i) * pow2 30})
  (requires fun h -> B.live h heights /\ B.live h bu /\ B.disjoint heights bu)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer bu) h0 h1)
  (decreases (U32.v n - U32.v i))
=
  if i = n then offset
  else begin
    FStar.Math.Lemmas.pow2_le_compat 30 (U32.v size);
    FStar.UInt.shift_left_value_lemma #64 1 (U32.v size);
    FStar.Math.Lemmas.pow2_lt_compat 64 30;
    FStar.Math.Lemmas.small_mod (pow2 (U32.v size)) (pow2 64);
    assert_norm (pow2 30 == 1073741824);
    assert_norm (pow2 64 == 18446744073709551616);
    let s = entry_size side i log_memory log_bytecode heights in
    if s = size then begin
      bu.(U32.add (U32.mul side 108ul) i) <- Cast.uint32_to_uint64 size;
      bu.(U32.add (U32.add (U32.mul side 108ul) 54ul) i) <- offset;
      let next = U64.add offset (U64.shift_left 1uL size) in
      if U64.gt next (U64.mul 108uL 0x40000000uL) then
        place_entries side log_memory log_bytecode heights bu n size (U32.add i 1ul) offset
      else place_entries side log_memory log_bytecode heights bu n size (U32.add i 1ul) next
    end else place_entries side log_memory log_bytecode heights bu n size (U32.add i 1ul) offset
  end

let rec place_side_sizes (side: U32.t{U32.v side < 3}) (log_memory log_bytecode: U32.t) (heights: B.lbuffer U32.t 6)
  (bu: bu_t) (n: U32.t{U32.v n <= 54}) (size: U32.t{U32.v size <= 30}) (offset: U64.t{U64.v offset <= 2 * 54 * pow2 30})
: Stack U64.t
  (requires fun h -> B.live h heights /\ B.live h bu /\ B.disjoint heights bu)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer bu) h0 h1)
  (decreases (U32.v size))
=
  assert_norm (pow2 30 == 1073741824);
  let placed = place_entries side log_memory log_bytecode heights bu n size 0ul offset in
  let placed = if U64.gt placed (U64.mul 108uL 0x40000000uL) then offset else placed in
  if size = 0ul then placed else place_side_sizes side log_memory log_bytecode heights bu n (U32.sub size 1ul) placed

/// A side's layout: every entry's size and index, its blocks largest first, ties by entry; returns the depth, the log
/// of the padded cube.
let bus_layout (side: U32.t{U32.v side < 3}) (log_memory log_bytecode: U32.t) (heights: B.lbuffer U32.t 6) (bu: bu_t)
: Stack U32.t
  (requires fun h -> B.live h heights /\ B.live h bu /\ B.disjoint heights bu)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer bu) h0 h1)
=
  let n = U32.add (side_framework side) (side_blocks side) in
  let placed = place_side_sizes side log_memory log_bytecode heights bu n 30ul 0uL in
  LeanVm.Multilinear.log2_ceil placed

/// Entry `i`'s selector at zeta: the eq weight of the coordinates above its window.
let selector (side: U32.t{U32.v side < 3}) (bu: bu_t) (i: U32.t{U32.v i < 54}) (depth: U32.t{U32.v depth <= 64})
  (zeta: B.lbuffer e (U32.v depth))
: Stack e
  (requires fun h -> B.live h bu /\ B.live h zeta)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  let variables = bu.(U32.add (U32.mul side 108ul) i) in
  let index = bu.(U32.add (U32.add (U32.mul side 108ul) 54ul) i) in
  if U64.gt variables (Cast.uint32_to_uint64 depth) then zero
  else LeanVm.Layout.eq_above depth zeta (Cast.uint64_to_uint32 variables) index

(* Static forms and the side totals. *)

module LD = LeanVm.LayoutData

let block_first (side: U32.t{U32.v side < 3}) (b: U32.t) : Stack U32.t
  (requires fun _ -> True)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  if side = 0ul then (if U32.lt b 51ul then (IB.recall LD.push_first; LD.push_first.(b)) else 0ul)
  else if side = 1ul then (if U32.lt b 51ul then (IB.recall LD.pull_first; LD.pull_first.(b)) else 0ul)
  else (if U32.lt b 45ul then (IB.recall LD.count_first; LD.count_first.(b)) else 0ul)

let block_coords (side: U32.t{U32.v side < 3}) (b: U32.t) : Stack U32.t
  (requires fun _ -> True)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  if side = 0ul then (if U32.lt b 51ul then (IB.recall LD.push_count; LD.push_count.(b)) else 0ul)
  else if side = 1ul then (if U32.lt b 51ul then (IB.recall LD.pull_count; LD.pull_count.(b)) else 0ul)
  else (if U32.lt b 45ul then (IB.recall LD.count_count; LD.count_count.(b)) else 0ul)

/// Coordinate `k` of a side's blocks, in block order, on its owner's padding row.
let padding_value (side: U32.t{U32.v side < 3}) (k: U32.t) : Stack e
  (requires fun _ -> True)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  if side = 0ul then (if U32.lt k 274ul then (IB.recall LD.push_padding; LD.push_padding.(k)) else zero)
  else if side = 1ul then (if U32.lt k 274ul then (IB.recall LD.pull_padding; LD.pull_padding.(k)) else zero)
  else (if U32.lt k 45ul then (IB.recall LD.count_padding; LD.count_padding.(k)) else zero)

inline_for_extraction noextract
let factor (index: U8.t) (width: U32.t) (evals: B.lbuffer e (U32.v width)) : Stack e
  (requires fun h -> B.live h evals)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  if index = 255uy then one
  else if U32.lt (Cast.uint8_to_uint32 index) width then evals.(Cast.uint8_to_uint32 index)
  else zero

let rec terms_from (width: U32.t) (evals: B.lbuffer e (U32.v width)) (k stop: U32.t) (sum: e) : Stack e
  (requires fun h -> B.live h evals)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (if U32.v k < U32.v stop then U32.v stop - U32.v k else 0))
=
  if U32.gte k stop || U32.gte k LD.n_terms then sum
  else begin
    IB.recall LD.term_a;
    IB.recall LD.term_b;
    IB.recall LD.term_c;
    let c = LD.term_c.(k) in
    let xa = factor LD.term_a.(k) width evals in
    let xb = factor LD.term_b.(k) width evals in
    terms_from width evals (U32.add k 1ul) stop (e_add sum (e_mul c (e_mul xa xb)))
  end

/// A static form at a table's column values: `sum c * x_a * x_b`.
let form_eval (f: U32.t) (width: U32.t) (evals: B.lbuffer e (U32.v width)) : Stack e
  (requires fun h -> B.live h evals)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  if U32.gte f LD.n_forms then zero
  else begin
    IB.recall LD.form_start;
    terms_from width evals LD.form_start.(f) LD.form_start.(U32.add f 1ul) zero
  end

/// A side's tuple weight for `slot`: the sampled weights on push and pull, `[1]` on count.
let side_weight (be: be_t) (side: U32.t{U32.v side < 3}) (slot: U32.t) : Stack e
  (requires fun h -> B.live h be)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  if side = 2ul then (if slot = 0ul then one else zero)
  else if U32.lt slot 16ul then be.(U32.add o_weights slot) else zero

/// A side's beta: the sampled one on push and pull, zero on count.
let side_beta (be: be_t) (side: U32.t{U32.v side < 3}) : Stack e
  (requires fun h -> B.live h be)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  if side = 2ul then zero else be.(o_beta)

let rec padding_fingerprint (be: be_t) (side: U32.t{U32.v side < 3}) (pad: U32.t) (coords: U32.t)
  (slot: U32.t{U32.v slot <= 64}) (acc: e)
: Stack e
  (requires fun h -> B.live h be)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (64 - U32.v slot))
=
  if slot = 64ul || U32.gte slot coords then acc
  else begin
    let w = side_weight be side slot in
    let v = padding_value side (U32.add_mod pad slot) in
    padding_fingerprint be side pad coords (U32.add slot 1ul) (e_add acc (e_mul w v))
  end

type pair_e = {
  first: e;
  second: e;
}

#push-options "--z3rlimit 80 --split_queries always"

/// A side's table blocks: each block's selector, kept for the table sumcheck, and the padding rows' share, whose
/// leaves hold 1 where the forms count the padding row. Returns the selectors' sum and the padding rows' total.
let rec side_blocks_from (be: be_t) (bu: bu_t) (heights: B.lbuffer U32.t 6) (rows: B.lbuffer U64.t 6)
  (side: U32.t{U32.v side < 3}) (depth: U32.t{U32.v depth <= 63}) (b: U32.t{U32.v b <= 51}) (acc: pair_e)
: Stack pair_e
  (requires fun h -> B.live h be /\ B.live h bu /\ B.live h heights /\ B.live h rows /\
    B.all_disjoint [B.loc_buffer be; B.loc_buffer bu; B.loc_buffer heights; B.loc_buffer rows])
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer be) h0 h1)
  (decreases (51 - U32.v b))
=
  if b = 51ul || U32.gte b (side_blocks side) then acc
  else begin
    let zeta = B.sub be o_zeta (FStar.Ghost.hide depth) in
    let sel = selector side bu (U32.add (side_framework side) b) depth zeta in
    be.(U32.add (U32.add o_selectors (U32.mul side 51ul)) b) <- sel;
    let owner = block_owner side b in
    let h = heights.(owner) in
    let r = rows.(owner) in
    let pw = if U32.lte h depth then LeanVm.Multilinear.padding_weight h (B.sub be o_zeta (FStar.Ghost.hide h)) r else zero in
    let pad = U32.sub_mod (block_first side b) (block_first side 0ul) in
    let fingerprint = padding_fingerprint be side pad (block_coords side b) 0ul (side_beta be side) in
    let acc = { first = e_add acc.first sel; second = e_add acc.second (e_mul sel (e_mul pw (e_add fingerprint one))) } in
    side_blocks_from be bu heights rows side depth (U32.add b 1ul) acc
  end

let rec framework_known (be: be_t) (bu: bu_t) (side: U32.t{U32.v side < 2}) (depth: U32.t{U32.v depth <= 63})
  (f: U32.t{U32.v f <= 3}) (acc: pair_e)
: Stack pair_e
  (requires fun h -> B.live h be /\ B.live h bu /\ B.disjoint be bu)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (3 - U32.v f))
=
  if f = 3ul then acc
  else begin
    let sel = selector side bu f depth (B.sub be o_zeta (FStar.Ghost.hide depth)) in
    let fp = be.(U32.add (U32.add o_fingerprints (U32.mul 3ul side)) f) in
    let beta = side_beta be side in
    framework_known be bu side depth (U32.add f 1ul)
      { first = e_add acc.first sel; second = e_add acc.second (e_mul sel (e_add beta fp)) }
  end

/// What the tables owe one tree: the GKR value, less the framework blocks' known fingerprints, the leaves outside every
/// block (which hold 1) and the padding rows.
let side_total (be: be_t) (bu: bu_t) (heights: B.lbuffer U32.t 6) (rows: B.lbuffer U64.t 6)
  (side: U32.t{U32.v side < 3}) (depth: U32.t{U32.v depth <= 63})
: Stack e
  (requires fun h -> B.live h be /\ B.live h bu /\ B.live h heights /\ B.live h rows /\
    B.all_disjoint [B.loc_buffer be; B.loc_buffer bu; B.loc_buffer heights; B.loc_buffer rows])
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer be) h0 h1)
=
  let framework = if side = 2ul then { first = zero; second = zero } else framework_known be bu side depth 0ul { first = zero; second = zero } in
  let blocks = side_blocks_from be bu heights rows side depth 0ul { first = zero; second = zero } in
  let tree_value = be.(U32.add o_values side) in
  let ones_padding = e_add (e_add framework.first blocks.first) one in
  e_add (e_add tree_value framework.second) (e_add ones_padding blocks.second)

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

/// The bus up to the GKR: the three layouts, the fingerprint's grind, weights and beta, the GKR itself and the count
/// root's check. Returns the push side's depth, which the GKR walks.
let bus_begin (ts: transcript) (p: proof) (be: be_t) (bu: bu_t) (heights: B.lbuffer U32.t 6)
  (log_memory log_bytecode: U32.t)
: Stack result_u32
  (requires fun h -> bus_inv h ts p be /\ B.live h bu /\ B.live h heights /\
    B.all_disjoint [B.loc_buffer ts; B.loc_buffer be; B.loc_buffer bu; B.loc_buffer heights] /\
    B.loc_disjoint (B.loc_union (B.loc_buffer bu) (B.loc_buffer heights)) (LeanVm.Whir.proof_loc p))
  (ensures fun h0 r h1 -> B.modifies (B.loc_union (bus_foot ts be) (B.loc_buffer bu)) h0 h1 /\ bus_inv h1 ts p be /\
    (r.ustatus = Success ==> U32.v r.uvalue <= 63 /\ U32.v log_memory <= U32.v r.uvalue /\
      U32.v log_bytecode <= U32.v r.uvalue /\ U32.v log_bytecode + 4 <= 64))
=
  let depth = bus_layout 0ul log_memory log_bytecode heights bu in
  let _ = bus_layout 1ul log_memory log_bytecode heights bu in
  let _ = bus_layout 2ul log_memory log_bytecode heights bu in
  let h0 = ST.get () in
  if U32.gt depth max_depth || U32.gt log_memory depth || U32.gt log_bytecode depth || U32.gt log_bytecode 30ul
  then { ustatus = AnnouncedTableSizes; uvalue = 0ul }
  else begin
    let st = grind_check ts p (grinding_bits (U64.shift_left 1uL depth)) in
    if st <> Success then { ustatus = st; uvalue = 0ul }
    else begin
      samples ts 16ul (B.sub be o_weights 16ul);
      be.(o_beta) <- sample ts;
      let h1 = ST.get () in
      bus_inv_frame ts p be h0 h1;
      let root = verify_gkr ts p be depth in
      let h2 = ST.get () in
      bus_inv_frame ts p be h1 h2;
      if root.status <> Success then { ustatus = root.status; uvalue = 0ul }
      else begin
        let check = checked ts in
        if check && root.value = zero then { ustatus = BusCountZero; uvalue = 0ul }
        else { ustatus = Success; uvalue = depth }
      end
    end
  end

/// The framework blocks' committed columns, in stream order: the memory image, then each array's final count. The
/// values land in the arena; their points are zeta's prefixes.
let bus_columns (ts: transcript) (p: proof) (be: be_t) : Stack status
  (requires fun h -> bus_inv h ts p be)
  (ensures fun h0 _ h1 -> B.modifies (bus_foot ts be) h0 h1 /\ bus_inv h1 ts p be)
=
  let h0 = ST.get () in
  let st = next_scalars ts p 2ul (B.sub be o_memory 2ul) in
  let st = if st = Success then (let r = next_scalar ts p in if r.status = Success then be.(o_memory_final) <- r.value; r.status) else st in
  let st = if st = Success then (let r = next_scalar ts p in if r.status = Success then be.(o_bytecode_final) <- r.value; r.status) else st in
  let h1 = ST.get () in
  bus_inv_frame ts p be h0 h1;
  st

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

noeq type bytecode_scratch = {
  len: U32.t;
  words: B.buffer U64.t;
  low_w: B.lbuffer e 16384;
  high_w: B.lbuffer e 16384;
  tables: LeanVm.Multilinear.scaled;
}

let bytecode_live (h: HS.mem) (bc: bytecode_scratch) =
  U32.v bc.len <= 0x10000000 /\ B.live h bc.words /\ B.length bc.words == U32.v bc.len /\ not (B.g_is_null bc.words) /\
  B.live h bc.low_w /\ B.live h bc.high_w /\ B.live h bc.tables /\
  B.all_disjoint [B.loc_buffer bc.words; B.loc_buffer bc.low_w; B.loc_buffer bc.high_w; B.loc_buffer bc.tables]

let bytecode_foot (bc: bytecode_scratch) : GTot B.loc =
  B.loc_union (B.loc_buffer bc.low_w) (B.loc_union (B.loc_buffer bc.high_w) (B.loc_buffer bc.tables))

let e_eq (a b: e) : bool = a.c0 = b.c0 && a.c1 = b.c1

/// The bytecode's share of a leaf at the slot point: `dot(eq_kernel(slot_point), weights)`.
let share_weight (be: be_t) (bc: bytecode_scratch) : Stack e
  (requires fun h -> B.live h be /\ bytecode_live h bc /\
    B.loc_disjoint (B.loc_buffer be) (B.loc_union (B.loc_buffer bc.words) (bytecode_foot bc)))
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer be) (bytecode_foot bc)) h0 h1)
=
  assert_norm (pow2 4 == 16);
  LeanVm.Multilinear.eq_kernel 4ul (B.sub be o_slot 4ul) (B.sub be o_next 16ul) bc.tables;
  LeanVm.Multilinear.dot 16ul (B.sub be o_next 16ul) (B.sub be o_weights 16ul)

/// The bytecode's value at `bytecode_low || slot_point`, built at `o_x`.
let bytecode_value_at (be: be_t) (bc: bytecode_scratch) (log_bytecode: U32.t{U32.v log_bytecode <= 24}) : Stack result_e
  (requires fun h -> B.live h be /\ bytecode_live h bc /\
    B.loc_disjoint (B.loc_buffer be) (B.loc_union (B.loc_buffer bc.words) (bytecode_foot bc)))
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer be) (bytecode_foot bc)) h0 h1)
=
  let n = U32.add log_bytecode 4ul in
  B.blit be o_zeta be o_x log_bytecode;
  B.blit be o_slot be (U32.add o_x log_bytecode) 4ul;
  let words : B.lbuffer U64.t (U32.v bc.len) = bc.words in
  LeanVm.Bytecode.evaluate bc.len words n (B.sub be o_x (FStar.Ghost.hide n)) bc.low_w bc.high_w bc.tables

/// The bytecode's checks: its share of a bytecode leaf against the sumcheck's end, and the bytecode's own value at
/// `bytecode_low || slot_point`.
let bytecode_checks (be: be_t) (bc: bytecode_scratch) (log_bytecode: U32.t{U32.v log_bytecode <= 30}) (claim: e)
: Stack status
  (requires fun h -> B.live h be /\ bytecode_live h bc /\
    B.loc_disjoint (B.loc_buffer be) (B.loc_union (B.loc_buffer bc.words) (bytecode_foot bc)))
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer be) (bytecode_foot bc)) h0 h1)
=
  let h0 = ST.get () in
  let value = be.(o_bytecode_value) in
  let share = share_weight be bc in
  let h1 = ST.get () in
  assert (bytecode_live h1 bc);
  if not (e_eq (e_mul share value) claim) then BytecodeShare
  else if U32.gt log_bytecode 24ul then MultilinearSize
  else begin
    let r = bytecode_value_at be bc log_bytecode in
    if r.status <> Success then r.status else if not (e_eq r.value value) then BytecodeValue else Success
  end

/// The program's share of a bytecode leaf, then a sumcheck over the slot down to one evaluation of the bytecode.
let bus_bytecode (ts: transcript) (p: proof) (be: be_t) (bc: bytecode_scratch) (log_bytecode: U32.t{U32.v log_bytecode <= 30})
  (depth: U32.t)
: Stack status
  (requires fun h -> bus_inv h ts p be /\ bytecode_live h bc /\ U32.v log_bytecode <= U32.v depth /\ U32.v depth <= 63 /\
    B.loc_disjoint (B.loc_union (B.loc_buffer ts) (B.loc_buffer be)) (B.loc_union (B.loc_buffer bc.words) (bytecode_foot bc)))
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (bus_foot ts be) (bytecode_foot bc)) h0 h1)
=
  let h0 = ST.get () in
  let share = next_scalar ts p in
  if share.status <> Success then share.status
  else begin
    be.(o_share) <- share.value;
    let r = sumcheck ts p share.value 3ul 4ul false (B.sub be o_x 4ul) (B.sub be o_slot 4ul) (B.sub be o_poly 3ul) in
    if r.status <> Success then r.status
    else begin
      let value = next_scalar ts p in
      if value.status <> Success then value.status
      else begin
        be.(o_bytecode_value) <- value.value;
        if checked ts then bytecode_checks be bc log_bytecode r.value else Success
      end
    end
  end

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

inline_for_extraction noextract let gen : e = { c0 = 2uL; c1 = 0uL }
/// The bus's separators: state 1, memory `g`, bytecode `g^2`.
inline_for_extraction noextract let sep_mem : e = { c0 = 2uL; c1 = 0uL }
inline_for_extraction noextract let sep_bytecode : e = { c0 = 4uL; c1 = 0uL }

/// The three framework tuples a side flushes, each its coordinates weighed by the tuple weights: the boundary state
/// at `pc`, the memory image at `memory_count`, the bytecode at `bytecode_count` plus the program's share.
let framework_fingerprints (w0 w1 w2 w3 w4 memory_index bytecode_index memory0 memory1 share pc memory_count bytecode_count: e)
: e & e & e
=
  let state = e_add (e_add w0 (e_mul w1 pc)) w2 in
  let memory = e_add (e_add (e_add (e_mul w0 sep_mem) (e_mul w1 memory_index)) (e_mul w2 memory_count))
    (e_add (e_mul w3 memory0) (e_mul w4 memory1)) in
  let bytecode = e_add (e_add (e_add (e_mul w0 sep_bytecode) (e_mul w1 bytecode_index)) (e_mul w2 bytecode_count)) share in
  (state, memory, bytecode)

let store_fingerprints (be: be_t) (side: U32.t{U32.v side < 2}) (f: e & e & e) : Stack unit
  (requires fun h -> B.live h be)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer be) h0 h1)
=
  let (a, b, c) = f in
  let base = U32.add o_fingerprints (U32.mul 3ul side) in
  be.(base) <- a;
  be.(U32.add base 1ul) <- b;
  be.(U32.add base 2ul) <- c

/// Push seeds each array at count one from pc `g^0`; pull ends at the bytecode's last instruction and finalizes each
/// array with its committed final count.
let fingerprints (be: be_t) (log_memory: U32.t) (log_bytecode: U32.t{U32.v log_bytecode <= 30}) (depth: U32.t{U32.v depth <= 63})
: Stack unit
  (requires fun h -> B.live h be /\ U32.v log_memory <= U32.v depth /\ U32.v log_bytecode <= U32.v depth)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer be) h0 h1)
=
  let memory_index = LeanVm.Multilinear.index_mle log_memory (B.sub be o_zeta (FStar.Ghost.hide log_memory)) in
  let bytecode_index = LeanVm.Multilinear.index_mle log_bytecode (B.sub be o_zeta (FStar.Ghost.hide log_bytecode)) in
  let w0 = be.(o_weights) in
  let w1 = be.(U32.add o_weights 1ul) in
  let w2 = be.(U32.add o_weights 2ul) in
  let w3 = be.(U32.add o_weights 3ul) in
  let w4 = be.(U32.add o_weights 4ul) in
  let memory0 = be.(o_memory) in
  let memory1 = be.(U32.add o_memory 1ul) in
  let share = be.(o_share) in
  let memory_final = be.(o_memory_final) in
  let bytecode_final = be.(o_bytecode_final) in
  FStar.Math.Lemmas.pow2_le_compat 30 (U32.v log_bytecode);
  FStar.Math.Lemmas.pow2_lt_compat 64 30;
  FStar.UInt.shift_left_value_lemma #64 1 (U32.v log_bytecode);
  FStar.Math.Lemmas.small_mod (pow2 (U32.v log_bytecode)) (pow2 64);
  let final_pc = e_pow gen (U64.sub (U64.shift_left 1uL log_bytecode) 1uL) in
  store_fingerprints be 0ul (framework_fingerprints w0 w1 w2 w3 w4 memory_index bytecode_index memory0 memory1 share one one one);
  store_fingerprints be 1ul
    (framework_fingerprints w0 w1 w2 w3 w4 memory_index bytecode_index memory0 memory1 share final_pc memory_final bytecode_final)

let store_totals (be: be_t) (t0 t1 t2: e) : Stack unit
  (requires fun h -> B.live h be)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer be) h0 h1)
=
  be.(o_totals) <- t0;
  be.(U32.add o_totals 1ul) <- t1;
  be.(U32.add o_totals 2ul) <- t2

/// The framework fingerprints, then what the tables owe each tree.
let bus_finish (be: be_t) (bu: bu_t) (heights: B.lbuffer U32.t 6) (rows: B.lbuffer U64.t 6) (log_memory: U32.t)
  (log_bytecode: U32.t{U32.v log_bytecode <= 30}) (depth: U32.t{U32.v depth <= 63})
: Stack unit
  (requires fun h -> B.live h be /\ B.live h bu /\ B.live h heights /\ B.live h rows /\
    B.all_disjoint [B.loc_buffer be; B.loc_buffer bu; B.loc_buffer heights; B.loc_buffer rows] /\
    U32.v log_memory <= U32.v depth /\ U32.v log_bytecode <= U32.v depth)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer be) h0 h1)
=
  fingerprints be log_memory log_bytecode depth;
  let t0 = side_total be bu heights rows 0ul depth in
  let t1 = side_total be bu heights rows 1ul depth in
  let t2 = side_total be bu heights rows 2ul depth in
  store_totals be t0 t1 t2

#pop-options

(* The table sumcheck. *)

#push-options "--z3rlimit 80 --split_queries always"

let table_width (t: U32.t{U32.v t < 6}) : Stack (r:U32.t{U32.v r <= 92})
  (requires fun _ -> True)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  IB.recall LD.table_width;
  let w = LD.table_width.(t) in
  if U32.lte w 92ul then w else 0ul

/// Where table `t`'s column values sit in the arena: the widths before it, summed.
let rec table_base (t: U32.t{U32.v t <= 6}) : Stack (r:U32.t{U32.v r <= 92 * U32.v t})
  (requires fun _ -> True)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v t))
=
  if t = 0ul then 0ul else U32.add (table_base (U32.sub t 1ul)) (table_width (U32.sub t 1ul))

let rec max_height (heights: B.lbuffer U32.t 6) (t: U32.t{U32.v t <= 6}) (m: U32.t) : Stack U32.t
  (requires fun h -> B.live h heights)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (6 - U32.v t))
=
  if t = 6ul then m else (let ht = heights.(t) in max_height heights (U32.add t 1ul) (if U32.gt ht m then ht else m))

/// Table `t`'s weight at the sumcheck's point: per variable `eq(zeta_v, point_v)` below its height, and `point_v`
/// above it, where the table is the zero padding of a smaller cube.
let rec table_weight (be: be_t) (height: U32.t) (n: U32.t{U32.v n <= 30}) (v: U32.t{U32.v v <= U32.v n}) (w: e) : Stack e
  (requires fun h -> B.live h be)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v n - U32.v v))
=
  if v = n then w
  else begin
    let x = be.(U32.add o_table_point v) in
    let z = be.(U32.add o_zeta v) in
    let factor = if U32.gt height v then e_add one (e_add z x) else x in
    table_weight be height n (U32.add v 1ul) (e_mul w factor)
  end

/// The point: the challenges reversed.
let reverse_challenges (be: be_t) (n: U32.t{U32.v n <= 30}) : Stack unit
  (requires fun h -> B.live h be)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer be) h0 h1)
=
  let h0 = ST.get () in
  C.Loops.for 0ul n (fun h _ -> B.live h be /\ B.modifies (B.loc_buffer be) h0 h) (fun v ->
    be.(U32.add o_table_point v) <- be.(U32.add o_challenges (U32.sub (U32.sub n v) 1ul)))

let rec read_tables (ts: transcript) (p: proof) (be: be_t) (t: U32.t{U32.v t <= 6}) : Stack status
  (requires fun h -> bus_inv h ts p be)
  (ensures fun h0 _ h1 -> B.modifies (bus_foot ts be) h0 h1 /\ bus_inv h1 ts p be)
  (decreases (6 - U32.v t))
=
  if t = 6ul then Success
  else begin
    let h0 = ST.get () in
    let width = table_width t in
    let base = table_base t in
    if U32.gt (U32.add base width) 153ul then AnnouncedTableSizes
    else begin
      let st = next_scalars ts p width (B.sub be (U32.add o_evaluations base) (FStar.Ghost.hide width)) in
      let h1 = ST.get () in
      bus_inv_frame ts p be h0 h1;
      if st <> Success then st else read_tables ts p be (U32.add t 1ul)
    end
  end

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

let rec slots_value (be: be_t) (side: U32.t{U32.v side < 3}) (first coords: U32.t) (width: U32.t)
  (evals: B.lbuffer e (U32.v width)) (slot: U32.t{U32.v slot <= 64}) (acc: e)
: Stack e
  (requires fun h -> B.live h be /\ B.live h evals)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (64 - U32.v slot))
=
  if slot = 64ul || U32.gte slot coords then acc
  else begin
    let w = side_weight be side slot in
    let v = form_eval (U32.add_mod first slot) width evals in
    slots_value be side first coords width evals (U32.add slot 1ul) (e_add acc (e_mul w v))
  end

/// A table's form for one tree at its column values: each of the side's blocks it owns, its selector times its
/// fingerprint.
let rec form_value (be: be_t) (side: U32.t{U32.v side < 3}) (t: U32.t) (width: U32.t) (evals: B.lbuffer e (U32.v width))
  (b: U32.t{U32.v b <= 51}) (acc: e)
: Stack e
  (requires fun h -> B.live h be /\ B.live h evals)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (51 - U32.v b))
=
  if b = 51ul || U32.gte b (side_blocks side) then acc
  else if (let owner = block_owner side b in owner <> t) then form_value be side t width evals (U32.add b 1ul) acc
  else begin
    let sel = be.(U32.add (U32.add o_selectors (U32.mul side 51ul)) b) in
    let fingerprint = slots_value be side (block_first side b) (block_coords side b) width evals 0ul (side_beta be side) in
    form_value be side t width evals (U32.add b 1ul) (e_add acc (e_mul sel fingerprint))
  end

let rec constraints_value (be: be_t) (t: U32.t{U32.v t < 6}) (width: U32.t) (evals: B.lbuffer e (U32.v width))
  (cursor: U32.t) (k: U32.t{U32.v k <= 8}) (acc: e)
: Stack e
  (requires fun h -> B.live h be /\ B.live h evals)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (8 - U32.v k))
=
  IB.recall LD.constraint_first;
  IB.recall LD.constraint_count;
  let count = LD.constraint_count.(t) in
  let first = LD.constraint_first.(t) in
  if k = 8ul || U32.gte k count then acc
  else begin
    let power_index = U32.add_mod cursor k in
    let power = if U32.lt power_index 2ul then be.(U32.add o_xi power_index) else zero in
    let v = form_eval (U32.add_mod first k) width evals in
    constraints_value be t width evals cursor (U32.add k 1ul) (e_add acc (e_mul power v))
  end

/// The terminal sum: each table's weight times its constraints, each at its own power of xi, plus its three bus
/// forms at the forms' powers.
let rec terminal_from (be: be_t) (heights: B.lbuffer U32.t 6) (n: U32.t{U32.v n <= 30}) (t: U32.t{U32.v t <= 6})
  (cursor: U32.t) (acc: e)
: Stack e
  (requires fun h -> B.live h be /\ B.live h heights /\ B.disjoint be heights)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (6 - U32.v t))
=
  if t = 6ul then acc
  else begin
    let width = table_width t in
    let base = table_base t in
    if U32.gt (U32.add base width) 153ul then acc
    else begin
      let evals = B.sub be (U32.add o_evaluations base) (FStar.Ghost.hide width) in
      let weight = table_weight be heights.(t) n 0ul one in
      let constraints = constraints_value be t width evals cursor 0ul zero in
      let f0 = form_value be 0ul t width evals 0ul zero in
      let f1 = form_value be 1ul t width evals 0ul zero in
      let f2 = form_value be 2ul t width evals 0ul zero in
      let p0 = be.(U32.add o_xi 2ul) in
      let p1 = be.(U32.add o_xi 3ul) in
      let p2 = be.(U32.add o_xi 4ul) in
      let forms = e_add (e_mul p0 f0) (e_add (e_mul p1 f1) (e_mul p2 f2)) in
      IB.recall LD.constraint_count;
      let next_cursor = U32.add_mod cursor LD.constraint_count.(t) in
      terminal_from be heights n (U32.add t 1ul) next_cursor (e_add acc (e_mul weight (e_add constraints forms)))
    end
  end

/// One batched sumcheck over all six tables at the bus point, proving the target the trees' leaf claims derive and
/// that constraints vanish; then every table's column values at its point. xi's powers sit at `o_xi`: the two
/// constraint powers, then one per tree.
let table_sumcheck (ts: transcript) (p: proof) (be: be_t) (heights: B.lbuffer U32.t 6) (depth: U32.t) (target: e)
: Stack status
  (requires fun h -> bus_inv h ts p be /\ B.live h heights /\ B.disjoint be heights /\ B.disjoint ts heights)
  (ensures fun h0 _ h1 -> B.modifies (bus_foot ts be) h0 h1)
=
  let h0 = ST.get () in
  let n = max_height heights 0ul 0ul in
  if U32.gt n 30ul || U32.gt n depth then AnnouncedTableSizes
  else begin
    let r = sumcheck ts p target 4ul n false (B.sub be o_x (FStar.Ghost.hide n))
      (B.sub be o_challenges (FStar.Ghost.hide n)) (B.sub be o_poly 4ul) in
    if r.status <> Success then r.status
    else begin
      reverse_challenges be n;
      let h1 = ST.get () in
      bus_inv_frame ts p be h0 h1;
      let st = read_tables ts p be 0ul in
      if st <> Success then st
      else if checked ts then begin
        let terminal = terminal_from be heights n 0ul 0ul zero in
        if e_eq terminal r.value then Success else TableSumcheckTerminal
      end else Success
    end
  end

#pop-options
