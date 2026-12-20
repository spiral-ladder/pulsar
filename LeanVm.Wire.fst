module LeanVm.Wire

/// The proof's one encoding, decoded: the scalar stream, then each Merkle phase unpruned back into its paths.
/// Nothing is verified here; what is refused is anything but the one encoding of a proof within the bounds.
/// Ported from leanVM `crates/verifier/src/wire.rs` at c5ee9d239.
///
/// Every count and size is a little-endian `u32`, every word a little-endian `u64`. The stream: its length, then each
/// element as its two words. The number of phases, then each phase pruned: its queries' count and positions, in the
/// order the verifier samples them; the tree's height, the leaf width, and the row width; the leaf at each distinct
/// position, ascending, as its last row-width words, the ones before being zero in every leaf of the phase; then the
/// siblings no other path's node gives, bottom level first and left to right within a level.

module B = LowStar.Buffer
module HS = FStar.HyperStack
module ST = FStar.HyperStack.ST
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module Cast = FStar.Int.Cast
module LE = LowStar.Endianness

open FStar.HyperStack.ST
open LowStar.BufferOps
open FStar.Mul
open LeanVm.Field

inline_for_extraction noextract let max_phases = 8ul
inline_for_extraction noextract let max_queries = 256ul
inline_for_extraction noextract let max_leaf_words = 64ul
inline_for_extraction noextract let max_height = 32ul
/// The decoded proof's capacities: every phase's paths, each a full leaf and a full set of siblings.
inline_for_extraction noextract let max_paths = 2048ul
inline_for_extraction noextract let words_len = 133120ul
inline_for_extraction noextract let siblings_len = 2097152ul

/// A read's result: whether it stayed within the bytes, the value, and where the next read starts.
type read = {
  ok: bool;
  value: U64.t;
  next: U32.t;
}

inline_for_extraction noextract
let fail_read : read = { ok = false; value = 0uL; next = 0ul }

let read_u32 (len: U32.t) (bytes: B.lbuffer U8.t (U32.v len)) (off: U32.t) : Stack read
  (requires fun h -> B.live h bytes)
  (ensures fun h0 r h1 -> h0 == h1 /\ (r.ok ==> U32.v r.next <= U32.v len /\ U32.v r.next == U32.v off + 4))
=
  if U32.gt off len || U32.lt (U32.sub len off) 4ul then fail_read
  else begin
    let word = LE.load32_le_i bytes off in
    { ok = true; value = Cast.uint32_to_uint64 word; next = U32.add off 4ul }
  end

let read_u64 (len: U32.t) (bytes: B.lbuffer U8.t (U32.v len)) (off: U32.t) : Stack read
  (requires fun h -> B.live h bytes)
  (ensures fun h0 r h1 -> h0 == h1 /\ (r.ok ==> U32.v r.next <= U32.v len /\ U32.v r.next == U32.v off + 8))
=
  if U32.gt off len || U32.lt (U32.sub len off) 8ul then fail_read
  else begin
    let word = LE.load64_le_i bytes off in
    { ok = true; value = word; next = U32.add off 8ul }
  end

/// The stream: its length, then each element as its two words, into `stream`. Returns its length in `value`.
let read_stream (len: U32.t) (bytes: B.lbuffer U8.t (U32.v len)) (cap: U32.t) (stream: B.lbuffer e (U32.v cap))
: Stack read
  (requires fun h -> B.live h bytes /\ B.live h stream /\ B.disjoint bytes stream)
  (ensures fun h0 r h1 -> B.modifies (B.loc_buffer stream) h0 h1 /\
    (r.ok ==> U64.v r.value <= U32.v cap /\ U32.v r.next <= U32.v len))
=
  let n = read_u32 len bytes 0ul in
  if not n.ok || U64.gt n.value (Cast.uint32_to_uint64 cap) then fail_read
  else begin
    let count = Cast.uint64_to_uint32 n.value in
    let start = n.next in
    // Sixteen bytes an element, and at most `2^32 / 16` elements fit in the bytes at all.
    if U32.gt count 0x0FFFFFFFul || U32.lt (U32.sub len start) (U32.mul count 16ul) then fail_read
    else begin
      let h0 = ST.get () in
      C.Loops.for 0ul count (fun h _ -> B.live h bytes /\ B.live h stream /\ B.modifies (B.loc_buffer stream) h0 h)
        (fun i ->
          let at = U32.add start (U32.mul i 16ul) in
          let c0 = LE.load64_le_i bytes at in
          let c1 = LE.load64_le_i bytes (U32.add at 8ul) in
          stream.(i) <- { c0 = c0; c1 = c1 });
      { ok = true; value = n.value; next = U32.add start (U32.mul count 16ul) }
    end
  end

(* One phase. *)

// U64 scratch: the queries, the distinct positions, the current level's node positions and the next level's, then
// the distinct leaves, 64 words each.
inline_for_extraction noextract let su_len = 17408ul
inline_for_extraction noextract let s_queries = 0ul
inline_for_extraction noextract let s_positions = 256ul
inline_for_extraction noextract let s_nodes = 512ul
inline_for_extraction noextract let s_parents = 768ul
inline_for_extraction noextract let s_leaves = 1024ul
// Byte scratch: the current level's node hashes, the next level's, the distinct paths' siblings (32 levels of 32
// bytes each), each node's sibling, and a pair being hashed.
inline_for_extraction noextract let sb_len = 287296ul
inline_for_extraction noextract let b_hashes = 0ul
inline_for_extraction noextract let b_parents = 8192ul
inline_for_extraction noextract let b_siblings = 16384ul
inline_for_extraction noextract let b_node_siblings = 278528ul
inline_for_extraction noextract let b_pair = 286720ul

type su_t = B.lbuffer U64.t 17408
type sb_t = B.lbuffer U8.t 287296

/// Insert `positions[i]` into the sorted `positions[0..i]`.
let rec insert_down (su: su_t) (j: U32.t{U32.v j < 256}) : Stack unit
  (requires fun h -> B.live h su)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer su) h0 h1)
  (decreases (U32.v j))
=
  if j = 0ul then ()
  else begin
    let a = su.(U32.add s_positions (U32.sub j 1ul)) in
    let b = su.(U32.add s_positions j) in
    if U64.gt a b then begin
      su.(U32.add s_positions (U32.sub j 1ul)) <- b;
      su.(U32.add s_positions j) <- a;
      insert_down su (U32.sub j 1ul)
    end
  end

let rec dedup_from (su: su_t) (count: U32.t{U32.v count <= 256}) (i: U32.t{1 <= U32.v i /\ U32.v i <= U32.v count})
  (kept: U32.t{1 <= U32.v kept /\ U32.v kept <= U32.v i})
: Stack (r:U32.t{U32.v r <= U32.v count})
  (requires fun h -> B.live h su)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer su) h0 h1)
  (decreases (U32.v count - U32.v i))
=
  if i = count then kept
  else begin
    let last = su.(U32.add s_positions (U32.sub kept 1ul)) in
    let value = su.(U32.add s_positions i) in
    if value = last then dedup_from su count (U32.add i 1ul) kept
    else begin
      su.(U32.add s_positions kept) <- value;
      dedup_from su count (U32.add i 1ul) (U32.add kept 1ul)
    end
  end

/// Drop repeats from the sorted positions: returns how many remain.
let dedup (su: su_t) (count: U32.t{U32.v count <= 256}) : Stack (r:U32.t{U32.v r <= U32.v count})
  (requires fun h -> B.live h su)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer su) h0 h1)
=
  if count = 0ul then 0ul else dedup_from su count 1ul 1ul

/// The queries' distinct positions, ascending: returns how many.
let sort_positions (su: su_t) (count: U32.t{U32.v count <= 256}) : Stack (r:U32.t{U32.v r <= U32.v count})
  (requires fun h -> B.live h su)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer su) h0 h1)
=
  B.blit (B.sub su s_queries 256ul) 0ul (B.sub su s_positions 256ul) 0ul count;
  let h0 = ST.get () in
  C.Loops.for 0ul count (fun h _ -> B.live h su /\ B.modifies (B.loc_buffer su) h0 h) (fun i -> insert_down su i);
  dedup su count


let scratch_ok (h: HS.mem) (su: su_t) (sb: sb_t) = B.live h su /\ B.live h sb /\ B.disjoint su sb

let scratch_loc (su: su_t) (sb: sb_t) : GTot B.loc = B.loc_union (B.loc_buffer su) (B.loc_buffer sb)

#push-options "--z3rlimit 80 --split_queries always"

/// Level 0's nodes: the distinct positions, each its leaf's hash.
let hash_leaves (su: su_t) (sb: sb_t) (n: U32.t{U32.v n <= 256}) (width: U32.t{U32.v width <= 64}) : Stack unit
  (requires fun h -> scratch_ok h su sb)
  (ensures fun h0 _ h1 -> B.modifies (scratch_loc su sb) h0 h1)
=
  let h0 = ST.get () in
  C.Loops.for 0ul n (fun h _ -> scratch_ok h su sb /\ B.modifies (scratch_loc su sb) h0 h) (fun d ->
    let leaf = B.sub su (U32.add s_leaves (U32.mul 64ul d)) (FStar.Ghost.hide width) in
    LeanVm.Transcript.hash_leaf width leaf (B.sub sb (U32.add b_hashes (U32.mul 32ul d)) 32ul));
  B.blit (B.sub su s_positions 256ul) 0ul (B.sub su s_nodes 256ul) 0ul n

/// Node `i`'s sibling into `b_node_siblings`: a neighbour's hash when the neighbour is a node, else the next 32 bytes.
let node_sibling (len: U32.t) (bytes: B.lbuffer U8.t (U32.v len)) (off: U32.t) (su: su_t) (sb: sb_t)
  (n: U32.t{U32.v n <= 256}) (i: U32.t{U32.v i < U32.v n})
: Stack read
  (requires fun h -> scratch_ok h su sb /\ B.live h bytes /\ B.disjoint bytes sb /\ B.disjoint bytes su)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer sb) h0 h1)
=
  let p = su.(U32.add s_nodes i) in
  let target = B.sub sb (U32.add b_node_siblings (U32.mul 32ul i)) 32ul in
  let even = U64.rem p 2uL = 0uL in
  let has_next = U32.lt (U32.add i 1ul) n in
  let next = if has_next then su.(U32.add s_nodes (U32.add i 1ul)) else 0uL in
  let has_previous = U32.gt i 0ul in
  let previous = if has_previous then su.(U32.add s_nodes (U32.sub i 1ul)) else 0uL in
  let next_is_sibling = even && has_next && next = U64.add_mod p 1uL in
  if next_is_sibling then begin
    B.blit (B.sub sb (U32.add b_hashes (U32.mul 32ul (U32.add i 1ul))) 32ul) 0ul target 0ul 32ul;
    { ok = true; value = 0uL; next = off }
  end else begin
    let previous_is_sibling = not even && has_previous && previous = U64.sub_mod p 1uL in
    if previous_is_sibling then begin
      B.blit (B.sub sb (U32.add b_hashes (U32.mul 32ul (U32.sub i 1ul))) 32ul) 0ul target 0ul 32ul;
      { ok = true; value = 0uL; next = off }
    end else if U32.gt off len || U32.lt (U32.sub len off) 32ul then fail_read
    else begin
      B.blit bytes off target 0ul 32ul;
      { ok = true; value = 0uL; next = U32.add off 32ul }
    end
  end

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

/// Node `i`'s parent, when the node is the first of its pair among the nodes: the pair's hash, appended to the
/// parents. Returns the parents' count.
let node_parent (su: su_t) (sb: sb_t) (n: U32.t{U32.v n <= 256}) (i: U32.t{U32.v i < U32.v n})
  (n_parents: U32.t{U32.v n_parents <= U32.v i})
: Stack (r:U32.t{U32.v r <= U32.v i + 1})
  (requires fun h -> scratch_ok h su sb)
  (ensures fun h0 _ h1 -> B.modifies (scratch_loc su sb) h0 h1)
=
  let p = su.(U32.add s_nodes i) in
  let previous = if U32.gt i 0ul then su.(U32.add s_nodes (U32.sub i 1ul)) else 0uL in
  let first = i = 0ul || U64.shift_right previous 1ul <> U64.shift_right p 1ul in
  if not first then n_parents
  else begin
    let node = B.sub sb (U32.add b_hashes (U32.mul 32ul i)) 32ul in
    let sibling = B.sub sb (U32.add b_node_siblings (U32.mul 32ul i)) 32ul in
    let pair = B.sub sb b_pair 64ul in
    if U64.rem p 2uL = 0uL then begin
      B.blit node 0ul pair 0ul 32ul;
      B.blit sibling 0ul pair 32ul 32ul
    end else begin
      B.blit sibling 0ul pair 0ul 32ul;
      B.blit node 0ul pair 32ul 32ul
    end;
    LeanVm.Keccak.keccak256 64ul pair (B.sub sb (U32.add b_parents (U32.mul 32ul n_parents)) 32ul);
    su.(U32.add s_parents n_parents) <- U64.shift_right p 1ul;
    U32.add n_parents 1ul
  end

let rec level_from (len: U32.t) (bytes: B.lbuffer U8.t (U32.v len)) (su: su_t) (sb: sb_t) (n: U32.t{U32.v n <= 256})
  (i: U32.t{U32.v i <= U32.v n}) (off: U32.t) (n_parents: U32.t{U32.v n_parents <= U32.v i})
: Stack read
  (requires fun h -> scratch_ok h su sb /\ B.live h bytes /\ B.disjoint bytes sb /\ B.disjoint bytes su)
  (ensures fun h0 r h1 -> B.modifies (scratch_loc su sb) h0 h1 /\ (r.ok ==> U64.v r.value <= U32.v n))
  (decreases (U32.v n - U32.v i))
=
  if i = n then { ok = true; value = Cast.uint32_to_uint64 n_parents; next = off }
  else begin
    let r = node_sibling len bytes off su sb n i in
    if not r.ok then fail_read
    else begin
      let n_parents = node_parent su sb n i n_parents in
      level_from len bytes su sb n (U32.add i 1ul) r.next n_parents
    end
  end

let rec find_node (su: su_t) (n: U32.t{U32.v n <= 256}) (target: U64.t) (k: U32.t{U32.v k <= U32.v n}) : Stack U32.t
  (requires fun h -> B.live h su)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v n - U32.v k))
=
  if k = n then k else if su.(U32.add s_nodes k) = target then k else find_node su n target (U32.add k 1ul)

/// Each distinct path's sibling at `level`: the sibling of the node its position climbs to.
let record_siblings (su: su_t) (sb: sb_t) (n_positions n: U32.t{U32.v n_positions <= 256 /\ U32.v n <= 256})
  (level: U32.t{U32.v level < 32})
: Stack unit
  (requires fun h -> scratch_ok h su sb)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer sb) h0 h1)
=
  let h0 = ST.get () in
  C.Loops.for 0ul n_positions (fun h _ -> scratch_ok h su sb /\ B.modifies (B.loc_buffer sb) h0 h) (fun d ->
    let target = U64.shift_right su.(U32.add s_positions d) level in
    let k = find_node su n target 0ul in
    if U32.lt k n then
      B.blit (B.sub sb (U32.add b_node_siblings (U32.mul 32ul k)) 32ul) 0ul
        (B.sub sb (U32.add b_siblings (U32.mul 1024ul d)) 1024ul) (U32.mul 32ul level) 32ul)

/// The next level's nodes become the current ones.
let climb (su: su_t) (sb: sb_t) (n_parents: U32.t{U32.v n_parents <= 256}) : Stack unit
  (requires fun h -> scratch_ok h su sb)
  (ensures fun h0 _ h1 -> B.modifies (scratch_loc su sb) h0 h1)
=
  B.blit (B.sub su s_parents 256ul) 0ul (B.sub su s_nodes 256ul) 0ul n_parents;
  B.blit (B.sub sb b_parents 8192ul) 0ul (B.sub sb b_hashes 8192ul) 0ul (U32.mul 32ul n_parents)

/// Level by level, the nodes the paths climb through: their siblings, read where no other path's node gives them.
let rec unprune (len: U32.t) (bytes: B.lbuffer U8.t (U32.v len)) (su: su_t) (sb: sb_t)
  (n_positions: U32.t{U32.v n_positions <= 256}) (height: U32.t{U32.v height <= 32})
  (level: U32.t{U32.v level <= U32.v height}) (n: U32.t{U32.v n <= 256}) (off: U32.t)
: Stack read
  (requires fun h -> scratch_ok h su sb /\ B.live h bytes /\ B.disjoint bytes sb /\ B.disjoint bytes su)
  (ensures fun h0 _ h1 -> B.modifies (scratch_loc su sb) h0 h1)
  (decreases (U32.v height - U32.v level))
=
  if level = height then { ok = true; value = 0uL; next = off }
  else begin
    let r = level_from len bytes su sb n 0ul off 0ul in
    if not r.ok then fail_read
    else begin
      record_siblings su sb n_positions n level;
      let n_parents = Cast.uint64_to_uint32 r.value in
      climb su sb n_parents;
      unprune len bytes su sb n_positions height (U32.add level 1ul) n_parents r.next
    end
  end

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

let rec read_queries (len: U32.t) (bytes: B.lbuffer U8.t (U32.v len)) (su: su_t) (count: U32.t{U32.v count <= 256})
  (j: U32.t{U32.v j <= U32.v count}) (off: U32.t)
: Stack read
  (requires fun h -> B.live h bytes /\ B.live h su /\ B.disjoint bytes su)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer su) h0 h1)
  (decreases (U32.v count - U32.v j))
=
  if j = count then { ok = true; value = 0uL; next = off }
  else begin
    let r = read_u32 len bytes off in
    if not r.ok then fail_read
    else begin
      su.(U32.add s_queries j) <- r.value;
      read_queries len bytes su count (U32.add j 1ul) r.next
    end
  end

/// The distinct leaves: each its zero prefix, then its row's words.
let read_rows (len: U32.t) (bytes: B.lbuffer U8.t (U32.v len)) (su: su_t) (n: U32.t{U32.v n <= 256})
  (width: U32.t{U32.v width <= 64}) (row: U32.t{U32.v row <= U32.v width}) (off: U32.t)
: Stack read
  (requires fun h -> B.live h bytes /\ B.live h su /\ B.disjoint bytes su)
  (ensures fun h0 r h1 -> B.modifies (B.loc_buffer su) h0 h1)
=
  let need = U32.mul (U32.mul n row) 8ul in
  if U32.gt off len || U32.lt (U32.sub len off) need then fail_read
  else begin
    let h0 = ST.get () in
    C.Loops.for 0ul n (fun h _ -> B.live h bytes /\ B.live h su /\ B.modifies (B.loc_buffer su) h0 h) (fun d ->
      let leaf = U32.add s_leaves (U32.mul 64ul d) in
      B.fill (B.sub su leaf 64ul) 0uL 64ul;
      let h1 = ST.get () in
      C.Loops.for 0ul row (fun h _ -> B.live h bytes /\ B.live h su /\ B.modifies (B.loc_buffer su) h1 h) (fun w ->
        let at = U32.add off (U32.mul 8ul (U32.add (U32.mul d row) w)) in
        FStar.Math.Lemmas.lemma_mult_le_right (U32.v row) (U32.v d + 1) (U32.v n);
        let word = LE.load64_le_i bytes at in
        su.(U32.add leaf (U32.add (U32.sub width row) w)) <- word));
    { ok = true; value = 0uL; next = U32.add off need }
  end

let rec rows_start_nonzero (su: su_t) (n: U32.t{U32.v n <= 256}) (index: U32.t{U32.v index < 64}) (d: U32.t{U32.v d <= U32.v n})
: Stack bool
  (requires fun h -> B.live h su)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v n - U32.v d))
=
  if d = n then false
  else if su.(U32.add s_leaves (U32.add (U32.mul 64ul d) index)) <> 0uL then true
  else rows_start_nonzero su n index (U32.add d 1ul)

let rec find_position (su: su_t) (n: U32.t{U32.v n <= 256}) (q: U64.t) (k: U32.t{U32.v k <= U32.v n}) : Stack U32.t
  (requires fun h -> B.live h su)
  (ensures fun h0 r h1 -> h0 == h1 /\ U32.v r <= U32.v n)
  (decreases (U32.v n - U32.v k))
=
  if k = n then k else if su.(U32.add s_positions k) = q then k else find_position su n q (U32.add k 1ul)

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

type words_t = B.lbuffer U64.t 133120
type siblings_t = B.lbuffer U8.t 2097152

let out_ok (h: HS.mem) (su: su_t) (sb: sb_t) (words: words_t) (sib: siblings_t) =
  B.live h su /\ B.live h sb /\ B.live h words /\ B.live h sib /\
  B.all_disjoint [B.loc_buffer su; B.loc_buffer sb; B.loc_buffer words; B.loc_buffer sib]

let out_loc (su: su_t) (sb: sb_t) (words: words_t) (sib: siblings_t) : GTot B.loc =
  B.loc_union (B.loc_union (B.loc_buffer su) (B.loc_buffer sb)) (B.loc_union (B.loc_buffer words) (B.loc_buffer sib))

/// Each query's path in query order: its position, its leaf and its siblings, a repeated query repeated. Indices sit
/// in `words[0..2048]`, leaves from `words[2048]`.
let write_paths (su: su_t) (sb: sb_t) (words: words_t) (sib: siblings_t) (count n: U32.t{U32.v count <= 256 /\ U32.v n <= 256})
  (width: U32.t{U32.v width <= 64}) (height: U32.t{U32.v height <= 32}) (path_off leaf_off sib_off: U32.t{
    U32.v path_off + U32.v count <= 2048 /\ U32.v leaf_off + U32.v count * U32.v width <= 131072 /\
    U32.v sib_off + U32.v count * (32 * U32.v height) <= 2097152})
: Stack unit
  (requires fun h -> out_ok h su sb words sib)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer words) (B.loc_buffer sib)) h0 h1)
=
  let h0 = ST.get () in
  let l = B.loc_union (B.loc_buffer words) (B.loc_buffer sib) in
  C.Loops.for 0ul count (fun h _ -> out_ok h su sb words sib /\ B.modifies l h0 h) (fun j ->
    FStar.Math.Lemmas.lemma_mult_le_right (U32.v width) (U32.v j + 1) (U32.v count);
    FStar.Math.Lemmas.lemma_mult_le_right (32 * U32.v height) (U32.v j + 1) (U32.v count);
    FStar.Math.Lemmas.distributivity_add_left (U32.v j) 1 (U32.v width);
    FStar.Math.Lemmas.distributivity_add_left (U32.v j) 1 (32 * U32.v height);
    let q = su.(U32.add s_queries j) in
    words.(U32.add path_off j) <- q;
    let d = find_position su n q 0ul in
    if U32.lt d n then begin
      B.blit (B.sub su (U32.add s_leaves (U32.mul 64ul d)) 64ul) 0ul
        (B.sub words 2048ul 131072ul) (U32.add leaf_off (U32.mul j width)) width;
      B.blit (B.sub sb (U32.add b_siblings (U32.mul 1024ul d)) 1024ul) 0ul
        sib (U32.add sib_off (U32.mul j (U32.mul 32ul height))) (U32.mul 32ul height)
    end)

/// One phase's sizes after decoding.
type phase_read = {
  pok: bool;
  pnext: U32.t;
  pcount: U32.t;
  pheight: U32.t;
  pwidth: U32.t;
  pdistinct: U32.t;
}

inline_for_extraction noextract
let phase_fail : phase_read = { pok = false; pnext = 0ul; pcount = 0ul; pheight = 0ul; pwidth = 0ul; pdistinct = 0ul }

/// A phase's header up to the leaf width: its queries, the tree's height and the leaf width, checked against the
/// bounds. The row width follows.
let phase_header (len: U32.t) (bytes: B.lbuffer U8.t (U32.v len)) (su: su_t) (off: U32.t) : Stack phase_read
  (requires fun h -> B.live h bytes /\ B.live h su /\ B.disjoint bytes su)
  (ensures fun h0 r h1 -> B.modifies (B.loc_buffer su) h0 h1 /\
    (r.pok ==> U32.v r.pcount <= 256 /\ U32.v r.pheight <= 32 /\ U32.v r.pwidth <= 64))
=
  let c = read_u32 len bytes off in
  if not c.ok || U64.gt c.value 256uL then phase_fail
  else begin
    let count = Cast.uint64_to_uint32 c.value in
    let q = read_queries len bytes su count 0ul c.next in
    if not q.ok then phase_fail
    else begin
      let height = read_u32 len bytes q.next in
      let width = if height.ok then read_u32 len bytes height.next else fail_read in
      if not width.ok || U64.gt height.value 32uL || U64.gt width.value 64uL then phase_fail
      else { pok = true; pnext = width.next; pcount = count; pheight = Cast.uint64_to_uint32 height.value;
        pwidth = Cast.uint64_to_uint32 width.value; pdistinct = 0ul }
    end
  end

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

/// The distinct leaves and the paths' nodes: the row width, the positions, the rows, then the siblings.
let phase_body (len: U32.t) (bytes: B.lbuffer U8.t (U32.v len)) (su: su_t) (sb: sb_t) (hd: phase_read{
  hd.pok /\ U32.v hd.pcount <= 256 /\ U32.v hd.pheight <= 32 /\ U32.v hd.pwidth <= 64})
: Stack phase_read
  (requires fun h -> scratch_ok h su sb /\ B.live h bytes /\ B.disjoint bytes sb /\ B.disjoint bytes su)
  (ensures fun h0 r h1 -> B.modifies (scratch_loc su sb) h0 h1 /\ (r.pok ==> U32.v r.pdistinct <= 256 /\
    r.pcount == hd.pcount /\ r.pheight == hd.pheight /\ r.pwidth == hd.pwidth))
=
  let row = read_u32 len bytes hd.pnext in
  if not row.ok || U64.gt row.value (Cast.uint32_to_uint64 hd.pwidth) then phase_fail
  else begin
    let row_words = Cast.uint64_to_uint32 row.value in
    let n = sort_positions su hd.pcount in
    let last = if U32.gt n 0ul then su.(U32.add s_positions (U32.sub n 1ul)) else 0uL in
    let fits_tree = if hd.pheight = 32ul then U64.lt last 0x100000000uL else U64.shift_right last hd.pheight = 0uL in
    if n = 0ul || not fits_tree then phase_fail
    else begin
      let rows = read_rows len bytes su n hd.pwidth row_words row.next in
      if not rows.ok then phase_fail
      else if (if U32.gt row_words 0ul then not (rows_start_nonzero su n (U32.sub hd.pwidth row_words) 0ul) else false)
      then phase_fail
      else begin
        hash_leaves su sb n hd.pwidth;
        let r = unprune len bytes su sb n hd.pheight 0ul n rows.next in
        if not r.ok then phase_fail
        else { hd with pnext = r.next; pok = true; pdistinct = n }
      end
    end
  end

/// One phase, appended to the decoded paths from `path_off`, `leaf_off` and `sib_off`.
let read_phase (len: U32.t) (bytes: B.lbuffer U8.t (U32.v len)) (su: su_t) (sb: sb_t) (words: words_t)
  (sib: siblings_t) (off path_off leaf_off sib_off: U32.t)
: Stack phase_read
  (requires fun h -> out_ok h su sb words sib /\ B.live h bytes /\
    B.loc_disjoint (B.loc_buffer bytes) (out_loc su sb words sib))
  (ensures fun h0 _ h1 -> B.modifies (out_loc su sb words sib) h0 h1)
=
  let hd = phase_header len bytes su off in
  if not hd.pok then phase_fail
  else begin
    let body = phase_body len bytes su sb hd in
    let wide (x: U32.t) : U64.t = Cast.uint32_to_uint64 x in
    let count = wide hd.pcount in
    if not body.pok ||
      U64.gt (U64.add (wide path_off) count) 2048uL ||
      U64.gt (U64.add (wide leaf_off) (U64.mul count (wide hd.pwidth))) 131072uL ||
      U64.gt (U64.add (wide sib_off) (U64.mul count (U64.mul 32uL (wide hd.pheight)))) 2097152uL
    then phase_fail
    else begin
      write_paths su sb words sib hd.pcount body.pdistinct hd.pwidth hd.pheight path_off leaf_off sib_off;
      body
    end
  end

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

/// What decoding leaves: whether the bytes were exactly one proof's encoding, then the sizes the `proof` record takes.
type decoded = {
  dok: bool;
  dstream: U32.t;
  dphases: U32.t;
  dpaths: U32.t;
  dleaf_words: U32.t;
  dsib_bytes: U32.t;
}

inline_for_extraction noextract
let decode_fail : decoded = { dok = false; dstream = 0ul; dphases = 0ul; dpaths = 0ul; dleaf_words = 0ul; dsib_bytes = 0ul }

let store_meta (meta: B.lbuffer U32.t 48) (ph: U32.t{U32.v ph < 8}) (count height width path_off leaf_off sib_off: U32.t)
: Stack unit
  (requires fun h -> B.live h meta)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer meta) h0 h1)
=
  let m = U32.mul 6ul ph in
  meta.(m) <- count;
  meta.(U32.add m 1ul) <- height;
  meta.(U32.add m 2ul) <- width;
  meta.(U32.add m 3ul) <- path_off;
  meta.(U32.add m 4ul) <- leaf_off;
  meta.(U32.add m 5ul) <- sib_off

let all_loc (su: su_t) (sb: sb_t) (words: words_t) (sib: siblings_t) (meta: B.lbuffer U32.t 48) : GTot B.loc =
  B.loc_union (out_loc su sb words sib) (B.loc_buffer meta)

let rec phases_from (len: U32.t) (bytes: B.lbuffer U8.t (U32.v len)) (su: su_t) (sb: sb_t) (words: words_t)
  (sib: siblings_t) (meta: B.lbuffer U32.t 48) (n: U32.t{U32.v n <= 8}) (ph: U32.t{U32.v ph <= U32.v n})
  (off path_off leaf_off sib_off: U32.t)
: Stack decoded
  (requires fun h -> out_ok h su sb words sib /\ B.live h bytes /\ B.live h meta /\
    B.loc_disjoint (B.loc_buffer bytes) (all_loc su sb words sib meta) /\
    B.loc_disjoint (B.loc_buffer meta) (out_loc su sb words sib))
  (ensures fun h0 _ h1 -> B.modifies (all_loc su sb words sib meta) h0 h1)
  (decreases (U32.v n - U32.v ph))
=
  if ph = n then
    { dok = off = len; dstream = 0ul; dphases = n; dpaths = path_off; dleaf_words = leaf_off; dsib_bytes = sib_off }
  else begin
    let r = read_phase len bytes su sb words sib off path_off leaf_off sib_off in
    if not r.pok || U32.gt r.pcount 256ul || U32.gt r.pwidth 64ul || U32.gt r.pheight 32ul then decode_fail
    else begin
      store_meta meta ph r.pcount r.pheight r.pwidth path_off leaf_off sib_off;
      let next_path = U32.add_mod path_off r.pcount in
      let next_leaf = U32.add_mod leaf_off (U32.mul r.pcount r.pwidth) in
      let next_sib = U32.add_mod sib_off (U32.mul r.pcount (U32.mul 32ul r.pheight)) in
      phases_from len bytes su sb words sib meta n (U32.add ph 1ul) r.pnext next_path next_leaf next_sib
    end
  end

/// The proof `bytes` encode, into the caller's buffers: the stream into `stream`, each phase's six words into `meta`,
/// path indices into `words[0..2048]` and leaves from `words[2048]`, siblings into `sib`. `dok` is false unless the
/// bytes are exactly one proof's encoding.
let decode (len: U32.t) (bytes: B.lbuffer U8.t (U32.v len)) (cap: U32.t) (stream: B.lbuffer e (U32.v cap))
  (meta: B.lbuffer U32.t 48) (words: words_t) (sib: siblings_t) (su: su_t) (sb: sb_t)
: Stack decoded
  (requires fun h -> out_ok h su sb words sib /\ B.live h bytes /\ B.live h meta /\ B.live h stream /\
    B.loc_disjoint (B.loc_buffer bytes) (B.loc_union (B.loc_buffer stream) (all_loc su sb words sib meta)) /\
    B.loc_disjoint (B.loc_buffer meta) (out_loc su sb words sib) /\
    B.loc_disjoint (B.loc_buffer stream) (all_loc su sb words sib meta))
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer stream) (all_loc su sb words sib meta)) h0 h1)
=
  let s = read_stream len bytes cap stream in
  if not s.ok then decode_fail
  else begin
    let phases = read_u32 len bytes s.next in
    if not phases.ok || U64.gt phases.value 8uL then decode_fail
    else begin
      let r = phases_from len bytes su sb words sib meta (Cast.uint64_to_uint32 phases.value) 0ul phases.next 0ul 0ul 0ul in
      { r with dstream = Cast.uint64_to_uint32 s.value }
    end
  end

#pop-options
