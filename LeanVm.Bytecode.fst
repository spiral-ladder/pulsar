module LeanVm.Bytecode

/// The program a proof is about: its encoding check, its Fiat-Shamir IV and its multilinear evaluation.
/// Ported from leanVM `crates/verifier/src/bytecode.rs` at c5ee9d239.
///
/// The Rust admits bytecodes of up to `2^34` words. Low* buffers have 32-bit lengths, so this port takes at most
/// `2^28` words, a preimage under 2^31 bytes.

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

inline_for_extraction noextract let max_words = 0x10000000ul
inline_for_extraction noextract let tag_len = 9ul

inline_for_extraction noextract
let tag_list : list U8.t = [0x6cuy; 0x65uy; 0x61uy; 0x6euy; 0x76uy; 0x6duy; 0x2duy; 0x76uy; 0x31uy]

/// The proof system's version, `leanvm-v1`, leading the IV's preimage.
let tag : b:IB.libuffer U8.t 9 (Seq.seq_of_list tag_list){B.frameOf b == HS.root /\ B.recallable b} =
  assert_norm (List.Tot.length tag_list = 9);
  IB.igcmalloc_of_list HS.root tag_list

(* The encoding check. *)

inline_for_extraction noextract
let slot (n: U32.t) (words: B.lbuffer U64.t (16 * U32.v n)) (s: U32.t{U32.v s < 16}) (pc: U32.t{U32.v pc < U32.v n})
: Stack U64.t
  (requires fun h -> B.live h words)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  words.(U32.add (U32.mul s n) pc)

let rec zero_from (n: U32.t) (words: B.lbuffer U64.t (16 * U32.v n)) (pc: U32.t{U32.v pc < U32.v n})
  (s: U32.t{U32.v s <= 16})
: Stack bool
  (requires fun h -> B.live h words)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (16 - U32.v s))
=
  if s = 16ul then true else if slot n words s pc <> 0uL then false else zero_from n words pc (U32.add s 1ul)

/// One instruction's slots: three zero, slot 3 one opcode's bit, and the operands its opcode admits.
let instruction_ok (n: U32.t) (words: B.lbuffer U64.t (16 * U32.v n)) (pc: U32.t{U32.v pc < U32.v n}) : Stack bool
  (requires fun h -> B.live h words)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  let s0 = slot n words 0ul pc in
  let s1 = slot n words 1ul pc in
  let s2 = slot n words 2ul pc in
  let op = slot n words 3ul pc in
  if s0 <> 0uL || s1 <> 0uL || s2 <> 0uL then false
  else if op = 8uL then begin
    // DEREF: the flags (slot 7, slot 8) are (0, 0), (1, 0) or (0, 1).
    let f7 = slot n words 7ul pc in
    let f8 = slot n words 8ul pc in
    if (f7 = 0uL && f8 = 0uL) || (f7 = 1uL && f8 = 0uL) || (f7 = 0uL && f8 = 1uL) then zero_from n words pc 9ul
    else false
  end else if op = 32uL then begin
    // KECCAK: slots 12 and 13 bits, (slot 14, slot 15) one of (0, 0), (1, 0), (1, 1).
    let s12 = slot n words 12ul pc in
    let s13 = slot n words 13ul pc in
    let s14 = slot n words 14ul pc in
    let s15 = slot n words 15ul pc in
    U64.lte s12 1uL && U64.lte s13 1uL &&
    ((s14 = 0uL && s15 = 0uL) || (s14 = 1uL && s15 = 0uL) || (s14 = 1uL && s15 = 1uL))
  end else if op = 1uL || op = 2uL || op = 4uL || op = 16uL then zero_from n words pc 7ul
  else false

let rec instructions_ok (n: U32.t) (words: B.lbuffer U64.t (16 * U32.v n)) (pc: U32.t{U32.v pc <= U32.v n})
: Stack bool
  (requires fun h -> B.live h words)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v n - U32.v pc))
=
  if pc = n then true else if not (instruction_ok n words pc) then false else instructions_ok n words (U32.add pc 1ul)

/// Whether `words` encodes a program: `2^k` instructions of 16 slots each, slot `s` of instruction `pc` at
/// `s * n + pc`, every instruction well formed.
let is_valid_encoding (len: U32.t) (words: B.lbuffer U64.t (U32.v len)) : Stack bool
  (requires fun h -> B.live h words)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  let n = U32.shift_right len 4ul in
  FStar.UInt.shift_right_value_lemma #32 (U32.v len) 4;
  assert_norm (pow2 4 == 16);
  if n = 0ul || U32.logand n (U32.sub n 1ul) <> 0ul || U32.mul n 16ul <> len || U32.gt len max_words then false
  else instructions_ok n (words <: B.lbuffer U64.t (16 * U32.v n)) 0ul

(* The Fiat-Shamir IV. *)

/// Byte `i` of the IV's preimage, the tag then the words little-endian.
let preimage_byte (len: U32.t{U32.v len <= 0x10000000}) (words: B.lbuffer U64.t (U32.v len))
  (i: U32.t{U32.v i < 9 + 8 * U32.v len})
: Stack U8.t
  (requires fun h -> B.live h words)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  if U32.lt i tag_len then begin IB.recall tag; tag.(i) end
  else begin
    let j = U32.sub i tag_len in
    let word = words.(U32.div j 8ul) in
    Cast.uint64_to_uint8 (U64.shift_right word (U32.mul 8ul (U32.rem j 8ul)))
  end

/// Bytes `from .. from + count` of the preimage into `block`, zeroing the rest.
let fill_block (len: U32.t{U32.v len <= 0x10000000}) (words: B.lbuffer U64.t (U32.v len))
  (from: U32.t) (count: U32.t{U32.v count <= 136 /\ U32.v from + U32.v count <= 9 + 8 * U32.v len})
  (block: B.lbuffer U8.t 136)
: Stack unit
  (requires fun h -> B.live h words /\ B.live h block /\ B.disjoint words block)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer block) h0 h1)
=
  B.fill block 0uy 136ul;
  let h0 = ST.get () in
  C.Loops.for 0ul count (fun h _ -> B.live h words /\ B.live h block /\ B.modifies (B.loc_buffer block) h0 h) (fun k ->
    block.(k) <- preimage_byte len words (U32.add from k))

/// The last block: the preimage's remaining `tail` bytes, the padding `0x01 ... 0x80`, then the permutation.
let absorb_tail (len: U32.t{U32.v len <= 0x10000000}) (words: B.lbuffer U64.t (U32.v len)) (start: U32.t)
  (tail: U32.t{U32.v tail < 136 /\ U32.v start + U32.v tail <= 9 + 8 * U32.v len})
  (state: B.lbuffer U64.t 25) (block: B.lbuffer U8.t 136)
: Stack unit
  (requires fun h -> B.live h words /\ B.live h state /\ B.live h block /\
    B.all_disjoint [B.loc_buffer words; B.loc_buffer state; B.loc_buffer block])
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer state) (B.loc_buffer block)) h0 h1)
=
  fill_block len words start tail block;
  block.(tail) <- U8.logxor block.(tail) 0x01uy;
  block.(135ul) <- U8.logxor block.(135ul) 0x80uy;
  LeanVm.Keccak.absorb state block;
  LeanVm.Keccak.keccak_f state

/// The digest: the state's first four lanes, little-endian.
let squeeze (state: B.lbuffer U64.t 25) (out: B.lbuffer U8.t 32) : Stack unit
  (requires fun h -> B.live h state /\ B.live h out /\ B.disjoint state out)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer out) h0 h1)
=
  let l0 = state.(0ul) in
  let l1 = state.(1ul) in
  let l2 = state.(2ul) in
  let l3 = state.(3ul) in
  LowStar.Endianness.store64_le_i out 0ul l0;
  LowStar.Endianness.store64_le_i out 8ul l1;
  LowStar.Endianness.store64_le_i out 16ul l2;
  LowStar.Endianness.store64_le_i out 24ul l3

/// `Keccak-256(TAG || words)`, little-endian words, the bytecode's Fiat-Shamir IV. `state` and `block` are scratch.
let fiat_shamir_iv (len: U32.t{U32.v len <= 0x10000000}) (words: B.lbuffer U64.t (U32.v len))
  (state: B.lbuffer U64.t 25) (block: B.lbuffer U8.t 136) (out: B.lbuffer U8.t 32)
: Stack unit
  (requires fun h -> B.live h words /\ B.live h state /\ B.live h block /\ B.live h out /\
    B.all_disjoint [B.loc_buffer words; B.loc_buffer state; B.loc_buffer block; B.loc_buffer out])
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer state) (B.loc_union (B.loc_buffer block)
    (B.loc_buffer out))) h0 h1)
=
  let bytes = U32.add tag_len (U32.mul 8ul len) in
  let blocks = U32.div bytes 136ul in
  B.fill state 0uL 25ul;
  let h0 = ST.get () in
  let l = B.loc_union (B.loc_buffer state) (B.loc_union (B.loc_buffer block) (B.loc_buffer out)) in
  let inv (h: HS.mem) (_: nat) = B.live h words /\ B.live h state /\ B.live h block /\ B.live h out /\ B.modifies l h0 h in
  C.Loops.for 0ul blocks inv (fun b ->
    LeanVm.Keccak.block_in_bounds (U32.v bytes) (U32.v b);
    fill_block len words (U32.mul b 136ul) 136ul block;
    LeanVm.Keccak.absorb state block;
    LeanVm.Keccak.keccak_f state);
  FStar.Math.Lemmas.lemma_div_mod (U32.v bytes) 136;
  let start = U32.mul blocks 136ul in
  absorb_tail len words start (U32.sub bytes start) state block;
  squeeze state out

(* The multilinear at a point. *)

/// How many low coordinates one block spans.
inline_for_extraction noextract let block_log = 14ul

let rec block_sum (words: B.buffer U64.t) (base: U32.t) (low_size: U32.t) (low_w: B.lbuffer e 16384)
  (i: U32.t{U32.v i <= U32.v low_size}) (sum: e)
: Stack e
  (requires fun h -> B.live h words /\ B.live h low_w /\ U32.v low_size <= 16384 /\
    U32.v base + U32.v low_size <= B.length words)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v low_size - U32.v i))
=
  if i = low_size then sum
  else begin
    let word = words.(U32.add base i) in
    let sum = if word = 0uL then sum else e_add sum (e_mul_k low_w.(i) word) in
    block_sum words base low_size low_w (U32.add i 1ul) sum
  end

let rec blocks_sum (words: B.buffer U64.t) (low_size high_size: U32.t) (low_w high_w: B.lbuffer e 16384)
  (b: U32.t{U32.v b <= U32.v high_size}) (sum: e)
: Stack e
  (requires fun h -> B.live h words /\ B.live h low_w /\ B.live h high_w /\
    U32.v low_size <= 16384 /\ U32.v high_size <= 16384 /\ U32.v low_size * U32.v high_size <= B.length words)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v high_size - U32.v b))
=
  if b = high_size then sum
  else begin
    FStar.Math.Lemmas.lemma_mult_le_right (U32.v low_size) (U32.v b + 1) (U32.v high_size);
    FStar.Math.Lemmas.distributivity_add_left (U32.v b) 1 (U32.v low_size);
    FStar.Math.Lemmas.swap_mul (U32.v low_size) (U32.v high_size);
    let base = U32.mul b low_size in
    let inner = block_sum words base low_size low_w 0ul zero in
    blocks_sum words low_size high_size low_w high_w (U32.add b 1ul) (e_add sum (e_mul high_w.(b) inner))
  end

#push-options "--split_queries always"
/// The bytecode's multilinear at an LSB-first `point`: the low coordinates' eq table weighs the words of a block and
/// the high coordinates' weighs the blocks. `low_w`, `high_w` and `tables` are scratch.
let evaluate (len: U32.t{U32.v len <= 0x10000000}) (words: B.lbuffer U64.t (U32.v len))
  (n: U32.t{U32.v n <= 28}) (point: B.lbuffer e (U32.v n))
  (low_w high_w: B.lbuffer e 16384) (tables: LeanVm.Multilinear.scaled)
: Stack result_e
  (requires fun h -> B.live h words /\ B.live h point /\ B.live h low_w /\ B.live h high_w /\ B.live h tables /\
    B.all_disjoint [B.loc_buffer point; B.loc_buffer low_w; B.loc_buffer high_w; B.loc_buffer tables] /\
    B.disjoint words low_w /\ B.disjoint words high_w /\ B.disjoint words tables)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer low_w) (B.loc_union (B.loc_buffer high_w)
    (B.loc_buffer tables))) h0 h1)
=
  FStar.Math.Lemmas.pow2_lt_compat 32 28;
  FStar.Math.Lemmas.pow2_le_compat 28 (U32.v n);
  let size = LeanVm.Multilinear.pow2_u32 n in
  if size <> len then { status = MultilinearSize; value = zero }
  else begin
    let low = if U32.lt n block_log then n else block_log in
    let high = U32.sub n low in
    FStar.Math.Lemmas.pow2_le_compat 14 (U32.v low);
    FStar.Math.Lemmas.pow2_le_compat 14 (U32.v high);
    FStar.Math.Lemmas.pow2_plus (U32.v low) (U32.v high);
    assert_norm (pow2 14 == 16384);
    let low_size = LeanVm.Multilinear.pow2_u32 low in
    let high_size = LeanVm.Multilinear.pow2_u32 high in
    LeanVm.Multilinear.eq_kernel low (B.sub point 0ul (FStar.Ghost.hide low)) (B.sub low_w 0ul (FStar.Ghost.hide low_size)) tables;
    LeanVm.Multilinear.eq_kernel high (B.sub point low (FStar.Ghost.hide high)) (B.sub high_w 0ul (FStar.Ghost.hide high_size)) tables;
    { status = Success; value = blocks_sum words low_size high_size low_w high_w 0ul zero }
  end
#pop-options
