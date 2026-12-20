module LeanVm.Transcript

/// Proof transport, Fiat-Shamir and Merkle openings.
/// Ported from leanVM `crates/verifier/src/transcript.rs` and `merkle.rs` at c5ee9d239.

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

/// Why a proof was rejected, `Success` when it was not.
type status =
  | Success
  | MultilinearSize
  | NotPowerOfTwo
  | StreamExhausted
  | GrindingNonce
  | MerkleOpeningMissing
  | MerkleOpeningShape
  | MerkleOpeningPosition
  | MerkleRootMismatch
  | StreamNotConsumed
  | MerkleNotConsumed
  | GkrLayer
  | BusCountZero
  | BytecodeShare
  | BytecodeValue
  | TableSumcheckTerminal
  | AnnouncedTableSizes
  | WhirShape
  | QueryCountLadder
  | InducedBasisDimensions
  | WhirFinalQuery
  | WhirTerminal
  | WhirNoTerminalLevel
  | KeccakProduct
  | KeccakLayer
  | KeccakOutputOpening
  | KeccakInputOpening
  | AnnouncedHighLimb
  | PcsInverseRate
  | CommittedSize
  | StackedClaims
  | BytecodeShape

type result_e = {
  status: status;
  value: e;
}

type result_u32 = {
  ustatus: status;
  uvalue: U32.t;
}

(* The decoded proof. *)

/// The scalar stream and the Merkle openings, flat: phase `i` is words `6 i .. 6 i + 6` of `phase_meta`, its path
/// count, tree height, leaf width, and its offsets into `indices`, `leaves` and `siblings`. Path `j` of a phase is
/// leaf `j` of the phase's leaves and siblings `j * height .. (j + 1) * height`, bottom level first, 32 bytes each.
noeq type proof = {
  stream_len: U32.t;
  stream: B.buffer e;
  n_phases: U32.t;
  phase_meta: B.buffer U32.t;
  n_paths: U32.t;
  indices: B.buffer U64.t;
  n_leaf_words: U32.t;
  leaves: B.buffer U64.t;
  n_sibling_bytes: U32.t;
  siblings: B.buffer U8.t;
}

let proof_live (h: HS.mem) (p: proof) =
  B.live h p.stream /\ B.length p.stream == U32.v p.stream_len /\
  U32.v p.n_phases <= 8 /\ B.live h p.phase_meta /\ B.length p.phase_meta == 6 * U32.v p.n_phases /\
  B.live h p.indices /\ B.length p.indices == U32.v p.n_paths /\
  B.live h p.leaves /\ B.length p.leaves == U32.v p.n_leaf_words /\
  B.live h p.siblings /\ B.length p.siblings == U32.v p.n_sibling_bytes /\
  not (B.g_is_null p.stream) /\ not (B.g_is_null p.phase_meta) /\ not (B.g_is_null p.indices) /\
  not (B.g_is_null p.leaves) /\ not (B.g_is_null p.siblings)

(* The sponge and the transcript's position, in one buffer. *)

/// Words 0..25 the Keccak state; 25..37 the waiting scalars, each `c0, c1, tag`; 37 how many wait; 38 whether a grind
/// drew the next challenge, 39..41 that challenge; 41 the stream offset; 42 the opening offset; 43 whether checks run.
type transcript = B.lbuffer U64.t 44

inline_for_extraction noextract let rate_scalars = 4ul
inline_for_extraction noextract let ds_observe = 1uL
inline_for_extraction noextract let ds_pow_nonce = 4uL

let ts_inv (h: HS.mem) (ts: transcript) (p: proof) =
  B.live h ts /\ proof_live h p

inline_for_extraction noextract
let state_of (ts: transcript) : Stack (B.lbuffer U64.t 25)
  (requires fun h -> B.live h ts)
  (ensures fun h0 s h1 -> h0 == h1 /\ s == B.gsub ts 0ul 25ul)
=
  B.sub ts 0ul 25ul

let init (ts: transcript) (fiat_shamir_iv public_input: B.lbuffer U8.t 32) (checked: bool) : Stack unit
  (requires fun h -> B.live h ts /\ B.live h fiat_shamir_iv /\ B.live h public_input /\
    B.disjoint ts fiat_shamir_iv /\ B.disjoint ts public_input)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ts) h0 h1)
=
  B.fill ts 0uL 44ul;
  ts.(0ul) <- LE.load64_le_i fiat_shamir_iv 0ul;
  ts.(1ul) <- LE.load64_le_i fiat_shamir_iv 8ul;
  ts.(2ul) <- LE.load64_le_i fiat_shamir_iv 16ul;
  ts.(3ul) <- LE.load64_le_i fiat_shamir_iv 24ul;
  ts.(4ul) <- LE.load64_le_i public_input 0ul;
  ts.(5ul) <- LE.load64_le_i public_input 8ul;
  ts.(6ul) <- LE.load64_le_i public_input 16ul;
  ts.(7ul) <- LE.load64_le_i public_input 24ul;
  LeanVm.Keccak.keccak_f (state_of ts);
  ts.(43ul) <- (if checked then 1uL else 0uL)

/// Overwrite the rate with the waiting scalars, scalar `i` over lanes `4i..4i+4`, keep the capacity, and permute.
let duplex (ts: transcript) : Stack unit
  (requires fun h -> B.live h ts)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ts) h0 h1)
=
  let waiting = ts.(37ul) in
  let n = if U64.gt waiting 4uL then 4ul else Cast.uint64_to_uint32 waiting in
  B.fill ts 0uL 16ul;
  let h0 = ST.get () in
  C.Loops.for 0ul n (fun h _ -> B.live h ts /\ B.modifies (B.loc_buffer ts) h0 h) (fun i ->
    let slot = U32.add 25ul (U32.mul 3ul i) in
    let lane = U32.mul 4ul i in
    let c0 = ts.(slot) in
    let c1 = ts.(U32.add slot 1ul) in
    let tag = ts.(U32.add slot 2ul) in
    ts.(lane) <- c0;
    ts.(U32.add lane 1ul) <- c1;
    ts.(U32.add lane 3ul) <- tag);
  LeanVm.Keccak.keccak_f (state_of ts);
  ts.(37ul) <- 0uL

let absorb (ts: transcript) (value: e) (tag: U64.t) : Stack unit
  (requires fun h -> B.live h ts)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ts) h0 h1)
=
  let waiting = ts.(37ul) in
  let n =
    if U64.gte waiting 4uL then begin duplex ts; 0ul end
    else Cast.uint64_to_uint32 waiting
  in
  let slot = U32.add 25ul (U32.mul 3ul n) in
  ts.(slot) <- value.c0;
  ts.(U32.add slot 1ul) <- value.c1;
  ts.(U32.add slot 2ul) <- tag;
  ts.(37ul) <- Cast.uint32_to_uint64 (U32.add n 1ul)

let observe (ts: transcript) (value: e) : Stack unit
  (requires fun h -> B.live h ts)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ts) h0 h1)
=
  absorb ts value ds_observe

let sample (ts: transcript) : Stack e
  (requires fun h -> B.live h ts)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ts) h0 h1)
=
  if ts.(38ul) = 1uL then begin
    ts.(38ul) <- 0uL;
    { c0 = ts.(39ul); c1 = ts.(40ul) }
  end else begin
    duplex ts;
    { c0 = ts.(0ul); c1 = ts.(1ul) }
  end

let samples (ts: transcript) (count: U32.t) (out: B.lbuffer e (U32.v count)) : Stack unit
  (requires fun h -> B.live h ts /\ B.live h out /\ B.disjoint ts out)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer ts) (B.loc_buffer out)) h0 h1)
=
  let h0 = ST.get () in
  let l = B.loc_union (B.loc_buffer ts) (B.loc_buffer out) in
  C.Loops.for 0ul count (fun h _ -> B.live h ts /\ B.live h out /\ B.modifies l h0 h) (fun i ->
    let value = sample ts in
    out.(i) <- value)

/// Absorb a grinding nonce and permute: the output's first two lanes are the next challenge, kept for `sample`, and
/// its third lane is returned, the proof of work.
let absorb_nonce (ts: transcript) (nonce: e) : Stack U64.t
  (requires fun h -> B.live h ts)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ts) h0 h1)
=
  absorb ts nonce ds_pow_nonce;
  duplex ts;
  ts.(38ul) <- 1uL;
  ts.(39ul) <- ts.(0ul);
  ts.(40ul) <- ts.(1ul);
  ts.(2ul)

let checked (ts: transcript) : Stack bool
  (requires fun h -> B.live h ts)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  ts.(43ul) = 1uL

let stream_offset (ts: transcript) : Stack U64.t
  (requires fun h -> B.live h ts)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  ts.(41ul)

(* Reading the stream. *)

let next (ts: transcript) (p: proof) : Stack result_e
  (requires fun h -> ts_inv h ts p)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ts) h0 h1)
=
  let offset = ts.(41ul) in
  if U64.gte offset (Cast.uint32_to_uint64 p.stream_len) then { status = StreamExhausted; value = zero }
  else begin
    let value = p.stream.(Cast.uint64_to_uint32 offset) in
    ts.(41ul) <- U64.add offset 1uL;
    { status = Success; value = value }
  end

let next_scalar (ts: transcript) (p: proof) : Stack result_e
  (requires fun h -> ts_inv h ts p)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ts) h0 h1)
=
  let r = next ts p in
  if r.status = Success then observe ts r.value;
  r

let rec next_scalars_from (ts: transcript) (p: proof) (count: U32.t) (out: B.lbuffer e (U32.v count))
  (i: U32.t{U32.v i <= U32.v count})
: Stack status
  (requires fun h -> ts_inv h ts p /\ B.live h out /\ B.disjoint ts out)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer ts) (B.loc_buffer out)) h0 h1)
  (decreases (U32.v count - U32.v i))
=
  if i = count then Success
  else begin
    let r = next_scalar ts p in
    if r.status <> Success then r.status
    else begin
      out.(i) <- r.value;
      next_scalars_from ts p count out (U32.add i 1ul)
    end
  end

let next_scalars (ts: transcript) (p: proof) (count: U32.t) (out: B.lbuffer e (U32.v count)) : Stack status
  (requires fun h -> ts_inv h ts p /\ B.live h out /\ B.disjoint ts out)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer ts) (B.loc_buffer out)) h0 h1)
=
  next_scalars_from ts p count out 0ul

(* Grinding. *)

/// Round-by-round target in bits.
inline_for_extraction noextract let security_bits = 125ul

/// The grind before a verifier message whose round-by-round error is `numerator / 2^128`: the fewest bits that bring
/// it to `2^-125`.
let grinding_bits (numerator: U64.t) : U32.t =
  let log = LeanVm.Multilinear.log2_ceil numerator in
  if U32.lte log 3ul then 0ul else U32.sub log 3ul

/// The nonce is absorbed with its own tag, and the permutation that draws the next challenge must leave its third
/// lane with the low `bits` bits zero. A grind of zero bits is nothing: no nonce, no permutation.
let grind_check (ts: transcript) (p: proof) (bits: U32.t) : Stack status
  (requires fun h -> ts_inv h ts p)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ts) h0 h1)
=
  if bits = 0ul then Success
  else begin
    let r = next ts p in
    if r.status <> Success then r.status
    else begin
      let pow = absorb_nonce ts r.value in
      if checked ts then begin
        let mask = if U32.gte bits 64ul then 0xFFFFFFFFFFFFFFFFuL else U64.sub_mod (U64.shift_left 1uL bits) 1uL in
        if U64.logand pow mask = 0uL then Success else GrindingNonce
      end else Success
    end
  end

(* Merkle openings. *)

inline_for_extraction noextract let max_queries = 256ul
inline_for_extraction noextract let max_leaf_words = 64ul
inline_for_extraction noextract let max_height = 32ul

let rec log2_strict_from (value: U64.t) (k: U32.t{U32.v k <= 64}) : Tot result_u32 (decreases (64 - U32.v k)) =
  if k = 64ul then { ustatus = NotPowerOfTwo; uvalue = 0ul }
  else if U64.shift_left 1uL k = value then { ustatus = Success; uvalue = k }
  else log2_strict_from value (U32.add k 1ul)

let log2_strict (value: U64.t) : result_u32 = log2_strict_from value 0ul

let rec bytes_diff (a b: B.lbuffer U8.t 32) (i: U32.t{U32.v i <= 32}) (diff: U8.t) : Stack U8.t
  (requires fun h -> B.live h a /\ B.live h b)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (32 - U32.v i))
=
  if i = 32ul then diff
  else
    let x = a.(i) in
    let y = b.(i) in
    bytes_diff a b (U32.add i 1ul) (U8.logor diff (U8.logxor x y))

let bytes_equal (a b: B.lbuffer U8.t 32) : Stack bool
  (requires fun h -> B.live h a /\ B.live h b)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  bytes_diff a b 0ul 0uy = 0uy

/// Keccak-256 of a leaf image's words, little-endian.
let hash_leaf (width: U32.t{U32.v width <= 64}) (leaf: B.lbuffer U64.t (U32.v width)) (out: B.lbuffer U8.t 32)
: Stack unit
  (requires fun h -> B.live h leaf /\ B.live h out /\ B.disjoint leaf out)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer out) h0 h1)
=
  push_frame ();
  let bytes = B.alloca 0uy 512ul in
  let h0 = ST.get () in
  C.Loops.for 0ul width (fun h _ -> B.live h bytes /\ B.live h leaf /\ B.live h out /\ B.modifies (B.loc_buffer bytes) h0 h)
    (fun j -> LE.store64_le_i bytes (U32.mul 8ul j) leaf.(j));
  LeanVm.Keccak.keccak256 (U32.mul 8ul width) (B.sub bytes 0ul (U32.mul 8ul width)) out;
  pop_frame ()

#push-options "--z3rlimit 40 --split_queries always"
/// The root one path climbs to.
let path_root (index: U64.t) (width: U32.t{U32.v width <= 64}) (leaf: B.lbuffer U64.t (U32.v width))
  (height: U32.t{U32.v height <= 32}) (siblings: B.lbuffer U8.t (32 * U32.v height)) (node: B.lbuffer U8.t 32)
: Stack unit
  (requires fun h -> B.live h leaf /\ B.live h siblings /\ B.live h node /\
    B.disjoint node leaf /\ B.disjoint node siblings)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer node) h0 h1)
=
  hash_leaf width leaf node;
  push_frame ();
  let pair = B.alloca 0uy 64ul in
  let h0 = ST.get () in
  assert (B.disjoint pair siblings /\ B.disjoint pair node);
  let l = B.loc_union (B.loc_buffer node) (B.loc_buffer pair) in
  let inv (h: HS.mem) (_: nat) =
    B.live h pair /\ B.live h node /\ B.live h siblings /\ B.modifies l h0 h /\
    B.disjoint pair siblings /\ B.disjoint pair node
  in
  C.Loops.for 0ul height inv (fun level ->
    let sibling = B.sub siblings (U32.mul 32ul level) 32ul in
    if U64.logand (U64.shift_right index level) 1uL = 0uL then begin
      B.blit node 0ul pair 0ul 32ul;
      B.blit sibling 0ul pair 32ul 32ul
    end else begin
      B.blit sibling 0ul pair 0ul 32ul;
      B.blit node 0ul pair 32ul 32ul
    end;
    LeanVm.Keccak.keccak256 64ul pair node);
  pop_frame ()
#pop-options

#push-options "--z3rlimit 60"
let rec roots_match (p: proof) (root node: B.lbuffer U8.t 32)
  (count: U32.t{U32.v count <= 256}) (width: U32.t{U32.v width <= 64}) (height: U32.t{U32.v height <= 32})
  (path_off leaf_off sib_off: U32.t) (i: U32.t{U32.v i <= U32.v count})
: Stack status
  (requires fun h -> proof_live h p /\ B.live h root /\ B.live h node /\
    U32.v path_off + U32.v count <= U32.v p.n_paths /\
    U32.v leaf_off + U32.v count * U32.v width <= U32.v p.n_leaf_words /\
    U32.v sib_off + U32.v count * (32 * U32.v height) <= U32.v p.n_sibling_bytes /\
    B.disjoint node p.leaves /\ B.disjoint node p.siblings /\ B.disjoint node root)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer node) h0 h1)
  (decreases (U32.v count - U32.v i))
=
  if i = count then Success
  else begin
    FStar.Math.Lemmas.lemma_mult_le_right (U32.v width) (U32.v i + 1) (U32.v count);
    FStar.Math.Lemmas.lemma_mult_le_right (32 * U32.v height) (U32.v i + 1) (U32.v count);
    FStar.Math.Lemmas.distributivity_add_left (U32.v i) 1 (U32.v width);
    FStar.Math.Lemmas.distributivity_add_left (U32.v i) 1 (32 * U32.v height);
    assert (U32.v i * U32.v width + U32.v width <= U32.v count * U32.v width);
    assert (U32.v i * (32 * U32.v height) + 32 * U32.v height <= U32.v count * (32 * U32.v height));
    assert (U32.v leaf_off + U32.v i * U32.v width + U32.v width <= B.length p.leaves);
    assert (U32.v sib_off + U32.v i * (32 * U32.v height) + 32 * U32.v height <= B.length p.siblings);
    let leaf = B.sub p.leaves (U32.add leaf_off (U32.mul i width)) width in
    let siblings = B.sub p.siblings (U32.add sib_off (U32.mul i (U32.mul 32ul height))) (U32.mul 32ul height) in
    let index = p.indices.(U32.add path_off i) in
    assert (B.length leaf == U32.v width);
    assert (B.length siblings == 32 * U32.v height);
    path_root index width leaf height siblings node;
    if bytes_equal node root then roots_match p root node count width height path_off leaf_off sib_off (U32.add i 1ul)
    else MerkleRootMismatch
  end
#pop-options

let rec positions_match (p: proof) (path_off: U32.t) (count: U32.t) (queries: B.lbuffer U64.t (U32.v count))
  (i: U32.t{U32.v i <= U32.v count})
: Stack bool
  (requires fun h -> proof_live h p /\ B.live h queries /\ U32.v path_off + U32.v count <= U32.v p.n_paths)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v count - U32.v i))
=
  if i = count then true
  else if p.indices.(U32.add path_off i) = queries.(i) then positions_match p path_off count queries (U32.add i 1ul)
  else false

/// Whether `count` items of `width` from `off` fit in `capacity`.
let fits (off count width capacity: U32.t) : (r:bool{r ==> U32.v off + U32.v count * U32.v width <= U32.v capacity}) =
  if U32.gt count 256ul || U32.gt width 2048ul then false
  else begin
    FStar.Math.Lemmas.lemma_mult_le_right (U32.v width) (U32.v count) 256;
    FStar.Math.Lemmas.lemma_mult_le_left 256 (U32.v width) 2048;
    let wide = U64.add (Cast.uint32_to_uint64 off)
      (U64.mul (Cast.uint32_to_uint64 count) (Cast.uint32_to_uint64 width)) in
    U64.lte wide (Cast.uint32_to_uint64 capacity)
  end

/// The leaf images at `queries`, authenticated against `root`: the offset in `p.leaves` of the phase's first leaf,
/// its leaves `leaf_words` apart. `node` is scratch.
///
/// The paths' positions and sizes must be the protocol's, which is reading the proof, as the stream's length is,
/// so a replay refuses paths that differ too.

let merkle (ts: transcript) (p: proof) (root: B.lbuffer U8.t 32) (block_length: U64.t)
  (n_queries: U32.t) (queries: B.lbuffer U64.t (U32.v n_queries)) (leaf_words: U32.t) (node: B.lbuffer U8.t 32)
: Stack result_u32
  (requires fun h -> ts_inv h ts p /\ B.live h root /\ B.live h queries /\ B.live h node /\
    B.disjoint node p.leaves /\ B.disjoint node p.siblings /\ B.disjoint node root /\ B.disjoint ts node)
  (ensures fun h0 r h1 -> B.modifies (B.loc_union (B.loc_buffer ts) (B.loc_buffer node)) h0 h1 /\
    (r.ustatus = Success ==> U32.v r.uvalue + U32.v n_queries * U32.v leaf_words <= U32.v p.n_leaf_words))
=
  let fail (s: status) : result_u32 = { ustatus = s; uvalue = 0ul } in
  let log = log2_strict block_length in
  if log.ustatus <> Success then log
  else begin
    let height = log.uvalue in
    let phase64 = ts.(42ul) in
    if U64.gte phase64 (Cast.uint32_to_uint64 p.n_phases) then fail MerkleOpeningMissing
    else begin
      ts.(42ul) <- U64.add phase64 1uL;
      let m = U32.mul 6ul (Cast.uint64_to_uint32 phase64) in
      let count = p.phase_meta.(m) in
      let phase_height = p.phase_meta.(U32.add m 1ul) in
      let width = p.phase_meta.(U32.add m 2ul) in
      let path_off = p.phase_meta.(U32.add m 3ul) in
      let leaf_off = p.phase_meta.(U32.add m 4ul) in
      let sib_off = p.phase_meta.(U32.add m 5ul) in
      if not (U32.lte count max_queries && U32.lte width max_leaf_words && U32.lte phase_height max_height &&
        fits path_off count 1ul p.n_paths && fits leaf_off count width p.n_leaf_words &&
        fits sib_off count (U32.mul 32ul phase_height) p.n_sibling_bytes)
      then fail MerkleOpeningShape
      else if not (count = 0ul || (width = leaf_words && phase_height = height)) then fail MerkleOpeningShape
      else if count <> n_queries then fail MerkleOpeningPosition
      else if not (positions_match p path_off count queries 0ul) then fail MerkleOpeningPosition
      else if checked ts then begin
        let s = roots_match p root node count width phase_height path_off leaf_off sib_off 0ul in
        if s = Success then { ustatus = Success; uvalue = leaf_off } else fail s
      end else { ustatus = Success; uvalue = leaf_off }
    end
  end

(* Sumcheck. *)

let rec sum_from (n: U32.t) (values: B.lbuffer e (U32.v n)) (i: U32.t{U32.v i <= U32.v n}) (acc: e) : Stack e
  (requires fun h -> B.live h values)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v n - U32.v i))
=
  if i = n then acc else sum_from n values (U32.add i 1ul) (e_add acc values.(i))

#push-options "--z3rlimit 40 --split_queries always"
/// The round polynomial `q(X) = c0 + c1 X + c2 X^2 + ...`, `count` coefficients, after the round's grind: the
/// round's error is the degree of the whole round polynomial, eq factor included, over `|E|`.
let sumcheck_round_poly (ts: transcript) (p: proof) (count: U32.t{2 <= U32.v count /\ U32.v count <= 64})
  (claim: e) (has_eq: bool) (eq_factor: e) (poly: B.lbuffer e (U32.v count))
: Stack status
  (requires fun h -> ts_inv h ts p /\ B.live h poly /\ B.disjoint ts poly)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer ts) (B.loc_buffer poly)) h0 h1)
=
  let s =
    if has_eq then begin
      // `(1 + r) q(0) + r q(1) == claim`: the transcript holds c1, c2, ...
      let tail = B.sub poly 1ul (U32.sub count 1ul) in
      let s = next_scalars ts p (U32.sub count 1ul) tail in
      if s = Success then poly.(0ul) <- e_add claim (e_mul eq_factor (sum_from (U32.sub count 1ul) tail 0ul zero));
      s
    end else begin
      // `q(0) + q(1) == claim`: the transcript holds c0, c2, c3, ...
      let r = next_scalar ts p in
      if r.status <> Success then r.status
      else begin
        poly.(0ul) <- r.value;
        let tail = B.sub poly 2ul (U32.sub count 2ul) in
        let s = next_scalars ts p (U32.sub count 2ul) tail in
        if s = Success then poly.(1ul) <- e_add claim (sum_from (U32.sub count 2ul) tail 0ul zero);
        s
      end
    end
  in
  if s <> Success then s
  else grind_check ts p (grinding_bits (Cast.uint32_to_uint64 (U32.sub count (if has_eq then 0ul else 1ul))))
#pop-options

let rec sumcheck_from (ts: transcript) (p: proof) (claim: e) (count: U32.t{2 <= U32.v count /\ U32.v count <= 64})
  (rounds: U32.t) (has_eq: bool) (eqs point: B.lbuffer e (U32.v rounds)) (poly: B.lbuffer e (U32.v count))
  (i: U32.t{U32.v i <= U32.v rounds})
: Stack result_e
  (requires fun h -> ts_inv h ts p /\ B.live h eqs /\ B.live h point /\ B.live h poly /\
    B.disjoint ts point /\ B.disjoint ts poly /\ B.disjoint point poly)
  (ensures fun h0 _ h1 ->
    B.modifies (B.loc_union (B.loc_buffer ts) (B.loc_union (B.loc_buffer point) (B.loc_buffer poly))) h0 h1)
  (decreases (U32.v rounds - U32.v i))
=
  if i = rounds then { status = Success; value = claim }
  else begin
    let eq_factor = if has_eq then eqs.(i) else zero in
    let s = sumcheck_round_poly ts p count claim has_eq eq_factor poly in
    if s <> Success then { status = s; value = zero }
    else begin
      let challenge = sample ts in
      point.(i) <- challenge;
      let next_claim = LeanVm.Multilinear.poly_eval count poly challenge in
      sumcheck_from ts p next_claim count rounds has_eq eqs point poly (U32.add i 1ul)
    end
  end

/// `rounds` sumcheck rounds of `count` coefficients: the challenges into `point`, and the final claim. With `has_eq`,
/// round `i` carries the eq factor `eqs[i]`. `poly` is scratch.
let sumcheck (ts: transcript) (p: proof) (claim: e) (count: U32.t{2 <= U32.v count /\ U32.v count <= 64})
  (rounds: U32.t) (has_eq: bool) (eqs point: B.lbuffer e (U32.v rounds)) (poly: B.lbuffer e (U32.v count))
: Stack result_e
  (requires fun h -> ts_inv h ts p /\ B.live h eqs /\ B.live h point /\ B.live h poly /\
    B.disjoint ts point /\ B.disjoint ts poly /\ B.disjoint point poly)
  (ensures fun h0 _ h1 ->
    B.modifies (B.loc_union (B.loc_buffer ts) (B.loc_union (B.loc_buffer point) (B.loc_buffer poly))) h0 h1)
=
  sumcheck_from ts p claim count rounds has_eq eqs point poly 0ul

/// Nothing of the proof is left unread.
let finish (ts: transcript) (p: proof) : Stack status
  (requires fun h -> ts_inv h ts p)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  if ts.(41ul) <> Cast.uint32_to_uint64 p.stream_len then StreamNotConsumed
  else if ts.(42ul) <> Cast.uint32_to_uint64 p.n_phases then MerkleNotConsumed
  else Success
