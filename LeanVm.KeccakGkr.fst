module LeanVm.KeccakGkr

/// Keccak by GKR over its rounds: a claim on the permutation's output, `depth` layers down to openings of the
/// committed states. A claim is a weighted sum of the bits of one state per segment: the weight of bit `j` of instance
/// `i` of pack `y` in segment `m` is `eq(point, (y, m)) * weights[j] * mu[i]`. A pack is sixteen consecutive steps.
/// Ported from leanVM `crates/verifier/src/keccak.rs` at c5ee9d239.

module B = LowStar.Buffer
module IB = LowStar.ImmutableBuffer
module HS = FStar.HyperStack
module ST = FStar.HyperStack.ST
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module Cast = FStar.Int.Cast

open FStar.HyperStack.ST
open LowStar.BufferOps
open FStar.Mul
open LeanVm.Field
open LeanVm.Transcript

inline_for_extraction noextract let pack_bits = 4ul
inline_for_extraction noextract let embed_bits = 24ul
inline_for_extraction noextract let product_bits = 47ul
/// The state's bit positions: `j = z + 64 * (x + 5 * y)` is bit `z` of lane `x + 5 * y`.
inline_for_extraction noextract let bits = 1600ul
inline_for_extraction noextract let local_bits = 11ul
inline_for_extraction noextract let lane_bits = 5ul
/// A state committed every 12 rounds: two segments, a slot index of `log2_ceil(50) = 6` bits.
inline_for_extraction noextract let depth = 12ul
inline_for_extraction noextract let segments = 2ul
inline_for_extraction noextract let segment_bits = 1ul
inline_for_extraction noextract let slot_bits = 6ul

inline_for_extraction noextract
let rho_list : list U32.t = [0ul; 1ul; 62ul; 28ul; 27ul; 36ul; 44ul; 6ul; 55ul; 20ul; 3ul; 10ul; 43ul; 25ul; 39ul; 41ul; 45ul; 15ul; 21ul; 8ul; 18ul; 2ul; 61ul; 56ul; 14ul]

let rho : b:IB.libuffer U32.t 25 (Seq.seq_of_list rho_list){B.frameOf b == HS.root /\ B.recallable b} =
  assert_norm (List.Tot.length rho_list = 25);
  IB.igcmalloc_of_list HS.root rho_list

inline_for_extraction noextract
let pi_list : list U32.t = [0ul; 10ul; 20ul; 5ul; 15ul; 16ul; 1ul; 11ul; 21ul; 6ul; 7ul; 17ul; 2ul; 12ul; 22ul; 23ul; 8ul; 18ul; 3ul; 13ul; 14ul; 24ul; 9ul; 19ul; 4ul]

let pi : b:IB.libuffer U32.t 25 (Seq.seq_of_list pi_list){B.frameOf b == HS.root /\ B.recallable b} =
  assert_norm (List.Tot.length pi_list = 25);
  IB.igcmalloc_of_list HS.root pi_list

/// Sixteen bits embed in a binary polynomial of degree at most 23, and a product of two embeddings projects to the
/// AND of what they embed: each unit vector's embedding, and per bit of the projection the coefficients it is the parity of.
inline_for_extraction noextract
let rmfe_embed_list : list U32.t = [4244747ul; 8354290ul; 4935178ul; 7500812ul; 5461978ul; 1907870ul; 310894ul; 7885382ul; 621788ul; 1089150ul; 2036820ul; 2178300ul; 5045448ul; 7821168ul; 1602438ul; 8489494ul]

let rmfe_embed : b:IB.libuffer U32.t 16 (Seq.seq_of_list rmfe_embed_list){B.frameOf b == HS.root /\ B.recallable b} =
  assert_norm (List.Tot.length rmfe_embed_list = 16);
  IB.igcmalloc_of_list HS.root rmfe_embed_list

inline_for_extraction noextract
let rmfe_project_list : list U64.t = [0x1uL; 0x7fffffffffffuL; 0x274e9d3a74e9uL; 0x1d3a74e9d3a7uL; 0x65cb972e5cb9uL; 0x5cb972e5cb97uL; 0x6690aec7cd21uL; 0x5d8f9a42bb1fuL; 0x73485763e690uL; 0x3750967c6ea1uL; 0x12cf8dd4259fuL; 0x1ba84b3e3750uL; 0xad0c9f715a1uL; 0x64fb8ad0c9fuL; 0x456864fb8ad0uL; 0x400000000000uL]

let rmfe_project : b:IB.libuffer U64.t 16 (Seq.seq_of_list rmfe_project_list){B.frameOf b == HS.root /\ B.recallable b} =
  assert_norm (List.Tot.length rmfe_project_list = 16);
  IB.igcmalloc_of_list HS.root rmfe_project_list

// E arena: the first claim's weights, the current claim's, the next layer's before the transpose, the transpose's
// scratch and column sums; then each claim's mu and point, the product polynomial, the sumchecks' points and round
// polynomial, the eq tables, the openings' rows, the multilinear tables, and the output's pieces.
inline_for_extraction noextract let ke_len = 9000ul
inline_for_extraction noextract let k_w_first = 0ul
inline_for_extraction noextract let k_w = 1600ul
inline_for_extraction noextract let k_w_new = 3200ul
inline_for_extraction noextract let k_g = 4800ul
inline_for_extraction noextract let k_columns = 6400ul
inline_for_extraction noextract let k_mu_first = 6720ul
inline_for_extraction noextract let k_mu = 6736ul
inline_for_extraction noextract let k_point_first = 6752ul
inline_for_extraction noextract let k_point = 6784ul
inline_for_extraction noextract let k_point_new = 6816ul
inline_for_extraction noextract let k_product = 6848ul
inline_for_extraction noextract let k_local = 6895ul
inline_for_extraction noextract let k_t = 6906ul
inline_for_extraction noextract let k_eq_z = 6909ul
inline_for_extraction noextract let k_eq_lane = 6973ul
inline_for_extraction noextract let k_seg = 7005ul
inline_for_extraction noextract let k_slots = 7007ul
inline_for_extraction noextract let k_row = 7071ul
inline_for_extraction noextract let k_slot = 7135ul
inline_for_extraction noextract let k_low = 7141ul
inline_for_extraction noextract let k_slices = 7145ul
inline_for_extraction noextract let k_poly = 7209ul
inline_for_extraction noextract let k_lanes = 7214ul
inline_for_extraction noextract let k_samples = 7246ul
inline_for_extraction noextract let k_segment = 7251ul
inline_for_extraction noextract let k_out_point = 7252ul
inline_for_extraction noextract let k_in_point = 7290ul
inline_for_extraction noextract let k_noeq = 7328ul
inline_for_extraction noextract let k_tables = 7360ul
inline_for_extraction noextract let k_scalars = 8768ul
// Scalars: the first claim's value, the current claim's value, the output word, the committed output claim.
inline_for_extraction noextract let k_first_value = 8768ul
inline_for_extraction noextract let k_value = 8769ul
inline_for_extraction noextract let k_word = 8770ul

type ke_t = B.lbuffer e 9000

/// The transpose of theta, rho and pi on weight vectors, `<w, L(a)> = <L^T(w), a>`: from `k_w_new` into `k_w`.
let linear_transpose (ke: ke_t) : Stack unit
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ke) h0 h1)
=
  let h0 = ST.get () in
  let inv (h: HS.mem) (_: nat) = B.live h ke /\ B.modifies (B.loc_buffer ke) h0 h in
  IB.recall pi;
  IB.recall rho;
  // The weight each position of theta's output carries.
  C.Loops.for 0ul bits inv (fun j ->
    let lane = U32.div j 64ul in
    let z = U32.rem j 64ul in
    let source = U32.add (U32.mul 64ul (U32.rem pi.(lane) 25ul)) (U32.rem (U32.add z (U32.rem rho.(lane) 64ul)) 64ul) in
    ke.(U32.add k_g j) <- ke.(U32.add k_w_new source));
  B.fill (B.sub ke k_columns 320ul) zero 320ul;
  C.Loops.for 0ul bits inv (fun j ->
    let column = U32.add (U32.mul 64ul (U32.rem (U32.div j 64ul) 5ul)) (U32.rem j 64ul) in
    ke.(U32.add k_columns column) <- e_add ke.(U32.add k_columns column) ke.(U32.add k_g j));
  C.Loops.for 0ul bits inv (fun j ->
    let x = U32.rem (U32.div j 64ul) 5ul in
    let z = U32.rem j 64ul in
    let a = ke.(U32.add k_columns (U32.add (U32.mul 64ul (U32.rem (U32.add x 1ul) 5ul)) z)) in
    let b = ke.(U32.add k_columns (U32.add (U32.mul 64ul (U32.rem (U32.add x 4ul) 5ul)) (U32.rem (U32.add z 1ul) 64ul))) in
    ke.(U32.add k_w j) <- e_add ke.(U32.add k_g j) (e_add a b))

let rec embed_at (s power: e) (embedding: U32.t) (b: U32.t{U32.v b <= 24}) (sum: e) : Tot e (decreases (24 - U32.v b)) =
  if b = 24ul then sum
  else
    let sum = if U32.rem (U32.shift_right embedding b) 2ul = 1ul then e_add sum power else sum in
    embed_at s (e_mul power s) embedding (U32.add b 1ul) sum

/// The instance weights of a claim made at the polynomial point `s`: each unit vector's embedding at `s`, into `k_mu`.
let instance_weights (ke: ke_t) (s: e) : Stack unit
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ke) h0 h1)
=
  let h0 = ST.get () in
  IB.recall rmfe_embed;
  C.Loops.for 0ul 16ul (fun h _ -> B.live h ke /\ B.modifies (B.loc_buffer ke) h0 h) (fun i ->
    ke.(U32.add k_mu i) <- embed_at s one rmfe_embed.(i) 0ul zero)

/// The lane `k` columns along from `lane` in the same row.
inline_for_extraction noextract
let along_lane (lane: U32.t{U32.v lane < 25}) (k: U32.t{U32.v k < 5}) : (r:U32.t{U32.v r < 25}) =
  U32.add (U32.rem (U32.add (U32.rem lane 5ul) k) 5ul) (U32.mul 5ul (U32.div lane 5ul))

let k_inv (h: HS.mem) (ts: transcript) (p: proof) (ke: ke_t) =
  ts_inv h ts p /\ B.live h ke /\ B.disjoint ts ke /\
  B.loc_disjoint (B.loc_buffer ke) (LeanVm.Whir.proof_loc p) /\ B.loc_disjoint (B.loc_buffer ts) (LeanVm.Whir.proof_loc p)

let k_foot (ts: transcript) (ke: ke_t) : GTot B.loc = B.loc_union (B.loc_buffer ts) (B.loc_buffer ke)

let k_inv_frame (ts: transcript) (p: proof) (ke: ke_t) (h0 h1: HS.mem) : Lemma
  (requires k_inv h0 ts p ke /\ B.modifies (k_foot ts ke) h0 h1)
  (ensures k_inv h1 ts p ke)
=
  ()

#push-options "--z3rlimit 80 --split_queries always"

let rec projection_weight (ke: ke_t) (c: U32.t{U32.v c < 47}) (i: U32.t{U32.v i <= 16}) (sum: e) : Stack e
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (16 - U32.v i))
=
  if i = 16ul then sum
  else begin
    IB.recall rmfe_project;
    let bit = U64.logand (U64.shift_right rmfe_project.(i) c) 1uL in
    let sum = if bit = 1uL then e_add sum ke.(U32.add k_mu i) else sum in
    projection_weight ke c (U32.add i 1ul) sum
  end

let rec projected_from (ke: ke_t) (c: U32.t{U32.v c <= 47}) (sum: e) : Stack e
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (47 - U32.v c))
=
  if c = 47ul then sum
  else projected_from ke (U32.add c 1ul) (e_add sum (e_mul (projection_weight ke c 0ul zero) ke.(U32.add k_product c)))

let rec rc_weight (ke: ke_t) (constant: U64.t) (z: U32.t{U32.v z <= 64}) (sum: e) : Stack e
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (64 - U32.v z))
=
  if z = 64ul then sum
  else begin
    let sum = if U64.logand (U64.shift_right constant z) 1uL = 1uL then e_add sum ke.(U32.add k_w z) else sum in
    rc_weight ke constant (U32.add z 1ul) sum
  end

let rec mu_sum (ke: ke_t) (i: U32.t{U32.v i <= 16}) (sum: e) : Stack e
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (16 - U32.v i))
=
  if i = 16ul then sum else mu_sum ke (U32.add i 1ul) (e_add sum ke.(U32.add k_mu i))

/// The product polynomial carries the claim: the claim's weighted sum of the packs' unprojected chi, plus iota, which
/// flips known positions of lane 0 in every instance. `pb` is the point's pack part, its last coordinate the segment.
let product_check (ke: ke_t) (pb: U32.t{U32.v pb < 32}) (step: U32.t{U32.v step < 12}) : Stack bool
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  let projected = projected_from ke 0ul zero in
  let r = ke.(U32.add k_point pb) in
  IB.recall LeanVm.Keccak.keccak_rc;
  let rc0 = LeanVm.Keccak.keccak_rc.(U32.sub (U32.sub depth step) 1ul) in
  let rc1 = LeanVm.Keccak.keccak_rc.(U32.sub (U32.sub (U32.mul depth 2ul) step) 1ul) in
  // The segments' eq table at the segment coordinate `r`: `[1 + r, r]`.
  let iota = e_add (e_mul (e_add one r) (rc_weight ke rc0 0ul zero)) (e_mul r (rc_weight ke rc1 0ul zero)) in
  let value = ke.(k_value) in
  e_add projected (e_mul iota (mu_sum ke 0ul zero)) = value

#pop-options

inline_for_extraction noextract let k_kappa = 8771ul

#push-options "--z3rlimit 80 --split_queries always"

/// The product polynomial, and its check against the claim.
let layer_product (ts: transcript) (p: proof) (ke: ke_t) (pb: U32.t{U32.v pb < 32}) (step: U32.t{U32.v step < 12})
: Stack status
  (requires fun h -> k_inv h ts p ke)
  (ensures fun h0 _ h1 -> B.modifies (k_foot ts ke) h0 h1 /\ k_inv h1 ts p ke)
=
  let h0 = ST.get () in
  let st = next_scalars ts p product_bits (B.sub ke k_product 47ul) in
  let h1 = ST.get () in
  k_inv_frame ts p ke h0 h1;
  if st <> Success then st
  else if checked ts then (if product_check ke pb step then Success else KeccakProduct)
  else Success

/// At a random point a pack is one field element and the polynomial's value a sumcheck claim, then the sumcheck over
/// the pack and the segment.
let layer_point (ts: transcript) (p: proof) (ke: ke_t) (pb: U32.t{U32.v pb < 32}) : Stack status
  (requires fun h -> k_inv h ts p ke)
  (ensures fun h0 _ h1 -> B.modifies (k_foot ts ke) h0 h1 /\ k_inv h1 ts p ke)
=
  let h0 = ST.get () in
  let st = grind_check ts p (grinding_bits 46uL) in
  if st <> Success then st
  else begin
    let s = sample ts in
    instance_weights ke s;
    ke.(k_kappa) <- mu_sum ke 0ul zero;
    let value = LeanVm.Multilinear.poly_eval product_bits (B.sub ke k_product 47ul) s in
    let rounds = U32.add pb 1ul in
    let r = sumcheck ts p value 3ul rounds true (B.sub ke k_point (FStar.Ghost.hide rounds))
      (B.sub ke k_point_new (FStar.Ghost.hide rounds)) (B.sub ke k_poly 3ul) in
    if r.status = Success then ke.(k_value) <- r.value;
    let h1 = ST.get () in
    k_inv_frame ts p ke h0 h1;
    r.status
  end

let rec lanes_dot (ke: ke_t) (lane: U32.t{U32.v lane <= 25}) (sum: e) : Stack e
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (25 - U32.v lane))
=
  if lane = 25ul then sum
  else begin
    let weights = B.sub ke (U32.add k_w (U32.mul 64ul lane)) 64ul in
    let inner = LeanVm.Multilinear.dot 64ul (B.sub ke k_eq_z 64ul) weights in
    lanes_dot ke (U32.add lane 1ul) (e_add sum (e_mul ke.(U32.add k_eq_lane lane) inner))
  end

/// The bit position's sumcheck, `sum_j w[j] (kappa T[j] + (kappa + T[j + 1]) T[j + 2])`, then `t[k] = sum_j eq[j]
/// T[j + k]`. Leaves the sumcheck's final claim at `k_value`.
let local_sumcheck (ts: transcript) (p: proof) (ke: ke_t) : Stack status
  (requires fun h -> k_inv h ts p ke)
  (ensures fun h0 _ h1 -> B.modifies (k_foot ts ke) h0 h1 /\ k_inv h1 ts p ke)
=
  let h0 = ST.get () in
  let value = ke.(k_value) in
  let r = sumcheck ts p value 4ul local_bits false (B.sub ke k_noeq 11ul) (B.sub ke k_local 11ul) (B.sub ke k_poly 4ul) in
  let h1 = ST.get () in
  k_inv_frame ts p ke h0 h1;
  if r.status <> Success then r.status
  else begin
    ke.(k_value) <- r.value;
    let st = next_scalars ts p 3ul (B.sub ke k_t 3ul) in
    let h2 = ST.get () in
    k_inv_frame ts p ke h0 h2;
    st
  end

/// The eq tables of the bit (`local[..6]`) and of the lane (`local[6..]`).
let local_tables (ke: ke_t) : Stack unit
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ke) h0 h1)
=
  assert_norm (pow2 6 == 64);
  assert_norm (pow2 5 == 32);
  let tables = B.sub ke k_tables 1408ul in
  LeanVm.Multilinear.eq_kernel 6ul (B.sub ke k_local 6ul) (B.sub ke k_eq_z 64ul) tables;
  LeanVm.Multilinear.eq_kernel 5ul (B.sub ke (U32.add k_local 6ul) 5ul) (B.sub ke k_eq_lane 32ul) tables

/// The layer's evaluations against the sumcheck: the weights at the local point times the chi relation.
let local_check (ke: ke_t) : Stack bool
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  let kappa = ke.(k_kappa) in
  let t0 = ke.(k_t) in
  let t1 = ke.(U32.add k_t 1ul) in
  let t2 = ke.(U32.add k_t 2ul) in
  let value = ke.(k_value) in
  let at_local = lanes_dot ke 0ul zero in
  e_mul at_local (e_add (e_mul kappa t0) (e_mul (e_add kappa t1) t2)) = value

let layer_local (ts: transcript) (p: proof) (ke: ke_t) : Stack status
  (requires fun h -> k_inv h ts p ke)
  (ensures fun h0 _ h1 -> B.modifies (k_foot ts ke) h0 h1 /\ k_inv h1 ts p ke)
=
  let h0 = ST.get () in
  let st = local_sumcheck ts p ke in
  if st <> Success then st
  else begin
    local_tables ke;
    let h1 = ST.get () in
    k_inv_frame ts p ke h0 h1;
    if checked ts then (if local_check ke then Success else KeccakLayer) else Success
  end

/// The next claim from beta: its weights before the transpose, its value, its point, then the transpose. Each lane's
/// weight is computed once, into the column sums' slots, which the transpose overwrites after.
let next_claim (ke: ke_t) (pb: U32.t{U32.v pb < 32}) (beta: e) : Stack unit
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ke) h0 h1)
=
  let h0 = ST.get () in
  let inv (h: HS.mem) (_: nat) = B.live h ke /\ B.modifies (B.loc_buffer ke) h0 h in
  C.Loops.for 0ul 25ul inv (fun lane ->
    let e0 = ke.(U32.add k_eq_lane lane) in
    let e4 = ke.(U32.add k_eq_lane (along_lane lane 4ul)) in
    let e3 = ke.(U32.add k_eq_lane (along_lane lane 3ul)) in
    ke.(U32.add k_columns lane) <- e_add e0 (e_mul beta (e_add e4 (e_mul beta e3))));
  C.Loops.for 0ul bits inv (fun j ->
    let lane_weight = ke.(U32.add k_columns (U32.div j 64ul)) in
    ke.(U32.add k_w_new j) <- e_mul lane_weight ke.(U32.add k_eq_z (U32.rem j 64ul)));
  let t0 = ke.(k_t) in
  let t1 = ke.(U32.add k_t 1ul) in
  let t2 = ke.(U32.add k_t 2ul) in
  ke.(k_value) <- e_add t0 (e_mul beta (e_add t1 (e_mul beta t2)));
  B.blit (B.sub ke k_point_new 32ul) 0ul (B.sub ke k_point 32ul) 0ul (U32.add pb 1ul);
  linear_transpose ke

/// The next claim: on the state before chi through `t` and beta, then on the round's input through the linear map.
let layer_next (ts: transcript) (p: proof) (ke: ke_t) (pb: U32.t{U32.v pb < 32}) : Stack status
  (requires fun h -> k_inv h ts p ke)
  (ensures fun h0 _ h1 -> B.modifies (k_foot ts ke) h0 h1 /\ k_inv h1 ts p ke)
=
  let h0 = ST.get () in
  let st = grind_check ts p (grinding_bits 2uL) in
  if st <> Success then st
  else begin
    let beta = sample ts in
    let h1 = ST.get () in
    k_inv_frame ts p ke h0 h1;
    next_claim ke pb beta;
    let h2 = ST.get () in
    k_inv_frame ts p ke h1 h2;
    Success
  end

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

/// A claim on the states `step` layers below the committed outputs becomes one on the states a layer further down.
let verify_layer (ts: transcript) (p: proof) (ke: ke_t) (pb: U32.t{U32.v pb < 32}) (step: U32.t{U32.v step < 12})
: Stack status
  (requires fun h -> k_inv h ts p ke)
  (ensures fun h0 _ h1 -> B.modifies (k_foot ts ke) h0 h1 /\ k_inv h1 ts p ke)
=
  let st = layer_product ts p ke pb step in
  if st <> Success then st
  else begin
    let st = layer_point ts p ke pb in
    if st <> Success then st
    else begin
      let st = layer_local ts p ke in
      if st <> Success then st else layer_next ts p ke pb
    end
  end

let rec verify_layers (ts: transcript) (p: proof) (ke: ke_t) (pb: U32.t{U32.v pb < 32}) (step: U32.t{U32.v step <= 12})
: Stack status
  (requires fun h -> k_inv h ts p ke)
  (ensures fun h0 _ h1 -> B.modifies (k_foot ts ke) h0 h1 /\ k_inv h1 ts p ke)
  (decreases (12 - U32.v step))
=
  if step = 12ul then Success
  else begin
    let st = verify_layer ts p ke pb step in
    if st <> Success then st else verify_layers ts p ke pb (U32.add step 1ul)
  end

/// The row an opening leaves: at the slot point, each slot's row of 64 weighed by `eq(slot, s)`, over the states the
/// claim speaks of, segment `m` holding lane `l` at slot `25 (first + m) + l`.
let open_row (ke: ke_t) (weights point: U32.t) (pb: U32.t{U32.v pb < 32 /\ U32.v point + U32.v pb < 9000 /\
  U32.v weights + 1600 <= 9000}) (first count: U32.t{U32.v first + U32.v count <= 2})
: Stack unit
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ke) h0 h1)
=
  let r = ke.(U32.add point pb) in
  B.fill (B.sub ke k_row 64ul) zero 64ul;
  let h0 = ST.get () in
  let inv (h: HS.mem) (_: nat) = B.live h ke /\ B.modifies (B.loc_buffer ke) h0 h in
  C.Loops.for 0ul count inv (fun segment ->
    let segment_weight = if segment = 0ul then e_add one r else r in
    let h1 = ST.get () in
    C.Loops.for 0ul 25ul (fun h _ -> B.live h ke /\ B.modifies (B.loc_buffer ke) h1 h) (fun lane ->
      let scale = e_mul segment_weight ke.(U32.add k_slots (U32.add (U32.mul 25ul (U32.add first segment)) lane)) in
      let h2 = ST.get () in
      C.Loops.for 0ul 64ul (fun h _ -> B.live h ke /\ B.modifies (B.loc_buffer ke) h2 h) (fun z ->
        let w = ke.(U32.add weights (U32.add (U32.mul 64ul lane) z)) in
        ke.(U32.add k_row z) <- e_add ke.(U32.add k_row z) (e_mul scale w))))

/// A sumcheck over the slot, then the row the claim at `weights` and `point` puts on each slice there. Returns what
/// is left to match.
let open_claim (ts: transcript) (p: proof) (ke: ke_t) (weights point: U32.t)
  (pb: U32.t{U32.v pb < 32 /\ U32.v point + U32.v pb < 9000 /\ U32.v weights + 1600 <= 9000})
  (first count: U32.t{U32.v first + U32.v count <= 2}) (value: e)
: Stack result_e
  (requires fun h -> k_inv h ts p ke)
  (ensures fun h0 _ h1 -> B.modifies (k_foot ts ke) h0 h1 /\ k_inv h1 ts p ke)
=
  let h0 = ST.get () in
  let r = sumcheck ts p value 3ul slot_bits false (B.sub ke k_noeq 6ul) (B.sub ke k_slot 6ul) (B.sub ke k_poly 3ul) in
  let h1 = ST.get () in
  k_inv_frame ts p ke h0 h1;
  if r.status <> Success then r
  else begin
    assert_norm (pow2 6 == 64);
    LeanVm.Multilinear.eq_kernel 6ul (B.sub ke k_slot 6ul) (B.sub ke k_slots 64ul) (B.sub ke k_tables 1408ul);
    open_row ke weights point pb first count;
    let h2 = ST.get () in
    k_inv_frame ts p ke h1 h2;
    r
  end

#pop-options

inline_for_extraction noextract let k_committed = 8772ul

#push-options "--z3rlimit 80 --split_queries always"

/// The first claim becomes the current one.
let first_to_current (ke: ke_t) (pb: U32.t{U32.v pb < 32}) : Stack unit
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ke) h0 h1)
=
  B.blit (B.sub ke k_w_first 1600ul) 0ul (B.sub ke k_w 1600ul) 0ul 1600ul;
  B.blit (B.sub ke k_mu_first 16ul) 0ul (B.sub ke k_mu 16ul) 0ul 16ul;
  B.blit (B.sub ke k_point_first 32ul) 0ul (B.sub ke k_point 32ul) 0ul (U32.add pb 1ul);
  ke.(k_value) <- ke.(k_first_value)

/// The first claim's value, the committed outputs' claim plus the last segment's (the permutation's output:
/// `eq(segment)[1] = segment` times the lanes against the output), and its instance weights.
let first_scalars (ke: ke_t) (segment committed: e) : Stack unit
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ke) h0 h1)
=
  assert_norm (pow2 4 == 16);
  let last = e_mul segment (LeanVm.Multilinear.dot 25ul (B.sub ke k_lanes 25ul) (B.sub ke k_slices 25ul)) in
  ke.(k_committed) <- committed;
  ke.(k_first_value) <- e_add committed last;
  LeanVm.Multilinear.eq_kernel 4ul (B.sub ke k_out_point 4ul) (B.sub ke k_mu_first 16ul) (B.sub ke k_tables 1408ul)

/// The first claim's data, from the segment challenge, the lane challenges at `k_samples` and the committed outputs'
/// claim; then a copy of it as the current claim.
let first_claim_data (ke: ke_t) (log_steps: U32.t{4 <= U32.v log_steps /\ U32.v log_steps <= 30}) (segment committed: e)
: Stack unit
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ke) h0 h1)
=
  let pb = U32.sub log_steps pack_bits in
  let tables = B.sub ke k_tables 1408ul in
  assert_norm (pow2 5 == 32);
  assert_norm (pow2 4 == 16);
  B.blit (B.sub ke k_out_point 38ul) pack_bits (B.sub ke k_point_first 32ul) 0ul pb;
  ke.(U32.add k_point_first pb) <- segment;
  LeanVm.Multilinear.eq_kernel 5ul (B.sub ke k_samples 5ul) (B.sub ke k_lanes 32ul) tables;
  let h0 = ST.get () in
  C.Loops.for 0ul bits (fun h _ -> B.live h ke /\ B.modifies (B.loc_buffer ke) h0 h) (fun j ->
    let lane = ke.(U32.add k_lanes (U32.div j 64ul)) in
    ke.(U32.add k_w_first j) <- e_mul_k lane (U64.shift_left 1uL (U32.rem j 64ul)));
  first_scalars ke segment committed;
  first_to_current ke pb

/// The first claim: a random claim on every segment's output at the instance, the output lanes combined as words
/// (bit `z` of a word weighs `x^z`). The instance sits at `k_out_point`, the output lanes at `k_slices`.
let first_claim (ts: transcript) (p: proof) (ke: ke_t) (log_steps: U32.t{4 <= U32.v log_steps /\ U32.v log_steps <= 30})
: Stack status
  (requires fun h -> k_inv h ts p ke)
  (ensures fun h0 _ h1 -> B.modifies (k_foot ts ke) h0 h1 /\ k_inv h1 ts p ke)
=
  let h0 = ST.get () in
  let pb = U32.sub log_steps pack_bits in
  let st = grind_check ts p (grinding_bits 6uL) in
  if st <> Success then st
  else begin
    let segment = sample ts in
    samples ts 5ul (B.sub ke k_samples 5ul);
    let committed = next_scalar ts p in
    let h1 = ST.get () in
    k_inv_frame ts p ke h0 h1;
    if committed.status <> Success then committed.status
    else begin
      first_claim_data ke log_steps segment committed.value;
      let h2 = ST.get () in
      k_inv_frame ts p ke h1 h2;
      Success
    end
  end
#pop-options

#push-options "--z3rlimit 80 --split_queries always"

/// The committed outputs, whose instance weights are an eq already: slice 0 holds the slot's weight, the others
/// `x^z` times it. Leaves the output point `instance || slot` at `k_out_point` and the word at `k_word`.
let store_output (ke: ke_t) (word: e) (log_steps: U32.t{U32.v log_steps <= 30}) : Stack unit
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ke) h0 h1)
=
  ke.(k_word) <- word;
  B.blit (B.sub ke k_slot 6ul) 0ul (B.sub ke k_out_point 38ul) log_steps 6ul

let output_opening (ts: transcript) (p: proof) (ke: ke_t) (log_steps: U32.t{4 <= U32.v log_steps /\ U32.v log_steps <= 30})
: Stack status
  (requires fun h -> k_inv h ts p ke)
  (ensures fun h0 _ h1 -> B.modifies (k_foot ts ke) h0 h1 /\ k_inv h1 ts p ke)
=
  let pb = U32.sub log_steps pack_bits in
  let committed = ke.(k_committed) in
  let r = open_claim ts p ke k_w_first k_point_first pb 1ul 1ul committed in
  if r.status <> Success then r.status
  else begin
    let h0 = ST.get () in
    let word = next_scalar ts p in
    let h1 = ST.get () in
    k_inv_frame ts p ke h0 h1;
    if word.status <> Success then word.status
    else begin
      store_output ke word.value log_steps;
      let h2 = ST.get () in
      k_inv_frame ts p ke h1 h2;
      let row0 = ke.(k_row) in
      if checked ts then (if e_mul row0 word.value = r.value then Success else KeccakOutputOpening) else Success
    end
  end

/// The input point `low || claim point's packs || slot`, at `k_in_point`.
let input_point (ke: ke_t) (pb: U32.t{U32.v pb <= 26}) : Stack unit
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ke) h0 h1)
=
  let target = B.sub ke k_in_point 38ul in
  B.blit (B.sub ke k_low 4ul) 0ul target 0ul 4ul;
  B.blit (B.sub ke k_point 32ul) 0ul target 4ul pb;
  B.blit (B.sub ke k_slot 6ul) 0ul target (U32.add 4ul pb) 6ul

/// The input check: the instances' weights at the low point times the row against the slices.
let input_check (ke: ke_t) (value: e) : Stack bool
  (requires fun h -> B.live h ke)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer ke) h0 h1)
=
  assert_norm (pow2 4 == 16);
  let m = LeanVm.Multilinear.multilinear_eval 4ul (B.sub ke k_mu 16ul) (B.sub ke k_low 4ul) (B.sub ke k_g 16ul)
    (B.sub ke k_tables 1408ul) in
  let d = LeanVm.Multilinear.dot 64ul (B.sub ke k_row 64ul) (B.sub ke k_slices 64ul) in
  e_mul m d = value

/// The inputs: the instances of a pack first, then the slot, then the 64 slices.
let input_opening (ts: transcript) (p: proof) (ke: ke_t) (log_steps: U32.t{4 <= U32.v log_steps /\ U32.v log_steps <= 30})
: Stack status
  (requires fun h -> k_inv h ts p ke)
  (ensures fun h0 _ h1 -> B.modifies (k_foot ts ke) h0 h1 /\ k_inv h1 ts p ke)
=
  let h0 = ST.get () in
  let pb = U32.sub log_steps pack_bits in
  let value = ke.(k_value) in
  let r = sumcheck ts p value 3ul pack_bits false (B.sub ke k_noeq 4ul) (B.sub ke k_low 4ul) (B.sub ke k_poly 3ul) in
  let h1 = ST.get () in
  k_inv_frame ts p ke h0 h1;
  if r.status <> Success then r.status
  else begin
    let r2 = open_claim ts p ke k_w k_point pb 0ul 2ul r.value in
    if r2.status <> Success then r2.status
    else begin
      let st = next_scalars ts p 64ul (B.sub ke k_slices 64ul) in
      let h2 = ST.get () in
      k_inv_frame ts p ke h1 h2;
      if st <> Success then st
      else begin
        input_point ke pb;
        let h3 = ST.get () in
        k_inv_frame ts p ke h2 h3;
        if checked ts then begin
          let ok = input_check ke r2.value in
          let h4 = ST.get () in
          k_inv_frame ts p ke h3 h4;
          if ok then Success else KeccakInputOpening
        end else Success
      end
    end
  end

/// The reduction: a random claim on every segment's output at the instance, `depth` layers down to the committed
/// inputs. The caller puts the instance at `k_out_point` and the output lanes at `k_slices`. Leaves the committed
/// outputs' word at `k_word` and point at `k_out_point`, and the inputs' 64 slices at `k_slices` and point at
/// `k_in_point`, both points `log_steps + 6` long.
let verify_keccak (ts: transcript) (p: proof) (ke: ke_t) (log_steps: U32.t) : Stack status
  (requires fun h -> k_inv h ts p ke)
  (ensures fun h0 _ h1 -> B.modifies (k_foot ts ke) h0 h1)
=
  if U32.lt log_steps pack_bits || U32.gt log_steps 30ul then AnnouncedTableSizes
  else begin
    let st = first_claim ts p ke log_steps in
    if st <> Success then st
    else begin
      let st = verify_layers ts p ke (U32.sub log_steps pack_bits) 0ul in
      if st <> Success then st
      else begin
        let st = output_opening ts p ke log_steps in
        if st <> Success then st else input_opening ts p ke log_steps
      end
    end
  end

#pop-options
