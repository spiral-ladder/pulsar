module LeanVm.Whir

/// WHIR opening.
/// Ported from leanVM `crates/verifier/src/whir.rs` at c5ee9d239.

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

inline_for_extraction noextract let min_log_inv_rate = 1ul
inline_for_extraction noextract let max_log_inv_rate = 4ul
inline_for_extraction noextract let min_stacked_log = 16ul
inline_for_extraction noextract let max_stacked_log = 30ul
/// Level 0's fold count, which is also the number of lanes a level-0 leaf holds, `2^INITIAL_FOLDING_FACTOR`.
inline_for_extraction noextract let initial_folding_factor = 6ul
inline_for_extraction noextract let subsequent_folding_factor = 4ul
inline_for_extraction noextract let rs_domain_initial_reduction_factor = 3ul
inline_for_extraction noextract let rs_domain_subsequent_reduction_factor = 1ul
/// Folding stops once at most this many variables remain: the final level is sent in clear.
inline_for_extraction noextract let residual_max_log = 5ul
inline_for_extraction noextract let query_grinding_bits = 17ul
inline_for_extraction noextract let fold_grinding_bits = 7ul
inline_for_extraction noextract let ood_grinding_bits = 15ul
/// The most levels a ladder has, at `log_n = 30`.
inline_for_extraction noextract let max_levels = 6ul

inline_for_extraction noextract
let queries_list : list U32.t = [230ul; 60ul; 42ul; 0ul; 0ul; 0ul; 225ul; 58ul; 38ul; 0ul; 0ul; 0ul; 222ul; 57ul; 35ul; 0ul; 0ul; 0ul; 220ul; 56ul; 34ul; 0ul; 0ul; 0ul; 219ul; 55ul; 33ul; 27ul; 0ul; 0ul; 218ul; 55ul; 32ul; 25ul; 0ul; 0ul; 218ul; 55ul; 32ul; 24ul; 0ul; 0ul; 218ul; 55ul; 32ul; 23ul; 0ul; 0ul; 218ul; 55ul; 32ul; 23ul; 20ul; 0ul; 218ul; 55ul; 32ul; 23ul; 19ul; 0ul; 218ul; 55ul; 32ul; 23ul; 18ul; 0ul; 218ul; 55ul; 32ul; 23ul; 18ul; 0ul; 218ul; 55ul; 32ul; 23ul; 18ul; 16ul; 218ul; 55ul; 32ul; 23ul; 18ul; 15ul; 218ul; 55ul; 32ul; 23ul; 18ul; 15ul; 112ul; 47ul; 35ul; 0ul; 0ul; 0ul; 111ul; 46ul; 32ul; 0ul; 0ul; 0ul; 110ul; 45ul; 31ul; 0ul; 0ul; 0ul; 110ul; 45ul; 29ul; 0ul; 0ul; 0ul; 109ul; 44ul; 29ul; 24ul; 0ul; 0ul; 109ul; 44ul; 28ul; 23ul; 0ul; 0ul; 109ul; 44ul; 28ul; 22ul; 0ul; 0ul; 109ul; 44ul; 28ul; 21ul; 0ul; 0ul; 109ul; 44ul; 28ul; 21ul; 18ul; 0ul; 109ul; 44ul; 28ul; 21ul; 17ul; 0ul; 109ul; 44ul; 28ul; 21ul; 17ul; 0ul; 109ul; 44ul; 28ul; 21ul; 17ul; 0ul; 109ul; 44ul; 28ul; 21ul; 17ul; 15ul; 109ul; 44ul; 28ul; 21ul; 17ul; 15ul; 109ul; 44ul; 28ul; 21ul; 17ul; 15ul; 74ul; 39ul; 30ul; 0ul; 0ul; 0ul; 74ul; 38ul; 28ul; 0ul; 0ul; 0ul; 73ul; 37ul; 27ul; 0ul; 0ul; 0ul; 73ul; 37ul; 26ul; 0ul; 0ul; 0ul; 73ul; 37ul; 25ul; 22ul; 0ul; 0ul; 73ul; 37ul; 25ul; 20ul; 0ul; 0ul; 73ul; 37ul; 25ul; 20ul; 0ul; 0ul; 73ul; 37ul; 25ul; 19ul; 0ul; 0ul; 73ul; 37ul; 25ul; 19ul; 17ul; 0ul; 73ul; 37ul; 25ul; 19ul; 16ul; 0ul; 73ul; 37ul; 25ul; 19ul; 16ul; 0ul; 73ul; 37ul; 25ul; 19ul; 16ul; 0ul; 73ul; 37ul; 25ul; 19ul; 16ul; 15ul; 73ul; 37ul; 25ul; 19ul; 16ul; 14ul; 73ul; 37ul; 25ul; 19ul; 16ul; 15ul; 56ul; 33ul; 27ul; 0ul; 0ul; 0ul; 55ul; 32ul; 25ul; 0ul; 0ul; 0ul; 55ul; 32ul; 24ul; 0ul; 0ul; 0ul; 55ul; 32ul; 23ul; 0ul; 0ul; 0ul; 55ul; 32ul; 23ul; 20ul; 0ul; 0ul; 55ul; 32ul; 23ul; 19ul; 0ul; 0ul; 55ul; 32ul; 23ul; 18ul; 0ul; 0ul; 55ul; 32ul; 23ul; 18ul; 0ul; 0ul; 55ul; 32ul; 23ul; 18ul; 16ul; 0ul; 55ul; 32ul; 23ul; 18ul; 15ul; 0ul; 55ul; 32ul; 23ul; 18ul; 15ul; 0ul; 55ul; 32ul; 23ul; 18ul; 15ul; 0ul; 55ul; 32ul; 23ul; 18ul; 15ul; 14ul; 55ul; 32ul; 23ul; 18ul; 16ul; 14ul; 55ul; 32ul; 23ul; 18ul; 16ul; 14ul]

/// The tabulated query counts, six slots for each rate and stacked size, rate major, zero past the ladder's levels.
let whir_queries : b:IB.libuffer U32.t 360 (Seq.seq_of_list queries_list){B.frameOf b == HS.root /\ B.recallable b} =
  assert_norm (List.Tot.length queries_list = 360);
  IB.igcmalloc_of_list HS.root queries_list

inline_for_extraction noextract
let levels_list : list U32.t = [3ul; 3ul; 3ul; 3ul; 4ul; 4ul; 4ul; 4ul; 5ul; 5ul; 5ul; 5ul; 6ul; 6ul; 6ul; 3ul; 3ul; 3ul; 3ul; 4ul; 4ul; 4ul; 4ul; 5ul; 5ul; 5ul; 5ul; 6ul; 6ul; 6ul; 3ul; 3ul; 3ul; 3ul; 4ul; 4ul; 4ul; 4ul; 5ul; 5ul; 5ul; 5ul; 6ul; 6ul; 6ul; 3ul; 3ul; 3ul; 3ul; 4ul; 4ul; 4ul; 4ul; 5ul; 5ul; 5ul; 5ul; 6ul; 6ul; 6ul]

/// How many levels each rate and stacked size tabulates.
let whir_levels : b:IB.libuffer U32.t 60 (Seq.seq_of_list levels_list){B.frameOf b == HS.root /\ B.recallable b} =
  assert_norm (List.Tot.length levels_list = 60);
  IB.igcmalloc_of_list HS.root levels_list

/// The ladder: each level's fold count and rate, from `levels` on.
let rec ladder (folds rates: B.lbuffer U32.t 6) (levels: U32.t{1 <= U32.v levels /\ U32.v levels <= 6})
  (remaining: U32.t) (last_rate: U32.t) (last_fold: U32.t{4 <= U32.v last_fold /\ U32.v last_fold <= 6})
: Stack U32.t
  (requires fun h -> B.live h folds /\ B.live h rates /\ B.disjoint folds rates /\
    4 * (U32.v levels - 1) + U32.v remaining <= 24 /\ U32.v last_rate <= 6 * U32.v levels)
  (ensures fun h0 r h1 -> B.modifies (B.loc_union (B.loc_buffer folds) (B.loc_buffer rates)) h0 h1 /\
    1 <= U32.v r /\ U32.v r <= 6)
  (decreases (U32.v remaining))
=
  if U32.lte remaining residual_max_log then levels
  else begin
    let reduction = if levels = 1ul then rs_domain_initial_reduction_factor else rs_domain_subsequent_reduction_factor in
    let rate = U32.sub (U32.add last_rate last_fold) reduction in
    folds.(levels) <- subsequent_folding_factor;
    rates.(levels) <- rate;
    ladder folds rates (U32.add levels 1ul) (U32.sub remaining subsequent_folding_factor) rate subsequent_folding_factor
  end

/// The opening shape at this size and rate: each level's fold count and rate, and the number of levels.
let derive_config (log_n log_inv_rate: U32.t) (folds rates: B.lbuffer U32.t 6) : Stack result_u32
  (requires fun h -> B.live h folds /\ B.live h rates /\ B.disjoint folds rates)
  (ensures fun h0 r h1 -> B.modifies (B.loc_union (B.loc_buffer folds) (B.loc_buffer rates)) h0 h1 /\
    (r.ustatus = Success ==> 1 <= U32.v r.uvalue /\ U32.v r.uvalue <= 6 /\
      16 <= U32.v log_n /\ U32.v log_n <= 30 /\ 1 <= U32.v log_inv_rate /\ U32.v log_inv_rate <= 4))
=
  if U32.lt log_inv_rate min_log_inv_rate || U32.gt log_inv_rate max_log_inv_rate ||
    U32.lt log_n min_stacked_log || U32.gt log_n max_stacked_log
  then { ustatus = WhirShape; uvalue = 0ul }
  else begin
    IB.recall whir_levels;
    let tabulated = whir_levels.(U32.add (U32.mul (U32.sub log_inv_rate 1ul) 15ul) (U32.sub log_n 16ul)) in
    folds.(0ul) <- initial_folding_factor;
    rates.(0ul) <- log_inv_rate;
    let levels = ladder folds rates 1ul (U32.sub log_n initial_folding_factor) log_inv_rate initial_folding_factor in
    if tabulated = levels then { ustatus = Success; uvalue = levels } else { ustatus = QueryCountLadder; uvalue = 0ul }
  end

/// The tabulated query count of `level`.
let level_queries (log_n: U32.t{16 <= U32.v log_n /\ U32.v log_n <= 30})
  (log_inv_rate: U32.t{1 <= U32.v log_inv_rate /\ U32.v log_inv_rate <= 4}) (level: U32.t{U32.v level < 6})
: Stack U32.t
  (requires fun _ -> True)
  (ensures fun h0 _ h1 -> h0 == h1)
=
  IB.recall whir_queries;
  whir_queries.(U32.add (U32.add (U32.mul (U32.sub log_inv_rate 1ul) 90ul) (U32.mul (U32.sub log_n 16ul) 6ul)) level)

(* Subspace polynomials. *)

/// The subspace polynomials' normalizers for `log_n` variables, `log_n + 1` of them; those of a smaller size are a
/// prefix. The subspaces are spanned by powers of x, so every one lies in K. `layer` is scratch.
let subspace_roots (log_n: U32.t{U32.v log_n <= 30}) (roots: B.lbuffer U64.t 31) (layer: B.lbuffer U64.t 30)
: Stack unit
  (requires fun h -> B.live h roots /\ B.live h layer /\ B.disjoint roots layer)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer roots) (B.loc_buffer layer)) h0 h1)
=
  let h0 = ST.get () in
  let l = B.loc_union (B.loc_buffer roots) (B.loc_buffer layer) in
  roots.(0ul) <- 1uL;
  C.Loops.for 0ul log_n (fun h _ -> B.live h roots /\ B.live h layer /\ B.modifies l h0 h) (fun i ->
    layer.(i) <- U64.shift_left 1uL (U32.add i 1ul));
  C.Loops.for 0ul log_n (fun h _ -> B.live h roots /\ B.live h layer /\ B.modifies l h0 h) (fun step ->
    let root = roots.(step) in
    let h1 = ST.get () in
    C.Loops.for step log_n (fun h _ -> B.live h roots /\ B.live h layer /\ B.modifies l h1 h) (fun i ->
      let value = layer.(i) in
      layer.(i) <- U64.logxor (k_square value) (k_mul root value));
    roots.(U32.add step 1ul) <- layer.(step))

let subspace_inverses (log_n: U32.t{U32.v log_n <= 30}) (roots inverses: B.lbuffer U64.t 31) : Stack unit
  (requires fun h -> B.live h roots /\ B.live h inverses /\ B.disjoint roots inverses)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer inverses) h0 h1)
=
  let h0 = ST.get () in
  C.Loops.for 0ul (U32.add log_n 1ul) (fun h _ -> B.live h roots /\ B.live h inverses /\ B.modifies (B.loc_buffer inverses) h0 h)
    (fun i -> inverses.(i) <- k_inv roots.(i))

let rec subspace_at_from (mu: U32.t{U32.v mu <= 30}) (roots inverses what: B.lbuffer U64.t 31) (i: U32.t{U32.v i <= U32.v mu + 1})
  (basis: U64.t)
: Stack unit
  (requires fun h -> B.live h roots /\ B.live h inverses /\ B.live h what /\ B.disjoint what roots /\ B.disjoint what inverses)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer what) h0 h1)
  (decreases (U32.v mu + 1 - U32.v i))
=
  if i = U32.add mu 1ul then ()
  else begin
    let root = roots.(i) in
    what.(i) <- k_mul basis inverses.(i);
    subspace_at_from mu roots inverses what (U32.add i 1ul) (U64.logxor (k_square basis) (k_mul root basis))
  end

/// `What_i(x)` for `i <= mu`, by `W_(i+1) = W_i^2 + W_i(beta_i) W_i`.
let subspace_at (mu: U32.t{U32.v mu <= 30}) (roots inverses what: B.lbuffer U64.t 31) (x: U64.t) : Stack unit
  (requires fun h -> B.live h roots /\ B.live h inverses /\ B.live h what /\ B.disjoint what roots /\ B.disjoint what inverses)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer what) h0 h1)
=
  subspace_at_from mu roots inverses what 0ul x

(* The novel basis and row folding. *)

let rec novel_grow (count: U32.t{U32.v count <= 64}) (mu: U32.t{U32.v mu <= 30}) (what: B.lbuffer U64.t 31)
  (basis: B.lbuffer U64.t 128) (len: U32.t{1 <= U32.v len /\ U32.v len <= 127}) (i: U32.t)
: Stack status
  (requires fun h -> B.live h what /\ B.live h basis /\ B.disjoint what basis)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer basis) h0 h1)
  (decreases (128 - U32.v len))
=
  if U32.gte len count then Success
  else if U32.gt i mu then WhirShape
  else begin
    let value = what.(i) in
    let h0 = ST.get () in
    C.Loops.for 0ul len (fun h _ -> B.live h what /\ B.live h basis /\ B.modifies (B.loc_buffer basis) h0 h) (fun j ->
      basis.(U32.add len j) <- k_mul basis.(j) value);
    novel_grow count mu what basis (U32.mul 2ul len) (U32.add i 1ul)
  end

let rec novel_sum (count: U32.t{U32.v count <= 64}) (coefficients: B.lbuffer e (U32.v count)) (basis: B.lbuffer U64.t 128)
  (c: U32.t{U32.v c <= U32.v count}) (sum: e)
: Stack e
  (requires fun h -> B.live h coefficients /\ B.live h basis)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v count - U32.v c))
=
  if c = count then sum else novel_sum count coefficients basis (U32.add c 1ul) (e_add sum (e_mul_k coefficients.(c) basis.(c)))

/// `P(x) = sum_c p_c X_c(x)`, `p` the coefficients in the novel basis, `X_c(x) = prod_(i: c_i = 1) What_i(x)` from
/// `what`, `mu + 1` of them. `basis` is scratch.
let novel_eval (count: U32.t{U32.v count <= 64}) (coefficients: B.lbuffer e (U32.v count)) (mu: U32.t{U32.v mu <= 30})
  (what: B.lbuffer U64.t 31) (basis: B.lbuffer U64.t 128)
: Stack result_e
  (requires fun h -> B.live h coefficients /\ B.live h what /\ B.live h basis /\ B.disjoint what basis)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer basis) h0 h1)
=
  basis.(0ul) <- 1uL;
  let s = novel_grow count mu what basis 1ul 0ul in
  if s <> Success then { status = s; value = zero }
  else { status = Success; value = novel_sum count coefficients basis 0ul zero }

/// An opened row's lanes in eq_kernel order: level 0's leaf image reversed, every deeper level's words paired.
let load_lanes (level0: bool) (lanes: U32.t{U32.v lanes <= 64}) (width: U32.t)
  (row: B.lbuffer U64.t (U32.v width)) (values: B.lbuffer e 64)
: Stack unit
  (requires fun h -> B.live h row /\ B.live h values /\
    U32.v width == (if level0 then U32.v lanes else 2 * U32.v lanes))
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer values) h0 h1)
=
  let h0 = ST.get () in
  C.Loops.for 0ul lanes (fun h _ -> B.live h row /\ B.live h values /\ B.modifies (B.loc_buffer values) h0 h) (fun i ->
    if level0 then values.(i) <- e_of_k row.(U32.sub (U32.sub lanes 1ul) i)
    else values.(i) <- { c0 = row.(U32.mul 2ul i); c1 = row.(U32.add (U32.mul 2ul i) 1ul) })

/// One opened row, folded at its domain point `x` round by round as the prover folds the lanes, `F` and `G` the
/// lanes `2m` and `2m + 1`: `P = G + (alpha + beta X) F`.
let fold_row (fold: U32.t{U32.v fold <= 6}) (values: B.lbuffer e 64) (x: U64.t) (alphas betas: B.lbuffer e 6)
: Stack e
  (requires fun h -> B.live h values /\ B.live h alphas /\ B.live h betas /\
    B.disjoint values alphas /\ B.disjoint values betas)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer values) h0 h1)
=
  let h0 = ST.get () in
  let inv (h: HS.mem) (_: nat) = B.live h values /\ B.live h alphas /\ B.live h betas /\ B.modifies (B.loc_buffer values) h0 h in
  C.Loops.for 0ul fold inv (fun r ->
    let half = LeanVm.Multilinear.pow2_u32 (U32.sub (U32.sub fold r) 1ul) in
    FStar.Math.Lemmas.pow2_le_compat 5 (U32.v fold - U32.v r - 1);
    assert_norm (pow2 5 == 32);
    let affine = e_add alphas.(r) (e_mul_k betas.(r) x) in
    let h1 = ST.get () in
    C.Loops.for 0ul half (fun h _ -> B.live h values /\ B.live h alphas /\ B.live h betas /\ B.modifies (B.loc_buffer values) h1 h)
      (fun i ->
        let f = values.(U32.mul 2ul i) in
        let g = values.(U32.add (U32.mul 2ul i) 1ul) in
        values.(i) <- e_add g (e_mul affine f)));
  values.(0ul)

(* Queries. *)

/// Bits `shift..shift + 64` of the 128-bit `c0 + 2^64 c1`.
inline_for_extraction noextract
let bits_at (value: e) (shift: U32.t{U32.v shift < 128}) : U64.t =
  if shift = 0ul then value.c0
  else if U32.lt shift 64ul then U64.logor (U64.shift_right value.c0 shift) (U64.shift_left value.c1 (U32.sub 64ul shift))
  else U64.shift_right value.c1 (U32.sub shift 64ul)

let rec sample_chunks (count: U32.t{U32.v count <= 256}) (out: B.lbuffer U64.t (U32.v count)) (word: e)
  (depth: U32.t{1 <= U32.v depth /\ U32.v depth <= 64}) (mask: U64.t) (chunks: U32.t{U32.v chunks * U32.v depth <= 128})
  (chunk: U32.t{U32.v chunk <= U32.v chunks}) (filled: U32.t{U32.v filled + U32.v chunks - U32.v chunk <= U32.v count})
: Stack unit
  (requires fun h -> B.live h out)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer out) h0 h1)
  (decreases (U32.v chunks - U32.v chunk))
=
  if chunk = chunks then ()
  else begin
    FStar.Math.Lemmas.lemma_mult_le_right (U32.v depth) (U32.v chunk + 1) (U32.v chunks);
    let shift = U32.mul chunk depth in
    out.(filled) <- U64.logand (bits_at word shift) mask;
    sample_chunks count out word depth mask chunks (U32.add chunk 1ul) (U32.add filled 1ul)
  end

let rec sample_words (ts: transcript) (p: proof) (count: U32.t{U32.v count <= 256}) (out: B.lbuffer U64.t (U32.v count))
  (depth: U32.t{1 <= U32.v depth /\ U32.v depth <= 64}) (mask: U64.t) (filled: U32.t{U32.v filled <= U32.v count})
: Stack unit
  (requires fun h -> ts_inv h ts p /\ B.live h out /\ B.disjoint ts out)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer ts) (B.loc_buffer out)) h0 h1)
  (decreases (U32.v count - U32.v filled))
=
  if filled = count then ()
  else begin
    let word = sample ts in
    let per_word = U32.div 128ul depth in
    FStar.Math.Lemmas.lemma_div_mod 128 (U32.v depth);
    let left = U32.sub count filled in
    let chunks = if U32.lt per_word left then per_word else left in
    FStar.Math.Lemmas.lemma_mult_le_right (U32.v depth) (U32.v chunks) (U32.v per_word);
    sample_chunks count out word depth mask chunks 0ul filled;
    sample_words ts p count out depth mask (U32.add filled chunks)
  end

/// `count` positions in a block of `block_length`, `128 / log2(block_length)` from each sample.
let sample_queries (ts: transcript) (p: proof) (block_length: U64.t) (count: U32.t{U32.v count <= 256})
  (out: B.lbuffer U64.t (U32.v count))
: Stack status
  (requires fun h -> ts_inv h ts p /\ B.live h out /\ B.disjoint ts out)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer ts) (B.loc_buffer out)) h0 h1)
=
  let log = log2_strict block_length in
  if log.ustatus <> Success then log.ustatus
  else if log.uvalue = 0ul || U32.gt log.uvalue 64ul then WhirShape
  else begin
    sample_words ts p count out log.uvalue (U64.sub_mod block_length 1uL) 0ul;
    Success
  end

(* The level's batched query claims as one weight. *)

let rec column_weight (mu: U32.t{U32.v mu <= 30}) (point: B.lbuffer e (U32.v mu)) (what: B.lbuffer U64.t 31)
  (k: U32.t{U32.v k <= U32.v mu}) (product: e)
: Stack e
  (requires fun h -> B.live h point /\ B.live h what)
  (ensures fun h0 _ h1 -> h0 == h1)
  (decreases (U32.v mu - U32.v k))
=
  if k = mu then product
  else column_weight mu point what (U32.add k 1ul)
    (e_mul product (e_add one (e_mul_k point.(k) (U64.logxor 1uL what.(k)))))

let rec induced_from (mu: U32.t{U32.v mu <= 30}) (n: U32.t) (queries: B.lbuffer U64.t (U32.v n))
  (weights: B.lbuffer e (U32.v n)) (point: B.lbuffer e (U32.v mu)) (roots inverses what: B.lbuffer U64.t 31)
  (q: U32.t{U32.v q <= U32.v n}) (sum: e)
: Stack e
  (requires fun h -> B.live h queries /\ B.live h weights /\ B.live h point /\ B.live h roots /\
    B.live h inverses /\ B.live h what /\ B.disjoint what roots /\ B.disjoint what inverses /\
    B.disjoint what queries /\ B.disjoint what weights /\ B.disjoint what point)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer what) h0 h1)
  (decreases (U32.v n - U32.v q))
=
  if q = n then sum
  else begin
    subspace_at mu roots inverses what queries.(q);
    let product = column_weight mu point what 0ul weights.(q) in
    induced_from mu n queries weights point roots inverses what (U32.add q 1ul) (e_add sum product)
  end

/// Each query contributes the novel-basis column weight `prod_k (1 + p_k (1 + What_k(x_q)))`, scaled by its power of
/// the level's batching challenge. `what` is scratch.
let induced_weight (mu: U32.t{U32.v mu <= 30}) (n: U32.t) (queries: B.lbuffer U64.t (U32.v n))
  (weights: B.lbuffer e (U32.v n)) (point: B.lbuffer e (U32.v mu)) (roots inverses what: B.lbuffer U64.t 31)
: Stack e
  (requires fun h -> B.live h queries /\ B.live h weights /\ B.live h point /\ B.live h roots /\
    B.live h inverses /\ B.live h what /\ B.disjoint what roots /\ B.disjoint what inverses /\
    B.disjoint what queries /\ B.disjoint what weights /\ B.disjoint what point)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer what) h0 h1)
=
  induced_from mu n queries weights point roots inverses what 0ul zero

(* The opening. *)

/// Its scratch, four arenas sliced at fixed offsets.
inline_for_extraction noextract let we_len = 3100ul
inline_for_extraction noextract let wu_len = 1787ul
inline_for_extraction noextract let wc_len = 32ul
inline_for_extraction noextract let wb_len = 96ul

type we_t = B.lbuffer e 3100
type wu_t = B.lbuffer U64.t 1787
type wc_t = B.lbuffer U32.t 32
type wb_t = B.lbuffer U8.t 96

// E arena: the terminal point (alphas, then the tail), the basis point, a level's round challenges, one row's
// lanes, a fold round's table, the next root's halves, the high part, the final level's folded lane, the sumcheck's
// round polynomial, each level's OOD point and query weights, the glued scalars, the claim, a dummy eq vector, and
// the multilinear tables.
inline_for_extraction noextract let o_point = 0ul
inline_for_extraction noextract let o_basis_point = 30ul
inline_for_extraction noextract let o_ra = 60ul
inline_for_extraction noextract let o_rb = 66ul
inline_for_extraction noextract let o_lanes = 72ul
inline_for_extraction noextract let o_table = 136ul
inline_for_extraction noextract let o_halves = 140ul
inline_for_extraction noextract let o_high = 142ul
inline_for_extraction noextract let o_folded = 148ul
inline_for_extraction noextract let o_poly = 186ul
inline_for_extraction noextract let o_ood = 189ul
inline_for_extraction noextract let o_qw = 339ul
inline_for_extraction noextract let o_scalar = 1619ul
inline_for_extraction noextract let o_claim = 1629ul
inline_for_extraction noextract let o_noeq = 1630ul
inline_for_extraction noextract let o_cur = 1660ul
inline_for_extraction noextract let o_tables = 1692ul
// U64 arena: subspace roots and inverses, What, the novel basis, the roots' layer, each level's queries, the
// final level's queries.
inline_for_extraction noextract let u_roots = 0ul
inline_for_extraction noextract let u_inverses = 31ul
inline_for_extraction noextract let u_what = 62ul
inline_for_extraction noextract let u_basis = 93ul
inline_for_extraction noextract let u_layer = 221ul
inline_for_extraction noextract let u_queries = 251ul
inline_for_extraction noextract let u_final_queries = 1531ul
// U32 arena: folds, rates, then per glued level mu, fold start and query count.
inline_for_extraction noextract let c_folds = 0ul
inline_for_extraction noextract let c_rates = 6ul
inline_for_extraction noextract let c_mu = 12ul
inline_for_extraction noextract let c_start = 17ul
inline_for_extraction noextract let c_nq = 22ul
// Byte arena: the current root, Merkle scratch, the next root.
inline_for_extraction noextract let b_root = 0ul
inline_for_extraction noextract let b_node = 32ul
inline_for_extraction noextract let b_next = 64ul

noeq type scratch = {
  we: we_t;
  wu: wu_t;
  wc: wc_t;
  wb: wb_t;
}

let proof_loc (p: proof) : GTot B.loc =
  B.loc_union (B.loc_buffer p.stream) (B.loc_union (B.loc_buffer p.phase_meta) (B.loc_union (B.loc_buffer p.indices)
    (B.loc_union (B.loc_buffer p.leaves) (B.loc_buffer p.siblings))))

let scratch_loc (s: scratch) : GTot B.loc =
  B.loc_union (B.loc_buffer s.we) (B.loc_union (B.loc_buffer s.wu) (B.loc_union (B.loc_buffer s.wc) (B.loc_buffer s.wb)))

let scratch_inv (h: HS.mem) (ts: transcript) (p: proof) (s: scratch) =
  ts_inv h ts p /\ B.live h s.we /\ B.live h s.wu /\ B.live h s.wc /\ B.live h s.wb /\
  B.all_disjoint [B.loc_buffer ts; B.loc_buffer s.we; B.loc_buffer s.wu; B.loc_buffer s.wc; B.loc_buffer s.wb] /\
  B.loc_disjoint (scratch_loc s) (proof_loc p) /\ B.loc_disjoint (B.loc_buffer ts) (proof_loc p)

let footprint (ts: transcript) (s: scratch) : GTot B.loc = B.loc_union (B.loc_buffer ts) (scratch_loc s)

let scratch_inv_frame (ts: transcript) (p: proof) (s: scratch) (h0 h1: HS.mem) : Lemma
  (requires scratch_inv h0 ts p s /\ B.modifies (footprint ts s) h0 h1)
  (ensures scratch_inv h1 ts p s)
=
  ()

#push-options "--z3rlimit 60 --split_queries always"

/// The claim after a fold round: `u0 + beta c0 + alpha (u0 + claim + alpha w + beta (c0 + c1))`.
let fold_claim (u0 w c0 c1 claim alpha beta: e) : e =
  e_add (e_add u0 (e_mul beta c0))
    (e_mul alpha (e_add (e_add (e_add u0 claim) (e_mul alpha w)) (e_mul beta (e_add c0 c1))))

let store_round (s: scratch) (point_index: U32.t{U32.v point_index < 30}) (r: U32.t{U32.v r < 6}) (claim alpha beta: e)
: Stack unit
  (requires fun h -> B.live h s.we)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer s.we) h0 h1)
=
  s.we.(o_claim) <- claim;
  s.we.(U32.add o_point point_index) <- alpha;
  s.we.(U32.add o_ra r) <- alpha;
  s.we.(U32.add o_rb r) <- beta

/// A level's fold rounds: each reads `(u0, w, c0, c1)`, grinds and draws `(alpha, beta)`, then updates the claim. The
/// alphas append to the terminal point from `n_alpha`.
let rec fold_rounds (ts: transcript) (p: proof) (s: scratch) (fold: U32.t{U32.v fold <= 6})
  (n_alpha: U32.t{U32.v n_alpha + U32.v fold <= 30}) (r: U32.t{U32.v r <= U32.v fold})
: Stack status
  (requires fun h -> scratch_inv h ts p s)
  (ensures fun h0 _ h1 -> B.modifies (footprint ts s) h0 h1)
  (decreases (U32.v fold - U32.v r))
=
  if U32.gte r fold then Success
  else begin
    let h0 = ST.get () in
    let table = B.sub s.we o_table 4ul in
    let st = next_scalars ts p 4ul table in
    if st <> Success then st
    else begin
      let st = grind_check ts p fold_grinding_bits in
      if st <> Success then st
      else begin
        let alpha = sample ts in
        let beta = sample ts in
        let u0 = table.(0ul) in
        let w = table.(1ul) in
        let c0 = table.(2ul) in
        let c1 = table.(3ul) in
        let claim = s.we.(o_claim) in
        store_round s (U32.add n_alpha r) r (fold_claim u0 w c0 c1 claim alpha beta) alpha beta;
        let h1 = ST.get () in
        scratch_inv_frame ts p s h0 h1;
        fold_rounds ts p s fold n_alpha (U32.add r 1ul)
      end
    end
  end

/// The value one opened row folds to: row `q` of the leaves from `off`, its lanes loaded and folded at `x`.
let row_value (p: proof) (s: scratch) (off: U32.t) (nq: U32.t) (leaf_words: U32.t) (q: U32.t{U32.v q < U32.v nq})
  (level0: bool) (fold: U32.t{U32.v fold <= 6}) (x: U64.t)
: Stack e
  (requires fun h -> proof_live h p /\ B.live h s.we /\ B.loc_disjoint (B.loc_buffer s.we) (proof_loc p) /\
    U32.v off + U32.v nq * U32.v leaf_words <= U32.v p.n_leaf_words /\
    U32.v leaf_words == (if level0 then pow2 (U32.v fold) else 2 * pow2 (U32.v fold)))
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer s.we) h0 h1)
=
  FStar.Math.Lemmas.lemma_mult_le_right (U32.v leaf_words) (U32.v q + 1) (U32.v nq);
  FStar.Math.Lemmas.distributivity_add_left (U32.v q) 1 (U32.v leaf_words);
  FStar.Math.Lemmas.pow2_le_compat 6 (U32.v fold);
  assert_norm (pow2 6 == 64);
  let lanes = LeanVm.Multilinear.pow2_u32 fold in
  let row = B.sub p.leaves (U32.add off (U32.mul q leaf_words)) leaf_words in
  let values = B.sub s.we o_lanes 64ul in
  load_lanes level0 lanes leaf_words row values;
  fold_row fold values x (B.sub s.we o_ra 6ul) (B.sub s.we o_rb 6ul)

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

/// A non-final level's opened rows, each folded and corrected by the high part, `What_mu(x) sum_j p_(2^mu + j) X_j(x)`,
/// and batched by the level's query weights.
let rec batch_rows (p: proof) (s: scratch) (off: U32.t) (nq: U32.t{U32.v nq <= 256}) (leaf_words: U32.t)
  (level0: bool) (fold: U32.t{U32.v fold <= 6}) (mu: U32.t{U32.v mu <= 30}) (level: U32.t{U32.v level < 5})
  (q: U32.t{U32.v q <= U32.v nq}) (batched: e)
: Stack result_e
  (requires fun h -> proof_live h p /\ B.live h s.we /\ B.live h s.wu /\ B.disjoint s.we s.wu /\
    B.loc_disjoint (B.loc_buffer s.we) (proof_loc p) /\ B.loc_disjoint (B.loc_buffer s.wu) (proof_loc p) /\
    U32.v off + U32.v nq * U32.v leaf_words <= U32.v p.n_leaf_words /\
    U32.v leaf_words == (if level0 then pow2 (U32.v fold) else 2 * pow2 (U32.v fold)))
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer s.we) (B.loc_buffer s.wu)) h0 h1)
  (decreases (U32.v nq - U32.v q))
=
  if U32.gte q nq then { status = Success; value = batched }
  else begin
    let x = s.wu.(U32.add (U32.add u_queries (U32.mul 256ul level)) q) in
    let v = row_value p s off nq leaf_words q level0 fold x in
    let what = B.sub s.wu u_what 31ul in
    subspace_at mu (B.sub s.wu u_roots 31ul) (B.sub s.wu u_inverses 31ul) what x;
    let correction = novel_eval fold (B.sub s.we o_high fold) mu what (B.sub s.wu u_basis 128ul) in
    if correction.status <> Success then correction
    else begin
      let c = e_mul_k correction.value what.(mu) in
      let weight = s.we.(U32.add (U32.add o_qw (U32.mul 256ul level)) q) in
      batch_rows p s off nq leaf_words level0 fold mu level (U32.add q 1ul) (e_add batched (e_mul weight (e_add v c)))
    end
  end

/// The root a level commits, from its two halves: their four words, little-endian.
let store_root (halves: B.lbuffer e 2) (out: B.lbuffer U8.t 32) : Stack unit
  (requires fun h -> B.live h halves /\ B.live h out /\ B.disjoint halves out)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer out) h0 h1)
=
  let low = halves.(0ul) in
  let high = halves.(1ul) in
  LowStar.Endianness.store64_le_i out 0ul low.c0;
  LowStar.Endianness.store64_le_i out 8ul low.c1;
  LowStar.Endianness.store64_le_i out 16ul high.c0;
  LowStar.Endianness.store64_le_i out 24ul high.c1

let glue_claim (claim lambda ood_value batched: e) : e =
  e_add (e_add claim (e_mul lambda ood_value)) (e_mul (e_mul lambda lambda) batched)

let glue_scalars (s: scratch) (level: U32.t{U32.v level < 5}) (claim lambda: e) : Stack unit
  (requires fun h -> B.live h s.we)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer s.we) h0 h1)
=
  s.we.(o_claim) <- claim;
  s.we.(U32.add o_scalar (U32.mul 2ul level)) <- lambda;
  s.we.(U32.add o_scalar (U32.add (U32.mul 2ul level) 1ul)) <- e_mul lambda lambda

let glue_shape (s: scratch) (level: U32.t{U32.v level < 5}) (mu n_alpha nq: U32.t) : Stack unit
  (requires fun h -> B.live h s.wc)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer s.wc) h0 h1)
=
  s.wc.(U32.add c_mu level) <- mu;
  s.wc.(U32.add c_start level) <- n_alpha;
  s.wc.(U32.add c_nq level) <- nq

/// The level's glued claims: the OOD claim at `lambda`, the query batch at `lambda^2`.
let glue (s: scratch) (level: U32.t{U32.v level < 5}) (mu n_alpha nq: U32.t) (lambda ood_value batched: e) : Stack unit
  (requires fun h -> B.live h s.we /\ B.live h s.wc /\ B.disjoint s.we s.wc)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer s.we) (B.loc_buffer s.wc)) h0 h1)
=
  let claim = s.we.(o_claim) in
  glue_scalars s level (glue_claim claim lambda ood_value batched) lambda;
  glue_shape s level mu n_alpha nq

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

let root_and_high (ts: transcript) (p: proof) (s: scratch) (fold: U32.t{U32.v fold <= 6}) : Stack status
  (requires fun h -> scratch_inv h ts p s)
  (ensures fun h0 _ h1 -> B.modifies (footprint ts s) h0 h1 /\ scratch_inv h1 ts p s)
=
  let h0 = ST.get () in
  let halves = B.sub s.we o_halves 2ul in
  let st = next_scalars ts p 2ul halves in
  if st <> Success then st
  else begin
    store_root halves (B.sub s.wb b_next 32ul);
    let st = next_scalars ts p fold (B.sub s.we o_high fold) in
    let h1 = ST.get () in
    scratch_inv_frame ts p s h0 h1;
    st
  end

/// The OOD sample: its point into the level's slot, its value into table slot 1.
let read_level_ood (ts: transcript) (p: proof) (s: scratch) (level: U32.t{U32.v level < 5}) (mu: U32.t{U32.v mu <= 30})
: Stack status
  (requires fun h -> scratch_inv h ts p s)
  (ensures fun h0 _ h1 -> B.modifies (footprint ts s) h0 h1 /\ scratch_inv h1 ts p s)
=
  let h0 = ST.get () in
  let st = grind_check ts p ood_grinding_bits in
  if st <> Success then st
  else begin
    samples ts mu (B.sub s.we (U32.add o_ood (U32.mul 30ul level)) mu);
    let ood = next_scalar ts p in
    if ood.status = Success then s.we.(U32.add o_table 1ul) <- ood.value;
    let h1 = ST.get () in
    scratch_inv_frame ts p s h0 h1;
    ood.status
  end

/// The queries and lambda, one message: the positions into the level's slot, lambda into table slot 0 and its powers
/// into the level's query weights.
let read_level_queries (ts: transcript) (p: proof) (s: scratch) (level: U32.t{U32.v level < 5}) (block_length: U64.t)
  (nq: U32.t{U32.v nq <= 256})
: Stack status
  (requires fun h -> scratch_inv h ts p s)
  (ensures fun h0 _ h1 -> B.modifies (footprint ts s) h0 h1 /\ scratch_inv h1 ts p s)
=
  let h0 = ST.get () in
  let st = grind_check ts p query_grinding_bits in
  if st <> Success then st
  else begin
    let st = sample_queries ts p block_length nq (B.sub s.wu (U32.add u_queries (U32.mul 256ul level)) nq) in
    if st <> Success then st
    else begin
      let lambda = sample ts in
      s.we.(o_table) <- lambda;
      LeanVm.Multilinear.powers lambda nq (B.sub s.we (U32.add o_qw (U32.mul 256ul level)) nq);
      let h1 = ST.get () in
      scratch_inv_frame ts p s h0 h1;
      Success
    end
  end

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

/// The opening of a non-final level after its messages: the rows at the queries, batched, then the level's claims
/// glued and its root made current.
let level_open (ts: transcript) (p: proof) (s: scratch) (level: U32.t{U32.v level < 5}) (fold: U32.t{U32.v fold <= 6})
  (mu: U32.t{U32.v mu <= 30}) (n_alpha: U32.t) (block_length: U64.t) (nq: U32.t{U32.v nq <= 256})
: Stack status
  (requires fun h -> scratch_inv h ts p s)
  (ensures fun h0 _ h1 -> B.modifies (footprint ts s) h0 h1 /\ scratch_inv h1 ts p s)
=
  let h0 = ST.get () in
  FStar.Math.Lemmas.pow2_le_compat 6 (U32.v fold);
  assert_norm (pow2 6 == 64);
  let lanes = LeanVm.Multilinear.pow2_u32 fold in
  let leaf_words = if level = 0ul then lanes else U32.mul 2ul lanes in
  let queries = B.sub s.wu (U32.add u_queries (U32.mul 256ul level)) nq in
  let m = merkle ts p (B.sub s.wb b_root 32ul) block_length nq queries leaf_words (B.sub s.wb b_node 32ul) in
  if m.ustatus <> Success then m.ustatus
  else begin
    let b = batch_rows p s m.uvalue nq leaf_words (level = 0ul) fold mu level 0ul zero in
    if b.status <> Success then b.status
    else begin
      let lambda = s.we.(o_table) in
      let ood_value = s.we.(U32.add o_table 1ul) in
      glue s level mu n_alpha nq lambda ood_value b.value;
      B.blit (B.sub s.wb b_next 32ul) 0ul (B.sub s.wb b_root 32ul) 0ul 32ul;
      let h1 = ST.get () in
      scratch_inv_frame ts p s h0 h1;
      Success
    end
  end

/// A non-final level after its rounds.
let non_final_level (ts: transcript) (p: proof) (s: scratch)
  (log_n: U32.t{16 <= U32.v log_n /\ U32.v log_n <= 30}) (rate0: U32.t{1 <= U32.v rate0 /\ U32.v rate0 <= 4})
  (level: U32.t{U32.v level < 5}) (fold: U32.t{U32.v fold <= 6}) (rate: U32.t) (n_alpha: U32.t{U32.v n_alpha <= U32.v log_n})
: Stack status
  (requires fun h -> scratch_inv h ts p s)
  (ensures fun h0 _ h1 -> B.modifies (footprint ts s) h0 h1 /\ scratch_inv h1 ts p s)
=
  let mu = U32.sub log_n n_alpha in
  let nq = level_queries log_n rate0 level in
  if U32.gte rate 32ul || U32.gt nq 256ul then WhirShape
  else begin
    let block_length = U64.shift_left 1uL (U32.add mu rate) in
    let st = root_and_high ts p s fold in
    if st <> Success then st
    else begin
      let st = read_level_ood ts p s level mu in
      if st <> Success then st
      else begin
        let st = read_level_queries ts p s level block_length nq in
        if st <> Success then st
        else level_open ts p s level fold mu n_alpha block_length nq
      end
    end
  end

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

/// What the final level leaves for the caller's terminal check, `(basis(basis_point) + weight) * folded == claim`,
/// the basis point in the E arena at `o_basis_point`. A replay stops before it, with `replay_done`.
type whir_result = {
  wstatus: status;
  replay_done: bool;
  wclaim: e;
  wweight: e;
  wfolded: e;
}

let whir_fail (st: status) : whir_result =
  { wstatus = st; replay_done = false; wclaim = zero; wweight = zero; wfolded = zero }

/// Every opened row folds to the folded lane at its point.
let rec check_rows (p: proof) (s: scratch) (off: U32.t) (nq: U32.t{U32.v nq <= 256}) (leaf_words: U32.t)
  (level0: bool) (fold: U32.t{U32.v fold <= 6}) (mu: U32.t{U32.v mu <= 5}) (count: U32.t{U32.v count <= 38})
  (q: U32.t{U32.v q <= U32.v nq})
: Stack status
  (requires fun h -> proof_live h p /\ B.live h s.we /\ B.live h s.wu /\ B.disjoint s.we s.wu /\
    B.loc_disjoint (B.loc_buffer s.we) (proof_loc p) /\ B.loc_disjoint (B.loc_buffer s.wu) (proof_loc p) /\
    U32.v off + U32.v nq * U32.v leaf_words <= U32.v p.n_leaf_words /\
    U32.v leaf_words == (if level0 then pow2 (U32.v fold) else 2 * pow2 (U32.v fold)))
  (ensures fun h0 _ h1 -> B.modifies (B.loc_union (B.loc_buffer s.we) (B.loc_buffer s.wu)) h0 h1)
  (decreases (U32.v nq - U32.v q))
=
  if U32.gte q nq then Success
  else begin
    let x = s.wu.(U32.add u_final_queries q) in
    let v = row_value p s off nq leaf_words q level0 fold x in
    let what = B.sub s.wu u_what 31ul in
    subspace_at mu (B.sub s.wu u_roots 31ul) (B.sub s.wu u_inverses 31ul) what x;
    let expected = novel_eval count (B.sub s.we o_folded count) mu what (B.sub s.wu u_basis 128ul) in
    if expected.status <> Success then expected.status
    else if expected.value <> v then WhirFinalQuery
    else check_rows p s off nq leaf_words level0 fold mu count (U32.add q 1ul)
  end

/// The final level's messages and query checks: the folded lane, then the queries against it.
let final_queries (ts: transcript) (p: proof) (s: scratch) (level: U32.t) (fold: U32.t{U32.v fold <= 6})
  (mu: U32.t{U32.v mu <= 5}) (block_length: U64.t) (nq: U32.t{U32.v nq <= 256})
: Stack status
  (requires fun h -> scratch_inv h ts p s)
  (ensures fun h0 _ h1 -> B.modifies (footprint ts s) h0 h1 /\ scratch_inv h1 ts p s)
=
  let h0 = ST.get () in
  FStar.Math.Lemmas.pow2_le_compat 5 (U32.v mu);
  FStar.Math.Lemmas.pow2_le_compat 6 (U32.v fold);
  assert_norm (pow2 5 == 32);
  assert_norm (pow2 6 == 64);
  let count = U32.add (LeanVm.Multilinear.pow2_u32 mu) fold in
  let st = next_scalars ts p count (B.sub s.we o_folded count) in
  if st <> Success then st
  else begin
    let st = grind_check ts p query_grinding_bits in
    if st <> Success then st
    else begin
      let queries = B.sub s.wu u_final_queries nq in
      let st = sample_queries ts p block_length nq queries in
      if st <> Success then st
      else begin
        let lanes = LeanVm.Multilinear.pow2_u32 fold in
        let leaf_words = if level = 0ul then lanes else U32.mul 2ul lanes in
        let m = merkle ts p (B.sub s.wb b_root 32ul) block_length nq queries leaf_words (B.sub s.wb b_node 32ul) in
        if m.ustatus <> Success then m.ustatus
        else begin
          let st = if checked ts then check_rows p s m.uvalue nq leaf_words (level = 0ul) fold mu count 0ul else Success in
          let h1 = ST.get () in
          scratch_inv_frame ts p s h0 h1;
          st
        end
      end
    end
  end

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

/// The glued claims' weight at the terminal point: each rebound at the alphas its level drew after it was made, then
/// the tail.
let rec glued_from (s: scratch) (log_n: U32.t{U32.v log_n <= 30}) (n_levels: U32.t{U32.v n_levels <= 5})
  (l: U32.t{U32.v l <= U32.v n_levels}) (sum: e)
: Stack result_e
  (requires fun h -> B.live h s.we /\ B.live h s.wu /\ B.live h s.wc /\
    B.all_disjoint [B.loc_buffer s.we; B.loc_buffer s.wu; B.loc_buffer s.wc])
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer s.wu) h0 h1)
  (decreases (U32.v n_levels - U32.v l))
=
  if U32.gte l n_levels then { status = Success; value = sum }
  else begin
    let mu = s.wc.(U32.add c_mu l) in
    let start = s.wc.(U32.add c_start l) in
    let nq = s.wc.(U32.add c_nq l) in
    if U32.gt mu 30ul || U32.gt nq 256ul || U32.gt start 30ul || U32.add start mu <> log_n
    then { status = InducedBasisDimensions; value = zero }
    else begin
      let point = B.sub s.we (U32.add o_point start) mu in
      let ood_weight = LeanVm.Multilinear.eq_eval mu (B.sub s.we (U32.add o_ood (U32.mul 30ul l)) mu) point in
      let query_weight = induced_weight mu nq (B.sub s.wu (U32.add u_queries (U32.mul 256ul l)) nq)
        (B.sub s.we (U32.add o_qw (U32.mul 256ul l)) nq) point
        (B.sub s.wu u_roots 31ul) (B.sub s.wu u_inverses 31ul) (B.sub s.wu u_what 31ul) in
      let lambda = s.we.(U32.add o_scalar (U32.mul 2ul l)) in
      let lambda2 = s.we.(U32.add o_scalar (U32.add (U32.mul 2ul l) 1ul)) in
      glued_from s log_n n_levels (U32.add l 1ul)
        (e_add sum (e_add (e_mul lambda ood_weight) (e_mul lambda2 query_weight)))
    end
  end

/// The basis point: the terminal point with level 0's lane folds moved to the end.
let rotate_point (s: scratch) (log_n: U32.t{6 <= U32.v log_n /\ U32.v log_n <= 30}) : Stack unit
  (requires fun h -> B.live h s.we)
  (ensures fun h0 _ h1 -> B.modifies (B.loc_buffer s.we) h0 h1)
=
  let h0 = ST.get () in
  C.Loops.for 0ul log_n (fun h _ -> B.live h s.we /\ B.modifies (B.loc_buffer s.we) h0 h) (fun i ->
    let j = if U32.lt i (U32.sub log_n initial_folding_factor) then U32.add i initial_folding_factor
      else U32.sub i (U32.sub log_n initial_folding_factor) in
    s.we.(U32.add o_basis_point i) <- s.we.(U32.add o_point j))

/// The closing sumcheck over the low part, then the pieces of the terminal check.
let final_terminal (ts: transcript) (p: proof) (s: scratch) (log_n: U32.t{16 <= U32.v log_n /\ U32.v log_n <= 30})
  (n_levels: U32.t{U32.v n_levels <= 5}) (n_alpha: U32.t) (mu: U32.t{U32.v mu <= 5 /\ U32.v n_alpha + U32.v mu == U32.v log_n})
: Stack whir_result
  (requires fun h -> scratch_inv h ts p s)
  (ensures fun h0 _ h1 -> B.modifies (footprint ts s) h0 h1)
=
  let tail = B.sub s.we (U32.add o_point n_alpha) mu in
  let claim = s.we.(o_claim) in
  let r = sumcheck ts p claim 3ul mu false (B.sub s.we o_noeq mu) tail (B.sub s.we o_poly 3ul) in
  if r.status <> Success then whir_fail r.status
  else if not (checked ts) then { wstatus = Success; replay_done = true; wclaim = r.value; wweight = zero; wfolded = zero }
  else begin
    rotate_point s log_n;
    let weight = glued_from s log_n n_levels 0ul zero in
    if weight.status <> Success then whir_fail weight.status
    else begin
      FStar.Math.Lemmas.pow2_le_compat 5 (U32.v mu);
      assert_norm (pow2 5 == 32);
      let size = LeanVm.Multilinear.pow2_u32 mu in
      let folded = LeanVm.Multilinear.multilinear_eval mu (B.sub s.we o_folded size) tail
        (B.sub s.we o_cur size) (B.sub s.we o_tables 1408ul) in
      { wstatus = Success; replay_done = false; wclaim = r.value; wweight = weight.value; wfolded = folded }
    end
  end

#pop-options

#push-options "--z3rlimit 80 --split_queries always"

let rec levels_from (ts: transcript) (p: proof) (s: scratch) (log_n: U32.t{16 <= U32.v log_n /\ U32.v log_n <= 30})
  (rate0: U32.t{1 <= U32.v rate0 /\ U32.v rate0 <= 4}) (levels: U32.t{1 <= U32.v levels /\ U32.v levels <= 6})
  (level: U32.t{U32.v level < U32.v levels}) (n_alpha: U32.t{U32.v n_alpha <= U32.v log_n})
: Stack whir_result
  (requires fun h -> scratch_inv h ts p s)
  (ensures fun h0 _ h1 -> B.modifies (footprint ts s) h0 h1)
  (decreases (U32.v levels - U32.v level))
=
  let fold = s.wc.(U32.add c_folds level) in
  let rate = s.wc.(U32.add c_rates level) in
  if U32.gt fold 6ul || U32.gt fold (U32.sub log_n n_alpha) then whir_fail WhirShape
  else begin
    let st = fold_rounds ts p s fold n_alpha 0ul in
    if st <> Success then whir_fail st
    else begin
      let n_alpha = U32.add n_alpha fold in
      let mu = U32.sub log_n n_alpha in
      if level = U32.sub levels 1ul then begin
        let nq = level_queries log_n rate0 level in
        if U32.gt mu 5ul || U32.gte rate 32ul || U32.gt nq 256ul then whir_fail WhirShape
        else begin
          let block_length = U64.shift_left 1uL (U32.add mu rate) in
          let st = final_queries ts p s level fold mu block_length nq in
          if st <> Success then whir_fail st
          else final_terminal ts p s log_n level n_alpha mu
        end
      end else begin
        let st = non_final_level ts p s log_n rate0 level fold rate n_alpha in
        if st <> Success then whir_fail st
        else levels_from ts p s log_n rate0 levels (U32.add level 1ul) n_alpha
      end
    end
  end

/// The base-field multilevel opening of `root` at `target`, up to the terminal check, which the caller makes:
/// `(basis(basis_point) + wweight) * wfolded == wclaim`.
///
/// A level's rounds fold its lanes by the affine combiner `G + (alpha + beta X) F`, the claim carried by four scalars
/// a round and the weight folded at `alpha`, so the alphas are the weight's point. A non-final level then commits the
/// folded lane's low part, sends its high part, and glues its OOD claim and its queries, each opened row folded as
/// the lanes were and corrected by the high part. The final level sends the whole folded lane, checks the queries
/// against it, and closes with a sumcheck over the low part.
let verify_whir (ts: transcript) (p: proof) (s: scratch) (log_n log_inv_rate: U32.t) (target: e)
  (root: B.lbuffer U8.t 32)
: Stack whir_result
  (requires fun h -> scratch_inv h ts p s /\ B.live h root /\ B.disjoint root s.wb)
  (ensures fun h0 _ h1 -> B.modifies (footprint ts s) h0 h1)
=
  let h0 = ST.get () in
  let config = derive_config log_n log_inv_rate (B.sub s.wc c_folds 6ul) (B.sub s.wc c_rates 6ul) in
  if config.ustatus <> Success then whir_fail config.ustatus
  else begin
    let roots = B.sub s.wu u_roots 31ul in
    subspace_roots log_n roots (B.sub s.wu u_layer 30ul);
    subspace_inverses log_n roots (B.sub s.wu u_inverses 31ul);
    s.we.(o_claim) <- target;
    B.blit root 0ul (B.sub s.wb b_root 32ul) 0ul 32ul;
    let h1 = ST.get () in
    scratch_inv_frame ts p s h0 h1;
    levels_from ts p s log_n log_inv_rate config.uvalue 0ul 0ul
  end

#pop-options
