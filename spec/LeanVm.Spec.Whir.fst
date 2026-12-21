module LeanVm.Spec.Whir

/// The WHIR opening, transcribed from the Lean statement (`formal/Statement/LeanVmVerifier.lean`,
/// `LeanVM.Parameters.Whir` and "The WHIR opening"; `crates/verifier/src/whir.rs`). The parameters keep the Lean
/// `List` as F* `list`; field data is `Seq.seq`, as in the other spec modules.

open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck

module Seq = FStar.Seq
module U64 = FStar.UInt64
module L = FStar.List.Tot
module ML = LeanVm.Spec.Multilinear

/// {2 Parameters}

/// `initialFold`: `INITIAL_FOLDING_FACTOR`.
let initial_fold : nat = 6

/// `subsequentFold`: `SUBSEQUENT_FOLDING_FACTOR`.
let subsequent_fold : nat = 4

/// `initialReduction`: `RS_DOMAIN_INITIAL_REDUCTION_FACTOR`.
let initial_reduction : nat = 3

/// `subsequentReduction`: `RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR`.
let subsequent_reduction : nat = 1

/// `residualMaxLog`: `RESIDUAL_MAX_LOG`.
let residual_max_log : nat = 5

/// `queryGrindingBits`: `QUERY_GRINDING_BITS`.
let query_grinding_bits : nat = 17

/// `foldGrindingBits`: `FOLD_GRINDING_BITS`.
let fold_grinding_bits : nat = 7

/// `batchGrindingBits`: `BATCH_GRINDING_BITS`.
let batch_grinding_bits : nat = 13

/// `oodGrindingBits`: `OOD_GRINDING_BITS`.
let ood_grinding_bits : nat = 15

/// `minLogStack`: `MIN_STACKED_LOG` (`layout.rs`).
let min_log_stack : nat = 16

/// `maxLogStack`: `MAX_STACKED_LOG` (`layout.rs`).
let max_log_stack : nat = 30

/// `Level`: fold rounds `ℓ_i`, rate exponent `ν_i`, queries `ω_i`.
type level = { fold: nat; log_inv_rate: nat; queries: nat }

/// `levelsFrom`: the levels after the first as (fold, rate exponent) (`derive_config`). Lean `a - b` on `ℕ`
/// truncates at zero, written `sub`.
let sub (a b: nat) : nat = if a >= b then a - b else 0

let rec levels_from (fuel remaining prev_fold prev_rate reduction: nat) : Tot (list (nat & nat)) (decreases fuel) =
  if fuel = 0 then []
  else if remaining <= residual_max_log then []
  else
    let rate = sub (prev_rate + prev_fold) reduction in
    let fold = ML.min subsequent_fold remaining in
    (fold, rate) :: levels_from (fuel - 1) (sub remaining fold) fold rate subsequent_reduction

/// `ladderShape`: level 0 folds `initialFold` at the given rate, then `levelsFrom` (`derive_config`).
let ladder_shape (mu log_inv_rate: nat) : list (nat & nat) =
  (initial_fold, log_inv_rate) :: levels_from mu (sub mu initial_fold) initial_fold log_inv_rate initial_reduction

/// `queryTable`: `WHIR_QUERIES` of `whir.rs`, verbatim.
let query_table : list (list (list nat)) = [
  [[230; 60; 42]; [225; 58; 38]; [222; 57; 35]; [220; 56; 34]; [219; 55; 33; 27];
   [218; 55; 32; 25]; [218; 55; 32; 24]; [218; 55; 32; 23]; [218; 55; 32; 23; 20];
   [218; 55; 32; 23; 19]; [218; 55; 32; 23; 18]; [218; 55; 32; 23; 18]; [218; 55; 32; 23; 18; 16];
   [218; 55; 32; 23; 18; 15]; [218; 55; 32; 23; 18; 15]];
  [[112; 47; 35]; [111; 46; 32]; [110; 45; 31]; [110; 45; 29]; [109; 44; 29; 24];
   [109; 44; 28; 23]; [109; 44; 28; 22]; [109; 44; 28; 21]; [109; 44; 28; 21; 18];
   [109; 44; 28; 21; 17]; [109; 44; 28; 21; 17]; [109; 44; 28; 21; 17]; [109; 44; 28; 21; 17; 15];
   [109; 44; 28; 21; 17; 15]; [109; 44; 28; 21; 17; 15]];
  [[74; 39; 30]; [74; 38; 28]; [73; 37; 27]; [73; 37; 26]; [73; 37; 25; 22];
   [73; 37; 25; 20]; [73; 37; 25; 20]; [73; 37; 25; 19]; [73; 37; 25; 19; 17]; [73; 37; 25; 19; 16];
   [73; 37; 25; 19; 16]; [73; 37; 25; 19; 16]; [73; 37; 25; 19; 16; 15]; [73; 37; 25; 19; 16; 14];
   [73; 37; 25; 19; 16; 15]];
  [[56; 33; 27]; [55; 32; 25]; [55; 32; 24]; [55; 32; 23]; [55; 32; 23; 20];
   [55; 32; 23; 19]; [55; 32; 23; 18]; [55; 32; 23; 18]; [55; 32; 23; 18; 16]; [55; 32; 23; 18; 15];
   [55; 32; 23; 18; 15]; [55; 32; 23; 18; 15]; [55; 32; 23; 18; 15; 14]; [55; 32; 23; 18; 16; 14];
   [55; 32; 23; 18; 16; 14]]]

/// `Admissible`: the stacking window and the rate range `1..4` (`whir_queries`).
let admissible (mu log_inv_rate: nat) : bool =
  min_log_stack <= mu && mu <= max_log_stack && 1 <= log_inv_rate && log_inv_rate <= 4

/// `List.getD`.
let rec get_d (#a: Type) (xs: list a) (i: nat) (d: a) : Tot a (decreases xs) =
  match xs with
  | [] -> d
  | x :: rest -> if i = 0 then x else get_d rest (i - 1) d

/// `List.zipWith` of `ladder`: a geometry entry and its query count make a level.
let rec zip_levels (geometry: list (nat & nat)) (queries: list nat) : Tot (list level) (decreases geometry) =
  match geometry, queries with
  | (f, r) :: gs, q :: qs -> { fold = f; log_inv_rate = r; queries = q } :: zip_levels gs qs
  | _ -> []

/// `ladder`: `derive_config(log_n, log_inv_rate)`; `None` outside the window or on a count mismatch.
let ladder (mu log_inv_rate: nat) : option (list level) =
  if admissible mu log_inv_rate then
    let geometry = ladder_shape mu log_inv_rate in
    let queries = get_d (get_d query_table (sub log_inv_rate 1) []) (sub mu min_log_stack) [] in
    if L.length geometry = L.length queries then Some (zip_levels geometry queries) else None
  else None

/// {2 Arithmetic}

/// `K` addition, the XOR of the words. Opaque to SMT, as `eadd` is.
[@@"opaque_to_smt"] inline_for_extraction
let kadd (a b: k) : k = U64.logxor a b

/// `K` multiplication, without the implementation's refinement. Opaque to SMT, as `emul` is.
[@@"opaque_to_smt"] inline_for_extraction
let kmul (a b: k) : k = k_mul a b

/// `ofK`: `K` into `E` as the constant coefficient.
let of_k (a: k) : e = { c0 = a; c1 = 0uL }

/// `E.ofLimbs`.
let e_of_limbs (c0 c1: k) : e = { c0 = c0; c1 = c1 }

/// `K.ofBits`: a position's low 64 bits as the polynomial with those coefficients.
let k_of_bits (n: nat) : k = U64.uint_to_t (n % pow2 64)

/// `extRow` (`ext_row`): leaf words regrouped into `E`, two per value; a trailing odd word dropped.
let rec ext_row (words: Seq.seq k) : Tot (Seq.seq e) (decreases Seq.length words) =
  if Seq.length words < 2 then Seq.empty
  else Seq.cons (e_of_limbs (Seq.index words 0) (Seq.index words 1)) (ext_row (Seq.slice words 2 (Seq.length words)))

/// The layer map of `subspaceRootsAux`: `value * value + last * value`.
let square_shift (last: k) (layer: Seq.seq k) : Seq.seq k =
  Seq.init (Seq.length layer) (fun i -> kadd (kmul (Seq.index layer i) (Seq.index layer i)) (kmul last (Seq.index layer i)))

/// `subspaceRootsAux` (the layers of `subspace_roots`).
let rec subspace_roots_aux (n: nat) (last: k) (layer: Seq.seq k) : Tot (Seq.seq k) (decreases n) =
  if n = 0 then Seq.empty
  else
    let next = square_shift last layer in
    if Seq.length next = 0 then Seq.empty
    else let root = Seq.index next 0 in Seq.cons root (subspace_roots_aux (n - 1) root (Seq.tail next))

/// The first layer of `subspaceRoots`: `K.ofBits (2^(i + 1))` for `i < log_n`.
let first_layer (log_n: nat) : Seq.seq k = Seq.init log_n (fun i -> k_of_bits (pow2 (i + 1)))

/// `subspaceRoots` (`subspace_roots(log_n)`): `1`, then the subspace polynomials' normalizers.
let subspace_roots (log_n: nat) : Seq.seq k =
  Seq.cons 1uL (subspace_roots_aux log_n 1uL (first_layer log_n))

/// `subspaceAtAux` (the loop of `Subspace::at`): `What_i(x) = W_i(x) W_i(β_i)^-1`, then
/// `W_(i+1) = W_i^2 + W_i(β_i) W_i`. The pairs are (root, inverse).
let rec subspace_at_aux (pairs: Seq.seq (k & k)) (basis: k) : Tot (Seq.seq k) (decreases Seq.length pairs) =
  if Seq.length pairs = 0 then Seq.empty
  else
    let rest = Seq.tail pairs in
    let root = fst (Seq.head pairs) in
    let inverse = snd (Seq.head pairs) in
    Seq.cons (kmul basis inverse) (subspace_at_aux rest (kadd (kmul basis basis) (kmul root basis)))

/// The step of `novelBasis`'s fold: double the basis by `value` until it has `count` elements.
let novel_step (count: nat) (basis: Seq.seq k) (value: k) : Seq.seq k =
  if count <= Seq.length basis then basis
  else Seq.append basis (Seq.init (Seq.length basis) (fun i -> kmul (Seq.index basis i) value))

let rec novel_fold (count: nat) (basis: Seq.seq k) (what: Seq.seq k) : Tot (Seq.seq k) (decreases Seq.length what) =
  if Seq.length what = 0 then basis else novel_fold count (novel_step count basis (Seq.head what)) (Seq.tail what)

/// `List.take`.
let take (#a: Type) (n: nat) (xs: Seq.seq a) : Seq.seq a =
  if n <= Seq.length xs then Seq.slice xs 0 n else xs

/// `novelBasis` (`novel_basis(what, count)`): `X_c(x) = Π_{c_i = 1} What_i(x)` for `c < count`.
let novel_basis (what: Seq.seq k) (count: nat) : Seq.seq k = take count (novel_fold count (Seq.create 1 1uL) what)

/// `zipWith (fun p b => p * ofK b)`, to the shorter length.
let mul_by_k (ps: Seq.seq e) (bs: Seq.seq k) : Seq.seq e =
  let n = ML.min (Seq.length ps) (Seq.length bs) in
  Seq.init n (fun i -> emul (Seq.index ps i) (of_k (Seq.index bs i)))

/// `novelEval` (`novel_eval(coefficients, what)`): `Σ_c p_c X_c(x)`.
let novel_eval (coefficients: Seq.seq e) (what: Seq.seq k) : e =
  sum_e (mul_by_k coefficients (novel_basis what (Seq.length coefficients)))

/// `FoldRound`: `P = G + (α + β X) F`.
type fold_round = { alpha: e; beta: e }

/// `foldLanes`: adjacent lanes `(f, g)` become `g + (α + β x) f`.
let rec fold_lanes (x: k) (round: fold_round) (values: Seq.seq e) : Tot (Seq.seq e) (decreases Seq.length values) =
  if Seq.length values < 2 then Seq.empty
  else
    let f = Seq.index values 0 in
    let g = Seq.index values 1 in
    Seq.cons (eadd g (emul (eadd round.alpha (emul round.beta (of_k x))) f))
             (fold_lanes x round (Seq.slice values 2 (Seq.length values)))

let rec fold_all (x: k) (values: Seq.seq e) (rounds: Seq.seq fold_round) : Tot (Seq.seq e) (decreases Seq.length rounds) =
  if Seq.length rounds = 0 then values else fold_all x (fold_lanes x (Seq.head rounds) values) (Seq.tail rounds)

/// `foldRow` (`fold_row(values, x, rounds)`): the row folded round by round; `0` if nothing is left.
let fold_row (values: Seq.seq e) (x: k) (rounds: Seq.seq fold_round) : e =
  let r = fold_all x values rounds in
  if Seq.length r = 0 then zero else Seq.index r 0

/// `GluedClaim`.
noeq type glued_claim = { scalar: e; fold_start: nat; weight_at: Seq.seq e -> e }

/// `WhirState`: the running claim, every fold round's `α`, the glued claims.
noeq type whir_state = { claim: e; alphas: Seq.seq e; glued: Seq.seq glued_claim }

/// {2 Programs}
///
/// Every continuation is a named function, not a lambda, so that the unfolding lemmas below restate the same terms
/// (as in `LeanVm.Spec.Sumcheck`).

/// The claim of `foldRound`: `u0 + α (u0 + claim) + α² w + β c0 + α β (c0 + c1)`.
let fold_claim (claim u0 w c0 c1 alpha beta: e) : e =
  eadd (eadd (eadd (eadd u0 (emul alpha (eadd u0 claim))) (emul (emul alpha alpha) w)) (emul beta c0))
       (emul (emul alpha beta) (eadd c0 c1))

/// What `foldRound` returns.
let fold_result (s: whir_state) (u0 w c0 c1 alpha beta: e) : whir_state & fold_round =
  ({ s with claim = fold_claim s.claim u0 w c0 c1 alpha beta; alphas = Seq.snoc s.alphas alpha },
   { alpha = alpha; beta = beta })

let fold_after_beta (s: whir_state) (u0 w c0 c1 alpha beta: e) : prog (whir_state & fold_round) =
  Ret (fold_result s u0 w c0 c1 alpha beta)

let fold_after_alpha (s: whir_state) (u0 w c0 c1 alpha: e) : prog (whir_state & fold_round) =
  bind sample_challenge (fold_after_beta s u0 w c0 c1 alpha)

let fold_after_grind (s: whir_state) (u0 w c0 c1: e) (_: unit) : prog (whir_state & fold_round) =
  bind sample_challenge (fold_after_alpha s u0 w c0 c1)

let fold_after_c1 (s: whir_state) (u0 w c0 c1: e) : prog (whir_state & fold_round) =
  bind (grind_pow fold_grinding_bits) (fold_after_grind s u0 w c0 c1)

let fold_after_c0 (s: whir_state) (u0 w c0: e) : prog (whir_state & fold_round) =
  bind read_scalar (fold_after_c1 s u0 w c0)

let fold_after_w (s: whir_state) (u0 w: e) : prog (whir_state & fold_round) =
  bind read_scalar (fold_after_c0 s u0 w)

let fold_after_u0 (s: whir_state) (u0: e) : prog (whir_state & fold_round) =
  bind read_scalar (fold_after_w s u0)

/// `foldRound`: four scalars, a grind, `α` and `β`; the claim folded at `α`.
let fold_round_prog (s: whir_state) : prog (whir_state & fold_round) =
  bind read_scalar (fold_after_u0 s)

let cons_round (round: fold_round) (srs: whir_state & Seq.seq fold_round) : prog (whir_state & Seq.seq fold_round) =
  Ret (fst srs, Seq.cons round (snd srs))

/// `foldRounds`: a level's fold rounds, in order.
let rec fold_rounds (n: nat) (s: whir_state) : Tot (prog (whir_state & Seq.seq fold_round)) (decreases %[n; 1]) =
  if n = 0 then Ret (s, Seq.empty)
  else bind (fold_round_prog s) (rounds_after_round (n - 1))

and rounds_after_round (m: nat) (sr: whir_state & fold_round)
  : Tot (prog (whir_state & Seq.seq fold_round)) (decreases %[m; 2])
  = bind (fold_rounds m (fst sr)) (cons_round (snd sr))

/// `levelShape`: `2^(μ + rate)` leaves of `width` words, as (log height, width).
let level_shape (message_log_before: nat) (lv: level) (width: nat) : nat & nat =
  (sub message_log_before lv.fold + lv.log_inv_rate, width)

/// `eToNat`: limb 0 plus `2^64` times limb 1.
let e_to_nat (x: e) : nat = U64.v x.c0 + pow2 64 * U64.v x.c1

/// Lean `ℕ` division, `n / 0 = 0`.
let ndiv (a b: nat) : nat = if b = 0 then 0 else a / b

/// The positions of one sample in `sampleQueriesAux`: `(bits >>> (c * depth)) % 2^depth` for `c < n`.
let query_chunk (bits depth n: nat) : Seq.seq nat = Seq.init n (fun c -> ((bits / pow2 (c * depth)) % pow2 depth <: nat))

let append_queries (chunk rest: Seq.seq nat) : prog (Seq.seq nat) = Ret (Seq.append chunk rest)

/// `sampleQueriesAux` (the loop of `sample_queries`): up to `128 / depth` positions a sample, low bits first.
let rec sample_queries_aux (depth fuel remaining: nat) : Tot (prog (Seq.seq nat)) (decreases %[fuel; 1]) =
  if fuel = 0 then Ret Seq.empty
  else if remaining = 0 then Ret Seq.empty
  else bind sample_challenge (queries_after_sample depth (fuel - 1) remaining)

and queries_after_sample (depth fuel remaining: nat) (c: e) : Tot (prog (Seq.seq nat)) (decreases %[fuel; 2]) =
  let bits = e_to_nat c in
  let n = ML.min (ndiv 128 depth) remaining in
  bind (sample_queries_aux depth fuel (sub remaining n)) (append_queries (query_chunk bits depth n))

/// `sampleQueries` (`sample_queries(transcript, 2^depth, count)`).
let sample_queries (depth count: nat) : prog (Seq.seq nat) = sample_queries_aux depth count count

/// `liftOption`.
let lift_option (#a: Type) (o: option a) : prog a = match o with None -> Fail | Some x -> Ret x

let cons_challenge (x: e) (xs: Seq.seq e) : prog (Seq.seq e) = Ret (Seq.cons x xs)

/// `sampleChallenges`. Also in `LeanVm.Spec.RingSwitch` and `LeanVm.Spec.Bus`; to be shared.
let rec sample_challenges (n: nat) : Tot (prog (Seq.seq e)) (decreases %[n; 1]) =
  if n = 0 then Ret Seq.empty else bind sample_challenge (challenges_after_sample (n - 1))

and challenges_after_sample (m: nat) (x: e) : Tot (prog (Seq.seq e)) (decreases %[m; 2]) =
  bind (sample_challenges m) (cons_challenge x)

/// `StackClaim`: a weight on the stack's point and its claimed value.
let stack_claim = (Seq.seq e -> e) & e

let ood_after_value (z: Seq.seq e) (value: e) : prog stack_claim = Ret (ML.eq_eval z, value)

let ood_after_point (z: Seq.seq e) : prog stack_claim = bind read_scalar (ood_after_value z)

let ood_after_grind (stack_log: nat) (_: unit) : prog stack_claim =
  bind (sample_challenges stack_log) ood_after_point

/// `readOod` (`read_ood(transcript, stack_log, OOD_GRINDING_BITS)`, `lib.rs`): a grind, a point `z`, the value; the
/// claim `eq(z, ·)`.
let read_ood (stack_log: nat) : prog stack_claim =
  bind (grind_pow ood_grinding_bits) (ood_after_grind stack_log)

/// `maxStackedClaims`: `MAX_STACKED_CLAIMS` (`lib.rs`).
let max_stacked_claims : nat = 512

/// The `K` inverse, `0` to `0`, as `a^(2^64 - 2)`: the product of `a^(2^i)` for `1 <= i <= 63`. The Lean takes
/// `⁻¹` of mathlib's field `BF64`; this is the same value, not its definition.
let rec kinv_loop (i: nat) (sq acc: k) : Tot k (decreases i) =
  if i = 0 then acc else kinv_loop (i - 1) (kmul sq sq) (kmul acc sq)

let kinv (a: k) : k = kinv_loop 63 (kmul a a) 1uL

/// The roots of `subspaceAt` with their inverses.
let at_pairs (roots: Seq.seq k) : Seq.seq (k & k) =
  Seq.init (Seq.length roots) (fun i -> (Seq.index roots i, kinv (Seq.index roots i)))

/// `subspaceAt` (`Subspace::new(mu).at(x)`): `What_i(x) = W_i(x) / W_i(β_i)` for `i <= mu`.
let subspace_at (mu: nat) (x: k) : Seq.seq k = subspace_at_aux (at_pairs (subspace_roots mu)) x

/// The inner fold of `inducedWeight`: `product * (1 + challenge * ofK (1 + value))` over `zip point what`.
let rec induced_product (product: e) (point: Seq.seq e) (what: Seq.seq k)
  : Tot e (decreases Seq.length point) =
  if Seq.length point = 0 || Seq.length what = 0 then product
  else
    induced_product (emul product (eadd one (emul (Seq.head point) (of_k (kadd 1uL (Seq.head what))))))
                    (Seq.tail point) (Seq.tail what)

/// The outer fold of `inducedWeight`, over `zip queryWeights queries`.
let rec induced_sum (message_log: nat) (acc: e) (query_weights: Seq.seq e) (queries: Seq.seq nat) (point: Seq.seq e)
  : Tot e (decreases Seq.length query_weights) =
  if Seq.length query_weights = 0 || Seq.length queries = 0 then acc
  else
    let what = subspace_at message_log (k_of_bits (Seq.head queries)) in
    induced_sum message_log (eadd acc (induced_product (Seq.head query_weights) point what))
                (Seq.tail query_weights) (Seq.tail queries) point

/// `inducedWeight` (`induced_weight(message_log, queries, query_weights, point)`):
/// `Σ_q w_q Π_k (1 + p_k (1 + What_k(x_q)))`.
let induced_weight (message_log: nat) (queries: Seq.seq nat) (query_weights point: Seq.seq e) : e =
  induced_sum message_log zero query_weights queries point

/// `glueLevel`: the out-of-domain claim with `λ`, weight `eq(point, ·)`, then the query batch with `λ²`, weight
/// the induced one.
let glue_level (s: whir_state) (lam: e) (mu: nat) (ood_point: Seq.seq e) (ood_value: e)
               (queries: Seq.seq nat) (query_weights: Seq.seq e) (batched: e) : whir_state =
  { s with claim = eadd (eadd s.claim (emul lam ood_value)) (emul (emul lam lam) batched);
           glued = Seq.append s.glued
             (Seq.cons { scalar = lam; fold_start = Seq.length s.alphas;
                         weight_at = ML.eq_eval ood_point }
               (Seq.create 1 { scalar = emul lam lam; fold_start = Seq.length s.alphas;
                               weight_at = induced_weight mu queries query_weights })) }

/// {2 Pure parts of `whirLevels`}

/// `List.drop`.
let drop (#a: Type) (n: nat) (xs: Seq.seq a) : Seq.seq a =
  if n <= Seq.length xs then Seq.slice xs n (Seq.length xs) else Seq.empty

/// `lanesOf` in `whirLevels`: level 0's leaf words reversed into `E`, a deeper level's regrouped by `ext_row`.
let lanes_of (index: nat) (row: Seq.seq k) : Seq.seq e =
  if index = 0 then Seq.init (Seq.length row) (fun i -> of_k (Seq.index row (Seq.length row - 1 - i)))
  else ext_row row

#push-options "--fuel 0 --ifuel 0"
/// The final level's query check in `whirLevels`: every opened row, folded at its point, is the folded lane's
/// novel-basis value there (`List.all` over `zip queries words`).
let rec final_queries_ok (index mu: nat) (folded: Seq.seq e) (rounds: Seq.seq fold_round)
                         (queries: Seq.seq nat) (words: Seq.seq (Seq.seq k))
  : Tot bool (decreases Seq.length queries) =
  if Seq.length queries = 0 || Seq.length words = 0 then true
  else
    let x = k_of_bits (Seq.head queries) in
    fold_row (lanes_of index (Seq.head words)) x rounds = novel_eval folded (subspace_at mu x) &&
    final_queries_ok index mu folded rounds (Seq.tail queries) (Seq.tail words)
#pop-options

/// `List.getD` on `K`, default `0`.
let k_get_d (xs: Seq.seq k) (i: nat) : k = if i < Seq.length xs then Seq.index xs i else 0uL

/// One term of a non-final level's `batched`: `w_q (foldRow row x rounds + novelEval high What · What_μ(x))`.
let batched_term (index mu: nat) (high: Seq.seq e) (rounds: Seq.seq fold_round) (query: nat) (row: Seq.seq k)
                 (query_weight: e) : e =
  let x = k_of_bits query in
  let what = subspace_at mu x in
  emul query_weight (eadd (fold_row (lanes_of index row) x rounds) (emul (novel_eval high what) (of_k (k_get_d what mu))))

/// A non-final level's `batched`: `sumE (zipWith _ (zip queries words) queryWeights)`.
let batched (index mu: nat) (high: Seq.seq e) (rounds: Seq.seq fold_round) (queries: Seq.seq nat)
            (words: Seq.seq (Seq.seq k)) (query_weights: Seq.seq e) : e =
  let n = ML.min (ML.min (Seq.length queries) (Seq.length words)) (Seq.length query_weights) in
  sum_e (Seq.init n (fun i -> batched_term index mu high rounds (Seq.index queries i) (Seq.index words i)
                                           (Seq.index query_weights i)))

/// The fold of the final level's `weight`: each glued claim's scalar times its weight at `point.drop foldStart`.
let rec glued_weight (w: e) (glued: Seq.seq glued_claim) (point: Seq.seq e) : Tot e (decreases Seq.length glued) =
  if Seq.length glued = 0 then w
  else
    let g = Seq.head glued in
    glued_weight (eadd w (emul g.scalar (g.weight_at (drop g.fold_start point)))) (Seq.tail glued) point

/// The final level's `weight`, starting from `evaluateBasis (point.drop laneFolds ++ point.take laneFolds)`.
let final_weight (s: whir_state) (point: Seq.seq e) (lane_folds: nat) (evaluate_basis: Seq.seq e -> e) : e =
  glued_weight (evaluate_basis (Seq.append (drop lane_folds point) (take lane_folds point))) s.glued point

/// {2 Pure parts of `verifyStackedOpening`}

/// `dot scales (claims.map (·.2))`: the batched target.
let stacked_target (scales: Seq.seq e) (claims: Seq.seq stack_claim) : e =
  ML.dot scales (Seq.init (Seq.length claims) (fun i -> snd (Seq.index claims i)))

/// `fun point ↦ dot scales (claims.map fun c ↦ c.1 point)`: the batched weight.
let stacked_basis (scales: Seq.seq e) (claims: Seq.seq stack_claim) (point: Seq.seq e) : e =
  ML.dot scales (Seq.init (Seq.length claims) (fun i -> fst (Seq.index claims i) point))

/// {2 The final level of `whirLevels`}
///
/// `lane_folds` and `evaluate_basis` are `whirLevels`'s; `mu` is the variables left after the level's folds, `s` and
/// `rounds` what its fold rounds returned.

let final_after_sumcheck (lane_folds: nat) (evaluate_basis: Seq.seq e -> e) (mu: nat) (s: whir_state)
                         (folded: Seq.seq e) (tc: Seq.seq e & e) : prog unit =
  let point = Seq.append s.alphas (fst tc) in
  require (emul (final_weight s point lane_folds evaluate_basis) (ML.multilinear_eval (take (pow2 mu) folded) (fst tc))
           = snd tc)

let final_after_check (lane_folds: nat) (evaluate_basis: Seq.seq e -> e) (mu: nat) (s: whir_state)
                      (folded: Seq.seq e) (_: unit) : prog unit =
  bind (sumcheck s.claim 3 (Seq.create mu None)) (final_after_sumcheck lane_folds evaluate_basis mu s folded)

let final_after_words (lane_folds: nat) (evaluate_basis: Seq.seq e -> e) (index mu: nat) (s: whir_state)
                      (rounds: Seq.seq fold_round) (folded: Seq.seq e) (queries: Seq.seq nat)
                      (words: Seq.seq (Seq.seq k)) : prog unit =
  bind (require (final_queries_ok index mu folded rounds queries words))
       (final_after_check lane_folds evaluate_basis mu s folded)

let final_after_queries (lane_folds: nat) (evaluate_basis: Seq.seq e -> e) (index mu: nat) (s: whir_state)
                        (rounds: Seq.seq fold_round) (folded: Seq.seq e) (queries: Seq.seq nat) : prog unit =
  bind (query_openings index queries) (final_after_words lane_folds evaluate_basis index mu s rounds folded queries)

let final_after_grind (lane_folds: nat) (evaluate_basis: Seq.seq e -> e) (index mu: nat) (lv: level) (s: whir_state)
                      (rounds: Seq.seq fold_round) (folded: Seq.seq e) (_: unit) : prog unit =
  bind (sample_queries (mu + lv.log_inv_rate) lv.queries)
       (final_after_queries lane_folds evaluate_basis index mu s rounds folded)

let final_after_folded (lane_folds: nat) (evaluate_basis: Seq.seq e -> e) (index mu: nat) (lv: level) (s: whir_state)
                       (rounds: Seq.seq fold_round) (folded: Seq.seq e) : prog unit =
  bind (grind_pow query_grinding_bits) (final_after_grind lane_folds evaluate_basis index mu lv s rounds folded)

/// The final level after its fold rounds: the whole folded lane, a grind, the queries checked against it, then a
/// sumcheck over the low part.
let final_level (lane_folds: nat) (evaluate_basis: Seq.seq e -> e) (index mu: nat) (lv: level) (s: whir_state)
                (rounds: Seq.seq fold_round) : prog unit =
  bind (read_scalars (pow2 mu + lv.fold)) (final_after_folded lane_folds evaluate_basis index mu lv s rounds)

/// {2 A non-final level of `whirLevels`}
///
/// `next` runs the levels after this one from the glued state.

let nonfinal_after_words (index mu: nat) (s: whir_state) (rounds: Seq.seq fold_round) (next: whir_state -> prog unit)
                         (high ood_point: Seq.seq e) (ood_value: e) (queries: Seq.seq nat) (lam: e)
                         (words: Seq.seq (Seq.seq k)) : prog unit =
  let query_weights = ML.powers lam (Seq.length queries) in
  next (glue_level s lam mu ood_point ood_value queries query_weights
          (batched index mu high rounds queries words query_weights))

let nonfinal_after_lambda (index mu: nat) (s: whir_state) (rounds: Seq.seq fold_round) (next: whir_state -> prog unit)
                          (high ood_point: Seq.seq e) (ood_value: e) (queries: Seq.seq nat) (lam: e) : prog unit =
  bind (query_openings index queries) (nonfinal_after_words index mu s rounds next high ood_point ood_value queries lam)

let nonfinal_after_queries (index mu: nat) (s: whir_state) (rounds: Seq.seq fold_round) (next: whir_state -> prog unit)
                           (high ood_point: Seq.seq e) (ood_value: e) (queries: Seq.seq nat) : prog unit =
  bind sample_challenge (nonfinal_after_lambda index mu s rounds next high ood_point ood_value queries)

let nonfinal_after_query_grind (index mu: nat) (lv: level) (s: whir_state) (rounds: Seq.seq fold_round)
                               (next: whir_state -> prog unit) (high ood_point: Seq.seq e) (ood_value: e) (_: unit)
  : prog unit =
  bind (sample_queries (mu + lv.log_inv_rate) lv.queries)
       (nonfinal_after_queries index mu s rounds next high ood_point ood_value)

let nonfinal_after_ood_value (index mu: nat) (lv: level) (s: whir_state) (rounds: Seq.seq fold_round)
                             (next: whir_state -> prog unit) (high ood_point: Seq.seq e) (ood_value: e) : prog unit =
  bind (grind_pow query_grinding_bits) (nonfinal_after_query_grind index mu lv s rounds next high ood_point ood_value)

let nonfinal_after_ood_point (index mu: nat) (lv: level) (s: whir_state) (rounds: Seq.seq fold_round)
                             (next: whir_state -> prog unit) (high ood_point: Seq.seq e) : prog unit =
  bind read_scalar (nonfinal_after_ood_value index mu lv s rounds next high ood_point)

let nonfinal_after_ood_grind (index mu: nat) (lv: level) (s: whir_state) (rounds: Seq.seq fold_round)
                             (next: whir_state -> prog unit) (high: Seq.seq e) (_: unit) : prog unit =
  bind (sample_challenges mu) (nonfinal_after_ood_point index mu lv s rounds next high)

let nonfinal_after_high (index mu: nat) (lv: level) (s: whir_state) (rounds: Seq.seq fold_round)
                        (next: whir_state -> prog unit) (high: Seq.seq e) : prog unit =
  bind (grind_pow ood_grinding_bits) (nonfinal_after_ood_grind index mu lv s rounds next high)

let nonfinal_after_commit (index mu: nat) (lv: level) (s: whir_state) (rounds: Seq.seq fold_round)
                          (next: whir_state -> prog unit) (_: unit) : prog unit =
  bind (read_scalars lv.fold) (nonfinal_after_high index mu lv s rounds next)

/// A non-final level after its fold rounds: the next commitment's root, the high part, the out-of-domain point and
/// value (`read_ood`, inline), the queries, `λ`, the openings; the claims glued, then `next`.
let nonfinal_level (index mu: nat) (lv nxt: level) (s: whir_state) (rounds: Seq.seq fold_round)
                   (next: whir_state -> prog unit) : prog unit =
  let shape = level_shape mu nxt (2 * pow2 nxt.fold) in
  bind (read_commitment (fst shape) (snd shape)) (nonfinal_after_commit index mu lv s rounds next)

/// {2 `whirLevels`, `verifyWhir`, `commitStack`, `verifyStackedOpening`}

/// A level after its fold rounds: the final level if no level follows, else a non-final one.
let level_after_folds (log_n lane_folds: nat) (evaluate_basis: Seq.seq e -> e) (index: nat) (lv: level)
                      (rest: list level) (next: whir_state -> prog unit) (sr: whir_state & Seq.seq fold_round)
  : prog unit =
  let s = fst sr in
  let rounds = snd sr in
  let mu = sub log_n (Seq.length s.alphas) in
  match rest with
  | [] -> final_level lane_folds evaluate_basis index mu lv s rounds
  | nxt :: _ -> nonfinal_level index mu lv nxt s rounds next

/// `whirLevels`: the level loop of `verify_whir` (`crates/verifier/src/whir.rs`). `index` is the level's index and
/// the index of the commitment it opens; `lane_folds` is `config.folds[0]`. Fails on an empty ladder.
let rec whir_levels (log_n lane_folds: nat) (evaluate_basis: Seq.seq e -> e) (index: nat) (levels: list level)
                    (s: whir_state)
  : Tot (prog unit) (decreases levels)
  = match levels with
    | [] -> Fail
    | lv :: rest ->
      bind (fold_rounds lv.fold s)
           (level_after_folds log_n lane_folds evaluate_basis index lv rest
              (whir_levels log_n lane_folds evaluate_basis (index + 1) rest))

/// `(config.head?.map (·.fold)).getD 0`.
let first_fold (config: list level) : nat = match config with [] -> 0 | lv :: _ -> lv.fold

let initial_state (target: e) : whir_state = { claim = target; alphas = Seq.empty; glued = Seq.empty }

let whir_after_config (log_n: nat) (target: e) (evaluate_basis: Seq.seq e -> e) (config: list level) : prog unit =
  whir_levels log_n (first_fold config) evaluate_basis 0 config (initial_state target)

/// `verifyWhir`: `verify_whir(transcript, log_n, log_inv_rate, target, root, evaluate_basis)`
/// (`crates/verifier/src/whir.rs`), the root being commitment `0`.
let verify_whir (log_n log_inv_rate: nat) (target: e) (evaluate_basis: Seq.seq e -> e) : prog unit =
  bind (lift_option (ladder log_n log_inv_rate)) (whir_after_config log_n target evaluate_basis)

let commit_after_config (log_n: nat) (config: list level) : prog unit =
  match config with
  | [] -> Fail
  | lv :: _ ->
    let shape = level_shape log_n lv (pow2 lv.fold) in
    read_commitment (fst shape) (snd shape)

/// `commitStack`: the stack's root, commitment `0`, in the shape level `0` opens it at (`walk`, step 2, called by
/// `verify_execution`, `crates/verifier/src/lib.rs`).
let commit_stack (log_n log_inv_rate: nat) : prog unit =
  bind (lift_option (ladder log_n log_inv_rate)) (commit_after_config log_n)

let stacked_after_challenge (stack_log log_inv_rate: nat) (claims: Seq.seq stack_claim) (c: e) : prog unit =
  let scales = ML.powers c (Seq.length claims) in
  verify_whir stack_log log_inv_rate (stacked_target scales claims) (stacked_basis scales claims)

let stacked_after_check (stack_log log_inv_rate: nat) (claims: Seq.seq stack_claim) (_: unit) : prog unit =
  bind sample_challenge (stacked_after_challenge stack_log log_inv_rate claims)

/// `verifyStackedOpening`: `verify_stacked_opening(transcript, root, stack_log, log_inv_rate, claims)`
/// (`crates/verifier/src/lib.rs`): at most `maxStackedClaims` claims, batched by the powers of one challenge into one
/// WHIR opening.
let verify_stacked_opening (stack_log log_inv_rate: nat) (claims: Seq.seq stack_claim) : prog unit =
  bind (require (Seq.length claims <= max_stacked_claims)) (stacked_after_check stack_log log_inv_rate claims)

/// {2 Unfolding, one step at a time}
///
/// What an implementation proves against: each program's run as the runs of its steps in turn.

let fold_round_unfold (s: whir_state) (st: pstate)
  : Lemma (run (fold_round_prog s) st ==
           (match run read_scalar st with
            | None -> None
            | Some (u0, st1) ->
            match run read_scalar st1 with
            | None -> None
            | Some (w, st2) ->
            match run read_scalar st2 with
            | None -> None
            | Some (c0, st3) ->
            match run read_scalar st3 with
            | None -> None
            | Some (c1, st4) ->
            match run (grind_pow fold_grinding_bits) st4 with
            | None -> None
            | Some (_, st5) ->
            match run sample_challenge st5 with
            | None -> None
            | Some (alpha, st6) ->
            match run sample_challenge st6 with
            | None -> None
            | Some (beta, st7) -> Some (fold_result s u0 w c0 c1 alpha beta, st7)))
  = run_bind read_scalar (fold_after_u0 s) st;
    match run read_scalar st with
    | None -> ()
    | Some (u0, st1) ->
    run_bind read_scalar (fold_after_w s u0) st1;
    match run read_scalar st1 with
    | None -> ()
    | Some (w, st2) ->
    run_bind read_scalar (fold_after_c0 s u0 w) st2;
    match run read_scalar st2 with
    | None -> ()
    | Some (c0, st3) ->
    run_bind read_scalar (fold_after_c1 s u0 w c0) st3;
    match run read_scalar st3 with
    | None -> ()
    | Some (c1, st4) ->
    run_bind (grind_pow fold_grinding_bits) (fold_after_grind s u0 w c0 c1) st4;
    match run (grind_pow fold_grinding_bits) st4 with
    | None -> ()
    | Some (_, st5) ->
    run_bind sample_challenge (fold_after_alpha s u0 w c0 c1) st5;
    match run sample_challenge st5 with
    | None -> ()
    | Some (alpha, st6) -> run_bind sample_challenge (fold_after_beta s u0 w c0 c1 alpha) st6

let fold_rounds_zero (s: whir_state) : Lemma (fold_rounds 0 s == Ret (s, Seq.empty)) =
  assert (fold_rounds 0 s == Ret (s, Seq.empty))
    by (FStar.Tactics.V2.norm [delta_only [`%fold_rounds]; zeta; iota; primops]; FStar.Tactics.V2.smt ())

let fold_rounds_unfold (n: pos) (s: whir_state) (st: pstate)
  : Lemma (run (fold_rounds n s) st ==
           (match run (fold_round_prog s) st with
            | None -> None
            | Some ((s1, round), st1) ->
              match run (fold_rounds (n - 1) s1) st1 with
              | None -> None
              | Some ((s2, rs), st2) -> Some ((s2, Seq.cons round rs), st2)))
  = assert (fold_rounds n s == bind (fold_round_prog s) (rounds_after_round (n - 1)))
      by (FStar.Tactics.V2.norm [delta_only [`%fold_rounds]; zeta; iota; primops]; FStar.Tactics.V2.smt ());
    run_bind (fold_round_prog s) (rounds_after_round (n - 1)) st;
    match run (fold_round_prog s) st with
    | None -> ()
    | Some (sr, st1) ->
      assert (rounds_after_round (n - 1) sr == bind (fold_rounds (n - 1) (fst sr)) (cons_round (snd sr)))
        by (FStar.Tactics.V2.norm [delta_only [`%rounds_after_round]; zeta; iota; primops]; FStar.Tactics.V2.smt ());
      run_bind (fold_rounds (n - 1) (fst sr)) (cons_round (snd sr)) st1

/// The first `j` fold rounds: the state, the rounds so far, the interpreter's state.
let rec fold_upto (s: whir_state) (st: pstate) (j: nat)
  : Tot (option (whir_state & Seq.seq fold_round & pstate)) (decreases j)
  = if j = 0 then Some (s, Seq.empty, st)
    else match fold_upto s st (j - 1) with
         | None -> None
         | Some (s1, rs, st1) ->
           match run (fold_round_prog s1) st1 with
           | None -> None
           | Some ((s2, round), st2) -> Some (s2, Seq.snoc rs round, st2)

let append_cons_snoc_rounds (rs: Seq.seq fold_round) (r: fold_round) (rs2: Seq.seq fold_round)
  : Lemma (Seq.append rs (Seq.cons r rs2) == Seq.append (Seq.snoc rs r) rs2)
  = assert (Seq.equal (Seq.append rs (Seq.cons r rs2)) (Seq.append (Seq.snoc rs r) rs2))

/// Running `n` fold rounds is running the first `j`, then the rest.
let rec fold_rounds_split (n: nat) (s: whir_state) (st: pstate) (j: nat { j <= n })
  : Lemma (ensures run (fold_rounds n s) st ==
                   (match fold_upto s st j with
                    | None -> None
                    | Some (s1, rs, st1) ->
                      match run (fold_rounds (n - j) s1) st1 with
                      | None -> None
                      | Some ((s2, rs2), st2) -> Some ((s2, Seq.append rs rs2), st2)))
          (decreases j)
  = if j = 0 then begin
      match run (fold_rounds n s) st with
      | None -> ()
      | Some ((_, rs2), _) -> assert (Seq.equal (Seq.append Seq.empty rs2) rs2)
    end else begin
      fold_rounds_split n s st (j - 1);
      match fold_upto s st (j - 1) with
      | None -> ()
      | Some (s1, rs, st1) ->
        fold_rounds_unfold (n - (j - 1)) s1 st1;
        match run (fold_round_prog s1) st1 with
        | None -> ()
        | Some ((s2, r), st2) ->
          match run (fold_rounds (n - j) s2) st2 with
          | None -> ()
          | Some ((_, rs2), _) -> append_cons_snoc_rounds rs r rs2
    end

/// After the last fold round nothing is left to run.
let fold_rounds_done (n: nat) (s: whir_state) (st: pstate)
  : Lemma (run (fold_rounds n s) st ==
           (match fold_upto s st n with
            | None -> None
            | Some (s1, rs, st1) -> Some ((s1, rs), st1)))
  = fold_rounds_split n s st n;
    match fold_upto s st n with
    | None -> ()
    | Some (s1, rs, st1) ->
      fold_rounds_zero s1;
      assert (Seq.equal (Seq.append rs Seq.empty) rs)

let sample_challenges_zero (st: pstate) : Lemma (run (sample_challenges 0) st == Some (Seq.empty, st)) =
  assert (sample_challenges 0 == Ret Seq.empty)
    by (FStar.Tactics.V2.norm [delta_only [`%sample_challenges]; zeta; iota; primops]; FStar.Tactics.V2.smt ())

let sample_challenges_unfold (n: pos) (st: pstate)
  : Lemma (run (sample_challenges n) st ==
           (match run sample_challenge st with
            | None -> None
            | Some (x, st1) ->
              match run (sample_challenges (n - 1)) st1 with
              | None -> None
              | Some (xs, st2) -> Some (Seq.cons x xs, st2)))
  = assert (sample_challenges n == bind sample_challenge (challenges_after_sample (n - 1)))
      by (FStar.Tactics.V2.norm [delta_only [`%sample_challenges]; zeta; iota; primops]; FStar.Tactics.V2.smt ());
    run_bind sample_challenge (challenges_after_sample (n - 1)) st;
    match run sample_challenge st with
    | None -> ()
    | Some (x, st1) ->
      assert (challenges_after_sample (n - 1) x == bind (sample_challenges (n - 1)) (cons_challenge x))
        by (FStar.Tactics.V2.norm [delta_only [`%challenges_after_sample]; zeta; iota; primops];
            FStar.Tactics.V2.smt ());
      run_bind (sample_challenges (n - 1)) (cons_challenge x) st1

/// No fuel or no positions left: nothing is sampled.
let sample_queries_stop (depth fuel remaining: nat) (st: pstate)
  : Lemma (requires fuel = 0 \/ remaining = 0)
          (ensures run (sample_queries_aux depth fuel remaining) st == Some (Seq.empty, st))
  = assert (sample_queries_aux depth fuel remaining == Ret Seq.empty)
      by (FStar.Tactics.V2.norm [delta_only [`%sample_queries_aux]; zeta; iota; primops]; FStar.Tactics.V2.smt ())

let sample_queries_unfold (depth fuel remaining: nat) (st: pstate)
  : Lemma (requires fuel > 0 /\ remaining > 0)
          (ensures run (sample_queries_aux depth fuel remaining) st ==
                   (match run sample_challenge st with
                    | None -> None
                    | Some (c, st1) ->
                      let n = ML.min (ndiv 128 depth) remaining in
                      match run (sample_queries_aux depth (fuel - 1) (sub remaining n)) st1 with
                      | None -> None
                      | Some (rest, st2) -> Some (Seq.append (query_chunk (e_to_nat c) depth n) rest, st2)))
  = assert (sample_queries_aux depth fuel remaining ==
            bind sample_challenge (queries_after_sample depth (fuel - 1) remaining))
      by (FStar.Tactics.V2.norm [delta_only [`%sample_queries_aux]; zeta; iota; primops]; FStar.Tactics.V2.smt ());
    run_bind sample_challenge (queries_after_sample depth (fuel - 1) remaining) st;
    match run sample_challenge st with
    | None -> ()
    | Some (c, st1) ->
      let n = ML.min (ndiv 128 depth) remaining in
      assert (queries_after_sample depth (fuel - 1) remaining c ==
              bind (sample_queries_aux depth (fuel - 1) (sub remaining n))
                   (append_queries (query_chunk (e_to_nat c) depth n)))
        by (FStar.Tactics.V2.norm [delta_only [`%queries_after_sample]; zeta; iota; primops];
            FStar.Tactics.V2.smt ());
      run_bind (sample_queries_aux depth (fuel - 1) (sub remaining n)) (append_queries (query_chunk (e_to_nat c) depth n))
               st1

let read_ood_unfold (stack_log: nat) (st: pstate)
  : Lemma (run (read_ood stack_log) st ==
           (match run (grind_pow ood_grinding_bits) st with
            | None -> None
            | Some (_, st1) ->
            match run (sample_challenges stack_log) st1 with
            | None -> None
            | Some (z, st2) ->
            match run read_scalar st2 with
            | None -> None
            | Some (value, st3) -> Some ((ML.eq_eval z, value), st3)))
  = run_bind (grind_pow ood_grinding_bits) (ood_after_grind stack_log) st;
    match run (grind_pow ood_grinding_bits) st with
    | None -> ()
    | Some (_, st1) ->
    run_bind (sample_challenges stack_log) ood_after_point st1;
    match run (sample_challenges stack_log) st1 with
    | None -> ()
    | Some (z, st2) -> run_bind read_scalar (ood_after_value z) st2

let final_level_unfold (lane_folds: nat) (evaluate_basis: Seq.seq e -> e) (index mu: nat) (lv: level)
                       (s: whir_state) (rounds: Seq.seq fold_round) (st: pstate)
  : Lemma (run (final_level lane_folds evaluate_basis index mu lv s rounds) st ==
           (match run (read_scalars (pow2 mu + lv.fold)) st with
            | None -> None
            | Some (folded, st1) ->
            match run (grind_pow query_grinding_bits) st1 with
            | None -> None
            | Some (_, st2) ->
            match run (sample_queries (mu + lv.log_inv_rate) lv.queries) st2 with
            | None -> None
            | Some (queries, st3) ->
            match run (query_openings index queries) st3 with
            | None -> None
            | Some (words, st4) ->
            if not (final_queries_ok index mu folded rounds queries words) then None
            else
            match run (sumcheck s.claim 3 (Seq.create mu None)) st4 with
            | None -> None
            | Some ((tail, claim), st5) ->
              if emul (final_weight s (Seq.append s.alphas tail) lane_folds evaluate_basis)
                      (ML.multilinear_eval (take (pow2 mu) folded) tail) = claim
              then Some ((), st5) else None))
  = run_bind (read_scalars (pow2 mu + lv.fold)) (final_after_folded lane_folds evaluate_basis index mu lv s rounds) st;
    match run (read_scalars (pow2 mu + lv.fold)) st with
    | None -> ()
    | Some (folded, st1) ->
    run_bind (grind_pow query_grinding_bits) (final_after_grind lane_folds evaluate_basis index mu lv s rounds folded) st1;
    match run (grind_pow query_grinding_bits) st1 with
    | None -> ()
    | Some (_, st2) ->
    run_bind (sample_queries (mu + lv.log_inv_rate) lv.queries)
             (final_after_queries lane_folds evaluate_basis index mu s rounds folded) st2;
    match run (sample_queries (mu + lv.log_inv_rate) lv.queries) st2 with
    | None -> ()
    | Some (queries, st3) ->
    run_bind (query_openings index queries) (final_after_words lane_folds evaluate_basis index mu s rounds folded queries)
             st3;
    match run (query_openings index queries) st3 with
    | None -> ()
    | Some (words, st4) ->
    run_bind (require (final_queries_ok index mu folded rounds queries words))
             (final_after_check lane_folds evaluate_basis mu s folded) st4;
    if final_queries_ok index mu folded rounds queries words then
      run_bind (sumcheck s.claim 3 (Seq.create mu None)) (final_after_sumcheck lane_folds evaluate_basis mu s folded) st4
    else ()

let nonfinal_level_unfold (index mu: nat) (lv nxt: level) (s: whir_state) (rounds: Seq.seq fold_round)
                          (next: whir_state -> prog unit) (st: pstate)
  : Lemma (run (nonfinal_level index mu lv nxt s rounds next) st ==
           (let shape = level_shape mu nxt (2 * pow2 nxt.fold) in
            match run (read_commitment (fst shape) (snd shape)) st with
            | None -> None
            | Some (_, st1) ->
            match run (read_scalars lv.fold) st1 with
            | None -> None
            | Some (high, st2) ->
            match run (grind_pow ood_grinding_bits) st2 with
            | None -> None
            | Some (_, st3) ->
            match run (sample_challenges mu) st3 with
            | None -> None
            | Some (ood_point, st4) ->
            match run read_scalar st4 with
            | None -> None
            | Some (ood_value, st5) ->
            match run (grind_pow query_grinding_bits) st5 with
            | None -> None
            | Some (_, st6) ->
            match run (sample_queries (mu + lv.log_inv_rate) lv.queries) st6 with
            | None -> None
            | Some (queries, st7) ->
            match run sample_challenge st7 with
            | None -> None
            | Some (lam, st8) ->
            match run (query_openings index queries) st8 with
            | None -> None
            | Some (words, st9) ->
              let query_weights = ML.powers lam (Seq.length queries) in
              run (next (glue_level s lam mu ood_point ood_value queries query_weights
                           (batched index mu high rounds queries words query_weights))) st9))
  = let shape = level_shape mu nxt (2 * pow2 nxt.fold) in
    run_bind (read_commitment (fst shape) (snd shape)) (nonfinal_after_commit index mu lv s rounds next) st;
    match run (read_commitment (fst shape) (snd shape)) st with
    | None -> ()
    | Some (_, st1) ->
    run_bind (read_scalars lv.fold) (nonfinal_after_high index mu lv s rounds next) st1;
    match run (read_scalars lv.fold) st1 with
    | None -> ()
    | Some (high, st2) ->
    run_bind (grind_pow ood_grinding_bits) (nonfinal_after_ood_grind index mu lv s rounds next high) st2;
    match run (grind_pow ood_grinding_bits) st2 with
    | None -> ()
    | Some (_, st3) ->
    run_bind (sample_challenges mu) (nonfinal_after_ood_point index mu lv s rounds next high) st3;
    match run (sample_challenges mu) st3 with
    | None -> ()
    | Some (ood_point, st4) ->
    run_bind read_scalar (nonfinal_after_ood_value index mu lv s rounds next high ood_point) st4;
    match run read_scalar st4 with
    | None -> ()
    | Some (ood_value, st5) ->
    run_bind (grind_pow query_grinding_bits) (nonfinal_after_query_grind index mu lv s rounds next high ood_point ood_value)
             st5;
    match run (grind_pow query_grinding_bits) st5 with
    | None -> ()
    | Some (_, st6) ->
    run_bind (sample_queries (mu + lv.log_inv_rate) lv.queries)
             (nonfinal_after_queries index mu s rounds next high ood_point ood_value) st6;
    match run (sample_queries (mu + lv.log_inv_rate) lv.queries) st6 with
    | None -> ()
    | Some (queries, st7) ->
    run_bind sample_challenge (nonfinal_after_lambda index mu s rounds next high ood_point ood_value queries) st7;
    match run sample_challenge st7 with
    | None -> ()
    | Some (lam, st8) ->
      run_bind (query_openings index queries) (nonfinal_after_words index mu s rounds next high ood_point ood_value queries lam)
               st8

let whir_levels_nil (log_n lane_folds: nat) (evaluate_basis: Seq.seq e -> e) (index: nat) (s: whir_state) (st: pstate)
  : Lemma (run (whir_levels log_n lane_folds evaluate_basis index [] s) st == None)
  = assert (whir_levels log_n lane_folds evaluate_basis index [] s == Fail)
      by (FStar.Tactics.V2.norm [delta_only [`%whir_levels]; zeta; iota; primops]; FStar.Tactics.V2.smt ())

/// One level: its fold rounds, then the final level or a non-final one that continues with the rest.
let whir_levels_unfold (log_n lane_folds: nat) (evaluate_basis: Seq.seq e -> e) (index: nat) (lv: level)
                       (rest: list level) (s: whir_state) (st: pstate)
  : Lemma (run (whir_levels log_n lane_folds evaluate_basis index (lv :: rest) s) st ==
           (match run (fold_rounds lv.fold s) st with
            | None -> None
            | Some ((s1, rounds), st1) ->
              let mu = sub log_n (Seq.length s1.alphas) in
              match rest with
              | [] -> run (final_level lane_folds evaluate_basis index mu lv s1 rounds) st1
              | nxt :: _ ->
                run (nonfinal_level index mu lv nxt s1 rounds
                       (whir_levels log_n lane_folds evaluate_basis (index + 1) rest)) st1))
  = assert (whir_levels log_n lane_folds evaluate_basis index (lv :: rest) s ==
            bind (fold_rounds lv.fold s)
                 (level_after_folds log_n lane_folds evaluate_basis index lv rest
                    (whir_levels log_n lane_folds evaluate_basis (index + 1) rest)))
      by (FStar.Tactics.V2.norm [delta_only [`%whir_levels]; zeta; iota; primops]; FStar.Tactics.V2.smt ());
    run_bind (fold_rounds lv.fold s)
             (level_after_folds log_n lane_folds evaluate_basis index lv rest
                (whir_levels log_n lane_folds evaluate_basis (index + 1) rest)) st

let verify_whir_unfold (log_n log_inv_rate: nat) (target: e) (evaluate_basis: Seq.seq e -> e) (st: pstate)
  : Lemma (run (verify_whir log_n log_inv_rate target evaluate_basis) st ==
           (match ladder log_n log_inv_rate with
            | None -> None
            | Some config ->
              run (whir_levels log_n (first_fold config) evaluate_basis 0 config (initial_state target)) st))
  = run_bind (lift_option (ladder log_n log_inv_rate)) (whir_after_config log_n target evaluate_basis) st

let commit_stack_unfold (log_n log_inv_rate: nat) (st: pstate)
  : Lemma (run (commit_stack log_n log_inv_rate) st ==
           (match ladder log_n log_inv_rate with
            | None -> None
            | Some [] -> None
            | Some (lv :: _) ->
              let shape = level_shape log_n lv (pow2 lv.fold) in
              run (read_commitment (fst shape) (snd shape)) st))
  = run_bind (lift_option (ladder log_n log_inv_rate)) (commit_after_config log_n) st

let verify_stacked_opening_unfold (stack_log log_inv_rate: nat) (claims: Seq.seq stack_claim) (st: pstate)
  : Lemma (run (verify_stacked_opening stack_log log_inv_rate claims) st ==
           (if Seq.length claims <= max_stacked_claims then
              match run sample_challenge st with
              | None -> None
              | Some (c, st1) ->
                let scales = ML.powers c (Seq.length claims) in
                run (verify_whir stack_log log_inv_rate (stacked_target scales claims) (stacked_basis scales claims)) st1
            else None))
  = run_bind (require (Seq.length claims <= max_stacked_claims)) (stacked_after_check stack_log log_inv_rate claims) st;
    if Seq.length claims <= max_stacked_claims then
      run_bind sample_challenge (stacked_after_challenge stack_log log_inv_rate claims) st
    else ()
