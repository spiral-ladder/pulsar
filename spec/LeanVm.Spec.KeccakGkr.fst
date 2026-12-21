module LeanVm.Spec.KeccakGkr

/// Keccak by GKR over its rounds, transcribed from the Lean statement (`formal/Statement/LeanVmVerifier.lean`,
/// "Keccak, by GKR over its rounds"; `crates/verifier/src/keccak.rs`). Lean lists of field elements are `Seq.seq e`;
/// the tables of binary polynomials (`rmfeEmbed`, `rmfeProject`, `keccakRC`) stay `list nat`. A left fold over
/// `List.range n` is `fold_range`, the same value. `getD`, `take`, `drop` and `sampleChallenges` are
/// `LeanVm.Spec.RingSwitch`'s, `min`, `eqKernel`, `dot`, `powers` and `multilinearEval` `LeanVm.Spec.Multilinear`'s,
/// Lean's truncated subtraction `LeanVm.Spec.Layout.sub`.
///
/// The bodies of the Lean's lambdas are named functions here (`add_term`, `transpose_set`, `layer_after_product`,
/// ...), partially applied where the Lean writes the lambda, so that lemmas and code can name the same terms. Each
/// program's continuations are named the same way, as in `LeanVm.Spec.Sumcheck`.

open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.RingSwitch
open LeanVm.Spec.Multilinear

module Seq = FStar.Seq
module U64 = FStar.UInt64
module L = FStar.List.Tot
module Ly = LeanVm.Spec.Layout

/// {2 Helpers from earlier sections and from `Keccak.lean`}

/// `List.foldl f init (List.range n)`.
let rec fold_range (#a: Type) (f: a -> nat -> a) (init: a) (n: nat) : Tot a (decreases n) =
  if n = 0 then init else f (fold_range f init (n - 1)) (n - 1)

/// `sumE ((List.range n).map f)`.
let add_term (f: nat -> e) (acc: e) (i: nat) : e = eadd acc (f i)
let sum_range (n: nat) (f: nat -> e) : e = fold_range (add_term f) zero n

/// `sumE ((List.range n).filterMap fun i => if p i then some (f i) else none)`.
let add_selected (p: nat -> bool) (f: nat -> e) (acc: e) (i: nat) : e = if p i then eadd acc (f i) else acc
let sum_select (n: nat) (p: nat -> bool) (f: nat -> e) : e = fold_range (add_selected p f) zero n

/// `List.getD` on naturals, `0` out of range.
let rec nat_get (l: list nat) (i: nat) : Tot nat (decreases l) =
  match l with
  | [] -> 0
  | x :: xs -> if i = 0 then x else nat_get xs (i - 1)

/// `eOfNat` (`Field.lean`): the field element of the binary polynomial `n`, through `K.ofBits` (the low 64 bits).
let e_of_nat (n: nat) : e = { c0 = U64.uint_to_t (n % pow2 64); c1 = 0uL }

/// `Nat.testBit`.
let test_bit (n i: nat) : bool = (n / pow2 i) % 2 = 1

/// `<<<`, `>>>` on naturals.
let shl (a k: nat) : nat = a * pow2 k
let shr (a k: nat) : nat = a / pow2 k

/// `^^^` on naturals.
let rec nxor (a b: nat) : Tot nat (decreases a) =
  if a = 0 then b else if b = 0 then a
  else (if a % 2 = b % 2 then 0 else 1) + 2 * nxor (a / 2) (b / 2)

/// `|||` on naturals.
let rec nor (a b: nat) : Tot nat (decreases a) =
  if a = 0 then b else if b = 0 then a
  else (if a % 2 = 1 || b % 2 = 1 then 1 else 0) + 2 * nor (a / 2) (b / 2)

/// Layout constants (`LeanVmVerifier.lean`, "Layout"; `layout.rs`). To be replaced by a shared layout module.
let k_bits : nat = 64
let keccak_depth : nat = 12
let keccak_segments : nat = 24 / keccak_depth
let keccak_segment_bits : nat = log2_ceil keccak_segments
let qkeccak_slot_bits : nat = log2_ceil (25 * keccak_segments)
let keccak_min_steps_log : nat = 9
let keccak_bits : nat = 1600
let keccak_local_bits : nat = 11
let keccak_lane_bits : nat = 5

/// `keccakRC` (`Keccak.lean`; `KECCAK_RC`, `hash.rs`).
let keccak_rc : list nat = [
  0x0000000000000001; 0x0000000000008082; 0x800000000000808A; 0x8000000080008000;
  0x000000000000808B; 0x0000000080000001; 0x8000000080008081; 0x8000000000008009;
  0x000000000000008A; 0x0000000000000088; 0x0000000080008009; 0x000000008000000A;
  0x000000008000808B; 0x800000000000008B; 0x8000000000008089; 0x8000000000008003;
  0x8000000000008002; 0x8000000000000080; 0x000000000000800A; 0x800000008000000A;
  0x8000000080008081; 0x8000000000008080; 0x0000000080000001; 0x8000000080008008]

/// `keccakRho` (`Keccak.lean`; `KECCAK_RHO`, `hash.rs`).
let keccak_rho : list nat =
  [0; 1; 62; 28; 27; 36; 44; 6; 55; 20; 3; 10; 43; 25; 39; 41; 45; 15; 21; 8; 18; 2; 61; 56; 14]

/// `keccakPi` (`Keccak.lean`; `KECCAK_PI`, `hash.rs`): where lane `i = x + 5y` lands.
let keccak_pi (i: nat) : nat = i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

/// {2 Constants (`keccak.rs`)}

/// `embedBits` (`EMBED_BITS`, `keccak.rs`).
let embed_bits : nat = 24

/// `productBits` (`PRODUCT_BITS`, `keccak.rs`).
let product_bits : nat = 2 * embed_bits - 1

/// `rmfeFactors`: the moduli the embedding is glued from, with the bits each holds.
let rmfe_factors : list (nat & nat) = [(2, 1); (3, 1); (11, 2); (13, 2); (37, 3); (41, 3); (47, 3)]

/// {2 The embedding (`RMFE_EMBED`, `RMFE_PROJECT`, `keccak.rs`)}

/// `carrylessAux`.
let rec carryless_aux (fuel a b out: nat) : Tot nat (decreases fuel) =
  if fuel = 0 then out
  else if b = 0 then out
  else carryless_aux (fuel - 1) (shl a 1) (shr b 1) (if b % 2 = 1 then nxor out a else out)

/// `carryless`.
let carryless (a b: nat) : nat = carryless_aux b a b 0

/// `carrylessDivmodAux`.
let rec carryless_divmod_aux (fuel f quotient a: nat) : Tot (nat & nat) (decreases fuel) =
  if fuel = 0 then (quotient, a)
  else if a <> 0 && bit_length f <= bit_length a then
    let shift = bit_length a - bit_length f in
    carryless_divmod_aux (fuel - 1) f (nor quotient (shl 1 shift)) (nxor a (shl f shift))
  else (quotient, a)

/// `carrylessDivmod`.
let carryless_divmod (a f: nat) : nat & nat = carryless_divmod_aux (bit_length a + 1) f 0 a

/// `bitParity`: the count of set bits below `bitLength n`, modulo 2.
let rec count_bits (n k: nat) : Tot nat (decreases k) =
  if k = 0 then 0 else count_bits n (k - 1) + (if test_bit n (k - 1) then 1 else 0)

let bit_parity (n: nat) : nat = count_bits n (bit_length n) % 2

/// `rmfeModulus`.
let rmfe_modulus : nat =
  match L.map fst rmfe_factors with
  | [] -> 0
  | f :: fs -> L.fold_left carryless f fs

/// `List.find?` on `g, g + 1, ..., n - 1`.
let rec find_from (p: nat -> bool) (g n: nat) : Tot (option nat) (decreases (Ly.sub n g)) =
  if g >= n then None else if p g then Some g else find_from p (g + 1) n

/// `List.zipWith` on naturals.
let rec zip_with_nat (f: nat -> nat -> nat) (l r: list nat) : list nat =
  match l, r with
  | x :: xs, y :: ys -> f x y :: zip_with_nat f xs ys
  | _, _ -> []

/// `List.replicate n 0`.
let rec zeros (n: nat) : list nat = if n = 0 then [] else 0 :: zeros (n - 1)

/// `rmfeFactor`: one factor's share of `rmfe`, its bits' embeddings and per bit the projection's mask.
let rmfe_factor (modulus f bits: nat) : list nat & list nat =
  let cofactor = fst (carryless_divmod modulus f) in
  let degree = Ly.sub (bit_length f) 1 in
  let inverse =
    match find_from (fun g -> snd (carryless_divmod (carryless (snd (carryless_divmod cofactor f)) g) f) = 1)
                    1 (pow2 degree) with
    | Some g -> g
    | None -> 0 in
  let lift = snd (carryless_divmod (carryless cofactor inverse) modulus) in
  let residues : list nat = if bits = 1 then [1] else if bits = 2 then [3; 2] else [3; 2; 6] in
  let embed = L.map (fun r -> snd (carryless_divmod (carryless lift r) modulus)) residues in
  let masks = fold_range (fun (masks: list nat) c ->
    let g = snd (carryless_divmod (shl 1 c) f) in
    let at_zero = g % 2 in
    let at_one = bit_parity g in
    let values : list nat = if bits = 1 then [if f = 2 then at_zero else at_one]
      else if bits = 2 then [at_zero; at_one] else [at_zero; at_one; shr g 4] in
    zip_with_nat (fun mask value -> nor mask (shl value c)) masks values)
    (zeros bits) product_bits in
  (embed, masks)

/// `rmfe`: each unit vector's embedding, and per bit of the projection its mask of product coefficients. Opaque to
/// SMT, which would otherwise unfold the computation; `rmfe_values` gives its value.
[@@"opaque_to_smt"]
let rmfe : list nat & list nat =
  let ep = L.fold_left (fun (acc: list nat & list nat) (fb: nat & nat) ->
    let ep' = rmfe_factor rmfe_modulus (fst fb) (snd fb) in
    (L.append (fst acc) (fst ep'), L.append (snd acc) (snd ep'))) ([], []) rmfe_factors in
  (L.append (fst ep) [rmfe_modulus], L.append (snd ep) [shl 1 (product_bits - 1)])

/// `rmfeEmbed` (`RMFE_EMBED`, `keccak.rs`).
[@@"opaque_to_smt"]
let rmfe_embed : list nat = fst rmfe

/// `rmfeProject` (`RMFE_PROJECT`, `keccak.rs`).
[@@"opaque_to_smt"]
let rmfe_project : list nat = snd rmfe

/// {2 Claims and the round's linear map (`keccak.rs`)}

/// `KeccakClaim` (`Claim`, `keccak.rs`).
noeq type keccak_claim = {
  value: e;
  mu: Seq.seq e;
  point: Seq.seq e;
  weights: Seq.seq e;
}

/// `keccakAlong` (`along`, `keccak.rs`): the position `k` columns along from `j`.
let keccak_along (j k: nat) : nat =
  let lane = j / 64 in
  let z = j % 64 in
  64 * ((lane % 5 + k) % 5 + 5 * (lane / 5)) + z

/// `Array.setIfInBounds`.
let set_if_in_bounds (#a: Type) (xs: Seq.seq a) (i: nat) (v: a) : Seq.seq a =
  if i < Seq.length xs then Seq.upd xs i v else xs

/// The weight theta's output position `64 lane + z` takes from `w`: rho and pi undone.
let transpose_source (w: Seq.seq e) (lane z: nat) : e =
  get_d w (64 * keccak_pi lane + (z + nat_get keccak_rho lane) % 64)

let transpose_set (w: Seq.seq e) (lane: nat) (g: Seq.seq e) (z: nat) : Seq.seq e =
  set_if_in_bounds g (64 * lane + z) (transpose_source w lane z)

let transpose_lane (w: Seq.seq e) (g: Seq.seq e) (lane: nat) : Seq.seq e = fold_range (transpose_set w lane) g 64

/// `g` of `keccakLinearTranspose`.
let transpose_g (w: Seq.seq e) : Seq.seq e = fold_range (transpose_lane w) (Seq.create keccak_bits zero) 25

let column_term (g: Seq.seq e) (x z: nat) (y: nat) : e = get_d g (64 * (x + 5 * y) + z)

/// `columns[i]` of `keccakLinearTranspose`: the sum over a column of `g`.
let column_sum (g: Seq.seq e) (i: nat) : e = sum_range 5 (column_term g (i / 64) (i % 64))

let transpose_out (g columns: Seq.seq e) (i: nat) : e =
  let lane = i / 64 in
  let z = i % 64 in
  eadd (eadd (get_d g (64 * lane + z)) (get_d columns (64 * ((lane % 5 + 1) % 5) + z)))
    (get_d columns (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64))

/// `keccakLinearTranspose` (`linear_transpose`, `keccak.rs`): the transpose of theta, rho, pi on weight vectors.
let keccak_linear_transpose (w: Seq.seq e) : Seq.seq e =
  let g = transpose_g w in
  let columns = Seq.init 320 (column_sum g) in
  Seq.init 1600 (transpose_out g columns)

/// One unit vector's embedding at `s`, from the powers of `s`.
let embed_weight (s_powers: Seq.seq e) (em: nat) : e = sum_select embed_bits (test_bit em) (get_d s_powers)

/// `keccakInstanceWeights` (`instance_weights`, `keccak.rs`): each unit vector's embedding at `s`.
let keccak_instance_weights (s: e) : Seq.seq e =
  Seq.seq_of_list (L.map (embed_weight (powers s embed_bits)) rmfe_embed)

/// {2 A layer (`keccak.rs`)}

/// `claim.point.map some`.
let some_at (p: Seq.seq e) (i: nat { i < Seq.length p }) : option e = Some (Seq.index p i)
let some_point (p: Seq.seq e) : Seq.seq (option e) = Seq.init (Seq.length p) (some_at p)

/// Whether product coefficient `c` takes part in projected bit `i`.
let project_bit (c i: nat) : bool = test_bit (nat_get rmfe_project i) c

/// The weight of product coefficient `c` in the projection.
let projection_weight (mu: Seq.seq e) (c: nat) : e =
  sum_select (min (Seq.length mu) (L.length rmfe_project)) (project_bit c) (get_d mu)

let projected_term (mu product: Seq.seq e) (c: nat) : e = emul (projection_weight mu c) (get_d product c)

/// `projected` of `verifyKeccakLayer`.
let projected (mu product: Seq.seq e) : e = sum_range product_bits (projected_term mu product)

/// The round constant of segment `segment`, `step` layers below the outputs.
let iota_constant (step segment: nat) : nat = nat_get keccak_rc (Ly.sub (Ly.sub (keccak_depth * (segment + 1)) step) 1)

let iota_term (segments weights: Seq.seq e) (step segment: nat) : e =
  emul (get_d segments segment) (sum_select 64 (test_bit (iota_constant step segment)) (get_d weights))

/// `iota` of `verifyKeccakLayer`.
let iota_sum (log_steps step: nat) (claim: keccak_claim) : e =
  sum_range keccak_segments (iota_term (eq_kernel (drop claim.point (Ly.sub log_steps 4))) claim.weights step)

/// The layer's first check: the product polynomial against the claim.
let product_ok (log_steps step: nat) (claim: keccak_claim) (product: Seq.seq e) : bool =
  eadd (projected claim.mu product) (emul (iota_sum log_steps step claim) (sum_e claim.mu)) = claim.value

/// The layer's second check: the weights at the local point times the chi relation.
let local_ok (claim: keccak_claim) (kappa: e) (eq: Seq.seq e) (value: e) (t: Seq.seq e) : bool =
  emul (dot (take eq keccak_bits) claim.weights)
       (eadd (emul kappa (get_d t 0)) (emul (eadd kappa (get_d t 1)) (get_d t 2))) = value

/// `weights[j]` of the next claim, before the transpose.
let next_weight (eq: Seq.seq e) (beta: e) (j: nat) : e =
  eadd (get_d eq j) (emul beta (eadd (get_d eq (keccak_along j 4)) (emul beta (get_d eq (keccak_along j 3)))))

let next_claim (mu point eq t: Seq.seq e) (beta: e) : keccak_claim =
  { value = eadd (get_d t 0) (emul beta (eadd (get_d t 1) (emul beta (get_d t 2))));
    mu = mu; point = point; weights = keccak_linear_transpose (Seq.init keccak_bits (next_weight eq beta)) }

let layer_finish (mu point eq t: Seq.seq e) (beta: e) : prog keccak_claim = Ret (next_claim mu point eq t beta)

let layer_after_grind2 (mu point eq t: Seq.seq e) (_: unit) : prog keccak_claim =
  bind sample_challenge (layer_finish mu point eq t)

let layer_after_local_check (mu point eq t: Seq.seq e) (_: unit) : prog keccak_claim =
  bind (grind_pow (grinding_bits 2)) (layer_after_grind2 mu point eq t)

let layer_after_t (claim: keccak_claim) (mu point: Seq.seq e) (lv: Seq.seq e & e) (t: Seq.seq e) : prog keccak_claim =
  bind (require (local_ok claim (sum_e mu) (eq_kernel (fst lv)) (snd lv) t))
    (layer_after_local_check mu point (eq_kernel (fst lv)) t)

let layer_after_local (claim: keccak_claim) (mu point: Seq.seq e) (lv: Seq.seq e & e) : prog keccak_claim =
  bind (read_scalars 3) (layer_after_t claim mu point lv)

let layer_after_point (claim: keccak_claim) (mu: Seq.seq e) (pv: Seq.seq e & e) : prog keccak_claim =
  bind (sumcheck (snd pv) 4 (Seq.create keccak_local_bits None)) (layer_after_local claim mu (fst pv))

let layer_after_s (claim: keccak_claim) (product: Seq.seq e) (s: e) : prog keccak_claim =
  bind (sumcheck (poly_eval product s) 3 (some_point claim.point)) (layer_after_point claim (keccak_instance_weights s))

let layer_after_grind (claim: keccak_claim) (product: Seq.seq e) (_: unit) : prog keccak_claim =
  bind sample_challenge (layer_after_s claim product)

let layer_after_check (claim: keccak_claim) (product: Seq.seq e) (_: unit) : prog keccak_claim =
  bind (grind_pow (grinding_bits (product_bits - 1))) (layer_after_grind claim product)

let layer_after_product (log_steps step: nat) (claim: keccak_claim) (product: Seq.seq e) : prog keccak_claim =
  bind (require (product_ok log_steps step claim product)) (layer_after_check claim product)

/// `verifyKeccakLayer` (`verify_layer`, `keccak.rs`): a claim `step` layers below the committed outputs becomes
/// one on the states a layer further down.
let verify_keccak_layer (log_steps step: nat) (claim: keccak_claim) : prog keccak_claim =
  bind (read_scalars product_bits) (layer_after_product log_steps step claim)

/// `keccakLayers`: the layers, `step` from `0` to `KECCAK_DEPTH - 1` (`keccak.rs`).
let rec keccak_layers (log_steps: nat) (steps: list nat) (claim: keccak_claim)
  : Tot (prog keccak_claim) (decreases steps) =
  match steps with
  | [] -> Ret claim
  | step :: steps' -> bind (verify_keccak_layer log_steps step claim) (keccak_layers log_steps steps')

/// {2 Opening `q_keccak` (`keccak.rs`)}

/// `qkeccak` (`LeanVmVerifier.lean`, "Layout"): the global column of `q_keccak`. To be replaced by a shared layout
/// module.
let qkeccak : nat = 4

/// `ColumnClaim` (`LeanVmVerifier.lean`). To be replaced by the one of `LeanVm.Spec.Verifier`, which comes later in
/// the dependency order.
noeq type column_claim = { column: nat; point: Seq.seq e; value: e }

/// `Array.modify` with `setIfInBounds` on the row.
let modify_row (rows: Seq.seq (Seq.seq e)) (r c: nat) (v: e) : Seq.seq (Seq.seq e) =
  if r < Seq.length rows then Seq.upd rows r (set_if_in_bounds (Seq.index rows r) c v) else rows

let slot_value (segments weights: Seq.seq e) (segment j: nat) : e = emul (get_d segments segment) (get_d weights j)

let slot_set (segments weights: Seq.seq e) (first segment: nat) (rows: Seq.seq (Seq.seq e)) (j: nat)
  : Seq.seq (Seq.seq e) =
  modify_row rows (25 * (first + segment) + j / 64) (j % 64) (slot_value segments weights segment j)

let slot_segment (segments weights: Seq.seq e) (first: nat) (rows: Seq.seq (Seq.seq e)) (segment: nat)
  : Seq.seq (Seq.seq e) =
  fold_range (slot_set segments weights first segment) rows keccak_bits

/// `keccakSlotWeights` (the weights of `open`, `keccak.rs`): the weight a claim puts on each `(slot, z)`.
let keccak_slot_weights (log_steps: nat) (claim: keccak_claim) (first count: nat) : Seq.seq (Seq.seq e) =
  fold_range (slot_segment (eq_kernel (drop claim.point (Ly.sub log_steps 4))) claim.weights first)
    (Seq.create (pow2 qkeccak_slot_bits) (Seq.create 64 zero)) count

/// `List.zipWith` on field elements.
let zip_with_e (f: e -> e -> e) (l r: Seq.seq e) : Seq.seq e =
  Seq.init (min (Seq.length l) (Seq.length r)) (fun (i: nat { i < min (Seq.length l) (Seq.length r) }) ->
    f (Seq.index l i) (Seq.index r i))

/// `List.getD rows i []`.
let row_d (rows: Seq.seq (Seq.seq e)) (i: nat) : Seq.seq e = if i < Seq.length rows then Seq.index rows i else Seq.empty

/// Two entries folded by one challenge.
let fold_pair (challenge lo hi: e) : e = eadd lo (emul challenge (eadd lo hi))

let fold_row (rows: Seq.seq (Seq.seq e)) (challenge: e) (i: nat) : Seq.seq e =
  zip_with_e (fold_pair challenge) (row_d rows (2 * i)) (row_d rows (2 * i + 1))

/// One step of `keccakOpen`'s fold: the table of rows folded by one challenge.
let fold_rows (rows: Seq.seq (Seq.seq e)) (challenge: e) : Seq.seq (Seq.seq e) =
  Seq.init (Seq.length rows / 2) (fold_row rows challenge)

/// `slot.foldl fold_rows rows`, left to right over the first `n` challenges.
let rec fold_rows_n (rows: Seq.seq (Seq.seq e)) (slot: Seq.seq e) (n: nat { n <= Seq.length slot })
  : Tot (Seq.seq (Seq.seq e)) (decreases n) =
  if n = 0 then rows else fold_rows (fold_rows_n rows slot (n - 1)) (Seq.index slot (n - 1))

let open_finish (log_steps: nat) (claim: keccak_claim) (first count: nat) (sv: Seq.seq e & e)
  : prog (Seq.seq e & Seq.seq e & e) =
  Ret (fst sv, row_d (fold_rows_n (keccak_slot_weights log_steps claim first count) (fst sv) (Seq.length (fst sv))) 0,
       snd sv)

/// `keccakOpen` (`open`, `keccak.rs`): a sumcheck over the slot; the point, the weight on each slice there, and what
/// is left to match.
let keccak_open (log_steps: nat) (claim: keccak_claim) (first count: nat) (value: e)
  : prog (Seq.seq e & Seq.seq e & e) =
  bind (sumcheck value 3 (Seq.create qkeccak_slot_bits None)) (open_finish log_steps claim first count)

/// The first claim's weight on bit `j`: its lane's weight times `x^z`.
let first_weight (lanes: Seq.seq e) (j: nat) : e = emul (get_d lanes (j / 64)) (e_of_nat (pow2 (j % 64)))

/// `keccakFirstClaim` (the first claim of `verify_keccak`, `keccak.rs`).
let keccak_first_claim (inst segment lane_point output: Seq.seq e) (committed: e) : keccak_claim =
  let lanes = eq_kernel lane_point in
  let last = emul (get_d (eq_kernel segment) (Ly.sub keccak_segments 1)) (dot (take lanes 25) output) in
  { value = eadd committed last; mu = eq_kernel (take inst 4); point = Seq.append (drop inst 4) segment;
    weights = Seq.init keccak_bits (first_weight lanes) }

/// `List.range n`.
let rec range_upto (i n: nat) : Tot (list nat) (decreases (Ly.sub n i)) =
  if i >= n then [] else i :: range_upto (i + 1) n

/// The column claim on `q_keccak` the committed outputs leave.
let output_claim (inst slot: Seq.seq e) (word: e) : Seq.seq column_claim =
  Seq.create 1 ({ column = qkeccak; point = Seq.append (take inst 4) (Seq.append (drop inst 4) slot); value = word }
                <: column_claim)

let output_finish (inst slot: Seq.seq e) (word: e) (_: unit) : prog (Seq.seq column_claim) =
  Ret (output_claim inst slot word)

let output_after_word (inst slot weights: Seq.seq e) (value word: e) : prog (Seq.seq column_claim) =
  bind (require (emul (get_d weights 0) word = value)) (output_finish inst slot word)

let output_after_open (inst: Seq.seq e) (sw: Seq.seq e & Seq.seq e & e) : prog (Seq.seq column_claim) =
  let (slot, weights, value) = sw in
  bind read_scalar (output_after_word inst slot weights value)

/// The committed outputs' opening.
let output_opening (log_steps: nat) (inst: Seq.seq e) (first: keccak_claim) (committed: e)
  : prog (Seq.seq column_claim) =
  if 1 < keccak_segments then
    bind (keccak_open log_steps first 1 (keccak_segments - 1) committed) (output_after_open inst)
  else Ret Seq.empty

/// What `verifyKeccak` returns: the column claims, the point and the slices for ring switching.
type keccak_result = Seq.seq column_claim & Seq.seq e & Seq.seq e

let input_finish (log_steps: nat) (claim: keccak_claim) (outputs: Seq.seq column_claim) (low slot slices: Seq.seq e)
                 (_: unit) : prog keccak_result =
  Ret (outputs, Seq.append low (Seq.append (take claim.point (Ly.sub log_steps 4)) slot), slices)

let input_after_slices (log_steps: nat) (claim: keccak_claim) (outputs: Seq.seq column_claim)
                       (low slot weights: Seq.seq e) (value: e) (slices: Seq.seq e) : prog keccak_result =
  bind (require (emul (multilinear_eval claim.mu low) (dot weights slices) = value))
    (input_finish log_steps claim outputs low slot slices)

let input_after_open (log_steps: nat) (claim: keccak_claim) (outputs: Seq.seq column_claim) (low: Seq.seq e)
                     (sw: Seq.seq e & Seq.seq e & e) : prog keccak_result =
  let (slot, weights, value) = sw in
  bind (read_scalars k_bits) (input_after_slices log_steps claim outputs low slot weights value)

let input_after_low (log_steps: nat) (claim: keccak_claim) (outputs: Seq.seq column_claim) (lv: Seq.seq e & e)
  : prog keccak_result =
  bind (keccak_open log_steps claim 0 keccak_segments (snd lv)) (input_after_open log_steps claim outputs (fst lv))

/// The committed inputs' opening.
let input_opening (log_steps: nat) (claim: keccak_claim) (outputs: Seq.seq column_claim) : prog keccak_result =
  bind (sumcheck claim.value 3 (Seq.create 4 None)) (input_after_low log_steps claim outputs)

let after_layers (log_steps: nat) (inst: Seq.seq e) (first: keccak_claim) (committed: e) (claim: keccak_claim)
  : prog keccak_result =
  bind (output_opening log_steps inst first committed) (input_opening log_steps claim)

let after_committed (log_steps: nat) (inst output segment lane_point: Seq.seq e) (committed: e) : prog keccak_result =
  let first = keccak_first_claim inst segment lane_point output committed in
  bind (keccak_layers log_steps (range_upto 0 keccak_depth) first) (after_layers log_steps inst first committed)

let after_lanes (log_steps: nat) (inst output segment lane_point: Seq.seq e) : prog keccak_result =
  bind (if 1 < keccak_segments then read_scalar else Ret zero) (after_committed log_steps inst output segment lane_point)

let after_segment (log_steps: nat) (inst output segment: Seq.seq e) : prog keccak_result =
  bind (sample_challenges keccak_lane_bits) (after_lanes log_steps inst output segment)

let after_grind (log_steps: nat) (inst output: Seq.seq e) (_: unit) : prog keccak_result =
  bind (sample_challenges keccak_segment_bits) (after_segment log_steps inst output)

/// `verifyKeccak` (`verify_keccak`, `keccak.rs`): a random claim on every segment's output at `instance`,
/// `KECCAK_DEPTH` layers down to the committed inputs; the openings of `q_keccak` it leaves.
let verify_keccak (log_steps: nat) (inst output: Seq.seq e) : prog keccak_result =
  bind (grind_pow (grinding_bits (keccak_segment_bits + keccak_lane_bits))) (after_grind log_steps inst output)

/// {2 Facts for an implementation}

/// The constants, by normalization.
let keccak_constants ()
  : Lemma (keccak_segments == 2 /\ keccak_segment_bits == 1 /\ qkeccak_slot_bits == 6 /\ pow2 qkeccak_slot_bits == 64 /\
           product_bits == 47 /\ embed_bits == 24 /\ k_bits == 64 /\ keccak_bits == 1600 /\ keccak_local_bits == 11 /\
           keccak_lane_bits == 5 /\ keccak_depth == 12 /\
           grinding_bits (product_bits - 1) == 3 /\ grinding_bits 2 == 0 /\
           grinding_bits (keccak_segment_bits + keccak_lane_bits) == 0)
  = assert_norm (keccak_segments == 2 /\ keccak_segment_bits == 1 /\ qkeccak_slot_bits == 6 /\ pow2 6 == 64 /\
                 product_bits == 47 /\ grinding_bits 46 == 3 /\ grinding_bits 2 == 0 /\ grinding_bits 6 == 0)

/// `rmfeEmbed` and `rmfeProject` evaluated: the tables of `RMFE_EMBED` and `RMFE_PROJECT` in `keccak.rs`.
let rmfe_embed_list : list nat =
  [4244747; 8354290; 4935178; 7500812; 5461978; 1907870; 310894; 7885382; 621788; 1089150; 2036820; 2178300; 5045448;
   7821168; 1602438; 8489494]

let rmfe_project_list : list nat =
  [0x1; 0x7fffffffffff; 0x274e9d3a74e9; 0x1d3a74e9d3a7; 0x65cb972e5cb9; 0x5cb972e5cb97; 0x6690aec7cd21;
   0x5d8f9a42bb1f; 0x73485763e690; 0x3750967c6ea1; 0x12cf8dd4259f; 0x1ba84b3e3750; 0xad0c9f715a1; 0x64fb8ad0c9f;
   0x456864fb8ad0; 0x400000000000]

let rmfe_values () : Lemma (rmfe_embed == rmfe_embed_list /\ rmfe_project == rmfe_project_list /\
                            L.length rmfe_embed == 16 /\ L.length rmfe_project == 16)
  = assert_norm (rmfe_embed == rmfe_embed_list);
    assert_norm (rmfe_project == rmfe_project_list);
    assert_norm (L.length rmfe_embed_list == 16 /\ L.length rmfe_project_list == 16)

/// Each entry of the two tables.
let rmfe_entries ()
  : Lemma (nat_get rmfe_embed 0 == 4244747 /\ nat_get rmfe_embed 1 == 8354290 /\ nat_get rmfe_embed 2 == 4935178 /\
           nat_get rmfe_embed 3 == 7500812 /\ nat_get rmfe_embed 4 == 5461978 /\ nat_get rmfe_embed 5 == 1907870 /\
           nat_get rmfe_embed 6 == 310894 /\ nat_get rmfe_embed 7 == 7885382 /\ nat_get rmfe_embed 8 == 621788 /\
           nat_get rmfe_embed 9 == 1089150 /\ nat_get rmfe_embed 10 == 2036820 /\ nat_get rmfe_embed 11 == 2178300 /\
           nat_get rmfe_embed 12 == 5045448 /\ nat_get rmfe_embed 13 == 7821168 /\ nat_get rmfe_embed 14 == 1602438 /\
           nat_get rmfe_embed 15 == 8489494 /\
           nat_get rmfe_project 0 == 0x1 /\ nat_get rmfe_project 1 == 0x7fffffffffff /\
           nat_get rmfe_project 2 == 0x274e9d3a74e9 /\ nat_get rmfe_project 3 == 0x1d3a74e9d3a7 /\
           nat_get rmfe_project 4 == 0x65cb972e5cb9 /\ nat_get rmfe_project 5 == 0x5cb972e5cb97 /\
           nat_get rmfe_project 6 == 0x6690aec7cd21 /\ nat_get rmfe_project 7 == 0x5d8f9a42bb1f /\
           nat_get rmfe_project 8 == 0x73485763e690 /\ nat_get rmfe_project 9 == 0x3750967c6ea1 /\
           nat_get rmfe_project 10 == 0x12cf8dd4259f /\ nat_get rmfe_project 11 == 0x1ba84b3e3750 /\
           nat_get rmfe_project 12 == 0xad0c9f715a1 /\ nat_get rmfe_project 13 == 0x64fb8ad0c9f /\
           nat_get rmfe_project 14 == 0x456864fb8ad0 /\ nat_get rmfe_project 15 == 0x400000000000)
  = rmfe_values ();
    assert_norm (nat_get rmfe_embed_list 0 == 4244747 /\ nat_get rmfe_embed_list 1 == 8354290 /\
                 nat_get rmfe_embed_list 2 == 4935178 /\ nat_get rmfe_embed_list 3 == 7500812 /\
                 nat_get rmfe_embed_list 4 == 5461978 /\ nat_get rmfe_embed_list 5 == 1907870 /\
                 nat_get rmfe_embed_list 6 == 310894 /\ nat_get rmfe_embed_list 7 == 7885382 /\
                 nat_get rmfe_embed_list 8 == 621788 /\ nat_get rmfe_embed_list 9 == 1089150 /\
                 nat_get rmfe_embed_list 10 == 2036820 /\ nat_get rmfe_embed_list 11 == 2178300 /\
                 nat_get rmfe_embed_list 12 == 5045448 /\ nat_get rmfe_embed_list 13 == 7821168 /\
                 nat_get rmfe_embed_list 14 == 1602438 /\ nat_get rmfe_embed_list 15 == 8489494);
    assert_norm (nat_get rmfe_project_list 0 == 0x1 /\ nat_get rmfe_project_list 1 == 0x7fffffffffff /\
                 nat_get rmfe_project_list 2 == 0x274e9d3a74e9 /\ nat_get rmfe_project_list 3 == 0x1d3a74e9d3a7 /\
                 nat_get rmfe_project_list 4 == 0x65cb972e5cb9 /\ nat_get rmfe_project_list 5 == 0x5cb972e5cb97 /\
                 nat_get rmfe_project_list 6 == 0x6690aec7cd21 /\ nat_get rmfe_project_list 7 == 0x5d8f9a42bb1f /\
                 nat_get rmfe_project_list 8 == 0x73485763e690 /\ nat_get rmfe_project_list 9 == 0x3750967c6ea1 /\
                 nat_get rmfe_project_list 10 == 0x12cf8dd4259f /\ nat_get rmfe_project_list 11 == 0x1ba84b3e3750 /\
                 nat_get rmfe_project_list 12 == 0xad0c9f715a1 /\ nat_get rmfe_project_list 13 == 0x64fb8ad0c9f /\
                 nat_get rmfe_project_list 14 == 0x456864fb8ad0 /\ nat_get rmfe_project_list 15 == 0x400000000000)

/// {3 Folds one step at a time}

let sum_range_step (n: nat) (f: nat -> e) : Lemma (sum_range (n + 1) f == eadd (sum_range n f) (f n)) = ()

let sum_select_step (n: nat) (p: nat -> bool) (f: nat -> e)
  : Lemma (sum_select (n + 1) p f == (if p n then eadd (sum_select n p f) (f n) else sum_select n p f))
  = ()

let sum_range_two (f: nat -> e) : Lemma (sum_range 2 f == eadd (eadd zero (f 0)) (f 1)) =
  sum_range_step 0 f; sum_range_step 1 f

let sum_range_five (f: nat -> e)
  : Lemma (sum_range 5 f == eadd (eadd (eadd (eadd (eadd zero (f 0)) (f 1)) (f 2)) (f 3)) (f 4))
  = sum_range_step 0 f; sum_range_step 1 f; sum_range_step 2 f; sum_range_step 3 f; sum_range_step 4 f

/// {3 Index arithmetic}

let div_mod_64 (l z: nat) : Lemma (requires z < 64) (ensures (64 * l + z) / 64 == l /\ (64 * l + z) % 64 == z)
  = FStar.Math.Lemmas.lemma_div_plus z l 64; FStar.Math.Lemmas.lemma_mod_plus z l 64;
    FStar.Math.Lemmas.small_div z 64; FStar.Math.Lemmas.small_mod z 64

/// {3 The transpose in closed form}

/// After the first `k` positions of lane `lane`.
let rec transpose_lane_index (w g: Seq.seq e) (lane: nat) (k: nat)
  : Lemma (requires Seq.length g == keccak_bits /\ lane < 25 /\ k <= 64)
          (ensures Seq.length (fold_range (transpose_set w lane) g k) == keccak_bits /\
                   (forall (p: nat). p < keccak_bits ==>
                      Seq.index (fold_range (transpose_set w lane) g k) p ==
                      (if 64 * lane <= p && p < 64 * lane + k then transpose_source w lane (p - 64 * lane)
                       else Seq.index g p)))
          (decreases k)
  = if k = 0 then ()
    else begin
      transpose_lane_index w g lane (k - 1);
      let prev = fold_range (transpose_set w lane) g (k - 1) in
      assert (fold_range (transpose_set w lane) g k == transpose_set w lane prev (k - 1));
      assert (64 * lane + (k - 1) < Seq.length prev);
      assert (transpose_set w lane prev (k - 1) ==
              Seq.upd prev (64 * lane + (k - 1)) (transpose_source w lane (k - 1)))
    end

/// After the first `l` lanes.
let rec transpose_g_upto (w: Seq.seq e) (l: nat)
  : Lemma (requires l <= 25)
          (ensures Seq.length (fold_range (transpose_lane w) (Seq.create keccak_bits zero) l) == keccak_bits /\
                   (forall (p: nat). p < keccak_bits ==>
                      Seq.index (fold_range (transpose_lane w) (Seq.create keccak_bits zero) l) p ==
                      (if p < 64 * l then transpose_source w (p / 64) (p % 64) else zero)))
          (decreases l)
  = if l = 0 then ()
    else begin
      transpose_g_upto w (l - 1);
      let g = fold_range (transpose_lane w) (Seq.create keccak_bits zero) (l - 1) in
      transpose_lane_index w g (l - 1) 64;
      let aux (p: nat { p < keccak_bits /\ 64 * (l - 1) <= p /\ p < 64 * l })
        : Lemma (p / 64 == l - 1 /\ p % 64 == p - 64 * (l - 1)) = div_mod_64 (l - 1) (p - 64 * (l - 1)) in
      FStar.Classical.forall_intro aux
    end

let transpose_g_index (w: Seq.seq e) (p: nat { p < keccak_bits })
  : Lemma (Seq.length (transpose_g w) == keccak_bits /\
           Seq.index (transpose_g w) p == transpose_source w (p / 64) (p % 64))
  = transpose_g_upto w 25

/// {3 The instance weights}

let rec nat_get_index (l: list nat) (i: nat { i < L.length l }) : Lemma (ensures nat_get l i == L.index l i) (decreases l)
  = match l with _ :: xs -> if i = 0 then () else nat_get_index xs (i - 1)

let rec map_index (f: nat -> e) (l: list nat) (i: nat { i < L.length l })
  : Lemma (ensures L.length (L.map f l) == L.length l /\ L.index (L.map f l) i == f (L.index l i)) (decreases l)
  = match l with _ :: xs -> if i = 0 then () else map_index f xs (i - 1)

let instance_weights_index (s: e) (i: nat { i < 16 })
  : Lemma (Seq.length (keccak_instance_weights s) == 16 /\
           Seq.index (keccak_instance_weights s) i == embed_weight (powers s embed_bits) (nat_get rmfe_embed i))
  = rmfe_values ();
    let f = embed_weight (powers s embed_bits) in
    map_index f rmfe_embed i;
    nat_get_index rmfe_embed i;
    FStar.Seq.Properties.lemma_seq_of_list_index (L.map f rmfe_embed) i

/// {3 The slot table in closed form}

/// Every row of 64.
let table_ok (rows: Seq.seq (Seq.seq e)) : prop =
  forall (r: nat). r < Seq.length rows ==> Seq.length (Seq.index rows r) == 64

/// Entry `(r, z)` of a table, `zero` out of range.
let entry (rows: Seq.seq (Seq.seq e)) (r z: nat) : e =
  if r < Seq.length rows && z < Seq.length (Seq.index rows r) then Seq.index (Seq.index rows r) z else zero

/// `keccakSlotWeights` at row `r`, column `z`: segment `r / 25 - first`'s weight on bit `z` of lane `r % 25`.
let slot_at (segments weights: Seq.seq e) (first count r z: nat) : e =
  let q = r / 25 in
  if first <= q && q < first + count then slot_value segments weights (q - first) (64 * (r % 25) + z) else zero

/// Row `25 q + l`, column `z`, is bit `64 l + z` of segment `q`.
let slot_position (r z k: nat)
  : Lemma (requires z < 64 /\ k < keccak_bits)
          (ensures (r == 25 * (r / 25) + k / 64 && z = k % 64) <==> (64 * (r % 25) + z == k /\ r % 25 == k / 64))
  = FStar.Math.Lemmas.euclidean_division_definition r 25;
    FStar.Math.Lemmas.euclidean_division_definition k 64;
    FStar.Math.Lemmas.lemma_mod_lt r 25;
    FStar.Math.Lemmas.lemma_mod_lt k 64

let rec slot_segment_index (segments weights: Seq.seq e) (first segment: nat) (rows: Seq.seq (Seq.seq e)) (k: nat)
  : Lemma (requires table_ok rows /\ Seq.length rows == 64 /\ first + segment < 2 /\ k <= keccak_bits)
          (ensures (let rows' = fold_range (slot_set segments weights first segment) rows k in
                    table_ok rows' /\ Seq.length rows' == 64 /\
                    (forall (r z: nat). r < 64 /\ z < 64 ==>
                       Seq.index (Seq.index rows' r) z ==
                       (if r / 25 = first + segment && 64 * (r % 25) + z < k
                        then slot_value segments weights segment (64 * (r % 25) + z)
                        else Seq.index (Seq.index rows r) z))))
          (decreases k)
  = if k = 0 then ()
    else begin
      slot_segment_index segments weights first segment rows (k - 1);
      let j = k - 1 in
      let prev = fold_range (slot_set segments weights first segment) rows j in
      let rr = 25 * (first + segment) + j / 64 in
      assert (j / 64 < 25);
      assert (rr < 64);
      let cur = slot_set segments weights first segment prev j in
      assert (cur == Seq.upd prev rr (Seq.upd (Seq.index prev rr) (j % 64) (slot_value segments weights segment j)));
      assert (Seq.length cur == 64 /\ table_ok cur);
      let aux (r z: nat)
        : Lemma (requires r < 64 /\ z < 64)
                (ensures entry cur r z ==
                         (if r / 25 = first + segment && 64 * (r % 25) + z < k
                          then slot_value segments weights segment (64 * (r % 25) + z)
                          else entry rows r z))
        = slot_position r z j;
          FStar.Math.Lemmas.euclidean_division_definition r 25;
          FStar.Math.Lemmas.lemma_mod_lt r 25;
          if r = rr then begin
            FStar.Math.Lemmas.lemma_div_plus (j / 64) (first + segment) 25;
            FStar.Math.Lemmas.small_div (j / 64) 25;
            FStar.Math.Lemmas.lemma_mod_plus (j / 64) (first + segment) 25;
            FStar.Math.Lemmas.small_mod (j / 64) 25
          end else ()
      in
      FStar.Classical.forall_intro_2 (fun r z -> FStar.Classical.move_requires (aux r) z)
    end

let rec slot_weights_upto (segments weights: Seq.seq e) (first c: nat)
  : Lemma (requires first + c <= 2)
          (ensures (let rows = fold_range (slot_segment segments weights first)
                                 (Seq.create (pow2 qkeccak_slot_bits) (Seq.create 64 zero)) c in
                    table_ok rows /\ Seq.length rows == 64 /\
                    (forall (r z: nat). r < 64 /\ z < 64 ==>
                       Seq.index (Seq.index rows r) z == slot_at segments weights first c r z)))
          (decreases c)
  = keccak_constants ();
    if c = 0 then ()
    else begin
      slot_weights_upto segments weights first (c - 1);
      let rows = fold_range (slot_segment segments weights first)
                   (Seq.create (pow2 qkeccak_slot_bits) (Seq.create 64 zero)) (c - 1) in
      slot_segment_index segments weights first (c - 1) rows keccak_bits;
      let aux (r: nat { r < 64 }) : Lemma (64 * (r % 25) + 63 < keccak_bits) = FStar.Math.Lemmas.lemma_mod_lt r 25 in
      FStar.Classical.forall_intro aux
    end

let slot_weights_index (log_steps: nat) (claim: keccak_claim) (first count: nat) (r z: nat)
  : Lemma (requires first + count <= 2 /\ r < 64 /\ z < 64)
          (ensures table_ok (keccak_slot_weights log_steps claim first count) /\
                   Seq.length (keccak_slot_weights log_steps claim first count) == 64 /\
                   Seq.index (Seq.index (keccak_slot_weights log_steps claim first count) r) z ==
                   slot_at (eq_kernel (drop claim.point (Ly.sub log_steps 4))) claim.weights first count r z)
  = slot_weights_upto (eq_kernel (drop claim.point (Ly.sub log_steps 4))) claim.weights first count

/// {3 Folding rows}

let fold_rows_index (rows: Seq.seq (Seq.seq e)) (challenge: e)
  : Lemma (requires table_ok rows)
          (ensures table_ok (fold_rows rows challenge) /\ Seq.length (fold_rows rows challenge) == Seq.length rows / 2 /\
                   (forall (i z: nat). i < Seq.length rows / 2 /\ z < 64 ==>
                      Seq.index (Seq.index (fold_rows rows challenge) i) z ==
                      fold_pair challenge (Seq.index (Seq.index rows (2 * i)) z) (Seq.index (Seq.index rows (2 * i + 1)) z)))
  = ()

/// {3 Running programs step by step}

let run_bind_some (#a #b: Type) (p: prog a) (k: a -> prog b) (s: pstate) (x: a) (s1: pstate)
  : Lemma (requires run p s == Some (x, s1)) (ensures run (bind p k) s == run (k x) s1)
  = run_bind p k s

let run_bind_none (#a #b: Type) (p: prog a) (k: a -> prog b) (s: pstate)
  : Lemma (requires run p s == None) (ensures run (bind p k) s == None)
  = run_bind p k s

let run_require (c: bool) (s: pstate) : Lemma (run (require c) s == (if c then Some ((), s) else None)) = ()
