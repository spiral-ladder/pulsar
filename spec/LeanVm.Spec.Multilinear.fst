module LeanVm.Spec.Multilinear

/// Multilinear helpers, transcribed from the Lean statement (`formal/Statement/LeanVmVerifier.lean`, "Verifier
/// arithmetic"; `crates/verifier/src/multilinear.rs`). The Lean lists are `Seq.seq` here. A left fold
/// `foldl f z xs` is written as recursion on the prefix, `f (fold (prefix n-1)) x[n-1]`, the same value, which is the
/// shape a loop over an array proves against. `zipWith` stops at the shorter list: `n = min` of the lengths.

open LeanVm.Field

module Seq = FStar.Seq

let min (a b: nat) : nat = if a <= b then a else b

/// `prodE`: the product of the first `n` values, from `one`, left to right.
let rec prod_n (xs: Seq.seq e) (n: nat { n <= Seq.length xs }) : Tot e (decreases n) =
  if n = 0 then one else emul (prod_n xs (n - 1)) (Seq.index xs (n - 1))

/// `prodE`.
let prod_e (xs: Seq.seq e) : e = prod_n xs (Seq.length xs)

/// `powersFrom acc base count`: `acc, acc base, acc base^2, ...`, `count` terms.
let rec powers_from (acc base: e) (count: nat) : Tot (Seq.seq e) (decreases count) =
  if count = 0 then Seq.empty else Seq.cons acc (powers_from (emul acc base) base (count - 1))

/// `powers base count`.
let powers (base: e) (count: nat) : Seq.seq e = powers_from one base count

/// `eqEval` over the first `n` pairs: the product of `1 + x + z`, from `one`, left to right.
let rec eq_eval_n (l r: Seq.seq e) (n: nat { n <= Seq.length l /\ n <= Seq.length r }) : Tot e (decreases n) =
  if n = 0 then one
  else emul (eq_eval_n l r (n - 1)) (eadd (eadd one (Seq.index l (n - 1))) (Seq.index r (n - 1)))

/// `eqEval left right`.
let eq_eval (l r: Seq.seq e) : e = eq_eval_n l r (min (Seq.length l) (Seq.length r))

/// `dot` over the first `n` pairs: the sum of `x z`, from `zero`, left to right.
let rec dot_n (l r: Seq.seq e) (n: nat { n <= Seq.length l /\ n <= Seq.length r }) : Tot e (decreases n) =
  if n = 0 then zero else eadd (dot_n l r (n - 1)) (emul (Seq.index l (n - 1)) (Seq.index r (n - 1)))

/// `dot left right`.
let dot (l r: Seq.seq e) : e = dot_n l r (min (Seq.length l) (Seq.length r))

/// `indexMleFrom g point acc`: `acc` times `1 + r_i (1 + g^(2^i))` over the point, squaring `g` each step.
let rec index_mle_from (g: e) (point: Seq.seq e) (acc: e) : Tot e (decreases Seq.length point) =
  if Seq.length point = 0 then acc
  else index_mle_from (emul g g) (Seq.tail point) (emul acc (eadd one (emul (Seq.head point) (eadd one g))))

/// One step of `eqKernel`: `out (1 + r)` followed by `out r`.
let kernel_step (out: Seq.seq e) (r: e) : Seq.seq e =
  Seq.append (Seq.init (Seq.length out) (fun i -> emul (Seq.index out i) (eadd one r)))
             (Seq.init (Seq.length out) (fun i -> emul (Seq.index out i) r))

/// `eqKernel` over the first `n` coordinates.
let rec eq_kernel_n (point: Seq.seq e) (n: nat { n <= Seq.length point }) : Tot (Seq.seq e) (decreases n) =
  if n = 0 then Seq.create 1 one else kernel_step (eq_kernel_n point (n - 1)) (Seq.index point (n - 1))

/// `eqKernel point`: the `2^|point|` equality weights, the first coordinate the lowest bit.
let eq_kernel (point: Seq.seq e) : Seq.seq e = eq_kernel_n point (Seq.length point)

/// `foldPairs r`: adjacent pairs `(a, b)` become `a (1 + r) + b r`; an odd last entry is dropped.
let rec fold_pairs (r: e) (xs: Seq.seq e) : Tot (Seq.seq e) (decreases Seq.length xs) =
  if Seq.length xs < 2 then Seq.empty
  else Seq.cons (eadd (emul (Seq.index xs 0) (eadd one r)) (emul (Seq.index xs 1) r))
                (fold_pairs r (Seq.slice xs 2 (Seq.length xs)))

/// The table after folding the first `n` coordinates.
let rec fold_n (mle point: Seq.seq e) (n: nat { n <= Seq.length point }) : Tot (Seq.seq e) (decreases n) =
  if n = 0 then mle else fold_pairs (Seq.index point (n - 1)) (fold_n mle point (n - 1))

/// `multilinearEval mle point`: the first entry of the folded table, `zero` if it is empty.
let multilinear_eval (mle point: Seq.seq e) : e =
  let t = fold_n mle point (Seq.length point) in
  if Seq.length t = 0 then zero else Seq.index t 0

/// `bitLength`: `0` at `0`, else `log2 n + 1`.
let rec bit_length (n: nat) : Tot nat (decreases n) = if n = 0 then 0 else 1 + bit_length (n / 2)

/// `log2Ceil`: the bit length of `value - 1`, saturating.
let log2_ceil (value: nat) : nat = bit_length (if value = 0 then 0 else value - 1)

/// Powers of two.
let rec is_pow2 (n: nat) : Tot bool (decreases n) = if n = 1 then true else n > 1 && n % 2 = 0 && is_pow2 (n / 2)

/// `log2Strict`: the exponent of a power of two, `None` otherwise. The Lean's `value &&& (value - 1) = 0` test is
/// `is_pow2` here.
let log2_strict (value: nat) : option nat = if value > 0 && is_pow2 value then Some (bit_length value - 1) else None

/// `eOfNat` of a bit: `one` or `zero`.
let e_of_bit (b: nat) : e = if b % 2 = 1 then one else zero

/// Bit `k` of `n`.
let rec nbit (n k: nat) : Tot nat (decreases k) = if k = 0 then n % 2 else nbit (n / 2) (k - 1)

/// The fold inside `paddingWeight` over the first `j` coordinates.
let rec pad_n (point: Seq.seq e) (n: nat) (j: nat { j <= Seq.length point }) : Tot e (decreases j) =
  if j = 0 then one
  else
    let r = Seq.index point (j - 1) in
    let b = e_of_bit (nbit n (j - 1)) in
    eadd (emul (eadd one b) r) (emul (eadd (eadd one b) r) (pad_n point n (j - 1)))

/// `paddingWeight point n`: `pad_n(point)`, the multilinear extension of `[z >= n]`.
let padding_weight (point: Seq.seq e) (n: nat) : e =
  emul (eadd one (e_of_bit (nbit n (Seq.length point)))) (pad_n point n (Seq.length point))

/// `selectorPoint selector length`: the low `length` bits of `selector` as `zero` or `one`, lowest first.
let selector_point (selector length: nat) : Seq.seq e = Seq.init length (fun k -> e_of_bit (nbit selector k))
