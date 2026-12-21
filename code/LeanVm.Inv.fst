module LeanVm.Inv

/// The K inverse by the Low* port's addition chain (Itoh-Tsujii): with `t_n = a^(2^n - 1)`,
/// `t_(m+n) = t_m^(2^n) t_n`; eight multiplications and 63 squarings reach `t_63`, one more squaring gives
/// `a^(2^64 - 2)`. Proved equal to `LeanVm.Spec.Whir.kinv`, the product of `a^(2^i)` for `1 <= i <= 63`, through
/// `kpow`.

open LeanVm.Field
open LeanVm.Spec.FieldLaws
open LeanVm.Spec.Whir

module U32 = FStar.UInt32
module M = FStar.Math.Lemmas

/// {2 Exponents}

/// `(2^m - 1) 2^n + 2^n - 1 = 2^(m+n) - 1`.
let chain_exp (m n: nat)
  : Lemma ((pow2 m - 1) * pow2 n >= 0 /\ (pow2 m - 1) * pow2 n + (pow2 n - 1) == pow2 (m + n) - 1) =
  M.nat_times_nat_is_nat (pow2 m - 1) (pow2 n);
  M.pow2_plus m n;
  M.distributivity_sub_left (pow2 m) 1 (pow2 n)

/// `(2^63 - 1) 2^1 = 2^64 - 2`.
let last_exp () : Lemma ((pow2 63 - 1) * pow2 1 == pow2 64 - 2) =
  assert_norm (pow2 1 == 2);
  M.pow2_double_mult 63

/// `2^n + 2^n = 2^(n+1)`.
let double_exp (n: nat) : Lemma (pow2 n + pow2 n == pow2 (n + 1)) = M.pow2_double_sum n

/// `2 2^(n-1) = 2^n`.
let half_exp (n: pos) : Lemma (2 * pow2 (n - 1) == pow2 n) = M.pow2_double_mult (n - 1)

/// The exponent `kinv_loop i` reaches from `a^(2^j)` and `a^m`: `m + 2^(j+i) - 2^j`.
let loop_exp (m j i: nat) : nat = M.pow2_le_compat (j + i) j; m + pow2 (j + i) - pow2 j

/// One step of `kinv_loop` keeps `loop_exp`.
let loop_exp_succ (m j: nat) (i: pos) : Lemma (loop_exp (m + pow2 j) (j + 1) (i - 1) == loop_exp m j i) =
  double_exp j

/// `loop_exp 0 1 63 = 2^64 - 2`.
let loop_exp_full () : Lemma (loop_exp 0 1 63 == pow2 64 - 2) = assert_norm (pow2 1 == 2)

/// {2 Powers}

/// `a^1 = a`.
let kpow_one (a: k) : Lemma (kpow a 1 == a) =
  kpow_succ a 1; kpow_zero a; k_mul_one_right a

/// `a a = a^2`.
let kpow_two (a: k) : Lemma (k_mul a a == kpow a 2) =
  kpow_add a 1 1; kpow_one a

/// `kmul` is `k_mul`.
let kmul_def (a b: k) : Lemma (kmul a b == k_mul a b) = reveal_opaque (`%kmul) kmul

/// {2 Squarings and the chain}

/// `n` squarings of `x`.
let rec sqn (x: k) (n: nat) : Tot k (decreases n) = if n = 0 then x else sqn (k_square x) (n - 1)

let sqn_zero (x: k) : Lemma (sqn x 0 == x) = ()

let sqn_succ (x: k) (n: pos) : Lemma (sqn x n == sqn (k_square x) (n - 1)) = ()

let kinv_loop_zero (sq acc: k) : Lemma (kinv_loop 0 sq acc == acc) = ()

let kinv_loop_succ (i: pos) (sq acc: k) : Lemma (kinv_loop i sq acc == kinv_loop (i - 1) (kmul sq sq) (kmul acc sq)) =
  ()

/// `t_n = a^(2^n - 1)`, the chain's terms.
let t (a: k) (n: nat) : k = kpow a (pow2 n - 1)

let t_one (a: k) : Lemma (t a 1 == a) = assert_norm (pow2 1 - 1 == 1); kpow_one a

/// `x^(2^n) y`, the chain's step. Opaque to SMT: unfolded, `k_mul`'s refinement swamps the chain's proof.
[@@"opaque_to_smt"]
let ch (x: k) (n: nat) (y: k) : k = k_mul (sqn x n) y

let ch_def (x: k) (n: nat) (y: k) : Lemma (ch x n y == k_mul (sqn x n) y) = reveal_opaque (`%ch) ch

#push-options "--fuel 0 --ifuel 0"

/// `n` squarings raise to `2^n`.
let rec sqn_kpow (x: k) (n: nat) : Lemma (ensures sqn x n == kpow x (pow2 n)) (decreases n) =
  if n = 0 then begin sqn_zero x; kpow_one x end
  else begin
    sqn_succ x n;
    sqn_kpow (k_square x) (n - 1);
    k_square_mul x;
    kpow_two x;
    kpow_mul x 2 (pow2 (n - 1));
    half_exp n
  end

/// `t_(m+n) = t_m^(2^n) t_n`.
let chain_step (a: k) (m n: nat) : Lemma (ch (t a m) n (t a n) == t a (m + n)) =
  chain_exp m n;
  ch_def (t a m) n (t a n);
  sqn_kpow (t a m) n;
  kpow_mul a (pow2 m - 1) (pow2 n);
  kpow_add a ((pow2 m - 1) * pow2 n) (pow2 n - 1)

/// The last squaring: `t_63^2 = a^(2^64 - 2)`.
let chain_last (a: k) : Lemma (sqn (t a 63) 1 == kpow a (pow2 64 - 2)) =
  sqn_kpow (t a 63) 1;
  kpow_mul a (pow2 63 - 1) (pow2 1);
  last_exp ()

/// `kinv_loop i (a^(2^j)) (a^m) = a^(m + 2^(j+i) - 2^j)`.
let rec kinv_loop_kpow (a: k) (i j m: nat)
  : Lemma (ensures kinv_loop i (kpow a (pow2 j)) (kpow a m) == kpow a (loop_exp m j i)) (decreases i)
  = if i = 0 then kinv_loop_zero (kpow a (pow2 j)) (kpow a m)
    else begin
      let sq = kpow a (pow2 j) in
      kinv_loop_succ i sq (kpow a m);
      kmul_def sq sq;
      kmul_def (kpow a m) sq;
      kpow_add a (pow2 j) (pow2 j);
      double_exp j;
      kpow_add a m (pow2 j);
      kinv_loop_kpow a (i - 1) (j + 1) (m + pow2 j);
      loop_exp_succ m j i
    end

/// `kinv a = a^(2^64 - 2)`.
let kinv_kpow (a: k) : Lemma (kinv a == kpow a (pow2 64 - 2)) =
  kmul_def a a;
  kpow_two a;
  kpow_zero a;
  assert_norm (pow2 1 == 2);
  kinv_loop_kpow a 63 1 0;
  loop_exp_full ()

/// The addition chain, as `k_inv` computes it.
let kinv_chain (a: k) : k =
  let t2 = ch a 1 a in
  let t3 = ch t2 1 a in
  let t6 = ch t3 3 t3 in
  let t12 = ch t6 6 t6 in
  let t24 = ch t12 12 t12 in
  let t48 = ch t24 24 t24 in
  let t60 = ch t48 12 t12 in
  let t63 = ch t60 3 t3 in
  sqn t63 1

/// The chain computes `a^(2^64 - 2)`.
let kinv_chain_kpow (a: k) : Lemma (kinv_chain a == kpow a (pow2 64 - 2)) =
  t_one a;
  chain_step a 1 1;
  chain_step a 2 1;
  chain_step a 3 3;
  chain_step a 6 6;
  chain_step a 12 12;
  chain_step a 24 24;
  chain_step a 48 12;
  chain_step a 60 3;
  chain_last a

#pop-options

/// {2 Code}

/// `n` squarings of `x`.
let rec k_square_n (x: k) (n: U32.t) : Tot (r: k { r == sqn x (U32.v n) }) (decreases U32.v n) =
  if n = 0ul then x else k_square_n (k_square x) (U32.sub n 1ul)

/// `x^(2^n) y`.
inline_for_extraction
let k_chain (x: k) (n: U32.t) (y: k) : r: k { r == ch x (U32.v n) y } =
  ch_def x (U32.v n) y;
  k_mul (k_square_n x n) y

/// The K inverse, `0` to `0`.
let k_inv (a: k) : r: k { r == kinv a } =
  let t2 = k_chain a 1ul a in
  let t3 = k_chain t2 1ul a in
  let t6 = k_chain t3 3ul t3 in
  let t12 = k_chain t6 6ul t6 in
  let t24 = k_chain t12 12ul t12 in
  let t48 = k_chain t24 24ul t24 in
  let t60 = k_chain t48 12ul t12 in
  let t63 = k_chain t60 3ul t3 in
  let r = k_square_n t63 1ul in
  kinv_chain_kpow a;
  kinv_kpow a;
  r
