module LeanVm.Spec.FieldLaws

/// Field laws for the implemented operations: `k_mul` on words, and `e_add`, `e_mul`, `e_square`, `eadd`, `emul` on
/// E elements. Each law is an equality of words or of E records, obtained from the relational specs in
/// `LeanVm.Spec.Field` through `rem_unique`: both sides are remainders of the same polynomial.
///
/// The polynomial laws underneath (commutativity, associativity and distributivity of `pmul`, and that congruence
/// modulo the field polynomial survives multiplication) follow the plan of hacl-pulse's `Spec.GF128.Algebra`, which
/// proves the same laws for GF(2^128):
/// https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/spec/Spec.GF128.Algebra.fst#L41-L63
/// That module works on a computed reduction; here the reduction is a relation, so associativity is a double sum
/// swapped (`conv_assoc`) and the reduction only enters through congruence.

open Spec.CarryLess
open LeanVm.Spec.Bits
open LeanVm.Spec.Conv
open LeanVm.Spec.Field
open LeanVm.Field

module Seq = FStar.Seq
module U64 = FStar.UInt64
module UInt = FStar.UInt
module Classical = FStar.Classical

#push-options "--fuel 1 --ifuel 1 --z3rlimit 40"

/// {2 Sums over named summands}
///
/// `Spec.CarryLess` states its sum lemmas over lambdas, which the solver does not identify with the same lambda
/// written elsewhere. These restate the ones needed here over partial applications of top-level functions; the
/// proofs are hacl-pulse's, one induction each:
/// https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/spec/Spec.CarryLess.fst#L87-L175

/// The summand `c && f i`.
let and_l (c: bool) (f: int -> bool) (i: int) : bool = c && f i

/// The summand `f i <> g i`.
let xor_f (f g: int -> bool) (i: int) : bool = f i <> g i

/// The summand `f (i + d)`.
let shift_f (f: int -> bool) (d: int) (i: int) : bool = f (i + d)

/// Row `j` of a double sum: the inner sum of `h j` over `[lo, lo + n)`.
let row (h: int -> int -> bool) (lo: int) (n: nat) (j: int) : bool = xsum (h j) lo n

/// `h` with its arguments swapped.
let flip (h: int -> int -> bool) (k: int) (j: int) : bool = h j k

/// A factor that does not depend on the index comes out of the sum.
let rec xsum_and_l (c: bool) (f: int -> bool) (lo: int) (n: nat)
  : Lemma (ensures xsum (and_l c f) lo n == (c && xsum f lo n)) (decreases n)
  = if n = 0 then () else xsum_and_l c f lo (n - 1)

/// The sum of a pointwise sum is the sum of the sums.
let rec xsum_xor_f (f g: int -> bool) (lo: int) (n: nat)
  : Lemma (ensures xsum (xor_f f g) lo n == (xsum f lo n <> xsum g lo n)) (decreases n)
  = if n = 0 then () else xsum_xor_f f g lo (n - 1)

/// Sliding the range by `d` and the summand by `-d` keeps the sum.
let rec xsum_shift_f (f: int -> bool) (lo: int) (n: nat) (d: int)
  : Lemma (ensures xsum f lo n == xsum (shift_f f d) (lo - d) n) (decreases n)
  = if n = 0 then () else xsum_shift_f f lo (n - 1) d

/// Two nested sums may be taken in either order.
let rec xsum_swap_rows (h: int -> int -> bool) (lo1: int) (n1: nat) (lo2: int) (n2: nat)
  : Lemma (ensures xsum (row h lo2 n2) lo1 n1 == xsum (row (flip h) lo1 n1) lo2 n2) (decreases n1)
  = if n1 = 0 then xsum_zero (row (flip h) lo1 0) lo2 n2
    else begin
      let top = lo1 + n1 - 1 in
      xsum_swap_rows h lo1 (n1 - 1) lo2 n2;
      xsum_xor_f (h top) (row (flip h) lo1 (n1 - 1)) lo2 n2;
      let aux (k: int) : Lemma (row (flip h) lo1 n1 k == xor_f (h top) (row (flip h) lo1 (n1 - 1)) k) =
        assert (flip h k top == h top k)
      in
      Classical.forall_intro aux;
      xsum_ext (row (flip h) lo1 n1) (xor_f (h top) (row (flip h) lo1 (n1 - 1))) lo2 n2
    end

/// {2 The polynomial product}

/// The summand of coefficient `k` of `a * b`.
let prod_at (a b: poly) (k: int) (i: int) : bool = pget a i && pget b (k - i)

/// `conv` over the named summand.
let conv_prod_at (a b: poly) (k: int) : Lemma (conv a b k == xsum (prod_at a b k) 0 (Seq.length a)) =
  conv_def a b k (prod_at a b k)

/// The summand of coefficient `k` of `(a * b) * c`, indexed by the exponent `j` taken from `a * b` and `i` from `a`.
let tri (a b c: poly) (k: int) (j i: int) : bool = pget a i && pget b (j - i) && pget c (k - j)

/// `tri` with `a`'s factor taken out.
let bc_at (b c: poly) (k i: int) (j: int) : bool = pget b (j - i) && pget c (k - j)

/// Row `j` of the left-nested sum is term `j` of `(a * b) * c`.
let assoc_row_left (a b c: poly) (k j: int)
  : Lemma (row (tri a b c k) 0 (Seq.length a) j == (pget (pmul a b) j && pget c (k - j)))
  = pmul_get a b j;
    conv_prod_at a b j;
    xsum_and_l (pget c (k - j)) (prod_at a b j) 0 (Seq.length a);
    xsum_ext (and_l (pget c (k - j)) (prod_at a b j)) (tri a b c k j) 0 (Seq.length a)

/// Row `i` of the swapped sum is term `i` of `a * (b * c)`: the inner sum, shifted by `i`, is `(b * c)_(k-i)`.
let assoc_row_right (a b c: poly) (k i: int)
  : Lemma (requires 0 <= i /\ i < Seq.length a)
          (ensures row (flip (tri a b c k)) 0 (Seq.length a + Seq.length b) i ==
                   (pget a i && pget (pmul b c) (k - i)))
  = let n = Seq.length a + Seq.length b in
    let lb = Seq.length b in
    xsum_ext (flip (tri a b c k) i) (and_l (pget a i) (bc_at b c k i)) 0 n;
    xsum_and_l (pget a i) (bc_at b c k i) 0 n;
    xsum_shift_f (bc_at b c k i) 0 n i;
    xsum_ext (shift_f (bc_at b c k i) i) (prod_at b c (k - i)) (0 - i) n;
    xsum_trim_lo (prod_at b c (k - i)) (0 - i) i n;
    xsum_trim_hi (prod_at b c (k - i)) 0 lb (n - i);
    pmul_get b c (k - i);
    conv_prod_at b c (k - i)

/// The product is associative: `(a b)_k = sum_j sum_i a_i b_(j-i) c_(k-j)`, and swapping the sums gives `(a (b c))_k`.
let conv_assoc (a b c: poly) (k: int)
  : Lemma (conv (pmul a b) c k == conv a (pmul b c) k)
  = let la = Seq.length a in
    let n = la + Seq.length b in
    Classical.forall_intro (assoc_row_left a b c k);
    conv_def (pmul a b) c k (row (tri a b c k) 0 la);
    xsum_swap_rows (tri a b c k) 0 n 0 la;
    Classical.forall_intro (Classical.move_requires (assoc_row_right a b c k));
    conv_def a (pmul b c) k (row (flip (tri a b c k)) 0 n)

/// `conv_add_left` with its range bound discharged.
let conv_add_l (a1 a2 b: poly) (k: int) : Lemma (conv (padd a1 a2) b k == (conv a1 b k <> conv a2 b k)) =
  conv_add_left a1 a2 b k (Seq.length a1 + Seq.length a2)

/// The left factor of a convolution matters only through its coefficients.
let conv_peq_left (a a' b: poly) (k: int) : Lemma (requires peq a a') (ensures conv a b k == conv a' b k) =
  conv_peq a a' b b k (Seq.length a + Seq.length a')

/// `a b = b a`.
let pmul_comm (a b: poly) : Lemma (peq (pmul a b) (pmul b a)) =
  let aux (k: int) : Lemma (pget (pmul a b) k == pget (pmul b a) k) =
    pmul_get a b k; pmul_get b a k; conv_comm a b k
  in
  Classical.forall_intro aux

/// `(a b) c = a (b c)`.
let pmul_assoc (a b c: poly) : Lemma (peq (pmul (pmul a b) c) (pmul a (pmul b c))) =
  let aux (k: int) : Lemma (pget (pmul (pmul a b) c) k == pget (pmul a (pmul b c)) k) =
    pmul_get (pmul a b) c k; pmul_get a (pmul b c) k; conv_assoc a b c k
  in
  Classical.forall_intro aux

/// `(a1 + a2) b = a1 b + a2 b`.
let pmul_add_left (a1 a2 b: poly) : Lemma (peq (pmul (padd a1 a2) b) (padd (pmul a1 b) (pmul a2 b))) =
  let aux (k: int) : Lemma (pget (pmul (padd a1 a2) b) k == pget (padd (pmul a1 b) (pmul a2 b)) k) =
    pmul_get (padd a1 a2) b k; pmul_get a1 b k; pmul_get a2 b k;
    padd_get (pmul a1 b) (pmul a2 b) k;
    conv_add_l a1 a2 b k
  in
  Classical.forall_intro aux

/// `a (b1 + b2) = a b1 + a b2`.
let pmul_add_right (a b1 b2: poly) : Lemma (peq (pmul a (padd b1 b2)) (padd (pmul a b1) (pmul a b2))) =
  let aux (k: int) : Lemma (pget (pmul a (padd b1 b2)) k == pget (padd (pmul a b1) (pmul a b2)) k) =
    pmul_get a (padd b1 b2) k; pmul_get a b1 k; pmul_get a b2 k;
    padd_get (pmul a b1) (pmul a b2) k;
    conv_add_right a b1 b2 k
  in
  Classical.forall_intro aux

/// A factor of `x` on the left of a product moves to the index: `((x p) q)_k = (p q)_(k-1)`.
let conv_x_left (p q: poly) (k: int) : Lemma (conv (pmul x_poly p) q k == conv p q (k - 1)) =
  conv_assoc x_poly p q k;
  pmul_get x_poly (pmul p q) k;
  times_x_coeff (pmul p q) k;
  pmul_get p q (k - 1)

/// A factor of `x` on the right of a product moves to the index: `(p (x q))_k = (p q)_(k-1)`.
let conv_x_right (p q: poly) (k: int) : Lemma (conv p (pmul x_poly q) k == conv p q (k - 1)) =
  conv_assoc p x_poly q k;
  pmul_comm p x_poly;
  conv_peq_left (pmul p x_poly) (pmul x_poly p) q k;
  conv_x_left p q k

/// {2 Congruence and multiplication}

/// Congruence is symmetric, with the same multiplier.
let cong_sym_by (p q t: poly) : Lemma (requires cong_by p q t) (ensures cong_by q p t) =
  let aux (k: int) : Lemma (pget (padd q p) k == pget (pmul t modulus) k) =
    assert (pget (padd p q) k == pget (pmul t modulus) k);
    padd_get p q k; padd_get q p k
  in
  Classical.forall_intro aux

/// `p - q = t m` gives `p r - q r = (t r) m`.
let cong_mul_right_by (p q t r: poly)
  : Lemma (requires cong_by p q t) (ensures cong_by (pmul p r) (pmul q r) (pmul t r))
  = let aux (k: int) : Lemma (pget (padd (pmul p r) (pmul q r)) k == pget (pmul (pmul t r) modulus) k) =
      padd_get (pmul p r) (pmul q r) k;
      pmul_get p r k; pmul_get q r k;
      conv_add_l p q r k;
      conv_peq_left (padd p q) (pmul t modulus) r k;
      conv_assoc t modulus r k;
      pmul_comm modulus r;
      conv_ext_right t (pmul modulus r) (pmul r modulus) k;
      conv_assoc t r modulus k;
      pmul_get (pmul t r) modulus k
    in
    Classical.forall_intro aux

/// `p - q = t m` gives `r p - r q = (r t) m`.
let cong_mul_left_by (r p q t: poly)
  : Lemma (requires cong_by p q t) (ensures cong_by (pmul r p) (pmul r q) (pmul r t))
  = let aux (k: int) : Lemma (pget (padd (pmul r p) (pmul r q)) k == pget (pmul (pmul r t) modulus) k) =
      padd_get (pmul r p) (pmul r q) k;
      pmul_get r p k; pmul_get r q k;
      conv_add_right r p q k;
      conv_ext_right r (padd p q) (pmul t modulus) k;
      conv_assoc r t modulus k;
      pmul_get (pmul r t) modulus k
    in
    Classical.forall_intro aux

/// Congruence is symmetric.
let cong_sym (p q: poly) : Lemma (requires cong p q) (ensures cong q p) =
  eliminate exists (t: poly). cong_by p q t
  with cong_sym_by p q t

/// Congruence is compatible with multiplication on the right.
let cong_mul_right (p q r: poly) : Lemma (requires cong p q) (ensures cong (pmul p r) (pmul q r)) =
  eliminate exists (t: poly). cong_by p q t
  with cong_mul_right_by p q t r

/// Congruence is compatible with multiplication on the left.
let cong_mul_left (r p q: poly) : Lemma (requires cong p q) (ensures cong (pmul r p) (pmul r q)) =
  eliminate exists (t: poly). cong_by p q t
  with cong_mul_left_by r p q t

/// `cong_add2` with the first multiplier in hand.
let cong_add_by2 (p1 q1 p2 q2 t1: poly)
  : Lemma (requires cong_by p1 q1 t1 /\ cong p2 q2) (ensures cong (padd p1 p2) (padd q1 q2))
  = eliminate exists (t2: poly). cong_by p2 q2 t2
    with cong_add p1 q1 t1 p2 q2 t2

/// Sums of congruent pairs are congruent.
let cong_add2 (p1 q1 p2 q2: poly)
  : Lemma (requires cong p1 q1 /\ cong p2 q2) (ensures cong (padd p1 p2) (padd q1 q2))
  = eliminate exists (t1: poly). cong_by p1 q1 t1
    with cong_add_by2 p1 q1 p2 q2 t1

/// `rem_cong` with the multiplier in hand.
let rem_cong_by (p q r: poly) (t1: poly)
  : Lemma (requires cong_by p q t1 /\ is_rem q r) (ensures is_rem p r)
  = eliminate exists (t2: poly). cong_by q r t2
    with cong_trans p q r t1 t2

/// A remainder of `q` is a remainder of anything congruent to `q`.
let rem_cong (p q r: poly) : Lemma (requires cong p q /\ is_rem q r) (ensures is_rem p r) =
  eliminate exists (t1: poly). cong_by p q t1
  with rem_cong_by p q r t1

/// A remainder is congruent to what it is the remainder of.
let rem_cong_back (p r: poly) : Lemma (requires is_rem p r) (ensures cong r p) = cong_sym p r

/// Remainders of `p1` and `p2` add to a remainder of `p1 + p2`.
let rem_padd (p1 r1 p2 r2: poly)
  : Lemma (requires is_rem p1 r1 /\ is_rem p2 r2) (ensures is_rem (padd p1 p2) (padd r1 r2))
  = cong_add2 p1 r1 p2 r2;
    let s (k: int) : Lemma (k >= 64 ==> pget (padd r1 r2) k == false) = padd_get r1 r2 k in
    Classical.forall_intro s

/// {2 K}

/// Words with the same polynomial are equal.
let kpoly_inj (a b: U64.t) : Lemma (requires peq (kpoly a) (kpoly b)) (ensures a == b) =
  let aux (k: nat) : Lemma (k < 64 ==> bit a k == bit b k) = assert (pget (kpoly a) k == pget (kpoly b) k) in
  Classical.forall_intro aux;
  bit_ext a b

/// Two words that are remainders of the same polynomial are equal.
let k_unique (p: poly) (r s: U64.t)
  : Lemma (requires is_rem p (kpoly r) /\ is_rem p (kpoly s)) (ensures r == s)
  = rem_unique p (kpoly r) (kpoly s);
    kpoly_inj r s

/// A word is its own remainder.
let rem_self (a: U64.t) : Lemma (is_rem (kpoly a) (kpoly a)) =
  short_kpoly a;
  cong_refl (kpoly a)

/// The only bit of 1 is bit 0.
let bit_one (k: int) : Lemma (bit 1uL k == (k = 0)) =
  reveal_opaque (`%bit) bit;
  if 0 <= k && k < 64 then UInt.one_nth_lemma #64 (63 - k)

/// The word 1 is the polynomial 1.
let conv_one_left (q: poly) (k: int) : Lemma (conv (kpoly 1uL) q k == pget q k) =
  let aux (i: int) : Lemma (pget (kpoly 1uL) i == pget (mono 0) i) = bit_one i in
  Classical.forall_intro aux;
  conv_comm (kpoly 1uL) q k;
  conv_ext_right q (kpoly 1uL) (mono 0) k;
  conv_mono q 0 k

/// The summand that is always false.
let ff (i: int) : bool = false

/// The word 0 is the polynomial 0.
let conv_zero_left (q: poly) (k: int) : Lemma (conv (kpoly 0uL) q k == false) =
  conv_def (kpoly 0uL) q k ff;
  xsum_zero ff 0 64

/// `k_mul` is commutative.
let k_mul_comm (a b: k) : Lemma (k_mul a b == k_mul b a) =
  pmul_comm (kpoly b) (kpoly a);
  rem_peq (pmul (kpoly b) (kpoly a)) (pmul (kpoly a) (kpoly b)) (kpoly (k_mul b a));
  k_unique (pmul (kpoly a) (kpoly b)) (k_mul a b) (k_mul b a)

/// `k_mul` is associative.
let k_mul_assoc (a b c: k) : Lemma (k_mul (k_mul a b) c == k_mul a (k_mul b c)) =
  let pa = kpoly a in let pb = kpoly b in let pc = kpoly c in
  let ab = k_mul a b in let bc = k_mul b c in
  let l = k_mul ab c in let r = k_mul a bc in
  rem_cong_back (pmul pa pb) (kpoly ab);
  cong_mul_right (kpoly ab) (pmul pa pb) pc;
  cong_sym (pmul (kpoly ab) pc) (pmul (pmul pa pb) pc);
  rem_cong (pmul (pmul pa pb) pc) (pmul (kpoly ab) pc) (kpoly l);
  rem_cong_back (pmul pb pc) (kpoly bc);
  cong_mul_left pa (kpoly bc) (pmul pb pc);
  cong_sym (pmul pa (kpoly bc)) (pmul pa (pmul pb pc));
  rem_cong (pmul pa (pmul pb pc)) (pmul pa (kpoly bc)) (kpoly r);
  pmul_assoc pa pb pc;
  rem_peq (pmul (pmul pa pb) pc) (pmul pa (pmul pb pc)) (kpoly l);
  k_unique (pmul pa (pmul pb pc)) l r

/// `k_mul` distributes over `logxor` on the right.
let k_mul_xor_right (a b c: k) : Lemma (k_mul a (U64.logxor b c) == U64.logxor (k_mul a b) (k_mul a c)) =
  let pa = kpoly a in let pb = kpoly b in let pc = kpoly c in
  let s = U64.logxor b c in
  let r = k_mul a s in let r1 = k_mul a b in let r2 = k_mul a c in
  rem_padd (pmul pa pb) (kpoly r1) (pmul pa pc) (kpoly r2);
  kpoly_xor r1 r2;
  rem_peq_r (padd (pmul pa pb) (pmul pa pc)) (padd (kpoly r1) (kpoly r2)) (kpoly (U64.logxor r1 r2));
  kpoly_xor b c;
  let aux (k: int) : Lemma (pget (padd (pmul pa pb) (pmul pa pc)) k == pget (pmul pa (kpoly s)) k) =
    pmul_get pa (kpoly s) k;
    conv_ext_right pa (kpoly s) (padd pb pc) k;
    conv_add_right pa pb pc k;
    pmul_get pa pb k; pmul_get pa pc k;
    padd_get (pmul pa pb) (pmul pa pc) k
  in
  Classical.forall_intro aux;
  rem_peq (padd (pmul pa pb) (pmul pa pc)) (pmul pa (kpoly s)) (kpoly (U64.logxor r1 r2));
  k_unique (pmul pa (kpoly s)) r (U64.logxor r1 r2)

/// `k_mul` distributes over `logxor` on the left.
let k_mul_xor_left (a b c: k) : Lemma (k_mul (U64.logxor a b) c == U64.logxor (k_mul a c) (k_mul b c)) =
  k_mul_comm (U64.logxor a b) c;
  k_mul_xor_right c a b;
  k_mul_comm c a;
  k_mul_comm c b

/// 1 is the identity of `k_mul`.
let k_mul_one (a: k) : Lemma (k_mul 1uL a == a) =
  let aux (k: int) : Lemma (pget (kpoly a) k == pget (pmul (kpoly 1uL) (kpoly a)) k) =
    pmul_get (kpoly 1uL) (kpoly a) k;
    conv_one_left (kpoly a) k
  in
  Classical.forall_intro aux;
  rem_self a;
  rem_peq (kpoly a) (pmul (kpoly 1uL) (kpoly a)) (kpoly a);
  k_unique (pmul (kpoly 1uL) (kpoly a)) (k_mul 1uL a) a

/// 1 is the identity of `k_mul` on the right.
let k_mul_one_right (a: k) : Lemma (k_mul a 1uL == a) = k_mul_comm a 1uL; k_mul_one a

/// 0 annihilates.
let k_mul_zero (a: k) : Lemma (k_mul 0uL a == 0uL) =
  let aux (k: int) : Lemma (pget (kpoly 0uL) k == pget (pmul (kpoly 0uL) (kpoly a)) k) =
    pmul_get (kpoly 0uL) (kpoly a) k;
    conv_zero_left (kpoly a) k
  in
  Classical.forall_intro aux;
  rem_self 0uL;
  rem_peq (kpoly 0uL) (pmul (kpoly 0uL) (kpoly a)) (kpoly 0uL);
  k_unique (pmul (kpoly 0uL) (kpoly a)) (k_mul 0uL a) 0uL

/// 0 annihilates on the right.
let k_mul_zero_right (a: k) : Lemma (k_mul a 0uL == 0uL) = k_mul_comm a 0uL; k_mul_zero a

/// Squaring is the product with itself.
let k_square_mul (a: k) : Lemma (k_square a == k_mul a a) = ()

/// {2 E, unreduced}
///
/// `et p q` is the schoolbook product of `is_emul` before reduction, `ered` the componentwise remainder; `is_emul p q r`
/// is `ered (et p q) r`.

/// The unreduced E product: `p0 q0 + p1 q1` and `p0 q1 + p1 q0 + x p1 q1`.
let et (p q: epoly) : epoly =
  { e0 = padd (pmul p.e0 q.e0) (pmul p.e1 q.e1);
    e1 = padd (padd (pmul p.e0 q.e1) (pmul p.e1 q.e0)) (pmul x_poly (pmul p.e1 q.e1)) }

/// The componentwise sum.
let eps (p q: epoly) : epoly = { e0 = padd p.e0 q.e0; e1 = padd p.e1 q.e1 }

/// `r` is the componentwise remainder of `p`.
let ered (p r: epoly) : prop = is_rem p.e0 r.e0 /\ is_rem p.e1 r.e1

/// Componentwise equality of coefficients.
let epeq (p q: epoly) : prop = peq p.e0 q.e0 /\ peq p.e1 q.e1

/// Componentwise congruence.
let econg (p q: epoly) : prop = cong p.e0 q.e0 /\ cong p.e1 q.e1

/// `e_mul` computes the remainder of `et`.
let e_mul_ered (a b: e) : Lemma (ered (et (epoly_of a) (epoly_of b)) (epoly_of (e_mul a b))) = ()

/// Two E elements that are remainders of the same pair are equal.
let e_unique (p: epoly) (r s: e)
  : Lemma (requires ered p (epoly_of r) /\ ered p (epoly_of s)) (ensures r == s)
  = k_unique p.e0 r.c0 s.c0;
    k_unique p.e1 r.c1 s.c1

/// A remainder depends only on the coefficients of what it reduces.
let ered_peq (p p' r: epoly) : Lemma (requires ered p r /\ epeq p p') (ensures ered p' r) =
  rem_peq p.e0 p'.e0 r.e0;
  rem_peq p.e1 p'.e1 r.e1

/// A remainder depends only on its own coefficients.
let ered_peq_r (p r r': epoly) : Lemma (requires ered p r /\ epeq r r') (ensures ered p r') =
  rem_peq_r p.e0 r.e0 r'.e0;
  rem_peq_r p.e1 r.e1 r'.e1

/// A remainder of `q` is a remainder of anything congruent to `q`.
let ered_cong (p q r: epoly) : Lemma (requires econg p q /\ ered q r) (ensures ered p r) =
  rem_cong p.e0 q.e0 r.e0;
  rem_cong p.e1 q.e1 r.e1

/// A remainder is congruent to what it reduces.
let ered_back (p r: epoly) : Lemma (requires ered p r) (ensures econg r p) =
  rem_cong_back p.e0 r.e0;
  rem_cong_back p.e1 r.e1

/// Congruence of pairs is symmetric.
let econg_sym (p q: epoly) : Lemma (requires econg p q) (ensures econg q p) =
  cong_sym p.e0 q.e0;
  cong_sym p.e1 q.e1

/// Remainders add.
let ered_add (p r q s: epoly) : Lemma (requires ered p r /\ ered q s) (ensures ered (eps p q) (eps r s)) =
  rem_padd p.e0 r.e0 q.e0 s.e0;
  rem_padd p.e1 r.e1 q.e1 s.e1

/// An E element is its own remainder.
let ered_self (a: e) : Lemma (ered (epoly_of a) (epoly_of a)) = rem_self a.c0; rem_self a.c1

/// Coefficient `k` of the first component.
let et0_get (p q: epoly) (k: int) : Lemma (pget (et p q).e0 k == (conv p.e0 q.e0 k <> conv p.e1 q.e1 k)) =
  padd_get (pmul p.e0 q.e0) (pmul p.e1 q.e1) k;
  pmul_get p.e0 q.e0 k; pmul_get p.e1 q.e1 k

/// Coefficient `k` of the second component.
let et1_get (p q: epoly) (k: int)
  : Lemma (pget (et p q).e1 k == ((conv p.e0 q.e1 k <> conv p.e1 q.e0 k) <> conv p.e1 q.e1 (k - 1)))
  = padd_get (padd (pmul p.e0 q.e1) (pmul p.e1 q.e0)) (pmul x_poly (pmul p.e1 q.e1)) k;
    padd_get (pmul p.e0 q.e1) (pmul p.e1 q.e0) k;
    pmul_get p.e0 q.e1 k; pmul_get p.e1 q.e0 k;
    times_x_coeff (pmul p.e1 q.e1) k;
    pmul_get p.e1 q.e1 (k - 1)

/// A first component as the left factor, expanded.
let conv_et0_left (p q: epoly) (r: poly) (k: int)
  : Lemma (conv (et p q).e0 r k == (conv (pmul p.e0 q.e0) r k <> conv (pmul p.e1 q.e1) r k))
  = conv_add_l (pmul p.e0 q.e0) (pmul p.e1 q.e1) r k

/// A second component as the left factor, expanded.
let conv_et1_left (p q: epoly) (r: poly) (k: int)
  : Lemma (conv (et p q).e1 r k ==
           ((conv (pmul p.e0 q.e1) r k <> conv (pmul p.e1 q.e0) r k) <> conv (pmul p.e1 q.e1) r (k - 1)))
  = conv_add_l (padd (pmul p.e0 q.e1) (pmul p.e1 q.e0)) (pmul x_poly (pmul p.e1 q.e1)) r k;
    conv_add_l (pmul p.e0 q.e1) (pmul p.e1 q.e0) r k;
    conv_x_left (pmul p.e1 q.e1) r k

/// A first component as the right factor, expanded and left-nested.
let conv_et0_right (r: poly) (p q: epoly) (k: int)
  : Lemma (conv r (et p q).e0 k == (conv (pmul r p.e0) q.e0 k <> conv (pmul r p.e1) q.e1 k))
  = conv_add_right r (pmul p.e0 q.e0) (pmul p.e1 q.e1) k;
    conv_assoc r p.e0 q.e0 k;
    conv_assoc r p.e1 q.e1 k

/// A second component as the right factor, expanded and left-nested.
let conv_et1_right (r: poly) (p q: epoly) (k: int)
  : Lemma (conv r (et p q).e1 k ==
           ((conv (pmul r p.e0) q.e1 k <> conv (pmul r p.e1) q.e0 k) <> conv (pmul r p.e1) q.e1 (k - 1)))
  = conv_add_right r (padd (pmul p.e0 q.e1) (pmul p.e1 q.e0)) (pmul x_poly (pmul p.e1 q.e1)) k;
    conv_add_right r (pmul p.e0 q.e1) (pmul p.e1 q.e0) k;
    conv_x_right r (pmul p.e1 q.e1) k;
    conv_assoc r p.e0 q.e1 k;
    conv_assoc r p.e1 q.e0 k;
    conv_assoc r p.e1 q.e1 (k - 1)

/// The unreduced product is commutative.
let et_comm (p q: epoly) : Lemma (epeq (et p q) (et q p)) =
  let aux (k: int) : Lemma (pget (et p q).e0 k == pget (et q p).e0 k /\ pget (et p q).e1 k == pget (et q p).e1 k) =
    et0_get p q k; et0_get q p k; et1_get p q k; et1_get q p k;
    conv_comm p.e0 q.e0 k; conv_comm p.e1 q.e1 k;
    conv_comm p.e0 q.e1 k; conv_comm p.e1 q.e0 k;
    conv_comm p.e1 q.e1 (k - 1)
  in
  Classical.forall_intro aux

/// The unreduced product is associative: both sides expand to the same eight products `a_i b_j c_l`, some shifted.
let et_assoc (a b c: epoly) : Lemma (epeq (et (et a b) c) (et a (et b c))) =
  let aux (k: int)
    : Lemma (pget (et (et a b) c).e0 k == pget (et a (et b c)).e0 k /\
             pget (et (et a b) c).e1 k == pget (et a (et b c)).e1 k)
    = et0_get (et a b) c k;
      et0_get a (et b c) k;
      conv_et0_left a b c.e0 k;
      conv_et1_left a b c.e1 k;
      conv_et0_right a.e0 b c k;
      conv_et1_right a.e1 b c k;
      et1_get (et a b) c k;
      et1_get a (et b c) k;
      conv_et0_left a b c.e1 k;
      conv_et1_left a b c.e0 k;
      conv_et1_left a b c.e1 (k - 1);
      conv_et1_right a.e0 b c k;
      conv_et0_right a.e1 b c k;
      conv_et1_right a.e1 b c (k - 1)
  in
  Classical.forall_intro aux

/// The unreduced product distributes over the sum.
let et_add_right (p q r: epoly) : Lemma (epeq (et p (eps q r)) (eps (et p q) (et p r))) =
  let aux (k: int)
    : Lemma (pget (et p (eps q r)).e0 k == pget (eps (et p q) (et p r)).e0 k /\
             pget (et p (eps q r)).e1 k == pget (eps (et p q) (et p r)).e1 k)
    = et0_get p (eps q r) k; et0_get p q k; et0_get p r k;
      et1_get p (eps q r) k; et1_get p q k; et1_get p r k;
      padd_get (et p q).e0 (et p r).e0 k;
      padd_get (et p q).e1 (et p r).e1 k;
      conv_add_right p.e0 q.e0 r.e0 k;
      conv_add_right p.e1 q.e1 r.e1 k;
      conv_add_right p.e0 q.e1 r.e1 k;
      conv_add_right p.e1 q.e0 r.e0 k;
      conv_add_right p.e1 q.e1 r.e1 (k - 1)
  in
  Classical.forall_intro aux

/// The unreduced product depends only on the coefficients of its right factor.
let et_peq_right (p q q': epoly) : Lemma (requires epeq q q') (ensures epeq (et p q) (et p q')) =
  let aux (k: int)
    : Lemma (pget (et p q).e0 k == pget (et p q').e0 k /\ pget (et p q).e1 k == pget (et p q').e1 k)
    = et0_get p q k; et0_get p q' k; et1_get p q k; et1_get p q' k;
      conv_ext_right p.e0 q.e0 q'.e0 k;
      conv_ext_right p.e1 q.e1 q'.e1 k;
      conv_ext_right p.e0 q.e1 q'.e1 k;
      conv_ext_right p.e1 q.e0 q'.e0 k;
      conv_ext_right p.e1 q.e1 q'.e1 (k - 1)
  in
  Classical.forall_intro aux

/// Congruent left factors give congruent unreduced products.
let et_cong_left (p p' q: epoly) : Lemma (requires econg p p') (ensures econg (et p q) (et p' q)) =
  cong_mul_right p.e0 p'.e0 q.e0;
  cong_mul_right p.e1 p'.e1 q.e1;
  cong_add2 (pmul p.e0 q.e0) (pmul p'.e0 q.e0) (pmul p.e1 q.e1) (pmul p'.e1 q.e1);
  cong_mul_right p.e0 p'.e0 q.e1;
  cong_mul_right p.e1 p'.e1 q.e0;
  cong_add2 (pmul p.e0 q.e1) (pmul p'.e0 q.e1) (pmul p.e1 q.e0) (pmul p'.e1 q.e0);
  cong_mul_left x_poly (pmul p.e1 q.e1) (pmul p'.e1 q.e1);
  cong_add2 (padd (pmul p.e0 q.e1) (pmul p.e1 q.e0)) (padd (pmul p'.e0 q.e1) (pmul p'.e1 q.e0))
            (pmul x_poly (pmul p.e1 q.e1)) (pmul x_poly (pmul p'.e1 q.e1))

/// Congruent right factors give congruent unreduced products.
let et_cong_right (p q q': epoly) : Lemma (requires econg q q') (ensures econg (et p q) (et p q')) =
  cong_mul_left p.e0 q.e0 q'.e0;
  cong_mul_left p.e1 q.e1 q'.e1;
  cong_add2 (pmul p.e0 q.e0) (pmul p.e0 q'.e0) (pmul p.e1 q.e1) (pmul p.e1 q'.e1);
  cong_mul_left p.e0 q.e1 q'.e1;
  cong_mul_left p.e1 q.e0 q'.e0;
  cong_add2 (pmul p.e0 q.e1) (pmul p.e0 q'.e1) (pmul p.e1 q.e0) (pmul p.e1 q'.e0);
  cong_mul_left x_poly (pmul p.e1 q.e1) (pmul p.e1 q'.e1);
  cong_add2 (padd (pmul p.e0 q.e1) (pmul p.e1 q.e0)) (padd (pmul p.e0 q'.e1) (pmul p.e1 q'.e0))
            (pmul x_poly (pmul p.e1 q.e1)) (pmul x_poly (pmul p.e1 q'.e1))

/// {2 E}
///
/// Each law is first proved for arbitrary elements that satisfy the remainder relations (`*_core`), then for `e_mul`.
/// With `e_mul` in the query, its refinement's quantifiers made distributivity time out; the cores keep it out.

/// Equal coefficients give equal elements.
let e_of_epeq (r s: e) : Lemma (requires epeq (epoly_of r) (epoly_of s)) (ensures r == s) =
  kpoly_inj r.c0 s.c0;
  kpoly_inj r.c1 s.c1

/// `epeq` is symmetric.
let epeq_sym (p q: epoly) : Lemma (requires epeq p q) (ensures epeq q p) =
  let aux (k: int) : Lemma (pget q.e0 k == pget p.e0 k /\ pget q.e1 k == pget p.e1 k) =
    assert (pget p.e0 k == pget q.e0 k);
    assert (pget p.e1 k == pget q.e1 k)
  in
  Classical.forall_intro aux

/// Commutativity for any remainders of `a b` and `b a`.
let e_comm_core (a b r s: e)
  : Lemma (requires ered (et (epoly_of a) (epoly_of b)) (epoly_of r) /\ ered (et (epoly_of b) (epoly_of a)) (epoly_of s))
          (ensures r == s)
  = et_comm (epoly_of b) (epoly_of a);
    ered_peq (et (epoly_of b) (epoly_of a)) (et (epoly_of a) (epoly_of b)) (epoly_of s);
    e_unique (et (epoly_of a) (epoly_of b)) r s

/// `e_mul` is commutative.
let e_mul_comm (a b: e) : Lemma (e_mul a b == e_mul b a) =
  e_mul_ered a b;
  e_mul_ered b a;
  e_comm_core a b (e_mul a b) (e_mul b a)

/// Associativity for any remainders of `(a b) c` and `a (b c)`, built from remainders of the inner products.
let e_assoc_core (a b c ab bc l r: e)
  : Lemma (requires ered (et (epoly_of a) (epoly_of b)) (epoly_of ab) /\
                    ered (et (epoly_of b) (epoly_of c)) (epoly_of bc) /\
                    ered (et (epoly_of ab) (epoly_of c)) (epoly_of l) /\
                    ered (et (epoly_of a) (epoly_of bc)) (epoly_of r))
          (ensures l == r)
  = let pa = epoly_of a in let pb = epoly_of b in let pc = epoly_of c in
    ered_back (et pa pb) (epoly_of ab);
    et_cong_left (epoly_of ab) (et pa pb) pc;
    econg_sym (et (epoly_of ab) pc) (et (et pa pb) pc);
    ered_cong (et (et pa pb) pc) (et (epoly_of ab) pc) (epoly_of l);
    ered_back (et pb pc) (epoly_of bc);
    et_cong_right pa (epoly_of bc) (et pb pc);
    econg_sym (et pa (epoly_of bc)) (et pa (et pb pc));
    ered_cong (et pa (et pb pc)) (et pa (epoly_of bc)) (epoly_of r);
    et_assoc pa pb pc;
    ered_peq (et (et pa pb) pc) (et pa (et pb pc)) (epoly_of l);
    e_unique (et pa (et pb pc)) l r

/// `e_mul` is associative.
let e_mul_assoc (a b c: e) : Lemma (e_mul (e_mul a b) c == e_mul a (e_mul b c)) =
  e_mul_ered a b; e_mul_ered b c;
  e_mul_ered (e_mul a b) c; e_mul_ered a (e_mul b c);
  e_assoc_core a b c (e_mul a b) (e_mul b c) (e_mul (e_mul a b) c) (e_mul a (e_mul b c))

/// Distributivity for any remainders, with `s = b + c` and `u = r1 + r2` by coefficients.
let e_add_core (a b c s r r1 r2 u: e)
  : Lemma (requires epeq (epoly_of s) (eps (epoly_of b) (epoly_of c)) /\
                    ered (et (epoly_of a) (epoly_of s)) (epoly_of r) /\
                    ered (et (epoly_of a) (epoly_of b)) (epoly_of r1) /\
                    ered (et (epoly_of a) (epoly_of c)) (epoly_of r2) /\
                    epeq (eps (epoly_of r1) (epoly_of r2)) (epoly_of u))
          (ensures r == u)
  = let pa = epoly_of a in let pb = epoly_of b in let pc = epoly_of c in
    ered_add (et pa pb) (epoly_of r1) (et pa pc) (epoly_of r2);
    ered_peq_r (eps (et pa pb) (et pa pc)) (eps (epoly_of r1) (epoly_of r2)) (epoly_of u);
    et_add_right pa pb pc;
    epeq_sym (et pa (eps pb pc)) (eps (et pa pb) (et pa pc));
    ered_peq (eps (et pa pb) (et pa pc)) (et pa (eps pb pc)) (epoly_of u);
    epeq_sym (epoly_of s) (eps pb pc);
    et_peq_right pa (eps pb pc) (epoly_of s);
    ered_peq (et pa (eps pb pc)) (et pa (epoly_of s)) (epoly_of u);
    e_unique (et pa (epoly_of s)) r u

/// The coefficients of `e_add`, as an `epeq`.
let e_add_epeq (a b: e) : Lemma (epeq (epoly_of (e_add a b)) (eps (epoly_of a) (epoly_of b))) = ()

/// `e_mul` distributes over `e_add` on the right.
let e_mul_add_right (a b c: e) : Lemma (e_mul a (e_add b c) == e_add (e_mul a b) (e_mul a c)) =
  e_add_epeq b c;
  e_add_epeq (e_mul a b) (e_mul a c);
  epeq_sym (epoly_of (e_add (e_mul a b) (e_mul a c))) (eps (epoly_of (e_mul a b)) (epoly_of (e_mul a c)));
  e_mul_ered a (e_add b c); e_mul_ered a b; e_mul_ered a c;
  e_add_core a b c (e_add b c) (e_mul a (e_add b c)) (e_mul a b) (e_mul a c) (e_add (e_mul a b) (e_mul a c))

/// `e_mul` distributes over `e_add` on the left.
let e_mul_add_left (a b c: e) : Lemma (e_mul (e_add a b) c == e_add (e_mul a c) (e_mul b c)) =
  e_mul_comm (e_add a b) c;
  e_mul_add_right c a b;
  e_mul_comm c a;
  e_mul_comm c b

/// A remainder of `1 a` is `a`.
let e_one_core (a r: e) : Lemma (requires ered (et (epoly_of one) (epoly_of a)) (epoly_of r)) (ensures r == a) =
  let pa = epoly_of a in
  let aux (k: int)
    : Lemma (pget (et (epoly_of one) pa).e0 k == pget pa.e0 k /\ pget (et (epoly_of one) pa).e1 k == pget pa.e1 k)
    = et0_get (epoly_of one) pa k; et1_get (epoly_of one) pa k;
      conv_one_left pa.e0 k; conv_one_left pa.e1 k;
      conv_zero_left pa.e1 k; conv_zero_left pa.e0 k; conv_zero_left pa.e1 (k - 1)
  in
  Classical.forall_intro aux;
  ered_self a;
  ered_peq pa (et (epoly_of one) pa) pa;
  e_unique (et (epoly_of one) pa) r a

/// `one` is the identity of `e_mul`.
let e_mul_one (a: e) : Lemma (e_mul one a == a) =
  e_mul_ered one a;
  e_one_core a (e_mul one a)

/// `one` is the identity of `e_mul` on the right.
let e_mul_one_right (a: e) : Lemma (e_mul a one == a) = e_mul_comm a one; e_mul_one a

/// A remainder of `0 a` is `0`.
let e_zero_core (a r: e) : Lemma (requires ered (et (epoly_of zero) (epoly_of a)) (epoly_of r)) (ensures r == zero) =
  let pa = epoly_of a in
  let pz = epoly_of zero in
  let aux (k: int)
    : Lemma (pget (et pz pa).e0 k == pget pz.e0 k /\ pget (et pz pa).e1 k == pget pz.e1 k)
    = et0_get pz pa k; et1_get pz pa k;
      conv_zero_left pa.e0 k; conv_zero_left pa.e1 k; conv_zero_left pa.e1 (k - 1)
  in
  Classical.forall_intro aux;
  ered_self zero;
  ered_peq pz (et pz pa) pz;
  e_unique (et pz pa) r zero

/// `zero` annihilates.
let e_mul_zero (a: e) : Lemma (e_mul zero a == zero) =
  e_mul_ered zero a;
  e_zero_core a (e_mul zero a)

/// `zero` annihilates on the right.
let e_mul_zero_right (a: e) : Lemma (e_mul a zero == zero) = e_mul_comm a zero; e_mul_zero a

/// `e_square` computes the remainder of `et`.
let e_square_ered (a: e) : Lemma (ered (et (epoly_of a) (epoly_of a)) (epoly_of (e_square a))) = ()

/// Squaring is the product with itself.
let e_square_mul (a: e) : Lemma (e_square a == e_mul a a) =
  e_mul_ered a a;
  e_square_ered a;
  e_unique (et (epoly_of a) (epoly_of a)) (e_square a) (e_mul a a)

/// {2 The opaque aliases}

/// `emul` is commutative.
let emul_comm (a b: e) : Lemma (emul a b == emul b a) =
  emul_spec a b; emul_spec b a; e_mul_comm a b

/// `emul` is associative.
let emul_assoc (a b c: e) : Lemma (emul (emul a b) c == emul a (emul b c)) =
  emul_spec a b; emul_spec b c;
  emul_spec (emul a b) c; emul_spec a (emul b c);
  e_mul_assoc a b c

/// `emul` distributes over `eadd` on the right.
let emul_add_right (a b c: e) : Lemma (emul a (eadd b c) == eadd (emul a b) (emul a c)) =
  eadd_spec b c; emul_spec a (eadd b c);
  emul_spec a b; emul_spec a c;
  eadd_spec (emul a b) (emul a c);
  e_mul_add_right a b c

/// `emul` distributes over `eadd` on the left.
let emul_add_left (a b c: e) : Lemma (emul (eadd a b) c == eadd (emul a c) (emul b c)) =
  eadd_spec a b; emul_spec (eadd a b) c;
  emul_spec a c; emul_spec b c;
  eadd_spec (emul a c) (emul b c);
  e_mul_add_left a b c

/// `one` is the identity of `emul`.
let emul_one (a: e) : Lemma (emul one a == a /\ emul a one == a) =
  emul_spec one a; emul_spec a one; e_mul_one a; e_mul_one_right a

/// `zero` annihilates under `emul`.
let emul_zero (a: e) : Lemma (emul zero a == zero /\ emul a zero == zero) =
  emul_spec zero a; emul_spec a zero; e_mul_zero a; e_mul_zero_right a

/// Squaring is `emul` with itself.
let e_square_emul (a: e) : Lemma (e_square a == emul a a) =
  emul_spec a a; e_square_mul a

/// {2 Powers}
///
/// What an addition-chain inverse needs: powers by repeated multiplication add and multiply their exponents.

/// `a^n` in K.
let rec kpow (a: k) (n: nat) : Tot k (decreases n) = if n = 0 then 1uL else k_mul a (kpow a (n - 1))

/// `a^0 = 1`.
let kpow_zero (a: k) : Lemma (kpow a 0 == 1uL) = ()

/// `a^n = a a^(n-1)`.
let kpow_succ (a: k) (n: pos) : Lemma (kpow a n == k_mul a (kpow a (n - 1))) = ()

/// `a^n` in E, over `emul`: with `e_mul`, its refinement in every step of the inductions swamped the solver.
let rec epow (a: e) (n: nat) : Tot e (decreases n) = if n = 0 then one else emul a (epow a (n - 1))

/// `a^0 = 1`.
let epow_zero (a: e) : Lemma (epow a 0 == one) = ()

/// `a^n = a a^(n-1)`.
let epow_succ (a: e) (n: pos) : Lemma (epow a n == emul a (epow a (n - 1))) = ()

/// `m (j + 1) = m + m j`, apart from the field facts, which slow the solver's arithmetic.
let mul_succ (m j: nat) : Lemma (m * j >= 0 /\ m + m * j == m * (j + 1)) =
  FStar.Math.Lemmas.nat_times_nat_is_nat m j;
  FStar.Math.Lemmas.distributivity_add_right m j 1

#push-options "--fuel 0 --ifuel 1"

/// `a^(m+n) = a^m a^n`.
let rec kpow_add (a: k) (m n: nat)
  : Lemma (ensures kpow a (m + n) == k_mul (kpow a m) (kpow a n)) (decreases m)
  = if m = 0 then begin kpow_zero a; k_mul_one (kpow a n) end
    else begin
      kpow_succ a (m + n);
      kpow_succ a m;
      kpow_add a (m - 1) n;
      k_mul_assoc a (kpow a (m - 1)) (kpow a n)
    end

/// `(a^m)^n = a^(m n)`.
let rec kpow_mul (a: k) (m n: nat)
  : Lemma (ensures kpow (kpow a m) n == kpow a (m * n)) (decreases n)
  = if n = 0 then begin kpow_zero (kpow a m); kpow_zero a end
    else begin
      let j : nat = n - 1 in
      mul_succ m j;
      let mj : nat = m * j in
      kpow_succ (kpow a m) n;
      kpow_mul a m j;
      kpow_add a m mj
    end

/// `a^(m+n) = a^m a^n`.
let rec epow_add (a: e) (m n: nat)
  : Lemma (ensures epow a (m + n) == emul (epow a m) (epow a n)) (decreases m)
  = if m = 0 then begin epow_zero a; emul_one (epow a n) end
    else begin
      epow_succ a (m + n);
      epow_succ a m;
      epow_add a (m - 1) n;
      emul_assoc a (epow a (m - 1)) (epow a n)
    end

/// `(a^m)^n = a^(m n)`.
let rec epow_mul (a: e) (m n: nat)
  : Lemma (ensures epow (epow a m) n == epow a (m * n)) (decreases n)
  = if n = 0 then begin epow_zero (epow a m); epow_zero a end
    else begin
      let j : nat = n - 1 in
      mul_succ m j;
      let mj : nat = m * j in
      epow_succ (epow a m) n;
      epow_mul a m j;
      epow_add a m mj
    end

#pop-options

#pop-options
