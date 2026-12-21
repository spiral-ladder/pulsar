module LeanVm.Spec.Field

/// The fields of leanVM, as in the Lean statement (`formal/Statement/Field.lean`):
///
///   K = GF(2)[x] / (x^64 + x^4 + x^3 + x + 1)
///   E = K[y] / (y^2 + x y + 1)
///
/// An element of K is a polynomial of length at most 64 (`kpoly` of a word). Multiplication in K is the product of
/// polynomials followed by the remainder modulo the field polynomial, and the remainder is characterized rather
/// than computed: `r` is a remainder of `p` when `p - r` is a multiple of the modulus and `r` has fewer than 64
/// coefficients. `rem_unique` shows there is at most one, so the characterization is a function.
///
/// Polynomials are hacl-pulse's `Spec.CarryLess`, read from its checkout, and every proof below about a product goes
/// through `conv_def`, which that module introduces because the solver cannot otherwise match two closures:
/// https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/spec/Spec.CarryLess.fst#L205-L213

open Spec.CarryLess
open LeanVm.Spec.Bits
open LeanVm.Spec.Conv

module Seq = FStar.Seq
module U64 = FStar.UInt64

/// x^64 + x^4 + x^3 + x + 1.
let modulus : poly = Seq.init 65 (fun k -> k = 0 || k = 1 || k = 3 || k = 4 || k = 64)

let modulus_get (k: int)
  : Lemma (pget modulus k == (k = 0 || k = 1 || k = 3 || k = 4 || k = 64)) [SMTPat (pget modulus k)]
  = ()

/// The modulus as a sum of its five monomials.
let modulus_sum : poly = padd (padd (padd (padd (mono 0) (mono 1)) (mono 3)) (mono 4)) (mono 64)

/// Coefficient `k` of `t * modulus` is `t_k + t_(k-1) + t_(k-3) + t_(k-4) + t_(k-64)`.
let conv_modulus (t: poly) (k: int)
  : Lemma (conv t modulus k ==
           ((((pget t k <> pget t (k - 1)) <> pget t (k - 3)) <> pget t (k - 4)) <> pget t (k - 64)))
  = let m01 = padd (mono 0) (mono 1) in
    let m013 = padd m01 (mono 3) in
    let m0134 = padd m013 (mono 4) in
    let same (i: int) : Lemma (pget modulus i == pget modulus_sum i) =
      padd_get (mono 0) (mono 1) i;
      padd_get m01 (mono 3) i;
      padd_get m013 (mono 4) i;
      padd_get m0134 (mono 64) i
    in
    FStar.Classical.forall_intro same;
    conv_ext_right t modulus modulus_sum k;
    conv_add_right t m0134 (mono 64) k;
    conv_add_right t m013 (mono 4) k;
    conv_add_right t m01 (mono 3) k;
    conv_add_right t (mono 0) (mono 1) k;
    conv_mono t 0 k; conv_mono t 1 k; conv_mono t 3 k; conv_mono t 4 k; conv_mono t 64 k

/// `p` and `q` differ by `t` times the modulus.
let cong_by (p q t: poly) : prop = peq (padd p q) (pmul t modulus)

let cong (p q: poly) : prop = exists (t: poly). cong_by p q t

let short (r: poly) : prop = forall (k: int). k >= 64 ==> pget r k == false

/// `r` is the remainder of `p`.
let is_rem (p r: poly) : prop = short r /\ cong p r

/// `r` is the product of `a` and `b` in K.
let is_kmul (a b r: poly) : prop = is_rem (pmul a b) r

/// {2 The coefficient of a multiple of the modulus above its top term}
///
/// If `t`'s highest coefficient is at `d`, then `t * modulus` has a coefficient at `d + 64`: the modulus is monic of
/// degree 64, so only `t_d * x^64` reaches that degree.

let rec top_from (t: poly) (n: nat) : Tot (option nat) (decreases n) =
  if n = 0 then None else if pget t (n - 1) then Some (n - 1) else top_from t (n - 1)

let rec top_from_spec (t: poly) (n: nat)
  : Lemma (ensures (match top_from t n with
                    | None -> forall (i: int). 0 <= i /\ i < n ==> pget t i == false
                    | Some d -> d < n /\ pget t d /\ (forall (i: int). d < i /\ i < n ==> pget t i == false)))
          (decreases n)
  = if n = 0 then () else top_from_spec t (n - 1)

let conv_modulus_top (t: poly) (d: nat)
  : Lemma (requires pget t d /\ (forall (i: int). i > d ==> pget t i == false))
          (ensures conv t modulus (d + 64) == true)
  = let f : int -> bool = fun i -> pget t i && pget modulus (d + 64 - i) in
    let n = Seq.length t in
    assert (d < n);
    conv_def t modulus (d + 64) f;
    xsum_one f 0 n d;
    assert (f d == true)

/// {2 Remainders are unique}

let rem_unique_by (p r1 r2 t1 t2: poly)
  : Lemma (requires short r1 /\ short r2 /\ cong_by p r1 t1 /\ cong_by p r2 t2) (ensures peq r1 r2)
  = let t = padd t1 t2 in
    let n = Seq.length t1 + Seq.length t2 in
    // r1 + r2 = (p + r1) + (p + r2) = (t1 + t2) * modulus
    let aux (k: int) : Lemma (pget (padd r1 r2) k == conv t modulus k) =
      pmul_get t1 modulus k;
      pmul_get t2 modulus k;
      conv_add_left t1 t2 modulus k n
    in
    FStar.Classical.forall_intro aux;
    top_from_spec t (Seq.length t);
    match top_from t (Seq.length t) with
    | None ->
      let zero (k: int) : Lemma (pget r1 k == pget r2 k) =
        aux k;
        let f : int -> bool = fun i -> pget t i && pget modulus (k - i) in
        conv_def t modulus k f;
        xsum_zero f 0 (Seq.length t)
      in
      FStar.Classical.forall_intro zero
    | Some d ->
      conv_modulus_top t d;
      aux (d + 64)

let rem_unique (p r1 r2: poly)
  : Lemma (requires is_rem p r1 /\ is_rem p r2) (ensures peq r1 r2)
  = eliminate exists (t1: poly). cong_by p r1 t1
    with begin
      eliminate exists (t2: poly). cong_by p r2 t2
      with rem_unique_by p r1 r2 t1 t2
    end

/// A remainder depends only on the coefficients.
let rem_peq (p p' r: poly)
  : Lemma (requires is_rem p r /\ peq p p') (ensures is_rem p' r)
  = eliminate exists (t: poly). cong_by p r t
    with begin
      let aux (k: int) : Lemma (pget (padd p' r) k == pget (pmul t modulus) k) =
        padd_get p r k; padd_get p' r k
      in
      FStar.Classical.forall_intro aux;
      assert (cong_by p' r t)
    end

/// {2 Congruence is an equivalence compatible with addition}

let peq_refl (p: poly) : Lemma (peq p p) = ()

let cong_refl (p: poly) : Lemma (cong p p) =
  let t = pzero 0 in
  let aux (k: int) : Lemma (pget (padd p p) k == pget (pmul t modulus) k) =
    pmul_get t modulus k;
    xsum_zero (fun i -> pget t i && pget modulus (k - i)) 0 0
  in
  FStar.Classical.forall_intro aux;
  assert (cong_by p p t)

/// Sums of congruent pairs are congruent: `(p1 + p2) - (q1 + q2) = (t1 + t2) * modulus`.
let cong_add (p1 q1 t1 p2 q2 t2: poly)
  : Lemma (requires cong_by p1 q1 t1 /\ cong_by p2 q2 t2)
          (ensures cong_by (padd p1 p2) (padd q1 q2) (padd t1 t2))
  = let n = Seq.length t1 + Seq.length t2 in
    let aux (k: int)
      : Lemma (pget (padd (padd p1 p2) (padd q1 q2)) k == pget (pmul (padd t1 t2) modulus) k)
      = assert (pget (padd p1 q1) k == pget (pmul t1 modulus) k);
        assert (pget (padd p2 q2) k == pget (pmul t2 modulus) k);
        padd_get p1 q1 k; padd_get p2 q2 k;
        padd_get p1 p2 k; padd_get q1 q2 k;
        padd_get (padd p1 p2) (padd q1 q2) k;
        pmul_get t1 modulus k;
        pmul_get t2 modulus k;
        pmul_get (padd t1 t2) modulus k;
        conv_add_left t1 t2 modulus k n
    in
    FStar.Classical.forall_intro aux

let cong_trans (p q r t1 t2: poly)
  : Lemma (requires cong_by p q t1 /\ cong_by q r t2) (ensures cong_by p r (padd t1 t2))
  = let n = Seq.length t1 + Seq.length t2 in
    let aux (k: int) : Lemma (pget (padd p r) k == pget (pmul (padd t1 t2) modulus) k) =
      assert (pget (padd p q) k == pget (pmul t1 modulus) k);
      assert (pget (padd q r) k == pget (pmul t2 modulus) k);
      padd_get p q k; padd_get q r k; padd_get p r k;
      pmul_get t1 modulus k;
      pmul_get t2 modulus k;
      pmul_get (padd t1 t2) modulus k;
      conv_add_left t1 t2 modulus k n
    in
    FStar.Classical.forall_intro aux

/// Multiplying by `x^s` preserves congruence: `x^s (p - q) = (x^s t) * modulus`.
let cong_shift (p q t: poly) (s: nat)
  : Lemma (requires cong_by p q t) (ensures cong_by (pshift p s) (pshift q s) (pshift t s))
  = let aux (k: int)
      : Lemma (pget (padd (pshift p s) (pshift q s)) k == pget (pmul (pshift t s) modulus) k)
      = pmul_get t modulus (k - s);
        pmul_get (pshift t s) modulus k;
        conv_shift_left t modulus s k
    in
    FStar.Classical.forall_intro aux

/// {2 Elements of E}
///
/// `c0 + c1 y` with `y^2 = x y + 1` (the Lean statement's `eParams`: lower coefficients `[1, g]`, `g = x`).

type epoly = { e0: poly; e1: poly }

let x_poly : poly = Seq.init 2 (fun k -> k = 1)

/// `r` is the product of `a` and `b` in E: componentwise remainders of the schoolbook product folded by
/// `y^2 = x y + 1`, i.e. `c0 = a0 b0 + a1 b1` and `c1 = a0 b1 + a1 b0 + x a1 b1`.
let is_emul (a b r: epoly) : prop =
  is_rem (padd (pmul a.e0 b.e0) (pmul a.e1 b.e1)) r.e0 /\
  is_rem (padd (padd (pmul a.e0 b.e1) (pmul a.e1 b.e0)) (pmul x_poly (pmul a.e1 b.e1))) r.e1

/// The Frobenius map `a -> a^(2^64)`: it fixes K and sends `y` to its conjugate `y + x`, so it is `c0 + x c1` and `c1`.
/// Stated by that formula; that it is the 2^64-th power is the Lean statement's concern, not this spec's.
let is_frob (a r: epoly) : prop =
  is_rem (padd a.e0 (pmul x_poly a.e1)) r.e0 /\ peq r.e1 a.e1

/// {2 Moving remainders}

/// A remainder depends only on the coefficients of the remainder too.
let rem_peq_r (p r r': poly)
  : Lemma (requires is_rem p r /\ peq r r') (ensures is_rem p r')
  = eliminate exists (t: poly). cong_by p r t
    with begin
      let aux (k: int) : Lemma (pget (padd p r') k == pget (pmul t modulus) k) =
        padd_get p r k; padd_get p r' k
      in
      FStar.Classical.forall_intro aux;
      assert (cong_by p r' t)
    end

/// Adding a short polynomial to both sides keeps a remainder.
let rem_add (p r q: poly)
  : Lemma (requires is_rem p r /\ short q) (ensures is_rem (padd q p) (padd q r))
  = eliminate exists (t: poly). cong_by p r t
    with begin
      let aux (k: int) : Lemma (pget (padd (padd q p) (padd q r)) k == pget (pmul t modulus) k) =
        padd_get p r k; padd_get q p k; padd_get q r k; padd_get (padd q p) (padd q r) k
      in
      FStar.Classical.forall_intro aux;
      assert (cong_by (padd q p) (padd q r) t);
      let s (k: int) : Lemma (k >= 64 ==> pget (padd q r) k == false) = padd_get q r k in
      FStar.Classical.forall_intro s
    end
