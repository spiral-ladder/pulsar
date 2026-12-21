module LeanVm.Spec.Conv

/// Facts about the convolution that `Spec.CarryLess` does not state: commutativity, and products with `x` and with
/// the field polynomial, each as one coefficient equation.

open Spec.CarryLess

module Seq = FStar.Seq

/// {2 Commutativity}
///
/// Both sums run over the same terms `a_i b_(k-i)`; the second, reversed and shifted, is the first over the range
/// `[k - n + 1, k + 1)`, and each range drops only zero terms.

let conv_comm_in_range (a b: poly) (k: int) (n: nat)
  : Lemma (requires Seq.length a <= n /\ Seq.length b <= n /\ n > 0 /\ 0 <= k /\ k <= 2 * n - 2)
          (ensures conv a b k == conv b a k)
  = let f : int -> bool = fun i -> pget a i && pget b (k - i) in
    let g : int -> bool = fun j -> pget b j && pget a (k - j) in
    conv_def_n a b k f n;
    conv_def_n b a k g n;
    xsum_rev g 0 n;
    let d = k - n + 1 in
    xsum_ext (fun j -> g (2 * 0 + n - 1 - j)) (fun j -> f (j + d)) 0 n;
    xsum_shift f d n d;
    // now: conv b a k == xsum f d n, conv a b k == xsum f 0 n
    if d <= 0 then begin
      xsum_trim_lo f d (0 - d) n;
      xsum_trim_hi f 0 (k + 1) n
    end else begin
      xsum_trim_lo f 0 d n;
      xsum_trim_hi f d (n - d) n
    end

let conv_comm (a b: poly) (k: int)
  : Lemma (conv a b k == conv b a k)
  = let n = Seq.length a + Seq.length b + 1 in
    if k < 0 then begin conv_zero_lo a b k; conv_zero_lo b a k end
    else if k > 2 * n - 2 then begin conv_zero_hi a b k; conv_zero_hi b a k end
    else conv_comm_in_range a b k n

/// {2 Monomials}

let mono (j: nat) : poly = Seq.init (j + 1) (fun i -> i = j)

let mono_get (j: nat) (i: int) : Lemma (pget (mono j) i == (i = j)) [SMTPat (pget (mono j) i)] = ()

/// Multiplying by `x^j` on the right shifts: coefficient `k` is `a_(k-j)`.
let conv_mono (a: poly) (j: nat) (k: int)
  : Lemma (conv a (mono j) k == pget a (k - j))
  = let n = Seq.length a in
    let f : int -> bool = fun i -> pget a i && pget (mono j) (k - i) in
    conv_def a (mono j) k f;
    if 0 <= k - j && k - j < n then xsum_one f 0 n (k - j)
    else xsum_zero f 0 n

/// Coefficients equal everywhere give equal convolutions on the right.
let conv_ext_right (a b b': poly) (k: int)
  : Lemma (requires peq b b') (ensures conv a b k == conv a b' k)
  = let f : int -> bool = fun i -> pget a i && pget b (k - i) in
    conv_def a b k f;
    conv_def a b' k f

/// {2 Sums of monomials}

/// `conv a (m1 + m2) = conv a m1 + conv a m2` coefficientwise, through `conv_add_right`.
let conv_add_right_get (a b1 b2: poly) (k: int)
  : Lemma (conv a (padd b1 b2) k == (conv a b1 k <> conv a b2 k))
  = conv_add_right a b1 b2 k
