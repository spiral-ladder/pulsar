module LeanVm.Multilinear

/// Multilinear helpers over arrays, proved equal to `LeanVm.Spec.Multilinear`.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Multilinear

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module R = Pulse.Lib.Reference

/// `dot` of the first `n` entries of `l` and `r`.
fn dot_impl (l r: A.array e) (n: SZ.t) (#pl #pr: perm) (#vl #vr: erased (Seq.seq e))
requires A.pts_to l #pl vl ** A.pts_to r #pr vr ** pure (SZ.v n <= Seq.length vl /\ SZ.v n <= Seq.length vr)
returns acc: e
ensures A.pts_to l #pl vl ** A.pts_to r #pr vr **
        pure (SZ.v n <= Seq.length vl /\ SZ.v n <= Seq.length vr /\ acc == dot_n vl vr (SZ.v n))
{
  let mut acc = zero;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi n)
  invariant exists* (vi: SZ.t) (vacc: e).
    R.pts_to i vi ** R.pts_to acc vacc ** A.pts_to l #pl vl ** A.pts_to r #pr vr **
    pure (SZ.v vi <= SZ.v n /\ SZ.v n <= Seq.length vl /\ SZ.v n <= Seq.length vr /\ vacc == dot_n vl vr (SZ.v vi))
  decreases (SZ.v n - SZ.v (!i))
  {
    let vi = !i;
    let x = A.(l.(vi));
    let z = A.(r.(vi));
    let vacc = !acc;
    acc := eadd vacc (emul x z);
    i := SZ.add vi 1sz;
  };
  !acc
}

/// `eq_eval` of the first `n` entries of `l` and `r`.
fn eq_eval_impl (l r: A.array e) (n: SZ.t) (#pl #pr: perm) (#vl #vr: erased (Seq.seq e))
requires A.pts_to l #pl vl ** A.pts_to r #pr vr ** pure (SZ.v n <= Seq.length vl /\ SZ.v n <= Seq.length vr)
returns acc: e
ensures A.pts_to l #pl vl ** A.pts_to r #pr vr **
        pure (SZ.v n <= Seq.length vl /\ SZ.v n <= Seq.length vr /\ acc == eq_eval_n vl vr (SZ.v n))
{
  let mut acc = one;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi n)
  invariant exists* (vi: SZ.t) (vacc: e).
    R.pts_to i vi ** R.pts_to acc vacc ** A.pts_to l #pl vl ** A.pts_to r #pr vr **
    pure (SZ.v vi <= SZ.v n /\ SZ.v n <= Seq.length vl /\ SZ.v n <= Seq.length vr /\
          vacc == eq_eval_n vl vr (SZ.v vi))
  decreases (SZ.v n - SZ.v (!i))
  {
    let vi = !i;
    let x = A.(l.(vi));
    let z = A.(r.(vi));
    let vacc = !acc;
    acc := emul vacc (eadd (eadd one x) z);
    i := SZ.add vi 1sz;
  };
  !acc
}

/// `prodE` of the first `n` entries of `xs`.
fn prod_impl (xs: A.array e) (n: SZ.t) (#p: perm) (#vx: erased (Seq.seq e))
requires A.pts_to xs #p vx ** pure (SZ.v n <= Seq.length vx)
returns acc: e
ensures A.pts_to xs #p vx ** pure (SZ.v n <= Seq.length vx /\ acc == prod_n vx (SZ.v n))
{
  let mut acc = one;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi n)
  invariant exists* (vi: SZ.t) (vacc: e).
    R.pts_to i vi ** R.pts_to acc vacc ** A.pts_to xs #p vx **
    pure (SZ.v vi <= SZ.v n /\ SZ.v n <= Seq.length vx /\ vacc == prod_n vx (SZ.v vi))
  decreases (SZ.v n - SZ.v (!i))
  {
    let vi = !i;
    let x = A.(xs.(vi));
    let vacc = !acc;
    acc := emul vacc x;
    i := SZ.add vi 1sz;
  };
  !acc
}

/// One step of `index_mle_from` on a suffix of the point.
let index_mle_step (g: e) (point: Seq.seq e) (i: nat { i < Seq.length point }) (acc: e)
  : Lemma (index_mle_from g (Seq.slice point i (Seq.length point)) acc ==
           index_mle_from (emul g g) (Seq.slice point (i + 1) (Seq.length point))
                          (emul acc (eadd one (emul (Seq.index point i) (eadd one g)))))
  = let sl = Seq.slice point i (Seq.length point) in
    assert (Seq.equal (Seq.tail sl) (Seq.slice point (i + 1) (Seq.length point)));
    assert (Seq.head sl == Seq.index point i)

/// `indexMleFrom g point one` over the whole array: the multilinear extension of `[1, g, g^2, ...]` at the point.
fn index_mle_impl (point: A.array e) (n: SZ.t) (g0: e) (#p: perm) (#vp: erased (Seq.seq e))
requires A.pts_to point #p vp ** pure (SZ.v n == Seq.length vp)
returns acc: e
ensures A.pts_to point #p vp ** pure (acc == index_mle_from g0 vp one)
{
  let mut acc = one;
  let mut g = g0;
  let mut i = 0sz;
  assert (pure (Seq.equal (Seq.slice vp 0 (SZ.v n)) vp));
  while (let vi = !i; SZ.lt vi n)
  invariant exists* (vi: SZ.t) (vacc vg: e).
    R.pts_to i vi ** R.pts_to acc vacc ** R.pts_to g vg ** A.pts_to point #p vp **
    pure (SZ.v vi <= SZ.v n /\ SZ.v n == Seq.length vp /\
          index_mle_from g0 vp one == index_mle_from vg (Seq.slice vp (SZ.v vi) (SZ.v n)) vacc)
  decreases (SZ.v n - SZ.v (!i))
  {
    let vi = !i;
    let r = A.(point.(vi));
    let vacc = !acc;
    let vg = !g;
    index_mle_step vg vp (SZ.v vi) vacc;
    acc := emul vacc (eadd one (emul r (eadd one vg)));
    g := emul vg vg;
    i := SZ.add vi 1sz;
  };
  with vi. assert (R.pts_to i vi);
  assert (pure (Seq.length (Seq.slice vp (SZ.v vi) (SZ.v n)) == 0));
  !acc
}

/// The table after the inner loop: entry `t` and entry `h + t` of `kernel_step prev r`.
let kernel_step_done (prev vout: Seq.seq e) (r: e) (h: nat)
  : Lemma (requires Seq.length prev == h /\ 2 * h <= Seq.length vout /\
                    (forall (t: nat). t < h ==> Seq.index vout t == emul (Seq.index prev t) (eadd one r) /\
                                               Seq.index vout (h + t) == emul (Seq.index prev t) r))
          (ensures Seq.slice vout 0 (2 * h) == kernel_step prev r)
  = assert (forall (t: nat). t < h ==> Seq.index (Seq.slice vout 0 (2 * h)) (h + t) == Seq.index vout (h + t));
    assert (Seq.equal (Seq.slice vout 0 (2 * h)) (kernel_step prev r))

#push-options "--z3rlimit 100"
/// One coordinate of `eq_kernel`: `out[0, h)` becomes `out (1 + r)` followed by `out r` in `out[0, 2h)`.
fn kernel_step_impl (out: A.array e) (h: SZ.t) (r: e) (#vout: erased (Seq.seq e))
requires A.pts_to out vout ** pure (2 * SZ.v h <= Seq.length vout)
ensures exists* vout'. A.pts_to out vout' **
  pure (Seq.length vout' == Seq.length vout /\ 2 * SZ.v h <= Seq.length vout /\
        Seq.slice vout' 0 (2 * SZ.v h) == kernel_step (Seq.slice vout 0 (SZ.v h)) r)
{
  A.pts_to_len out;
  let prev : erased (Seq.seq e) = hide (Seq.slice vout 0 (SZ.v h));
  let r1 = eadd one r;
  let mut t = 0sz;
  while (let vt = !t; SZ.lt vt h)
  invariant exists* (vt: SZ.t) (vo: Seq.seq e).
    R.pts_to t vt ** A.pts_to out vo **
    pure (SZ.v vt <= SZ.v h /\ Seq.length vo == Seq.length vout /\
          (forall (u: nat). u < SZ.v h ==>
            (u < SZ.v vt ==> Seq.index vo u == emul (Seq.index prev u) (eadd one r) /\
                             Seq.index vo (SZ.v h + u) == emul (Seq.index prev u) r) /\
            (u >= SZ.v vt ==> Seq.index vo u == Seq.index prev u)))
  decreases (SZ.v h - SZ.v (!t))
  {
    let vt = !t;
    let v = A.(out.(vt));
    A.(out.(SZ.add h vt) <- emul v r);
    A.(out.(vt) <- emul v r1);
    t := SZ.add vt 1sz;
  };
  with vo. assert (A.pts_to out vo);
  with vt. assert (R.pts_to t vt);
  assert (pure (SZ.v vt == SZ.v h));
  kernel_step_done (Seq.slice vout 0 (SZ.v h)) vo r (SZ.v h);
  assert (pure (Seq.slice vo 0 (2 * SZ.v h) == kernel_step (Seq.slice vout 0 (SZ.v h)) r));
}
#pop-options

#push-options "--z3rlimit 100"
/// `eqKernel point` into `out`, of `2^n` entries.
fn eq_kernel_impl (point: A.array e) (n: SZ.t) (out: A.array e) (#p: perm) (#vp: erased (Seq.seq e))
                  (#vout: erased (Seq.seq e))
requires A.pts_to point #p vp ** A.pts_to out vout **
         pure (SZ.v n == Seq.length vp /\ Seq.length vout == pow2 (SZ.v n))
ensures exists* vout'. A.pts_to point #p vp ** A.pts_to out vout' ** pure (vout' == eq_kernel vp)
{
  A.pts_to_len out;
  A.(out.(0sz) <- one);
  let mut h = 1sz;
  let mut k = 0sz;
  with vo0. assert (A.pts_to out vo0);
  assert (pure (Seq.equal (Seq.slice vo0 0 1) (eq_kernel_n vp 0)));
  FStar.Math.Lemmas.pow2_le_compat (SZ.v n) 0;
  while (let vk = !k; SZ.lt vk n)
  invariant exists* (vk vh: SZ.t) (vo: Seq.seq e).
    R.pts_to k vk ** R.pts_to h vh ** A.pts_to point #p vp ** A.pts_to out vo **
    pure (SZ.v vk <= SZ.v n /\ SZ.v n == Seq.length vp /\ Seq.length vo == pow2 (SZ.v n) /\
          SZ.v vh == pow2 (SZ.v vk) /\ SZ.v vh <= Seq.length vo /\ Seq.slice vo 0 (SZ.v vh) == eq_kernel_n vp (SZ.v vk))
  decreases (SZ.v n - SZ.v (!k))
  {
    let vk = !k;
    let vh = !h;
    let r = A.(point.(vk));
    FStar.Math.Lemmas.pow2_le_compat (SZ.v n) (SZ.v vk + 1);
    FStar.Math.Lemmas.pow2_double_mult (SZ.v vk);
    kernel_step_impl out vh r;
    h := SZ.add vh vh;
    k := SZ.add vk 1sz;
  };
  with vo. assert (A.pts_to out vo);
  with vk. assert (R.pts_to k vk);
  assert (pure (Seq.equal (Seq.slice vo 0 (pow2 (SZ.v n))) vo));
}
#pop-options

/// A pair of `fold_pairs`: entries `2i` and `2i + 1` folded at `r`.
let pair_at (r: e) (xs: Seq.seq e) (i: nat { 2 * i + 1 < Seq.length xs }) : e =
  eadd (emul (Seq.index xs (2 * i)) (eadd one r)) (emul (Seq.index xs (2 * i + 1)) r)

/// `fold_pairs` has half the entries, each a folded pair.
let rec fold_pairs_index (r: e) (xs: Seq.seq e)
  : Lemma (ensures Seq.length (fold_pairs r xs) == Seq.length xs / 2 /\
                   (forall (i: nat). i < Seq.length xs / 2 ==> Seq.index (fold_pairs r xs) i == pair_at r xs i))
          (decreases Seq.length xs)
  = if Seq.length xs < 2 then ()
    else begin
      let rest = Seq.slice xs 2 (Seq.length xs) in
      fold_pairs_index r rest;
      let f = fold_pairs r xs in
      assert (f == Seq.cons (pair_at r xs 0) (fold_pairs r rest));
      let aux (i: nat { i < Seq.length xs / 2 }) : Lemma (Seq.index f i == pair_at r xs i) =
        if i = 0 then () else begin
          assert (Seq.index f i == Seq.index (fold_pairs r rest) (i - 1));
          assert (Seq.index rest (2 * (i - 1)) == Seq.index xs (2 * i));
          assert (Seq.index rest (2 * (i - 1) + 1) == Seq.index xs (2 * i + 1))
        end
      in
      FStar.Classical.forall_intro aux
    end

/// The table after one in-place fold.
let fold_done (prev vo: Seq.seq e) (r: e) (h: nat)
  : Lemma (requires Seq.length prev == 2 * h /\ h <= Seq.length vo /\
                    (forall (u: nat). u < h ==> Seq.index vo u == pair_at r prev u))
          (ensures Seq.slice vo 0 h == fold_pairs r prev)
  = fold_pairs_index r prev;
    assert (Seq.equal (Seq.slice vo 0 h) (fold_pairs r prev))

#push-options "--z3rlimit 100"
/// One coordinate of `multilinear_eval`: `cur[0, 2h)` folds into `cur[0, h)`.
fn fold_impl (cur: A.array e) (h: SZ.t) (r: e) (#vcur: erased (Seq.seq e))
requires A.pts_to cur vcur ** pure (2 * SZ.v h <= Seq.length vcur)
ensures exists* vcur'. A.pts_to cur vcur' **
  pure (Seq.length vcur' == Seq.length vcur /\ 2 * SZ.v h <= Seq.length vcur /\
        Seq.slice vcur' 0 (SZ.v h) == fold_pairs r (Seq.slice vcur 0 (2 * SZ.v h)))
{
  A.pts_to_len cur;
  let prev : erased (Seq.seq e) = hide (Seq.slice vcur 0 (2 * SZ.v h));
  let r1 = eadd one r;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi h)
  invariant exists* (vi: SZ.t) (vo: Seq.seq e).
    R.pts_to i vi ** A.pts_to cur vo **
    pure (SZ.v vi <= SZ.v h /\ Seq.length vo == Seq.length vcur /\
          (forall (u: nat). u < SZ.v vi ==> Seq.index vo u == pair_at r prev u) /\
          (forall (u: nat). 2 * SZ.v vi <= u /\ u < 2 * SZ.v h ==> Seq.index vo u == Seq.index prev u))
  decreases (SZ.v h - SZ.v (!i))
  {
    let vi = !i;
    let j = SZ.add vi vi;
    let a = A.(cur.(j));
    let b = A.(cur.(SZ.add j 1sz));
    A.(cur.(vi) <- eadd (emul a r1) (emul b r));
    i := SZ.add vi 1sz;
  };
  with vo. assert (A.pts_to cur vo);
  with vi. assert (R.pts_to i vi);
  assert (pure (SZ.v vi == SZ.v h));
  fold_done (Seq.slice vcur 0 (2 * SZ.v h)) vo r (SZ.v h);
  assert (pure (Seq.slice vo 0 (SZ.v h) == fold_pairs r (Seq.slice vcur 0 (2 * SZ.v h))));
}
#pop-options

#push-options "--z3rlimit 100"
/// `multilinearEval` of the table in `cur`, of `len = 2^n` entries, at the point; `cur` is overwritten.
fn multilinear_eval_impl (cur: A.array e) (len: SZ.t) (point: A.array e) (n: SZ.t) (#p: perm) (#vp: erased (Seq.seq e))
                         (#vcur: erased (Seq.seq e))
requires A.pts_to point #p vp ** A.pts_to cur vcur **
         pure (SZ.v n == Seq.length vp /\ Seq.length vcur == pow2 (SZ.v n) /\ SZ.v len == Seq.length vcur)
returns res: e
ensures exists* vcur'. A.pts_to point #p vp ** A.pts_to cur vcur' ** pure (res == multilinear_eval vcur vp)
{
  A.pts_to_len cur;
  let mut h = len;
  let mut k = 0sz;
  assert (pure (Seq.equal (Seq.slice vcur 0 (Seq.length vcur)) (fold_n vcur vp 0)));
  while (let vk = !k; SZ.lt vk n)
  invariant exists* (vk vh: SZ.t) (vo: Seq.seq e).
    R.pts_to k vk ** R.pts_to h vh ** A.pts_to point #p vp ** A.pts_to cur vo **
    pure (SZ.v vk <= SZ.v n /\ SZ.v n == Seq.length vp /\ Seq.length vo == Seq.length vcur /\
          SZ.v vh == pow2 (SZ.v n - SZ.v vk) /\ SZ.v vh <= Seq.length vo /\
          Seq.slice vo 0 (SZ.v vh) == fold_n vcur vp (SZ.v vk))
  decreases (SZ.v n - SZ.v (!k))
  {
    let vk = !k;
    let vh = !h;
    let r = A.(point.(vk));
    FStar.Math.Lemmas.pow2_double_mult (SZ.v n - SZ.v vk - 1);
    let half = SZ.div vh 2sz;
    with vo. assert (A.pts_to cur vo);
    assert (pure (Seq.equal (Seq.slice vo 0 (2 * SZ.v half)) (Seq.slice vo 0 (SZ.v vh))));
    fold_impl cur half r;
    h := half;
    k := SZ.add vk 1sz;
  };
  with vo. assert (A.pts_to cur vo);
  with vk. assert (R.pts_to k vk);
  assert (pure (Seq.index (Seq.slice vo 0 1) 0 == Seq.index vo 0));
  A.(cur.(0sz))
}
#pop-options

/// {2 Bits of a word}

module U64 = FStar.UInt64
module U32 = FStar.UInt32

/// `nbit n k` is bit `k` of `n`, `(n / 2^k) % 2`.
let rec nbit_div (n k: nat) : Lemma (ensures nbit n k == (n / pow2 k) % 2) (decreases k)
  = if k = 0 then ()
    else begin
      nbit_div (n / 2) (k - 1);
      FStar.Math.Lemmas.division_multiplication_lemma n 2 (pow2 (k - 1))
    end

/// `eOfNat ((n >>> k) % 2)` for a word: `one` when bit `k` is set.
let bit_e (n: U64.t) (k: U32.t { U32.v k < 64 }) : r: e { r == e_of_bit (nbit (U64.v n) (U32.v k)) } =
  nbit_div (U64.v n) (U32.v k);
  let b = U64.rem (U64.shift_right n k) 2uL in
  if U64.eq b 1uL then one else zero

/// `selectorPoint selector len` into `out[0, len)`, `len < 64`.
fn selector_point_impl (selector: U64.t) (len: SZ.t) (out: A.array e) (#vout: erased (Seq.seq e))
requires A.pts_to out vout ** pure (SZ.v len < 64 /\ Seq.length vout == SZ.v len)
ensures exists* vout'. A.pts_to out vout' ** pure (vout' == selector_point (U64.v selector) (SZ.v len))
{
  A.pts_to_len out;
  let mut k = 0sz;
  while (let vk = !k; SZ.lt vk len)
  invariant exists* (vk: SZ.t) (vo: Seq.seq e).
    R.pts_to k vk ** A.pts_to out vo **
    pure (SZ.v vk <= SZ.v len /\ SZ.v len < 64 /\ Seq.length vo == SZ.v len /\
          (forall (u: nat). u < SZ.v vk ==> Seq.index vo u == e_of_bit (nbit (U64.v selector) u)))
  decreases (SZ.v len - SZ.v (!k))
  {
    let vk = !k;
    let b = bit_e selector (FStar.SizeT.sizet_to_uint32 vk);
    A.(out.(vk) <- b);
    k := SZ.add vk 1sz;
  };
  with vo. assert (A.pts_to out vo);
  assert (pure (Seq.equal vo (selector_point (U64.v selector) (SZ.v len))));
}

/// `paddingWeight point n` for a point of `len < 64` coordinates.
fn padding_weight_impl (point: A.array e) (len: SZ.t) (n: U64.t) (#p: perm) (#vp: erased (Seq.seq e))
requires A.pts_to point #p vp ** pure (SZ.v len < 64 /\ Seq.length vp == SZ.v len)
returns res: e
ensures A.pts_to point #p vp ** pure (res == padding_weight vp (U64.v n))
{
  let mut pad = one;
  let mut k = 0sz;
  while (let vk = !k; SZ.lt vk len)
  invariant exists* (vk: SZ.t) (vpad: e).
    R.pts_to k vk ** R.pts_to pad vpad ** A.pts_to point #p vp **
    pure (SZ.v vk <= SZ.v len /\ SZ.v len < 64 /\ Seq.length vp == SZ.v len /\
          vpad == pad_n vp (U64.v n) (SZ.v vk))
  decreases (SZ.v len - SZ.v (!k))
  {
    let vk = !k;
    let r = A.(point.(vk));
    let b = bit_e n (FStar.SizeT.sizet_to_uint32 vk);
    let b1 = eadd one b;
    let vpad = !pad;
    pad := eadd (emul b1 r) (emul (eadd b1 r) vpad);
    k := SZ.add vk 1sz;
  };
  let top = bit_e n (FStar.SizeT.sizet_to_uint32 len);
  let vpad = !pad;
  emul (eadd one top) vpad
}

/// {2 Powers}

let powers_snoc (s: Seq.seq e) (x: e) (rest: Seq.seq e)
  : Lemma (Seq.append s (Seq.cons x rest) == Seq.append (Seq.snoc s x) rest)
  = assert (Seq.equal (Seq.append s (Seq.cons x rest)) (Seq.append (Seq.snoc s x) rest))

/// `powers base count` into `out[0, count)`.
fn powers_impl (base: e) (count: SZ.t) (out: A.array e) (#vout: erased (Seq.seq e))
requires A.pts_to out vout ** pure (Seq.length vout == SZ.v count)
ensures exists* vout'. A.pts_to out vout' ** pure (vout' == powers base (SZ.v count))
{
  A.pts_to_len out;
  let mut acc = one;
  let mut k = 0sz;
  assert (pure (Seq.equal (Seq.append (Seq.slice vout 0 0) (powers_from one base (SZ.v count)))
                          (powers_from one base (SZ.v count))));
  while (let vk = !k; SZ.lt vk count)
  invariant exists* (vk: SZ.t) (vacc: e) (vo: Seq.seq e).
    R.pts_to k vk ** R.pts_to acc vacc ** A.pts_to out vo **
    pure (SZ.v vk <= SZ.v count /\ Seq.length vo == SZ.v count /\
          powers base (SZ.v count) == Seq.append (Seq.slice vo 0 (SZ.v vk)) (powers_from vacc base (SZ.v count - SZ.v vk)))
  decreases (SZ.v count - SZ.v (!k))
  {
    let vk = !k;
    let vacc = !acc;
    with vo. assert (A.pts_to out vo);
    powers_snoc (Seq.slice vo 0 (SZ.v vk)) vacc (powers_from (emul vacc base) base (SZ.v count - SZ.v vk - 1));
    A.(out.(vk) <- vacc);
    with vo2. assert (A.pts_to out vo2);
    assert (pure (Seq.equal (Seq.slice vo2 0 (SZ.v vk + 1)) (Seq.snoc (Seq.slice vo 0 (SZ.v vk)) vacc)));
    acc := emul vacc base;
    k := SZ.add vk 1sz;
  };
  with vo. assert (A.pts_to out vo);
  assert (pure (Seq.equal (Seq.slice vo 0 (SZ.v count)) vo));
  assert (pure (Seq.equal (Seq.append vo Seq.empty) vo));
}

/// {2 Logarithms}

let rec bit_length_bound (n: nat) (k: nat)
  : Lemma (requires n < pow2 k) (ensures bit_length n <= k) (decreases k)
  = if k = 0 then () else bit_length_bound (n / 2) (k - 1)

/// `bitLength` of a word.
fn bit_length_impl (v: U64.t)
requires emp
returns r: U32.t
ensures pure (U32.v r == bit_length (U64.v v))
{
  bit_length_bound (U64.v v) 64;
  let mut x = v;
  let mut l = 0ul;
  while (let vx = !x; not (U64.eq vx 0uL))
  invariant exists* (vx: U64.t) (vl: U32.t).
    R.pts_to x vx ** R.pts_to l vl **
    pure (bit_length (U64.v v) == U32.v vl + bit_length (U64.v vx) /\ bit_length (U64.v v) <= 64)
  decreases (U64.v (!x))
  {
    let vx = !x;
    let vl = !l;
    x := U64.shift_right vx 1ul;
    l := U32.add vl 1ul;
  };
  !l
}

/// `log2Ceil` of a word.
fn log2_ceil_impl (v: U64.t)
requires emp
returns r: U32.t
ensures pure (U32.v r == log2_ceil (U64.v v))
{
  let w = (if U64.eq v 0uL then 0uL else U64.sub v 1uL);
  bit_length_impl w
}

/// The result of `log2Strict`: `ok` false for `None`.
type log2_result = { ok: bool; log: U32.t }

/// `log2Strict` of a word.
fn log2_strict_impl (v: U64.t)
requires emp
returns r: log2_result
ensures pure (match log2_strict (U64.v v) with
              | None -> r.ok == false
              | Some k -> r.ok == true /\ U32.v r.log == k)
{
  let mut x = v;
  while (let vx = !x; U64.gt vx 1uL && U64.eq (U64.rem vx 2uL) 0uL)
  invariant exists* (vx: U64.t). R.pts_to x vx ** pure (is_pow2 (U64.v v) == is_pow2 (U64.v vx) /\ U64.v vx <= U64.v v)
  decreases (U64.v (!x))
  {
    let vx = !x;
    x := U64.div vx 2uL;
  };
  let vx = !x;
  if (U64.gt v 0uL && U64.eq vx 1uL) {
    let l = bit_length_impl v;
    Mklog2_result true (U32.sub l 1ul)
  } else {
    Mklog2_result false 0ul
  }
}
