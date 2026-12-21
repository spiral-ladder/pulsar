module LeanVm.Bytecode

/// The program's Fiat-Shamir IV, encoding check and value, proved against `LeanVm.Spec.Bytecode`.
///
/// The preimage is built in a caller's scratch buffer: the tag, then the words through `LeanVm.Merkle.store_words`
/// on the window after the tag, lent with hacl-pulse's `Hacl.Impl.Sub`:
/// https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/lib/Hacl.Impl.Sub.fst#L76-L140

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Spec.Merkle
open LeanVm.Spec.Bytecode

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U8 = FStar.UInt8
module U64 = FStar.UInt64
module Sub = Hacl.Impl.Sub
module U32 = FStar.UInt32
module R = Pulse.Lib.Reference
module Cast = FStar.Int.Cast
module K = LeanVm.Keccak
module D = Hacl.Secret.Declassify

#set-options "--smtencoding.nl_arith_repr wrapped --smtencoding.l_arith_repr native --smtencoding.elim_box true"

/// {2 The IV}

/// The buffer after the words are stored holds the preimage in its first `9 + 8 n` bytes.
let preimage_of (vt w v': Seq.seq U8.t) (vbc: Seq.seq U64.t) (n: nat)
  : Lemma (requires Seq.length vbc == n /\ Seq.length w == Seq.length vt /\ 9 + 8 * n <= Seq.length vt /\
                    Seq.length v' == 8 * n /\
                    Seq.slice vt 0 9 == version_tag /\
                    Seq.slice v' 0 (8 * n) == words_bytes (Seq.slice vbc 0 n) /\
                    (forall (k: nat). k < Seq.length w ==>
                       Seq.index w k == (if 9 <= k && k < 9 + 8 * n then Seq.index v' (k - 9) else Seq.index vt k)))
          (ensures Seq.slice w 0 (9 + 8 * n) == iv_preimage vbc)
  = assert (Seq.equal (Seq.slice vbc 0 n) vbc);
    assert (Seq.equal (Seq.slice v' 0 (8 * n)) v');
    let aux (k: nat { k < 9 + 8 * n })
      : Lemma (Seq.index (Seq.slice w 0 (9 + 8 * n)) k == Seq.index (iv_preimage vbc) k) =
      if k < 9 then assert (Seq.index (Seq.slice vt 0 9) k == Seq.index vt k)
      else assert (Seq.index (Seq.append version_tag (words_bytes vbc)) k == Seq.index v' (k - 9))
    in
    FStar.Classical.forall_intro aux;
    assert (Seq.equal (Seq.slice w 0 (9 + 8 * n)) (iv_preimage vbc))

#push-options "--z3rlimit 80"
/// `out` gets the IV of the `n` words of `bytecode`; `buf` is scratch of at least `9 + 8 n` bytes.
fn fiat_shamir_iv_impl (out: A.array U8.t) (buf: A.array U8.t) (bytecode: A.array U64.t) (n: SZ.t)
                       (#vout: erased (Seq.seq U8.t)) (#vbuf: erased (Seq.seq U8.t))
                       (#pb: perm) (#vbc: erased (Seq.seq U64.t))
requires A.pts_to out vout ** A.pts_to buf vbuf ** A.pts_to bytecode #pb vbc **
         pure (Seq.length vout == 32 /\ SZ.v n == Seq.length vbc /\ SZ.fits (9 + 8 * SZ.v n) /\
               9 + 8 * SZ.v n <= Seq.length vbuf)
ensures exists* vout' vbuf'. A.pts_to out vout' ** A.pts_to buf vbuf' ** A.pts_to bytecode #pb vbc **
  pure (Seq.length vout' == 32 /\ Seq.length vbuf' == Seq.length vbuf /\ vout' == fiat_shamir_iv vbc)
{
  A.pts_to_len buf;
  A.(buf.(0sz) <- 0x6cuy);
  A.(buf.(1sz) <- 0x65uy);
  A.(buf.(2sz) <- 0x61uy);
  A.(buf.(3sz) <- 0x6euy);
  A.(buf.(4sz) <- 0x76uy);
  A.(buf.(5sz) <- 0x6duy);
  A.(buf.(6sz) <- 0x2duy);
  A.(buf.(7sz) <- 0x76uy);
  A.(buf.(8sz) <- 0x31uy);
  with vt. assert (A.pts_to buf vt);
  assert (pure (Seq.equal (Seq.slice vt 0 9) version_tag));
  let len = SZ.add 9sz (SZ.mul 8sz n);
  let b = Sub.sub buf 9sz len;
  LeanVm.Merkle.store_words b bytecode 0sz n;
  with v'. assert (A.pts_to b v');
  Sub.unsub buf 9 (SZ.v len) b;
  with w. assert (A.pts_to buf w);
  preimage_of vt w v' vbc (SZ.v n);
  LeanVm.Merkle.hash_prefix out buf len;
  ()
}
#pop-options

/// {2 Well-formedness}

let sl16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15: U64.t) : slots =
  fun s -> match s with
  | 0 -> a0 | 1 -> a1 | 2 -> a2 | 3 -> a3 | 4 -> a4 | 5 -> a5 | 6 -> a6 | 7 -> a7
  | 8 -> a8 | 9 -> a9 | 10 -> a10 | 11 -> a11 | 12 -> a12 | 13 -> a13 | 14 -> a14 | _ -> a15

inline_for_extraction
let check16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15: U64.t)
  : b: bool { b == instruction_ok (sl16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) }
  = let z9 = a9 = 0UL && a10 = 0UL && a11 = 0UL && a12 = 0UL && a13 = 0UL && a14 = 0UL && a15 = 0UL in
    a0 = 0UL && a1 = 0UL && a2 = 0UL &&
    (if a3 = 8UL then ((a7 = 0UL && a8 = 0UL) || (a7 = 1UL && a8 = 0UL) || (a7 = 0UL && a8 = 1UL)) && z9
     else if a3 = 32UL then
       U64.lte a12 1UL && U64.lte a13 1UL &&
       ((a14 = 0UL && a15 = 0UL) || (a14 = 1UL && a15 = 0UL) || (a14 = 1UL && a15 = 1UL))
     else if a3 = 1UL || a3 = 2UL || a3 = 4UL || a3 = 16UL then a7 = 0UL && a8 = 0UL && z9
     else false)

let same_slots (s1 s2: slots)
  : Lemma (requires forall (s: nat { s < 16 }). s1 s == s2 s) (ensures instruction_ok s1 == instruction_ok s2)
  = ()

let slot_index (n pc s: nat) : Lemma (requires pc < n /\ s < 16) (ensures s * n + pc < 16 * n) =
  FStar.Math.Lemmas.lemma_mult_le_right n s 15

#push-options "--z3rlimit 100"
fn read_slot (bytecode: A.array U64.t) (n pc: SZ.t) (s: SZ.t) (#pb: perm) (#vbc: erased (Seq.seq U64.t))
requires A.pts_to bytecode #pb vbc ** pure (SZ.v pc < SZ.v n /\ SZ.v s < 16 /\ 16 * SZ.v n == Seq.length vbc)
returns w: U64.t
ensures A.pts_to bytecode #pb vbc **
  pure (SZ.v pc < SZ.v n /\ SZ.v s < 16 /\ 16 * SZ.v n == Seq.length vbc /\
        w == slots_at vbc (SZ.v n) (SZ.v pc) (SZ.v s))
{
  A.pts_to_len bytecode;
  slot_index (SZ.v n) (SZ.v pc) (SZ.v s);
  SZ.fits_lte (SZ.v s * SZ.v n + SZ.v pc) (Seq.length vbc);
  SZ.fits_lte (SZ.v s * SZ.v n) (Seq.length vbc);
  A.(bytecode.(SZ.add (SZ.mul s n) pc))
}

/// Whether instruction `pc` is well formed.
fn instruction_ok_impl (bytecode: A.array U64.t) (n pc: SZ.t) (#pb: perm) (#vbc: erased (Seq.seq U64.t))
requires A.pts_to bytecode #pb vbc ** pure (SZ.v pc < SZ.v n /\ 16 * SZ.v n == Seq.length vbc)
returns b: bool
ensures A.pts_to bytecode #pb vbc **
  pure (SZ.v pc < SZ.v n /\ 16 * SZ.v n == Seq.length vbc /\ b == instruction_ok (slots_at vbc (SZ.v n) (SZ.v pc)))
{
  let a0 = read_slot bytecode n pc 0sz; let a1 = read_slot bytecode n pc 1sz;
  let a2 = read_slot bytecode n pc 2sz; let a3 = read_slot bytecode n pc 3sz;
  let a4 = read_slot bytecode n pc 4sz; let a5 = read_slot bytecode n pc 5sz;
  let a6 = read_slot bytecode n pc 6sz; let a7 = read_slot bytecode n pc 7sz;
  let a8 = read_slot bytecode n pc 8sz; let a9 = read_slot bytecode n pc 9sz;
  let a10 = read_slot bytecode n pc 10sz; let a11 = read_slot bytecode n pc 11sz;
  let a12 = read_slot bytecode n pc 12sz; let a13 = read_slot bytecode n pc 13sz;
  let a14 = read_slot bytecode n pc 14sz; let a15 = read_slot bytecode n pc 15sz;
  same_slots (sl16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) (slots_at vbc (SZ.v n) (SZ.v pc));
  check16 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
}
#pop-options

/// Whether every instruction is well formed.
fn instructions_ok_impl (bytecode: A.array U64.t) (n: SZ.t) (#pb: perm) (#vbc: erased (Seq.seq U64.t))
requires A.pts_to bytecode #pb vbc ** pure (16 * SZ.v n == Seq.length vbc)
returns b: bool
ensures A.pts_to bytecode #pb vbc ** pure (16 * SZ.v n == Seq.length vbc /\ b == instructions_ok vbc (SZ.v n) (SZ.v n))
{
  let mut pc = 0sz;
  let mut ok = true;
  while (let vpc = !pc; SZ.lt vpc n)
  invariant exists* (vpc: SZ.t) (vok: bool).
    R.pts_to pc vpc ** R.pts_to ok vok ** A.pts_to bytecode #pb vbc **
    pure (SZ.v vpc <= SZ.v n /\ vok == instructions_ok vbc (SZ.v n) (SZ.v vpc))
  decreases (SZ.v n - SZ.v (!pc))
  {
    let vpc = !pc;
    let vok = !ok;
    let b = instruction_ok_impl bytecode n vpc;
    ok := (vok && b);
    pc := SZ.add vpc 1sz;
  };
  !ok
}

let halve (n m: nat) (k: nat)
  : Lemma (requires n == m * pow2 k /\ m % 2 = 0 /\ m > 1)
          (ensures n == (m / 2) * pow2 (k + 1) /\ m / 2 >= 1 /\ is_pow2 m == is_pow2 (m / 2))
  = FStar.Math.Lemmas.pow2_double_mult k;
    FStar.Math.Lemmas.paren_mul_right (m / 2) 2 (pow2 k)

let rec pow2_ge (k: nat) : Lemma (k < pow2 k) =
  if k = 0 then () else (pow2_ge (k - 1); FStar.Math.Lemmas.pow2_double_mult (k - 1))

let bound (n m k: nat)
  : Lemma (requires n == m * pow2 k /\ m >= 1) (ensures pow2 k <= n /\ k < n)
  = pow2_ge k; FStar.Math.Lemmas.lemma_mult_le_right (pow2 k) 1 m

let exit_pow2 (n m k: nat)
  : Lemma (requires n == m * pow2 k /\ m >= 1 /\ is_pow2 m == is_pow2 n /\ ~(m > 1 && m % 2 = 0))
          (ensures is_pow2 n == (m = 1) /\ (m = 1 ==> (n <= pow2 30 <==> k <= 30)))
  = if m = 1 then begin
      if k <= 30 then FStar.Math.Lemmas.pow2_le_compat 30 k
      else FStar.Math.Lemmas.pow2_lt_compat k 30
    end

#push-options "--z3rlimit 60"
/// `is_pow2 n && n <= 2^30`, for `n >= 1`, by halving.
fn pow2_at_most_30 (n: SZ.t)
requires pure (SZ.v n >= 1)
returns b: bool
ensures pure (b == (is_pow2 (SZ.v n) && SZ.v n <= pow2 30))
{
  let mut m = n;
  let mut k = 0sz;
  while (let vm = !m; SZ.gt vm 1sz && SZ.rem vm 2sz = 0sz)
  invariant exists* (vm vk: SZ.t).
    R.pts_to m vm ** R.pts_to k vk **
    pure (SZ.v vm >= 1 /\ SZ.v n == SZ.v vm * pow2 (SZ.v vk) /\ is_pow2 (SZ.v vm) == is_pow2 (SZ.v n))
  decreases (SZ.v (!m))
  {
    let vm = !m;
    let vk = !k;
    halve (SZ.v n) (SZ.v vm) (SZ.v vk);
    bound (SZ.v n) (SZ.v vm / 2) (SZ.v vk + 1);
    SZ.fits_lte (SZ.v vk + 1) (SZ.v n);
    m := SZ.div vm 2sz;
    k := SZ.add vk 1sz;
  };
  let vm = !m;
  let vk = !k;
  exit_pow2 (SZ.v n) (SZ.v vm) (SZ.v vk);
  (vm = 1sz && SZ.lte vk 30sz)
}
#pop-options

/// `Bytecode::new`'s check of `len` words.
fn valid_encoding_impl (bytecode: A.array U64.t) (len: SZ.t) (#pb: perm) (#vbc: erased (Seq.seq U64.t))
requires A.pts_to bytecode #pb vbc ** pure (SZ.v len == Seq.length vbc)
returns b: bool
ensures A.pts_to bytecode #pb vbc ** pure (b == valid_encoding vbc)
{
  let n = SZ.div len 16sz;
  if (n = 0sz) { false }
  else if (SZ.rem len 16sz <> 0sz) { false }
  else {
    let p = pow2_at_most_30 n;
    if p { instructions_ok_impl bytecode n } else { false }
  }
}

/// {2 The value}
///
/// `multilinearEval` of the words: the first coordinate folds the words straight into `cur`, skipping a pair of zero
/// words, whose fold is zero; `LeanVm.Multilinear.multilinear_eval_impl` folds the rest. Most of a program's words
/// are zero (slots 0 to 2 always, 9 to 15 but for `KECCAK`), and the first fold is half the work.
///
/// The Rust sums the words against an eq table in blocks (`Bytecode::evaluate`). That equals the fold only by the
/// field laws (distributivity, associativity), which are not proved here, so the code folds as the Lean does.

open LeanVm.Field
open LeanVm.Spec.Bits
open LeanVm.Spec.Field
open Spec.CarryLess

module M = LeanVm.Spec.Multilinear
module ML = LeanVm.Multilinear

let zf (i: int) : bool = false

let conv_zero (b: poly) (k: int) : Lemma (conv (kpoly 0uL) b k == false) =
  conv_def (kpoly 0uL) b k zf;
  xsum_zero zf 0 64

let pmul_zero (b: poly) (k: int) : Lemma (pget (pmul (kpoly 0uL) b) k == false) =
  pmul_get (kpoly 0uL) b k; conv_zero b k

let conv_x_zero (b: poly) (k: int) : Lemma (conv x_poly (pmul (kpoly 0uL) b) k == false) =
  let aux (i: int) : Lemma (zf i == (pget x_poly i && pget (pmul (kpoly 0uL) b) (k - i))) = pmul_zero b (k - i) in
  FStar.Classical.forall_intro aux;
  conv_def x_poly (pmul (kpoly 0uL) b) k zf;
  xsum_zero zf 0 (Seq.length x_poly)

/// A polynomial with no coefficient reduces to the zero word.
let rem_of_nothing (p: poly) (w: U64.t)
  : Lemma (requires (forall (k: int). pget p k == false) /\ is_rem p (kpoly w)) (ensures w == 0uL)
  = cong_refl (kpoly 0uL);
    assert (short (kpoly 0uL));
    rem_peq (kpoly 0uL) p (kpoly 0uL);
    rem_unique p (kpoly w) (kpoly 0uL);
    assert (forall (k: nat). k < 64 ==> pget (kpoly w) k == pget (kpoly 0uL) k);
    bit_ext w 0uL

/// `0 x = 0`.
let emul_zero (x: e) : Lemma (emul zero x == zero) =
  emul_spec zero x;
  let r = e_mul zero x in
  let a0 = kpoly 0uL in
  let b0 = kpoly x.c0 in
  let b1 = kpoly x.c1 in
  let t0 = padd (pmul a0 b0) (pmul a0 b1) in
  let t1 = padd (padd (pmul a0 b1) (pmul a0 b0)) (pmul x_poly (pmul a0 b1)) in
  let z0 (k: int) : Lemma (pget t0 k == false) =
    pmul_zero b0 k; pmul_zero b1 k; padd_get (pmul a0 b0) (pmul a0 b1) k
  in
  let z1 (k: int) : Lemma (pget t1 k == false) =
    pmul_zero b0 k; pmul_zero b1 k;
    pmul_get x_poly (pmul a0 b1) k; conv_x_zero b1 k;
    padd_get (pmul a0 b1) (pmul a0 b0) k;
    padd_get (padd (pmul a0 b1) (pmul a0 b0)) (pmul x_poly (pmul a0 b1)) k
  in
  FStar.Classical.forall_intro z0;
  FStar.Classical.forall_intro z1;
  rem_of_nothing t0 r.c0;
  rem_of_nothing t1 r.c1

/// `0 + 0 = 0`.
let eadd_zero () : Lemma (eadd zero zero == zero) =
  eadd_spec zero zero;
  FStar.UInt.logxor_self #64 0

/// The fold at `r` of words `a`, `b`, zero without products when both are zero.
inline_for_extraction
let fold_words (a b: U64.t) (r: e) : v: e { v == eadd (emul (of_k a) (eadd one r)) (emul (of_k b) r) } =
  if U64.eq a 0uL && U64.eq b 0uL then begin
    emul_zero (eadd one r); emul_zero r; eadd_zero ();
    zero
  end else eadd (emul (of_k a) (eadd one r)) (emul (of_k b) r)

let pair_words (r: e) (vw: Seq.seq U64.t) (i: nat { 2 * i + 1 < Seq.length vw })
  : Lemma (ML.pair_at r (words_e vw) i ==
           eadd (emul (of_k (Seq.index vw (2 * i))) (eadd one r)) (emul (of_k (Seq.index vw (2 * i + 1))) r))
  = ()

#push-options "--z3rlimit 60"
/// `cur[0, h)` gets the first fold at `r` of the `2 h` words.
fn first_fold (words: A.array U64.t) (h: SZ.t) (r: e) (cur: A.array e)
  (#pw: perm) (#vw: erased (Seq.seq U64.t)) (#vcur: erased (Seq.seq e))
requires A.pts_to words #pw vw ** A.pts_to cur vcur ** pure (Seq.length vw == 2 * SZ.v h /\ Seq.length vcur == SZ.v h)
ensures A.pts_to words #pw vw ** (exists* vc. A.pts_to cur vc ** pure (vc == M.fold_pairs r (words_e vw)))
{
  A.pts_to_len cur;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi h)
  invariant exists* (vi: SZ.t) (vc: Seq.seq e).
    R.pts_to i vi ** A.pts_to cur vc ** A.pts_to words #pw vw **
    pure (SZ.v vi <= SZ.v h /\ Seq.length vc == SZ.v h /\
          (forall (u: nat). u < SZ.v vi ==> Seq.index vc u == ML.pair_at r (words_e vw) u))
  decreases (SZ.v h - SZ.v (!i))
  {
    let vi = !i;
    A.pts_to_len words;
    SZ.fits_lte (2 * SZ.v vi + 1) (Seq.length vw);
    let a = A.(words.(SZ.mul 2sz vi));
    let b = A.(words.(SZ.add (SZ.mul 2sz vi) 1sz));
    pair_words r vw (SZ.v vi);
    let v = fold_words a b r;
    A.(cur.(vi) <- v);
    i := SZ.add vi 1sz;
  };
  with vc. assert (A.pts_to cur vc);
  ML.fold_done (words_e vw) vc r (SZ.v h);
  assert (pure (Seq.equal vc (Seq.slice vc 0 (SZ.v h))));
}
#pop-options

#push-options "--z3rlimit 60"
/// `multilinearEval` of the `len = 2^n` words at `point`; `cur` is scratch of `len / 2` entries.
fn bytecode_value_impl (words: A.array U64.t) (len: SZ.t) (point: A.array e) (n: SZ.t) (cur: A.array e)
  (#pw: perm) (#vw: erased (Seq.seq U64.t)) (#pp: perm) (#vp: erased (Seq.seq e)) (#vcur: erased (Seq.seq e))
requires A.pts_to words #pw vw ** A.pts_to point #pp vp ** A.pts_to cur vcur **
  pure (SZ.v len == Seq.length vw /\ Seq.length vw == pow2 (SZ.v n) /\ Seq.length vp == SZ.v n /\
        Seq.length vcur == SZ.v len / 2)
returns res: e
ensures A.pts_to words #pw vw ** A.pts_to point #pp vp ** (exists* vc. A.pts_to cur vc) **
  pure (res == M.multilinear_eval (words_e vw) vp)
{
  if (n = 0sz) {
    let w = A.(words.(0sz));
    of_k w
  } else {
    A.pts_to_len point;
    let r = A.(point.(0sz));
    FStar.Math.Lemmas.pow2_double_mult (SZ.v n - 1);
    let h = SZ.div len 2sz;
    first_fold words h r cur;
    ML.fold_pairs_index r (words_e vw);
    multilinear_eval_tail (words_e vw) vp;
    let pt = Sub.sub point 1sz n;
    assert (pure (Seq.equal (Seq.slice vp 1 (SZ.v n)) (Seq.tail vp)));
    let res = ML.multilinear_eval_impl cur h pt (SZ.sub n 1sz);
    Sub.unsub_id point 1 (SZ.v n) pt;
    res
  }
}
#pop-options

/// `computedBytecodeValue words point value`.
fn computed_bytecode_value_impl (words: A.array U64.t) (len: SZ.t) (point: A.array e) (n: SZ.t) (cur: A.array e)
  (value: e)
  (#pw: perm) (#vw: erased (Seq.seq U64.t)) (#pp: perm) (#vp: erased (Seq.seq e)) (#vcur: erased (Seq.seq e))
requires A.pts_to words #pw vw ** A.pts_to point #pp vp ** A.pts_to cur vcur **
  pure (SZ.v len == Seq.length vw /\ Seq.length vw == pow2 (SZ.v n) /\ Seq.length vp == SZ.v n /\
        Seq.length vcur == SZ.v len / 2)
returns ok: bool
ensures A.pts_to words #pw vw ** A.pts_to point #pp vp ** (exists* vc. A.pts_to cur vc) **
  pure (ok == computed_bytecode_value vw vp value)
{
  let v = bytecode_value_impl words len point n cur;
  (U64.eq v.c0 value.c0 && U64.eq v.c1 value.c1)
}
