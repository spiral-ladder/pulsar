module LeanVm.Merkle

/// Merkle paths, proved against `LeanVm.Spec.Merkle`: a leaf's hash, a path's climb, one opening's check.
///
/// Hashing reads a prefix of one scratch buffer, lent to Keccak-256 as an array of its own with hacl-pulse's
/// `Hacl.Impl.Sub`:
/// https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/lib/Hacl.Impl.Sub.fst#L63-L97

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Spec.Merkle

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U8 = FStar.UInt8
module U64 = FStar.UInt64
module U32 = FStar.UInt32
module R = Pulse.Lib.Reference
module Sub = Hacl.Impl.Sub
module Cast = FStar.Int.Cast
module K = LeanVm.Keccak
module D = Hacl.Secret.Declassify

/// Linear arithmetic encoded natively, nonlinear wrapped, as hacl-pulse sets it for its arithmetic-heavy modules:
/// https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/code/aes/Hacl.AES.GF128.fst#L49-L53
/// Without it, byte offsets like `8 * j + k` are not linear to the solver.
#set-options "--smtencoding.nl_arith_repr wrapped --smtencoding.l_arith_repr native --smtencoding.elim_box true"

/// {2 Words to bytes}

let byte_index (j: nat) (k: nat { k < 8 }) : Lemma ((8 * j + k) / 8 == j /\ (8 * j + k) % 8 == k) =
  FStar.Math.Lemmas.lemma_div_plus k j 8;
  FStar.Math.Lemmas.small_div k 8;
  FStar.Math.Lemmas.lemma_mod_plus k j 8;
  FStar.Math.Lemmas.small_mod k 8

inline_for_extraction
let byte_of (w: U64.t) (k: U32.t { U32.v k < 8 }) : r: U8.t { r == word_byte w (U32.v k) } =
  reveal_opaque (`%word_byte) word_byte;
  let s = U32.mul 8ul k in
  Cast.uint64_to_uint8 (U64.shift_right w s)

#push-options "--z3rlimit 40"
/// `out[pos, pos + 8)` gets the bytes of `w`; nothing else changes.
fn store_word (out: A.array U8.t) (pos: SZ.t) (w: U64.t) (#vout: erased (Seq.seq U8.t))
requires A.pts_to out vout ** pure (SZ.v pos + 8 <= Seq.length vout)
ensures exists* vout'. A.pts_to out vout' **
  pure (Seq.length vout' == Seq.length vout /\ SZ.v pos + 8 <= Seq.length vout' /\
        Seq.slice vout' (SZ.v pos) (SZ.v pos + 8) == word_bytes8 w /\
        Seq.slice vout' 0 (SZ.v pos) == Seq.slice vout 0 (SZ.v pos))
{
  A.pts_to_len out;
  let mut k = 0ul;
  while (let vk = !k; U32.lt vk 8ul)
  invariant exists* (vk: U32.t) (vo: Seq.seq U8.t).
    R.pts_to k vk ** A.pts_to out vo **
    pure (U32.v vk <= 8 /\ Seq.length vo == Seq.length vout /\
          (forall (k': nat). k' < U32.v vk ==> Seq.index vo (SZ.v pos + k') == word_byte w k') /\
          (forall (i: nat). i < SZ.v pos ==> Seq.index vo i == Seq.index vout i))
  decreases (8 - U32.v (!k))
  {
    let vk = !k;
    A.(out.(SZ.add pos (SZ.uint32_to_sizet vk)) <- byte_of w vk);
    k := U32.add vk 1ul;
  };
  with vo. assert (A.pts_to out vo);
  assert (pure (Seq.equal (Seq.slice vo (SZ.v pos) (SZ.v pos + 8)) (word_bytes8 w)));
  assert (pure (Seq.equal (Seq.slice vo 0 (SZ.v pos)) (Seq.slice vout 0 (SZ.v pos))));
  ()
}
#pop-options

let store_words_step (vo0 vo1: Seq.seq U8.t) (vws: Seq.seq U64.t) (lo j: nat)
  : Lemma (requires lo + j < Seq.length vws /\ 8 * j + 8 <= Seq.length vo0 /\ Seq.length vo1 == Seq.length vo0 /\
                    Seq.slice vo0 0 (8 * j) == words_bytes (Seq.slice vws lo (lo + j)) /\
                    Seq.slice vo1 (8 * j) (8 * j + 8) == word_bytes8 (Seq.index vws (lo + j)) /\
                    Seq.slice vo1 0 (8 * j) == Seq.slice vo0 0 (8 * j))
          (ensures Seq.slice vo1 0 (8 * (j + 1)) == words_bytes (Seq.slice vws lo (lo + j + 1)))
  = assert (Seq.equal (Seq.slice vws lo (lo + j + 1)) (Seq.snoc (Seq.slice vws lo (lo + j)) (Seq.index vws (lo + j))));
    words_bytes_snoc (Seq.slice vws lo (lo + j)) (Seq.index vws (lo + j));
    assert (Seq.equal (Seq.slice vo1 0 (8 * j + 8))
                      (Seq.append (Seq.slice vo1 0 (8 * j)) (Seq.slice vo1 (8 * j) (8 * j + 8))))

#push-options "--z3rlimit 80"
/// `out[0, 8 n)` gets the bytes of `ws[lo, lo + n)`.
fn store_words (out: A.array U8.t) (ws: A.array U64.t) (lo n: SZ.t)
               (#vout: erased (Seq.seq U8.t)) (#pw: perm) (#vws: erased (Seq.seq U64.t))
requires A.pts_to out vout ** A.pts_to ws #pw vws **
         pure (8 * SZ.v n <= Seq.length vout /\ SZ.v lo + SZ.v n <= Seq.length vws /\ SZ.fits (8 * SZ.v n))
ensures exists* vout'. A.pts_to out vout' ** A.pts_to ws #pw vws **
  pure (Seq.length vout' == Seq.length vout /\ 8 * SZ.v n <= Seq.length vout' /\
        SZ.v lo + SZ.v n <= Seq.length vws /\
        Seq.slice vout' 0 (8 * SZ.v n) == words_bytes (Seq.slice vws (SZ.v lo) (SZ.v lo + SZ.v n)))
{
  A.pts_to_len out;
  A.pts_to_len ws;
  let mut j = 0sz;
  assert (pure (Seq.equal (Seq.slice vout 0 0) (words_bytes (Seq.slice vws (SZ.v lo) (SZ.v lo)))));
  while (let vj = !j; SZ.lt vj n)
  invariant exists* (vj: SZ.t) (vo: Seq.seq U8.t).
    R.pts_to j vj ** A.pts_to out vo ** A.pts_to ws #pw vws **
    pure (SZ.v vj <= SZ.v n /\ Seq.length vo == Seq.length vout /\
          Seq.slice vo 0 (8 * SZ.v vj) == words_bytes (Seq.slice vws (SZ.v lo) (SZ.v lo + SZ.v vj)))
  decreases (SZ.v n - SZ.v (!j))
  {
    let vj = !j;
    let w = A.(ws.(SZ.add lo vj));
    with vo0. assert (A.pts_to out vo0);
    store_word out (SZ.mul 8sz vj) w;
    with vo1. assert (A.pts_to out vo1);
    store_words_step vo0 vo1 vws (SZ.v lo) (SZ.v vj);
    j := SZ.add vj 1sz;
  };
  ()
}
#pop-options

/// {2 Hashing}

/// `out` gets Keccak-256 of `buf[0, len)`.
fn hash_prefix (out: A.array U8.t) (buf: A.array U8.t) (len: SZ.t)
               (#vout: erased (Seq.seq U8.t)) (#pb: perm) (#vbuf: erased (Seq.seq U8.t))
requires A.pts_to out vout ** A.pts_to buf #pb vbuf **
         pure (Seq.length vout == 32 /\ SZ.v len <= Seq.length vbuf)
ensures exists* vout'. A.pts_to out vout' ** A.pts_to buf #pb vbuf **
  pure (Seq.length vout' == 32 /\ SZ.v len <= Seq.length vbuf /\
        vout' == hash (Seq.slice vbuf 0 (SZ.v len)))
{
  A.pts_to_len buf;
  let b = Sub.sub buf 0sz len;
  K.keccak256 out b len;
  Sub.unsub_id buf 0 (SZ.v len) b;
  with vo. assert (A.pts_to out vo);
  D.u8_seq_classify_seq vo;
  ()
}

/// `out` gets the hash of `width` leaf words from `leaves[off]`, serialized in `buf`.
fn hash_leaf (out: A.array U8.t) (buf: A.array U8.t) (leaves: A.array U64.t) (off width: SZ.t)
             (#vout: erased (Seq.seq U8.t)) (#vbuf: erased (Seq.seq U8.t)) (#pl: perm) (#vl: erased (Seq.seq U64.t))
requires A.pts_to out vout ** A.pts_to buf vbuf ** A.pts_to leaves #pl vl **
         pure (Seq.length vout == 32 /\ 8 * SZ.v width <= Seq.length vbuf /\ SZ.v off + SZ.v width <= Seq.length vl /\
               SZ.fits (8 * SZ.v width))
ensures exists* vout' vbuf'. A.pts_to out vout' ** A.pts_to buf vbuf' ** A.pts_to leaves #pl vl **
  pure (Seq.length vbuf' == Seq.length vbuf /\ SZ.v off + SZ.v width <= Seq.length vl /\
        vout' == hash (words_bytes (Seq.slice vl (SZ.v off) (SZ.v off + SZ.v width))))
{
  store_words buf leaves off width;
  hash_prefix out buf (SZ.mul 8sz width);
  ()
}

/// `dst[dpos, dpos + 32)` gets `src[spos, spos + 32)`.
fn copy32 (dst: A.array U8.t) (dpos: SZ.t) (src: A.array U8.t) (spos: SZ.t)
          (#vd: erased (Seq.seq U8.t)) (#ps: perm) (#vs: erased (Seq.seq U8.t))
requires A.pts_to dst vd ** A.pts_to src #ps vs **
         pure (SZ.v dpos + 32 <= Seq.length vd /\ SZ.v spos + 32 <= Seq.length vs)
ensures exists* vd'. A.pts_to dst vd' ** A.pts_to src #ps vs **
  pure (Seq.length vd' == Seq.length vd /\ SZ.v dpos + 32 <= Seq.length vd' /\ SZ.v spos + 32 <= Seq.length vs /\
        Seq.slice vd' (SZ.v dpos) (SZ.v dpos + 32) == Seq.slice vs (SZ.v spos) (SZ.v spos + 32) /\
        (forall (i: nat). i < Seq.length vd /\ (i < SZ.v dpos \/ SZ.v dpos + 32 <= i) ==>
           Seq.index vd' i == Seq.index vd i))
{
  A.pts_to_len dst;
  A.pts_to_len src;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi 32sz)
  invariant exists* (vi: SZ.t) (v: Seq.seq U8.t).
    R.pts_to i vi ** A.pts_to dst v ** A.pts_to src #ps vs **
    pure (SZ.v vi <= 32 /\ Seq.length v == Seq.length vd /\
          (forall (k: nat). k < SZ.v vi ==> Seq.index v (SZ.v dpos + k) == Seq.index vs (SZ.v spos + k)) /\
          (forall (k: nat). k < Seq.length vd /\ (k < SZ.v dpos \/ SZ.v dpos + 32 <= k) ==>
             Seq.index v k == Seq.index vd k))
  decreases (32 - SZ.v (!i))
  {
    let vi = !i;
    let x = A.(src.(SZ.add spos vi));
    A.(dst.(SZ.add dpos vi) <- x);
    i := SZ.add vi 1sz;
  };
  with v. assert (A.pts_to dst v);
  assert (pure (Seq.equal (Seq.slice v (SZ.v dpos) (SZ.v dpos + 32)) (Seq.slice vs (SZ.v spos) (SZ.v spos + 32))));
  ()
}

/// The path the sibling bytes from `off` encode: `height` digests.
let path_of (vs: Seq.seq U8.t) (off height: nat { off + 32 * height <= Seq.length vs }) : Seq.seq digest =
  Seq.init height (fun l -> Seq.slice vs (off + 32 * l) (off + 32 * l + 32) <: digest)

let climb_step (node: digest) (q: nat) (path: Seq.seq digest) (l: nat { l < Seq.length path })
  : Lemma (climb node q (Seq.slice path l (Seq.length path)) ==
           climb (if q % 2 = 0 then hash (Seq.append node (Seq.index path l))
                  else hash (Seq.append (Seq.index path l) node))
                 (q / 2) (Seq.slice path (l + 1) (Seq.length path)))
  = let sl = Seq.slice path l (Seq.length path) in
    assert (Seq.head sl == Seq.index path l);
    assert (Seq.equal (Seq.tail sl) (Seq.slice path (l + 1) (Seq.length path)))

/// The parent of `node` at position `q` with sibling `sib`: the low bit of `q` says which side `node` is on.
let parent_of (node: digest) (q: nat) (sib: digest) : digest =
  if q % 2 = 0 then hash (Seq.append node sib) else hash (Seq.append sib node)

let two_halves (v1 v2: Seq.seq U8.t) (a b: Seq.seq U8.t)
  : Lemma (requires Seq.length v1 >= 64 /\ Seq.length v2 == Seq.length v1 /\ Seq.length a == 32 /\ Seq.length b == 32 /\
                    Seq.slice v1 0 32 == a /\ Seq.slice v2 32 64 == b /\
                    (forall (i: nat). i < Seq.length v1 /\ (i < 32 \/ 64 <= i) ==> Seq.index v2 i == Seq.index v1 i))
          (ensures Seq.slice v2 0 64 == Seq.append a b)
  = assert (forall (i: nat). i < 32 ==> Seq.index (Seq.slice v1 0 32) i == Seq.index v1 i);
    assert (Seq.equal (Seq.slice v2 0 64) (Seq.append a b))

#push-options "--z3rlimit 100"
/// One step up: `node` becomes its parent.
fn climb_one (node: A.array U8.t) (buf: A.array U8.t) (sibs: A.array U8.t) (soff: SZ.t) (q: U64.t)
             (#vnode: erased (Seq.seq U8.t)) (#vbuf: erased (Seq.seq U8.t)) (#ps: perm) (#vs: erased (Seq.seq U8.t))
requires A.pts_to node vnode ** A.pts_to buf vbuf ** A.pts_to sibs #ps vs **
         pure (Seq.length vnode == 32 /\ 64 <= Seq.length vbuf /\ SZ.v soff + 32 <= Seq.length vs)
ensures exists* vnode' vbuf'. A.pts_to node vnode' ** A.pts_to buf vbuf' ** A.pts_to sibs #ps vs **
  pure (Seq.length vnode == 32 /\ SZ.v soff + 32 <= Seq.length vs /\ Seq.length vbuf' == Seq.length vbuf /\
        vnode' == parent_of vnode (U64.v q) (Seq.slice vs (SZ.v soff) (SZ.v soff + 32)))
{
  A.pts_to_len node;
  A.pts_to_len buf;
  FStar.UInt.logand_mask #64 (U64.v q) 1;
  assert_norm (pow2 1 == 2);
  let sib : erased digest = hide (Seq.slice vs (SZ.v soff) (SZ.v soff + 32));
  if (U64.eq (U64.logand q 1uL) 0uL) {
    copy32 buf 0sz node 0sz;
    with v1. assert (A.pts_to buf v1);
    copy32 buf 32sz sibs soff;
    with v2. assert (A.pts_to buf v2);
    assert (pure (Seq.equal (Seq.slice vnode 0 32) vnode));
    two_halves v1 v2 vnode sib;
    hash_prefix node buf 64sz;
  } else {
    copy32 buf 0sz sibs soff;
    with v1. assert (A.pts_to buf v1);
    copy32 buf 32sz node 0sz;
    with v2. assert (A.pts_to buf v2);
    assert (pure (Seq.equal (Seq.slice vnode 0 32) vnode));
    two_halves v1 v2 sib vnode;
    hash_prefix node buf 64sz;
  }
}
#pop-options

#push-options "--z3rlimit 100"
/// Climb from `node` at position `q` along `height` siblings from `sibs[off]`; `node` ends at the top.
fn climb_impl (node: A.array U8.t) (buf: A.array U8.t) (sibs: A.array U8.t) (off: SZ.t) (q: U64.t) (height: SZ.t)
              (#vnode: erased (Seq.seq U8.t)) (#vbuf: erased (Seq.seq U8.t)) (#ps: perm) (#vs: erased (Seq.seq U8.t))
requires A.pts_to node vnode ** A.pts_to buf vbuf ** A.pts_to sibs #ps vs **
         pure (Seq.length vnode == 32 /\ 64 <= Seq.length vbuf /\ SZ.v off + 32 * SZ.v height <= Seq.length vs /\
               SZ.fits (SZ.v off + 32 * SZ.v height))
ensures exists* vnode' vbuf'. A.pts_to node vnode' ** A.pts_to buf vbuf' ** A.pts_to sibs #ps vs **
  pure (Seq.length vnode == 32 /\ Seq.length vbuf' == Seq.length vbuf /\
        SZ.v off + 32 * SZ.v height <= Seq.length vs /\
        vnode' == climb vnode (U64.v q) (path_of vs (SZ.v off) (SZ.v height)))
{
  A.pts_to_len node;
  A.pts_to_len buf;
  let path : erased (Seq.seq digest) = hide (path_of vs (SZ.v off) (SZ.v height));
  let mut l = 0sz;
  let mut qc = q;
  assert (pure (Seq.equal (Seq.slice path 0 (SZ.v height)) path));
  while (let vl = !l; SZ.lt vl height)
  invariant exists* (vl: SZ.t) (vq: U64.t) (vn: Seq.seq U8.t) (vb: Seq.seq U8.t).
    R.pts_to l vl ** R.pts_to qc vq ** A.pts_to node vn ** A.pts_to buf vb ** A.pts_to sibs #ps vs **
    pure (SZ.v vl <= SZ.v height /\ Seq.length vn == 32 /\ Seq.length vb == Seq.length vbuf /\ 64 <= Seq.length vb /\
          climb vnode (U64.v q) path == climb vn (U64.v vq) (Seq.slice path (SZ.v vl) (SZ.v height)))
  decreases (SZ.v height - SZ.v (!l))
  {
    let vl = !l;
    let vq = !qc;
    with vn. assert (A.pts_to node vn);
    climb_step vn (U64.v vq) path (SZ.v vl);
    let soff = SZ.add off (SZ.mul 32sz vl);
    assert (pure (Seq.index path (SZ.v vl) == Seq.slice vs (SZ.v soff) (SZ.v soff + 32)));
    climb_one node buf sibs soff vq;
    assert_norm (pow2 1 == 2);
    qc := U64.shift_right vq 1ul;
    l := SZ.add vl 1sz;
  };
  with vl. assert (R.pts_to l vl);
  assert (pure (Seq.equal (Seq.slice path (SZ.v height) (SZ.v height)) Seq.empty));
  ()
}
#pop-options

/// Whether two 32-byte arrays hold the same bytes.
fn bytes_eq32 (a b: A.array U8.t) (#pa: perm) (#va: erased (Seq.seq U8.t)) (#pb: perm) (#vb: erased (Seq.seq U8.t))
requires A.pts_to a #pa va ** A.pts_to b #pb vb ** pure (Seq.length va == 32 /\ Seq.length vb == 32)
returns r: bool
ensures A.pts_to a #pa va ** A.pts_to b #pb vb ** pure (r == (reveal va = reveal vb))
{
  let mut i = 0sz;
  let mut same = true;
  while (let vi = !i; let vs = !same; vs && SZ.lt vi 32sz)
  invariant exists* (vi: SZ.t) (vs: bool).
    R.pts_to i vi ** R.pts_to same vs ** A.pts_to a #pa va ** A.pts_to b #pb vb **
    pure (SZ.v vi <= 32 /\
          (vs ==> (forall (k: nat). k < SZ.v vi ==> Seq.index va k == Seq.index vb k)) /\
          (not vs ==> SZ.v vi < 32 /\ Seq.index va (SZ.v vi) =!= Seq.index vb (SZ.v vi)))
  decreases (32 - SZ.v (!i) + (if !same then 1 else 0))
  {
    let vi = !i;
    let x = A.(a.(vi));
    let y = A.(b.(vi));
    if (x = y) { i := SZ.add vi 1sz } else { same := false }
  };
  let vs = !same;
  if (vs) { assert (pure (Seq.equal va vb)); true } else { false }
}

/// {2 One opening}

/// The opening the flat proof holds: `width` leaf words from `leaves[loff]`, `height` siblings from `sibs[soff]`.
let opening_of (vl: Seq.seq U64.t) (loff width: nat { loff + width <= Seq.length vl })
               (vs: Seq.seq U8.t) (soff height: nat { soff + 32 * height <= Seq.length vs }) (index: nat) : opening =
  { leaf_index = index; leaf = Seq.slice vl loff (loff + width); path = path_of vs soff height }

#push-options "--z3rlimit 60"
/// Check one opening at `position` against `root`: hash the leaf, climb, compare. `node` and `buf` are scratch.
fn open_one_impl (root: A.array U8.t) (leaves: A.array U64.t) (loff width: SZ.t)
                 (sibs: A.array U8.t) (soff height: SZ.t) (position: U64.t)
                 (node: A.array U8.t) (buf: A.array U8.t)
                 (#pr: perm) (#vroot: erased (Seq.seq U8.t)) (#pl: perm) (#vl: erased (Seq.seq U64.t))
                 (#ps: perm) (#vs: erased (Seq.seq U8.t)) (#vnode: erased (Seq.seq U8.t)) (#vbuf: erased (Seq.seq U8.t))
requires A.pts_to root #pr vroot ** A.pts_to leaves #pl vl ** A.pts_to sibs #ps vs **
         A.pts_to node vnode ** A.pts_to buf vbuf **
         pure (Seq.length vroot == 32 /\ Seq.length vnode == 32 /\ 64 <= Seq.length vbuf /\
               8 * SZ.v width <= Seq.length vbuf /\ SZ.fits (8 * SZ.v width) /\
               SZ.v loff + SZ.v width <= Seq.length vl /\
               SZ.v soff + 32 * SZ.v height <= Seq.length vs /\ SZ.fits (SZ.v soff + 32 * SZ.v height))
returns ok: bool
ensures exists* vnode' vbuf'. A.pts_to root #pr vroot ** A.pts_to leaves #pl vl ** A.pts_to sibs #ps vs **
  A.pts_to node vnode' ** A.pts_to buf vbuf' **
  pure (Seq.length vroot == 32 /\ SZ.v loff + SZ.v width <= Seq.length vl /\
        SZ.v soff + 32 * SZ.v height <= Seq.length vs /\
        Seq.length vnode' == 32 /\ Seq.length vbuf' == Seq.length vbuf /\
        ok == open_one vroot (SZ.v height) (SZ.v width) (U64.v position)
                (opening_of vl (SZ.v loff) (SZ.v width) vs (SZ.v soff) (SZ.v height) (U64.v position)))
{
  A.pts_to_len node;
  hash_leaf node buf leaves loff width;
  climb_impl node buf sibs soff position height;
  bytes_eq32 node root
}
#pop-options

/// {2 One phase}

/// The phase the flat proof holds: `count` openings, leaf `j` at `leaves[loff + j width]`, its siblings at
/// `sibs[soff + 32 j height]`, its position `indices[ioff + j]`.
let phase_of (vi: Seq.seq U64.t) (ioff: nat) (vl: Seq.seq U64.t) (loff width: nat) (vs: Seq.seq U8.t) (soff height: nat)
             (count: nat { ioff + count <= Seq.length vi /\ loff + count * width <= Seq.length vl /\
                           soff + count * (32 * height) <= Seq.length vs })
  : Seq.seq opening
  = Seq.init count (fun j ->
      FStar.Math.Lemmas.lemma_mult_le_right width (j + 1) count;
      FStar.Math.Lemmas.lemma_mult_le_right (32 * height) (j + 1) count;
      opening_of vl (loff + j * width) width vs (soff + j * (32 * height)) height (U64.v (Seq.index vi (ioff + j))))

/// Every opening of a phase checks out, from `j` on.
let rec all_open (root: digest) (height width: nat) (positions: Seq.seq nat) (phase: Seq.seq opening)
                 (j: nat { j <= Seq.length positions /\ Seq.length positions == Seq.length phase })
  : Tot bool (decreases Seq.length positions - j)
  = if j = Seq.length positions then true
    else open_one root height width (Seq.index positions j) (Seq.index phase j) &&
         all_open root height width positions phase (j + 1)

let leaves_of (phase: Seq.seq opening) : Seq.seq (Seq.seq U64.t) = Seq.init (Seq.length phase) (fun j -> (Seq.index phase j).leaf)

let rec open_all_suffix (root: digest) (height width: nat) (positions: Seq.seq nat) (phase: Seq.seq opening)
                        (j: nat { j <= Seq.length positions /\ Seq.length positions == Seq.length phase })
  : Lemma (ensures open_all root height width (Seq.slice positions j (Seq.length positions))
                                             (Seq.slice phase j (Seq.length phase)) ==
                   (if all_open root height width positions phase j
                    then Some (leaves_of (Seq.slice phase j (Seq.length phase)), Seq.empty)
                    else None))
          (decreases Seq.length positions - j)
  = let n = Seq.length positions in
    let ps = Seq.slice positions j n in
    let os = Seq.slice phase j n in
    if j = n then begin
      assert (Seq.equal (leaves_of os) Seq.empty);
      assert (Seq.equal os Seq.empty)
    end else begin
      open_all_suffix root height width positions phase (j + 1);
      assert (Seq.head ps == Seq.index positions j);
      assert (Seq.head os == Seq.index phase j);
      assert (Seq.equal (Seq.tail ps) (Seq.slice positions (j + 1) n));
      assert (Seq.equal (Seq.tail os) (Seq.slice phase (j + 1) n));
      assert (Seq.equal (leaves_of os) (Seq.cons (Seq.index phase j).leaf (leaves_of (Seq.slice phase (j + 1) n))))
    end

let positions_nat (vp: Seq.seq U64.t) : Seq.seq nat = Seq.init (Seq.length vp) (fun j -> (U64.v (Seq.index vp j) <: nat))

/// A flat phase is always shaped: every leaf has `width` words and every path `height` siblings by construction.
let phase_shaped (vi: Seq.seq U64.t) (ioff: nat) (vl: Seq.seq U64.t) (loff width: nat) (vs: Seq.seq U8.t)
                 (soff height: nat)
                 (count: nat { ioff + count <= Seq.length vi /\ loff + count * width <= Seq.length vl /\
                               soff + count * (32 * height) <= Seq.length vs })
  : Lemma (shaped height width (phase_of vi ioff vl loff width vs soff height count))
  = ()

/// The phase's positions are the queries exactly when each index matches.
let indices_match (vi: Seq.seq U64.t) (ioff: nat) (vl: Seq.seq U64.t) (loff width: nat) (vs: Seq.seq U8.t)
                  (soff height: nat)
                  (count: nat { ioff + count <= Seq.length vi /\ loff + count * width <= Seq.length vl /\
                                soff + count * (32 * height) <= Seq.length vs })
                  (vp: Seq.seq U64.t)
  : Lemma (requires Seq.length vp == count)
          (ensures Seq.eq (indices (phase_of vi ioff vl loff width vs soff height count)) (positions_nat vp) <==>
                   (forall (j: nat). j < count ==> Seq.index vi (ioff + j) == Seq.index vp j))
  = let ph = phase_of vi ioff vl loff width vs soff height count in
    assert (forall (j: nat). j < count ==> Seq.index (indices ph) j == U64.v (Seq.index vi (ioff + j)));
    assert (forall (j: nat). j < count ==> Seq.index (positions_nat vp) j == U64.v (Seq.index vp j));
    assert (Seq.equal (indices ph) (positions_nat vp) <==>
            (forall (j: nat). j < count ==> U64.v (Seq.index vi (ioff + j)) == U64.v (Seq.index vp j)))

let all_open_step (root: digest) (height width: nat) (positions: Seq.seq nat) (phase: Seq.seq opening)
                  (j: nat { j < Seq.length positions /\ Seq.length positions == Seq.length phase })
  : Lemma (all_open root height width positions phase j ==
           (open_one root height width (Seq.index positions j) (Seq.index phase j) &&
            all_open root height width positions phase (j + 1)))
  = ()

#push-options "--z3rlimit 120"
/// Every opening of a flat phase checks out against `root` at its query position.
fn all_open_impl (root: A.array U8.t) (positions: A.array U64.t) (indices: A.array U64.t) (ioff: SZ.t)
                 (leaves: A.array U64.t) (loff width: SZ.t) (sibs: A.array U8.t) (soff height: SZ.t) (count: SZ.t)
                 (node: A.array U8.t) (buf: A.array U8.t)
                 (#pr: perm) (#vroot: erased (Seq.seq U8.t)) (#pp: perm) (#vp: erased (Seq.seq U64.t))
                 (#pi: perm) (#vi: erased (Seq.seq U64.t)) (#pl: perm) (#vl: erased (Seq.seq U64.t))
                 (#ps: perm) (#vs: erased (Seq.seq U8.t)) (#vnode: erased (Seq.seq U8.t)) (#vbuf: erased (Seq.seq U8.t))
requires A.pts_to root #pr vroot ** A.pts_to positions #pp vp ** A.pts_to indices #pi vi ** A.pts_to leaves #pl vl **
         A.pts_to sibs #ps vs ** A.pts_to node vnode ** A.pts_to buf vbuf **
         pure (Seq.length vroot == 32 /\ Seq.length vnode == 32 /\ 64 <= Seq.length vbuf /\
               8 * SZ.v width <= Seq.length vbuf /\ SZ.fits (8 * SZ.v width) /\
               Seq.length vp == SZ.v count /\ SZ.v ioff + SZ.v count <= Seq.length vi /\
               SZ.v loff + SZ.v count * SZ.v width <= Seq.length vl /\ SZ.fits (SZ.v loff + SZ.v count * SZ.v width) /\
               SZ.v soff + SZ.v count * (32 * SZ.v height) <= Seq.length vs /\
               SZ.fits (SZ.v soff + SZ.v count * (32 * SZ.v height)))
returns ok: bool
ensures exists* vnode' vbuf'. A.pts_to root #pr vroot ** A.pts_to positions #pp vp ** A.pts_to indices #pi vi **
  A.pts_to leaves #pl vl ** A.pts_to sibs #ps vs ** A.pts_to node vnode' ** A.pts_to buf vbuf' **
  pure (Seq.length vp == SZ.v count /\ SZ.v ioff + SZ.v count <= Seq.length vi /\
        SZ.v loff + SZ.v count * SZ.v width <= Seq.length vl /\
        SZ.v soff + SZ.v count * (32 * SZ.v height) <= Seq.length vs /\ Seq.length vroot == 32 /\
        Seq.length vnode' == 32 /\ Seq.length vbuf' == Seq.length vbuf /\
        ok == all_open vroot (SZ.v height) (SZ.v width) (positions_nat vp)
                (phase_of vi (SZ.v ioff) vl (SZ.v loff) (SZ.v width) vs (SZ.v soff) (SZ.v height) (SZ.v count)) 0)
{
  let ph : erased (Seq.seq opening) =
    hide (phase_of vi (SZ.v ioff) vl (SZ.v loff) (SZ.v width) vs (SZ.v soff) (SZ.v height) (SZ.v count));
  let pn : erased (Seq.seq nat) = hide (positions_nat vp);
  let mut j = 0sz;
  let mut ok = true;
  while (let vj = !j; let vok = !ok; vok && SZ.lt vj count)
  invariant exists* (vj: SZ.t) (vok: bool) (vn: Seq.seq U8.t) (vb: Seq.seq U8.t).
    R.pts_to j vj ** R.pts_to ok vok ** A.pts_to root #pr vroot ** A.pts_to positions #pp vp **
    A.pts_to indices #pi vi ** A.pts_to leaves #pl vl ** A.pts_to sibs #ps vs ** A.pts_to node vn ** A.pts_to buf vb **
    pure (SZ.v vj <= SZ.v count /\ Seq.length vn == 32 /\ Seq.length vb == Seq.length vbuf /\
          Seq.length vroot == 32 /\
          (vok ==> all_open vroot (SZ.v height) (SZ.v width) pn ph 0 == all_open vroot (SZ.v height) (SZ.v width) pn ph (SZ.v vj)) /\
          (not vok ==> all_open vroot (SZ.v height) (SZ.v width) pn ph 0 == false))
  decreases (SZ.v count - SZ.v (!j) + (if !ok then 1 else 0))
  {
    let vj = !j;
    all_open_step vroot (SZ.v height) (SZ.v width) pn ph (SZ.v vj);
    FStar.Math.Lemmas.lemma_mult_le_right (SZ.v width) (SZ.v vj + 1) (SZ.v count);
    FStar.Math.Lemmas.lemma_mult_le_right (32 * SZ.v height) (SZ.v vj + 1) (SZ.v count);
    let q = A.(positions.(vj));
    let lo = SZ.add loff (SZ.mul vj width);
    let so = SZ.add soff (SZ.mul vj (SZ.mul 32sz height));
    let r = open_one_impl root leaves lo width sibs so height q node buf;
    if (r) { j := SZ.add vj 1sz } else { ok := false }
  };
  let vj = !j;
  let vok = !ok;
  if (vok) { assert (pure (SZ.v vj == SZ.v count)); true } else { false }
}
#pop-options
