module LeanVm.KeccakGkr.Table

/// The table of `keccakOpen` over a flat array: `keccakSlotWeights` (64 rows of 64) written row by row, then folded
/// in place by the slot's six challenges (`fold_rows_n`), leaving the row `keccakOpen` returns in `tab[0, 64)`.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.RingSwitch
open LeanVm.Spec.Multilinear
open LeanVm.Spec.KeccakGkr

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module R = Pulse.Lib.Reference

#set-options "--fuel 1 --ifuel 1"

/// Rows `0 .. n` of `rows` laid out flat, row `r` at `64 r`.
let flat_rep (vt: Seq.seq e) (rows: Seq.seq (Seq.seq e)) (n: nat) : prop =
  Seq.length rows == n /\ table_ok rows /\ 64 * n <= Seq.length vt /\
  (forall (r z: nat). r < n /\ z < 64 ==> Seq.index vt (64 * r + z) == Seq.index (Seq.index rows r) z)

/// Entry `i` of a flat table, `zero` out of range.
let at (vt: Seq.seq e) (i: nat) : e = if i < Seq.length vt then Seq.index vt i else zero

/// {2 The slot weights}

/// `keccakSlotWeights` for segment weights `segs` and position weights `w`.
let slot_rows (segs w: Seq.seq e) (first count: nat) : Seq.seq (Seq.seq e) =
  fold_range (slot_segment segs w first) (Seq.create (pow2 qkeccak_slot_bits) (Seq.create 64 zero)) count

let slot_rows_spec (log_steps: nat) (claim: keccak_claim) (first count: nat)
  : Lemma (keccak_slot_weights log_steps claim first count ==
           slot_rows (eq_kernel (drop claim.point (LeanVm.Spec.Layout.sub log_steps 4))) claim.weights first count)
  = ()

/// The weights of row `r`: segment `r / 25 - first` on lane `r % 25`, when that segment is among the claimed ones.
let row_active (first count r: nat) : bool = first <= r / 25 && r / 25 < first + count

#push-options "--z3rlimit 60"
/// Row `r` of `keccakSlotWeights` into `tab[64 r, 64 r + 64)`; `scale` is the row's segment weight.
fn slot_row (w tab: A.array e) (r: SZ.t) (active: bool) (scale: e) (#pw: perm) (#vw #vt: erased (Seq.seq e))
            (#segs: erased (Seq.seq e)) (first count: erased nat)
requires A.pts_to w #pw vw ** A.pts_to tab vt **
         pure (Seq.length vw == 1600 /\ Seq.length vt == 4096 /\ SZ.v r < 64 /\
               active == row_active first count (SZ.v r) /\
               (active ==> scale == get_d segs (SZ.v r / 25 - first)))
ensures exists* vt'. A.pts_to w #pw vw ** A.pts_to tab vt' **
  pure (Seq.length vt' == 4096 /\ Seq.length vt == 4096 /\ SZ.v r < 64 /\
        (forall (z: nat). z < 64 ==> Seq.index vt' (64 * SZ.v r + z) == slot_at segs vw first count (SZ.v r) z) /\
        (forall (k: nat). k < 4096 /\ (k < 64 * SZ.v r \/ 64 * SZ.v r + 64 <= k) ==> Seq.index vt' k == Seq.index vt k))
{
  A.pts_to_len w;
  A.pts_to_len tab;
  let base = SZ.mul 64sz r;
  let lw = SZ.mul 64sz (SZ.rem r 25sz);
  let mut z = 0sz;
  while (let vz = !z; SZ.lt vz 64sz)
  invariant exists* (vz: SZ.t) (v: Seq.seq e).
    R.pts_to z vz ** A.pts_to w #pw vw ** A.pts_to tab v **
    pure (SZ.v vz <= 64 /\ Seq.length v == 4096 /\ Seq.length vt == 4096 /\ SZ.v r < 64 /\
          (forall (y: nat). y < SZ.v vz ==> Seq.index v (64 * SZ.v r + y) == slot_at segs vw first count (SZ.v r) y) /\
          (forall (k: nat). k < 4096 /\ (k < 64 * SZ.v r \/ 64 * SZ.v r + SZ.v vz <= k) ==>
             Seq.index v k == Seq.index vt k))
  decreases (64 - SZ.v (!z))
  {
    let vz = !z;
    let x = A.(w.(SZ.add lw vz));
    let y = (if active then emul scale x else zero);
    A.(tab.(SZ.add base vz) <- y);
    z := SZ.add vz 1sz;
  };
  ()
}
#pop-options

/// Every row written is the slot weights' row.
let slot_done (vt: Seq.seq e) (segs vw: Seq.seq e) (first count: nat)
  : Lemma (requires Seq.length vt == 4096 /\ first + count <= 2 /\
                    (forall (r z: nat). r < 64 /\ z < 64 ==> Seq.index vt (64 * r + z) == slot_at segs vw first count r z))
          (ensures flat_rep vt (slot_rows segs vw first count) 64)
  = slot_weights_upto segs vw first count

#push-options "--z3rlimit 80"
/// The slot weights of a claim with segment weights `seg0`, `seg1` and position weights `w`, segments
/// `first .. first + count`, into `tab`.
fn slot_table_impl (w tab: A.array e) (seg0 seg1: e) (first count: SZ.t) (#pw: perm) (#vw #vt: erased (Seq.seq e))
                   (#segs: erased (Seq.seq e))
requires A.pts_to w #pw vw ** A.pts_to tab vt **
         pure (Seq.length vw == 1600 /\ Seq.length vt == 4096 /\ SZ.v first + SZ.v count <= 2 /\
               get_d segs 0 == seg0 /\ get_d segs 1 == seg1)
ensures exists* vt'. A.pts_to w #pw vw ** A.pts_to tab vt' **
  pure (Seq.length vt' == 4096 /\ flat_rep vt' (slot_rows segs vw (SZ.v first) (SZ.v count)) 64)
{
  A.pts_to_len tab;
  let mut r = 0sz;
  while (let vr = !r; SZ.lt vr 64sz)
  invariant exists* (vr: SZ.t) (v: Seq.seq e).
    R.pts_to r vr ** A.pts_to w #pw vw ** A.pts_to tab v **
    pure (SZ.v vr <= 64 /\ Seq.length v == 4096 /\
          (forall (q z: nat). q < SZ.v vr /\ z < 64 ==>
             Seq.index v (64 * q + z) == slot_at segs vw (SZ.v first) (SZ.v count) q z))
  decreases (64 - SZ.v (!r))
  {
    let vr = !r;
    let q = SZ.div vr 25sz;
    let active = (SZ.lte first q && SZ.lt q (SZ.add first count));
    let scale = (if SZ.eq q first then seg0 else seg1);
    slot_row w tab vr active scale #_ #_ #_ #segs (SZ.v first) (SZ.v count);
    r := SZ.add vr 1sz;
  };
  with v. assert (A.pts_to tab v);
  with vr. assert (R.pts_to r vr);
  assert (pure (SZ.v vr == 64));
  slot_done v segs vw (SZ.v first) (SZ.v count);
  ()
}
#pop-options

/// {2 Folding by the slot}

/// Entry `k = 64 i + z` of the table folded once: rows `2 i` and `2 i + 1` at column `z`. Opaque, so that loop
/// invariants carry no division.
[@@"opaque_to_smt"]
let fold_at (vt: Seq.seq e) (c: e) (k: nat) : e =
  fold_pair c (at vt (k + 64 * (k / 64))) (at vt (k + 64 * (k / 64) + 64))

let fold_at_def (vt: Seq.seq e) (c: e) (k: nat)
  : Lemma (fold_at vt c k == fold_pair c (at vt (k + 64 * (k / 64))) (at vt (k + 64 * (k / 64) + 64)))
  = reveal_opaque (`%fold_at) (fold_at vt c k)

/// Where row `k / 64`'s pair sits.
let pair_index (k h: nat)
  : Lemma (requires k < 64 * h) (ensures k <= k + 64 * (k / 64) /\ k + 64 * (k / 64) + 64 < 128 * h)
  = FStar.Math.Lemmas.euclidean_division_definition k 64

#push-options "--z3rlimit 80"
/// `tab[0, 128 h)`, `2 h` rows, folded in place by `c` into `tab[0, 64 h)`.
fn fold_level (tab: A.array e) (h: SZ.t) (c: e) (#vt: erased (Seq.seq e))
requires A.pts_to tab vt ** pure (Seq.length vt == 4096 /\ 128 * SZ.v h <= 4096)
ensures exists* vt'. A.pts_to tab vt' **
  pure (Seq.length vt' == 4096 /\ 128 * SZ.v h <= 4096 /\
        (forall (k: nat). k < 64 * SZ.v h ==> Seq.index vt' k == fold_at vt c k))
{
  A.pts_to_len tab;
  let n = SZ.mul 64sz h;
  let mut k = 0sz;
  while (let vk = !k; SZ.lt vk n)
  invariant exists* (vk: SZ.t) (v: Seq.seq e).
    R.pts_to k vk ** A.pts_to tab v **
    pure (SZ.v vk <= SZ.v n /\ Seq.length v == 4096 /\ Seq.length vt == 4096 /\
          (forall (j: nat). j < SZ.v vk ==> Seq.index v j == fold_at vt c j) /\
          (forall (j: nat). SZ.v vk <= j /\ j < 4096 ==> Seq.index v j == Seq.index vt j))
  decreases (SZ.v n - SZ.v (!k))
  {
    let vk = !k;
    pair_index (SZ.v vk) (SZ.v h);
    fold_at_def vt c (SZ.v vk);
    let base = SZ.add vk (SZ.mul 64sz (SZ.div vk 64sz));
    let a = A.(tab.(base));
    let b = A.(tab.(SZ.add base 64sz));
    A.(tab.(vk) <- fold_pair c a b);
    k := SZ.add vk 1sz;
  };
  ()
}
#pop-options

/// One fold of a flat table is `fold_rows`.
let fold_level_rep (vt v: Seq.seq e) (rows: Seq.seq (Seq.seq e)) (c: e) (h: nat)
  : Lemma (requires flat_rep vt rows (2 * h) /\ Seq.length v == 4096 /\ 128 * h <= 4096 /\
                    (forall (k: nat). k < 64 * h ==> Seq.index v k == fold_at vt c k))
          (ensures flat_rep v (fold_rows rows c) h)
  = fold_rows_index rows c;
    assert ((2 * h) / 2 == h);
    let aux (i z: nat)
      : Lemma (requires i < h /\ z < 64)
              (ensures 64 * i + z < Seq.length v /\ i < Seq.length (fold_rows rows c) /\
                       z < Seq.length (Seq.index (fold_rows rows c) i) /\
                       Seq.index v (64 * i + z) == Seq.index (Seq.index (fold_rows rows c) i) z)
      = let k = 64 * i + z in
        div_mod_64 i z;
        fold_at_def vt c k;
        assert (k + 64 * (k / 64) == 64 * (2 * i) + z);
        assert (k + 64 * (k / 64) + 64 == 64 * (2 * i + 1) + z);
        assert (at vt (64 * (2 * i) + z) == Seq.index (Seq.index rows (2 * i)) z);
        assert (at vt (64 * (2 * i + 1) + z) == Seq.index (Seq.index rows (2 * i + 1)) z);
        assert (Seq.index v k == fold_pair c (Seq.index (Seq.index rows (2 * i)) z)
                                             (Seq.index (Seq.index rows (2 * i + 1)) z))
    in
    FStar.Classical.forall_intro_2 (fun i z -> FStar.Classical.move_requires (aux i) z)

let fold_rows_n_step (rows: Seq.seq (Seq.seq e)) (slot: Seq.seq e) (n: nat)
  : Lemma (requires n < Seq.length slot)
          (ensures fold_rows_n rows slot (n + 1) == fold_rows (fold_rows_n rows slot n) (Seq.index slot n))
  = ()

#push-options "--z3rlimit 80"
/// The 64 rows in `tab` folded by the six challenges in `slot`: `fold_rows_n rows slot 6`, one row.
fn fold_all (tab slot: A.array e) (#ps: perm) (#vt #vslot: erased (Seq.seq e)) (#rows: erased (Seq.seq (Seq.seq e)))
requires A.pts_to tab vt ** A.pts_to slot #ps vslot **
         pure (Seq.length vt == 4096 /\ Seq.length vslot == 6 /\ flat_rep vt rows 64)
ensures exists* vt'. A.pts_to tab vt' ** A.pts_to slot #ps vslot **
  pure (Seq.length vt' == 4096 /\ Seq.length vslot == 6 /\ flat_rep vt' (fold_rows_n rows vslot 6) 1)
{
  A.pts_to_len slot;
  let mut n = 64sz;
  let mut l = 0sz;
  assert_norm (pow2 6 == 64);
  while (let vl = !l; SZ.lt vl 6sz)
  invariant exists* (vl vn: SZ.t) (v: Seq.seq e).
    R.pts_to l vl ** R.pts_to n vn ** A.pts_to tab v ** A.pts_to slot #ps vslot **
    pure (SZ.v vl <= 6 /\ Seq.length v == 4096 /\ Seq.length vslot == 6 /\ SZ.v vn == pow2 (6 - SZ.v vl) /\
          flat_rep v (fold_rows_n rows vslot (SZ.v vl)) (SZ.v vn))
  decreases (6 - SZ.v (!l))
  {
    let vl = !l;
    let vn = !n;
    with v. assert (A.pts_to tab v);
    FStar.Math.Lemmas.pow2_double_mult (5 - SZ.v vl);
    FStar.Math.Lemmas.pow2_le_compat 5 (5 - SZ.v vl);
    assert_norm (pow2 5 == 32);
    let half = SZ.div vn 2sz;
    let c = A.(slot.(vl));
    fold_level tab half c;
    with v'. assert (A.pts_to tab v');
    fold_level_rep v v' (fold_rows_n rows vslot (SZ.v vl)) c (SZ.v half);
    fold_rows_n_step rows vslot (SZ.v vl);
    n := half;
    l := SZ.add vl 1sz;
  };
  with vl. assert (R.pts_to l vl);
  assert (pure (SZ.v vl == 6));
  assert_norm (pow2 0 == 1);
  ()
}
#pop-options

/// The one row left is `tab[0, 64)`.
let row0 (vt: Seq.seq e) (rows: Seq.seq (Seq.seq e))
  : Lemma (requires flat_rep vt rows 1) (ensures row_d rows 0 == Seq.slice vt 0 64)
  = assert (Seq.equal (row_d rows 0) (Seq.slice vt 0 64))
