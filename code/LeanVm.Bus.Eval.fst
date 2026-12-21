module LeanVm.Bus.Eval

/// A block's form evaluated at a row of column values (`LeanVm.Bus.Forms.block_value`): each coordinate's form is
/// summed term by term from the generated data. The row is `cols[0, wd)`, read as `col_of`: zero past it.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Bus
open LeanVm.Bus.Laws
open LeanVm.Bus.Forms

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module R = Pulse.Lib.Reference
module LD = LeanVm.Spec.LayoutData
module D = LeanVm.Bus.Data

/// The row as a column function.
let colf (vc: Seq.seq e) (wd: nat) : nat -> e = col_of (if wd <= Seq.length vc then Seq.slice vc 0 wd else vc)

/// Column `j` of the row.
fn col_at (cols: A.array e) (wd: SZ.t) (j: U32.t) (#p: perm) (#vc: erased (Seq.seq e))
requires A.pts_to cols #p vc ** pure (SZ.v wd <= Seq.length vc /\ U32.v j < 255)
returns r: e
ensures A.pts_to cols #p vc ** pure (r == colf vc (SZ.v wd) (U32.v j))
{
  let jz = SZ.uint32_to_sizet j;
  if (SZ.lt jz wd) {
    A.pts_to_len cols;
    A.(cols.(jz))
  } else {
    zero
  }
}

/// A term's value: `c`, `c x_a` or `c x_a x_b`, 255 for no factor.
fn term_value (cols: A.array e) (wd: SZ.t) (k: SZ.t) (#p: perm) (#vc: erased (Seq.seq e))
requires A.pts_to cols #p vc ** pure (SZ.v wd <= Seq.length vc)
returns r: e
ensures A.pts_to cols #p vc **
  pure (r == term_val (colf vc (SZ.v wd)) (LD.lu32 LD.term_a (SZ.v k)) (LD.lu32 LD.term_b (SZ.v k))
                      (LD.le LD.term_c (SZ.v k)))
{
  let a = D.term_a k;
  let b = D.term_b k;
  let c = D.term_c k;
  if (U32.gte a 255ul) {
    c
  } else {
    let xa = col_at cols wd a;
    if (U32.gte b 255ul) {
      emul c xa
    } else {
      let xb = col_at cols wd b;
      emul (emul c xa) xb
    }
  }
}

#push-options "--z3rlimit 60"
/// Form `f` of the table set at the row: `form_evaluate (form_of f)`.
fn form_value (cols: A.array e) (wd: SZ.t) (f: SZ.t) (#p: perm) (#vc: erased (Seq.seq e))
requires A.pts_to cols #p vc ** pure (SZ.v wd <= Seq.length vc /\ SZ.v f < 1000)
returns r: e
ensures A.pts_to cols #p vc ** pure (r == form_evaluate (form_of (SZ.v f)) (colf vc (SZ.v wd)))
{
  form_of_eval (SZ.v f) (colf vc (SZ.v wd));
  LD.form_start_le (SZ.v f);
  LD.form_start_le (SZ.v f + 1);
  let base = SZ.uint32_to_sizet (D.form_start f);
  let next = SZ.uint32_to_sizet (D.form_start (SZ.add f 1sz));
  let n = (if SZ.gte next base then SZ.sub next base else 0sz);
  let mut acc = zero;
  let mut k = 0sz;
  while (let vk = !k; SZ.lt vk n)
  invariant exists* (vk: SZ.t) (vacc: e).
    R.pts_to k vk ** R.pts_to acc vacc ** A.pts_to cols #p vc **
    pure (SZ.v vk <= SZ.v n /\ vacc == coord_eval (colf vc (SZ.v wd)) (SZ.v base) (SZ.v vk))
  decreases (SZ.v n - SZ.v (!k))
  {
    let vk = !k;
    let t = term_value cols wd (SZ.add base vk);
    let vacc = !acc;
    acc := eadd vacc t;
    k := SZ.add vk 1sz;
  };
  !acc
}
#pop-options

/// A side's slot weight `get_d sw slot zero`: the sampled weights on push and pull, `[1]` on count.
fn side_weight (wts: A.array e) (side: SZ.t) (slot: SZ.t) (#p: perm) (#vw: erased (Seq.seq e))
requires A.pts_to wts #p vw ** pure (Seq.length vw == 16)
returns r: e
ensures A.pts_to wts #p vw ** pure (r == get_d (side_w vw (SZ.v side)) (SZ.v slot) zero)
{
  if (side = 2sz) {
    (if slot = 0sz then one else zero)
  } else if (SZ.lt slot 16sz) {
    A.(wts.(slot))
  } else {
    zero
  }
}

#push-options "--z3rlimit 100"
/// Block `b` of `side` at the row: `block_value side b (side_w vw side) (side_b beta side) (colf vc wd)`.
fn block_value_impl (wts: A.array e) (beta: e) (side b: SZ.t) (cols: A.array e) (wd: SZ.t)
                    (#pw: perm) (#vw: erased (Seq.seq e)) (#p: perm) (#vc: erased (Seq.seq e))
requires A.pts_to wts #pw vw ** A.pts_to cols #p vc **
         pure (Seq.length vw == 16 /\ SZ.v side < 3 /\ SZ.v wd <= Seq.length vc)
returns r: e
ensures A.pts_to wts #pw vw ** A.pts_to cols #p vc **
  pure (r == block_value (SZ.v side) (SZ.v b) (side_w vw (SZ.v side)) (side_b beta (SZ.v side)) (colf vc (SZ.v wd)))
{
  LD.side_le (SZ.v side) (SZ.v b);
  let first = SZ.uint32_to_sizet (D.first side b);
  let cnt = SZ.uint32_to_sizet (D.count side b);
  let sb = (if side = 2sz then zero else beta);
  let mut acc = sb;
  let mut j = 0sz;
  while (let vj = !j; SZ.lt vj cnt)
  invariant exists* (vj: SZ.t) (vacc: e).
    R.pts_to j vj ** R.pts_to acc vacc ** A.pts_to wts #pw vw ** A.pts_to cols #p vc **
    pure (SZ.v vj <= SZ.v cnt /\
          vacc == block_eval_n (coords (SZ.v side) (SZ.v b)) (side_w vw (SZ.v side)) (side_b beta (SZ.v side))
                    (colf vc (SZ.v wd)) (SZ.v vj))
  decreases (SZ.v cnt - SZ.v (!j))
  {
    let vj = !j;
    coord_index (SZ.v side) (SZ.v b) (SZ.v vj);
    let v = form_value cols wd (SZ.add first vj);
    let wj = side_weight wts side vj;
    let vacc = !acc;
    acc := eadd vacc (emul wj v);
    j := SZ.add vj 1sz;
  };
  !acc
}
#pop-options
