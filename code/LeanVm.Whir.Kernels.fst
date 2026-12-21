module LeanVm.Whir.Kernels

/// The field kernels of the WHIR opening, each proved equal to its `LeanVm.Spec.Whir` function: the subspace
/// polynomials (`subspaceRoots`, `subspaceAt`), `novelEval`, `foldRow`, the query positions of one sample, and the
/// induced weight.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.Whir

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module ML = LeanVm.Spec.Multilinear
module M = FStar.Math.Lemmas

/// {2 Subspace roots}

let rec roots_aux_len (n: nat) (last: k) (layer: Seq.seq k)
  : Lemma (requires Seq.length layer == n) (ensures Seq.length (subspace_roots_aux n last layer) == n) (decreases n)
  = if n = 0 then ()
    else begin
      let next = square_shift last layer in
      roots_aux_len (n - 1) (Seq.index next 0) (Seq.tail next)
    end

/// One layer: square-and-shift `cur`, pop its first entry as the next root.
let roots_step (vr vl': Seq.seq k) (i mu: nat) (last: k) (cur: Seq.seq k)
  : Lemma (requires i < mu /\ mu <= 30 /\ Seq.length vr == 31 /\ Seq.length vl' == 30 /\ Seq.length cur == mu - i /\
                    Seq.slice vl' i mu == square_shift last cur)
          (ensures Seq.append (Seq.slice vr 1 (i + 1)) (subspace_roots_aux (mu - i) last cur) ==
                   Seq.append (Seq.slice (Seq.upd vr (i + 1) (Seq.index vl' i)) 1 (i + 2))
                              (subspace_roots_aux (mu - i - 1) (Seq.index vl' i) (Seq.slice vl' (i + 1) mu)))
  = let next = square_shift last cur in
    assert (Seq.index next 0 == Seq.index vl' i);
    assert (Seq.equal (Seq.tail next) (Seq.slice vl' (i + 1) mu));
    let rest = subspace_roots_aux (mu - i - 1) (Seq.index vl' i) (Seq.slice vl' (i + 1) mu) in
    assert (subspace_roots_aux (mu - i) last cur == Seq.cons (Seq.index vl' i) rest);
    let vr' = Seq.upd vr (i + 1) (Seq.index vl' i) in
    assert (Seq.equal (Seq.slice vr' 1 (i + 2)) (Seq.snoc (Seq.slice vr 1 (i + 1)) (Seq.index vl' i)));
    assert (Seq.equal (Seq.append (Seq.slice vr 1 (i + 1)) (Seq.cons (Seq.index vl' i) rest))
                      (Seq.append (Seq.snoc (Seq.slice vr 1 (i + 1)) (Seq.index vl' i)) rest))

let shift_layer (last: k) (vl vl': Seq.seq k) (i mu: nat)
  : Lemma (requires i <= mu /\ mu <= Seq.length vl /\ Seq.length vl' == Seq.length vl /\
                    (forall (j: nat). i <= j /\ j < mu ==>
                       Seq.index vl' j == kadd (kmul (Seq.index vl j) (Seq.index vl j)) (kmul last (Seq.index vl j))))
          (ensures Seq.slice vl' i mu == square_shift last (Seq.slice vl i mu))
  = assert (Seq.equal (Seq.slice vl' i mu) (square_shift last (Seq.slice vl i mu)))

/// `square_shift` in place on `layer[i, mu)`.
fn square_shift_impl (layer: A.array k) (i mu: SZ.t) (last: k) (#vl: erased (Seq.seq k))
requires A.pts_to layer vl ** pure (SZ.v i <= SZ.v mu /\ SZ.v mu <= Seq.length vl)
ensures exists* vl'. A.pts_to layer vl' **
  pure (Seq.length vl' == Seq.length vl /\ SZ.v i <= SZ.v mu /\ SZ.v mu <= Seq.length vl /\
        Seq.slice vl' (SZ.v i) (SZ.v mu) == square_shift last (Seq.slice vl (SZ.v i) (SZ.v mu)) /\
        (forall (j: nat). j < Seq.length vl /\ (j < SZ.v i \/ SZ.v mu <= j) ==> Seq.index vl' j == Seq.index vl j))
{
  let mut j = i;
  while (let vj = !j; SZ.lt vj mu)
  invariant exists* (vj: SZ.t) (vl1: Seq.seq k).
    R.pts_to j vj ** A.pts_to layer vl1 **
    pure (SZ.v i <= SZ.v vj /\ SZ.v vj <= SZ.v mu /\ Seq.length vl1 == Seq.length vl /\
          (forall (t: nat). SZ.v i <= t /\ t < SZ.v vj ==>
             Seq.index vl1 t == kadd (kmul (Seq.index vl t) (Seq.index vl t)) (kmul last (Seq.index vl t))) /\
          (forall (t: nat). t < Seq.length vl /\ (t < SZ.v i \/ SZ.v vj <= t) ==> Seq.index vl1 t == Seq.index vl t))
  decreases (SZ.v mu - SZ.v (!j))
  {
    let vj = !j;
    let v = A.(layer.(vj));
    A.(layer.(vj) <- kadd (kmul v v) (kmul last v));
    j := SZ.add vj 1sz;
  };
  with vj. assert (R.pts_to j vj);
  with vl1. assert (A.pts_to layer vl1);
  assert (pure (SZ.v vj == SZ.v mu));
  shift_layer last vl vl1 (SZ.v i) (SZ.v mu);
  assert (pure (Seq.slice vl1 (SZ.v i) (SZ.v mu) == square_shift last (Seq.slice vl (SZ.v i) (SZ.v mu))));
}

/// A small `size_t` as a `u32`.
let sz_u32 (x: SZ.t { SZ.v x < pow2 32 }) : r: U32.t { U32.v r == SZ.v x } =
  M.small_mod (SZ.v x) (pow2 32);
  SZ.sizet_to_uint32 x

/// `K.ofBits (2^j)`, a single bit.
let bit_k (j: U32.t { U32.v j < 64 }) : r: k { r == k_of_bits (pow2 (U32.v j)) } =
  FStar.UInt.shift_left_value_lemma #64 1 (U32.v j);
  M.pow2_lt_compat 64 (U32.v j);
  M.small_mod (pow2 (U32.v j)) (pow2 64);
  U64.shift_left 1uL j

let first_layer_eq (vl: Seq.seq k) (mu: nat)
  : Lemma (requires mu <= Seq.length vl /\
                    (forall (j: nat). j < mu ==> Seq.index vl j == k_of_bits (pow2 (j + 1))))
          (ensures Seq.slice vl 0 mu == first_layer mu)
  = assert (Seq.equal (Seq.slice vl 0 mu) (first_layer mu))

/// `layer[0, mu)` is `first_layer mu`.
fn first_layer_impl (layer: A.array k) (mu: SZ.t) (#vl: erased (Seq.seq k))
requires A.pts_to layer vl ** pure (SZ.v mu <= 30 /\ Seq.length vl == 30)
ensures exists* vl'. A.pts_to layer vl' **
  pure (Seq.length vl' == 30 /\ SZ.v mu <= 30 /\ Seq.slice vl' 0 (SZ.v mu) == first_layer (SZ.v mu))
{
  let mut j = 0sz;
  while (let vj = !j; SZ.lt vj mu)
  invariant exists* (vj: SZ.t) (vl1: Seq.seq k).
    R.pts_to j vj ** A.pts_to layer vl1 **
    pure (SZ.v vj <= SZ.v mu /\ Seq.length vl1 == 30 /\
          (forall (t: nat). t < SZ.v vj ==> Seq.index vl1 t == k_of_bits (pow2 (t + 1))))
  decreases (SZ.v mu - SZ.v (!j))
  {
    let vj = !j;
    assert_norm (pow2 32 == 4294967296);
    A.(layer.(vj) <- bit_k (U32.add (sz_u32 vj) 1ul));
    j := SZ.add vj 1sz;
  };
  with vj. assert (R.pts_to j vj);
  assert (pure (SZ.v vj == SZ.v mu));
  with vl1. assert (A.pts_to layer vl1);
  first_layer_eq vl1 (SZ.v mu);
  ()
}

/// The roots are ready for `subspaceAt mu`: `roots[0, mu]` are `subspace_roots mu` and `invs[j]` their inverses.
let subspace_ready (mu: nat) (vr vi: Seq.seq k) : prop =
  mu <= 30 /\ Seq.length vr == 31 /\ Seq.length vi == 31 /\
  Seq.slice vr 0 (mu + 1) == subspace_roots mu /\
  (forall (j: nat). j <= mu ==> Seq.index vi j == kinv (Seq.index vr j))

let roots_done (vr: Seq.seq k) (mu: nat)
  : Lemma (requires mu <= 30 /\ Seq.length vr == 31 /\ Seq.index vr 0 == 1uL /\
                    subspace_roots_aux mu 1uL (first_layer mu) ==
                    Seq.append (Seq.slice vr 1 (mu + 1)) (subspace_roots_aux 0 (Seq.index vr mu) Seq.empty))
          (ensures Seq.slice vr 0 (mu + 1) == subspace_roots mu)
  = assert (Seq.equal (Seq.append (Seq.slice vr 1 (mu + 1)) Seq.empty) (Seq.slice vr 1 (mu + 1)));
    assert (Seq.equal (Seq.slice vr 0 (mu + 1)) (Seq.cons 1uL (Seq.slice vr 1 (mu + 1))))

#push-options "--z3rlimit 80"
/// `subspace_roots mu` into `roots[0, mu]`; `layer` is scratch.
fn subspace_roots_impl (mu: SZ.t) (roots layer: A.array k) (#vr #vl: erased (Seq.seq k))
requires A.pts_to roots vr ** A.pts_to layer vl ** pure (SZ.v mu <= 30 /\ Seq.length vr == 31 /\ Seq.length vl == 30)
ensures exists* vr' vl'. A.pts_to roots vr' ** A.pts_to layer vl' **
  pure (Seq.length vr' == 31 /\ Seq.length vl' == 30 /\ SZ.v mu <= 30 /\
        Seq.slice vr' 0 (SZ.v mu + 1) == subspace_roots (SZ.v mu))
{
  first_layer_impl layer mu;
  A.(roots.(0sz) <- 1uL);
  with vr0 vl0. assert (A.pts_to roots vr0 ** A.pts_to layer vl0);
  assert (pure (Seq.equal (Seq.slice vr0 1 1) Seq.empty));
  assert (pure (Seq.equal (Seq.slice vl0 0 (SZ.v mu)) (first_layer (SZ.v mu))));
  assert (pure (Seq.equal (Seq.append (Seq.slice vr0 1 1) (subspace_roots_aux (SZ.v mu) 1uL (Seq.slice vl0 0 (SZ.v mu))))
                          (subspace_roots_aux (SZ.v mu) 1uL (first_layer (SZ.v mu)))));
  let mut last = 1uL;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi mu)
  invariant exists* (vi: SZ.t) (vlast: k) (vr1 vl1: Seq.seq k).
    R.pts_to i vi ** R.pts_to last vlast ** A.pts_to roots vr1 ** A.pts_to layer vl1 **
    pure (SZ.v vi <= SZ.v mu /\ Seq.length vr1 == 31 /\ Seq.length vl1 == 30 /\ Seq.index vr1 0 == 1uL /\
          (SZ.v vi > 0 ==> vlast == Seq.index vr1 (SZ.v vi)) /\
          subspace_roots_aux (SZ.v mu) 1uL (first_layer (SZ.v mu)) ==
          Seq.append (Seq.slice vr1 1 (SZ.v vi + 1))
                     (subspace_roots_aux (SZ.v mu - SZ.v vi) vlast (Seq.slice vl1 (SZ.v vi) (SZ.v mu))))
  decreases (SZ.v mu - SZ.v (!i))
  {
    let vi = !i;
    let vlast = !last;
    with vr1 vl1. assert (A.pts_to roots vr1 ** A.pts_to layer vl1);
    square_shift_impl layer vi mu vlast;
    with vl2. assert (A.pts_to layer vl2);
    let root = A.(layer.(vi));
    roots_step vr1 vl2 (SZ.v vi) (SZ.v mu) vlast (Seq.slice vl1 (SZ.v vi) (SZ.v mu));
    A.(roots.(SZ.add vi 1sz) <- root);
    last := root;
    i := SZ.add vi 1sz;
  };
  with vi. assert (R.pts_to i vi);
  assert (pure (SZ.v vi == SZ.v mu));
  with vr1. assert (A.pts_to roots vr1);
  roots_done vr1 (SZ.v mu);
  ()
}
#pop-options

/// `invs[j] = kinv roots[j]` for `j <= mu`.
fn inverses_impl (mu: SZ.t) (roots invs: A.array k) (#vr #vi: erased (Seq.seq k))
requires A.pts_to roots vr ** A.pts_to invs vi ** pure (SZ.v mu <= 30 /\ Seq.length vr == 31 /\ Seq.length vi == 31)
ensures exists* vi'. A.pts_to roots vr ** A.pts_to invs vi' **
  pure (Seq.length vi' == 31 /\ Seq.length vr == 31 /\ SZ.v mu <= 30 /\
        (forall (j: nat). j <= SZ.v mu ==> Seq.index vi' j == kinv (Seq.index vr j)))
{
  let mut j = 0sz;
  while (let vj = !j; SZ.lte vj mu)
  invariant exists* (vj: SZ.t) (vi1: Seq.seq k).
    R.pts_to j vj ** A.pts_to roots vr ** A.pts_to invs vi1 **
    pure (SZ.v vj <= SZ.v mu + 1 /\ Seq.length vi1 == 31 /\
          (forall (t: nat). t < SZ.v vj ==> Seq.index vi1 t == kinv (Seq.index vr t)))
  decreases (SZ.v mu + 1 - SZ.v (!j))
  {
    let vj = !j;
    let r = A.(roots.(vj));
    A.(invs.(vj) <- LeanVm.Inv.k_inv r);
    j := SZ.add vj 1sz;
  };
}

/// The subspace polynomials' roots and inverses for `subspaceAt mu`.
fn subspace_impl (mu: SZ.t) (roots invs layer: A.array k) (#vr #vi #vl: erased (Seq.seq k))
requires A.pts_to roots vr ** A.pts_to invs vi ** A.pts_to layer vl **
         pure (SZ.v mu <= 30 /\ Seq.length vr == 31 /\ Seq.length vi == 31 /\ Seq.length vl == 30)
ensures exists* vr' vi' vl'. A.pts_to roots vr' ** A.pts_to invs vi' ** A.pts_to layer vl' **
  pure (Seq.length vl' == 30 /\ subspace_ready (SZ.v mu) vr' vi')
{
  subspace_roots_impl mu roots layer;
  inverses_impl mu roots invs;
  ()
}

/// {2 `subspaceAt`}

let at_step (pairs: Seq.seq (k & k)) (i: nat { i < Seq.length pairs }) (b: k)
  : Lemma (subspace_at_aux (Seq.slice pairs i (Seq.length pairs)) b ==
           Seq.cons (kmul b (snd (Seq.index pairs i)))
                    (subspace_at_aux (Seq.slice pairs (i + 1) (Seq.length pairs))
                                     (kadd (kmul b b) (kmul (fst (Seq.index pairs i)) b))))
  = let sl = Seq.slice pairs i (Seq.length pairs) in
    assert (Seq.head sl == Seq.index pairs i);
    assert (Seq.equal (Seq.tail sl) (Seq.slice pairs (i + 1) (Seq.length pairs)))

let at_snoc (vw: Seq.seq k) (i: nat) (x: k) (rest: Seq.seq k)
  : Lemma (requires i < Seq.length vw)
          (ensures Seq.append (Seq.slice vw 0 i) (Seq.cons x rest) == Seq.append (Seq.slice (Seq.upd vw i x) 0 (i + 1)) rest)
  = assert (Seq.equal (Seq.slice (Seq.upd vw i x) 0 (i + 1)) (Seq.snoc (Seq.slice vw 0 i) x));
    assert (Seq.equal (Seq.append (Seq.slice vw 0 i) (Seq.cons x rest)) (Seq.append (Seq.snoc (Seq.slice vw 0 i) x) rest))

let at_pair_index (mu: nat) (vr vi: Seq.seq k) (j: nat)
  : Lemma (requires subspace_ready mu vr vi /\ j <= mu)
          (ensures Seq.length (at_pairs (subspace_roots mu)) == mu + 1 /\
                   Seq.index (at_pairs (subspace_roots mu)) j == (Seq.index vr j, Seq.index vi j))
  = assert (Seq.index (Seq.slice vr 0 (mu + 1)) j == Seq.index vr j)

#push-options "--z3rlimit 80"
/// `subspace_at mu x` into `what[0, mu]` (`mu + 1` values).
fn subspace_at_impl (mu: SZ.t) (roots invs: A.array k) (x: k) (what: A.array k)
                    (#pr #pi: perm) (#vr #vi #vw: erased (Seq.seq k))
requires A.pts_to roots #pr vr ** A.pts_to invs #pi vi ** A.pts_to what vw **
         pure (subspace_ready (SZ.v mu) vr vi /\ Seq.length vw == 31)
ensures exists* vw'. A.pts_to roots #pr vr ** A.pts_to invs #pi vi ** A.pts_to what vw' **
  pure (Seq.length vw' == 31 /\ SZ.v mu <= 30 /\ Seq.slice vw' 0 (SZ.v mu + 1) == subspace_at (SZ.v mu) x)
{
  let pairs : erased (Seq.seq (k & k)) = hide (at_pairs (subspace_roots (SZ.v mu)));
  at_pair_index (SZ.v mu) vr vi 0;
  let n = SZ.add mu 1sz;
  A.pts_to_len what;
  assert (pure (Seq.equal (Seq.slice vw 0 0) Seq.empty));
  assert (pure (Seq.equal (Seq.slice pairs 0 (SZ.v n)) pairs));
  assert (pure (Seq.equal (Seq.append (Seq.slice vw 0 0) (subspace_at_aux (Seq.slice pairs 0 (SZ.v n)) x))
                          (subspace_at (SZ.v mu) x)));
  let mut b = x;
  let mut i = 0sz;
  while (let vi' = !i; SZ.lt vi' n)
  invariant exists* (vi': SZ.t) (vb: k) (vw1: Seq.seq k).
    R.pts_to i vi' ** R.pts_to b vb ** A.pts_to roots #pr vr ** A.pts_to invs #pi vi ** A.pts_to what vw1 **
    pure (SZ.v vi' <= SZ.v n /\ Seq.length vw1 == 31 /\ Seq.length pairs == SZ.v n /\
          subspace_at (SZ.v mu) x ==
          Seq.append (Seq.slice vw1 0 (SZ.v vi')) (subspace_at_aux (Seq.slice pairs (SZ.v vi') (SZ.v n)) vb))
  decreases (SZ.v n - SZ.v (!i))
  {
    let vi' = !i;
    let vb = !b;
    with vw1. assert (A.pts_to what vw1);
    at_pair_index (SZ.v mu) vr vi (SZ.v vi');
    at_step pairs (SZ.v vi') vb;
    let root = A.(roots.(vi'));
    let inv = A.(invs.(vi'));
    at_snoc vw1 (SZ.v vi') (kmul vb inv)
      (subspace_at_aux (Seq.slice pairs (SZ.v vi' + 1) (SZ.v n)) (kadd (kmul vb vb) (kmul root vb)));
    A.(what.(vi') <- kmul vb inv);
    b := kadd (kmul vb vb) (kmul root vb);
    i := SZ.add vi' 1sz;
  };
  with vi'. assert (R.pts_to i vi');
  assert (pure (SZ.v vi' == SZ.v n));
  with vw1. assert (A.pts_to what vw1);
  assert (pure (Seq.equal (Seq.append (Seq.slice vw1 0 (SZ.v n)) Seq.empty) (Seq.slice vw1 0 (SZ.v n))));
}
#pop-options

/// {2 `novelEval`}

let novel_fold_step (count: nat) (vb: Seq.seq k) (len: nat) (vw: Seq.seq k) (i nw: nat)
  : Lemma (requires i < nw /\ nw <= Seq.length vw /\ len <= Seq.length vb)
          (ensures novel_fold count (Seq.slice vb 0 len) (Seq.slice vw i nw) ==
                   novel_fold count (novel_step count (Seq.slice vb 0 len) (Seq.index vw i)) (Seq.slice vw (i + 1) nw))
  = let sl = Seq.slice vw i nw in
    assert (Seq.head sl == Seq.index vw i);
    assert (Seq.equal (Seq.tail sl) (Seq.slice vw (i + 1) nw))

let novel_double (count: nat) (vb vb': Seq.seq k) (len: nat) (w: k)
  : Lemma (requires count > len /\ 2 * len <= Seq.length vb' /\ len <= Seq.length vb /\
                    (forall (t: nat). t < len ==> Seq.index vb' t == Seq.index vb t) /\
                    (forall (t: nat). t < len ==> Seq.index vb' (len + t) == kmul (Seq.index vb t) w))
          (ensures Seq.slice vb' 0 (2 * len) == novel_step count (Seq.slice vb 0 len) w)
  = assert (Seq.equal (Seq.slice vb' 0 (2 * len)) (novel_step count (Seq.slice vb 0 len) w))

/// `basis[len + j] = basis[j] w` for `j < len`.
fn double_impl (basis: A.array k) (len: SZ.t) (w: k) (#vb: erased (Seq.seq k))
requires A.pts_to basis vb ** pure (2 * SZ.v len <= Seq.length vb)
ensures exists* vb'. A.pts_to basis vb' **
  pure (Seq.length vb' == Seq.length vb /\ 2 * SZ.v len <= Seq.length vb /\
        (forall (t: nat). t < SZ.v len ==> Seq.index vb' t == Seq.index vb t) /\
        (forall (t: nat). t < SZ.v len ==> Seq.index vb' (SZ.v len + t) == kmul (Seq.index vb t) w))
{
  A.pts_to_len basis;
  let mut j = 0sz;
  while (let vj = !j; SZ.lt vj len)
  invariant exists* (vj: SZ.t) (vb1: Seq.seq k).
    R.pts_to j vj ** A.pts_to basis vb1 **
    pure (SZ.v vj <= SZ.v len /\ Seq.length vb1 == Seq.length vb /\
          (forall (t: nat). t < SZ.v len ==> Seq.index vb1 t == Seq.index vb t) /\
          (forall (t: nat). t < SZ.v vj ==> Seq.index vb1 (SZ.v len + t) == kmul (Seq.index vb t) w))
  decreases (SZ.v len - SZ.v (!j))
  {
    let vj = !j;
    let b = A.(basis.(vj));
    A.(basis.(SZ.add len vj) <- kmul b w);
    j := SZ.add vj 1sz;
  };
  with vj. assert (R.pts_to j vj);
  assert (pure (SZ.v vj == SZ.v len));
  ()
}

#push-options "--z3rlimit 80"
/// `novel_fold count [1] what[0, nw)` into `basis[0, len)`.
fn novel_basis_impl (count: SZ.t) (what: A.array k) (nw: SZ.t) (basis: A.array k)
                    (#pw: perm) (#vw: erased (Seq.seq k)) (#vb: erased (Seq.seq k))
requires A.pts_to what #pw vw ** A.pts_to basis vb **
         pure (SZ.v count <= 64 /\ SZ.v nw <= Seq.length vw /\ Seq.length vb == 128)
returns len: SZ.t
ensures exists* vb'. A.pts_to what #pw vw ** A.pts_to basis vb' **
  pure (Seq.length vb' == 128 /\ SZ.v len <= 128 /\ SZ.v nw <= Seq.length vw /\
        novel_fold (SZ.v count) (Seq.create 1 1uL) (Seq.slice vw 0 (SZ.v nw)) == Seq.slice vb' 0 (SZ.v len))
{
  A.(basis.(0sz) <- 1uL);
  with vb0. assert (A.pts_to basis vb0);
  assert (pure (Seq.equal (Seq.slice vb0 0 1) (Seq.create 1 1uL)));
  let mut len = 1sz;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi nw)
  invariant exists* (vi vlen: SZ.t) (vb1: Seq.seq k).
    R.pts_to i vi ** R.pts_to len vlen ** A.pts_to what #pw vw ** A.pts_to basis vb1 **
    pure (SZ.v vi <= SZ.v nw /\ SZ.v nw <= Seq.length vw /\ Seq.length vb1 == 128 /\ 1 <= SZ.v vlen /\
          (SZ.v vlen == 1 \/ SZ.v vlen < 2 * SZ.v count) /\
          novel_fold (SZ.v count) (Seq.create 1 1uL) (Seq.slice vw 0 (SZ.v nw)) ==
          novel_fold (SZ.v count) (Seq.slice vb1 0 (SZ.v vlen)) (Seq.slice vw (SZ.v vi) (SZ.v nw)))
  decreases (SZ.v nw - SZ.v (!i))
  {
    let vi = !i;
    let vlen = !len;
    with vb1. assert (A.pts_to basis vb1);
    let w = A.(what.(vi));
    novel_fold_step (SZ.v count) vb1 (SZ.v vlen) vw (SZ.v vi) (SZ.v nw);
    if (SZ.lt vlen count) {
      double_impl basis vlen w;
      with vb2. assert (A.pts_to basis vb2);
      novel_double (SZ.v count) vb1 vb2 (SZ.v vlen) w;
      len := SZ.add vlen vlen;
      i := SZ.add vi 1sz;
    } else {
      i := SZ.add vi 1sz;
    }
  };
  with vi. assert (R.pts_to i vi);
  assert (pure (SZ.v vi == SZ.v nw));
  with vb1. assert (A.pts_to basis vb1);
  with vlen. assert (R.pts_to len vlen);
  assert (pure (Seq.length (Seq.slice vw (SZ.v nw) (SZ.v nw)) == 0));
  !len
}
#pop-options

/// `sum_e` of a prefix, one more term.
let sum_prefix_step (xs: Seq.seq e) (c: nat { c < Seq.length xs })
  : Lemma (sum_e (Seq.slice xs 0 (c + 1)) == eadd (sum_e (Seq.slice xs 0 c)) (Seq.index xs c))
  = sum_from_snoc zero (Seq.slice xs 0 c) (Seq.index xs c);
    assert (Seq.equal (Seq.slice xs 0 (c + 1)) (Seq.snoc (Seq.slice xs 0 c) (Seq.index xs c)))

let sum_prefix_zero (xs: Seq.seq e) : Lemma (sum_e (Seq.slice xs 0 0) == zero) =
  assert (Seq.equal (Seq.slice xs 0 0) Seq.empty)

let sum_prefix_all (xs: Seq.seq e) : Lemma (sum_e (Seq.slice xs 0 (Seq.length xs)) == sum_e xs) =
  assert (Seq.equal (Seq.slice xs 0 (Seq.length xs)) xs)

#push-options "--z3rlimit 60"
/// `novel_eval coeffs[0, count) what[0, nw)`; `basis` (128) is scratch.
fn novel_eval_impl (coeffs: A.array e) (count: SZ.t) (what: A.array k) (nw: SZ.t) (basis: A.array k)
                   (#pc: perm) (#vc: erased (Seq.seq e)) (#pw: perm) (#vw: erased (Seq.seq k))
                   (#vb: erased (Seq.seq k))
requires A.pts_to coeffs #pc vc ** A.pts_to what #pw vw ** A.pts_to basis vb **
         pure (SZ.v count <= 64 /\ SZ.v count <= Seq.length vc /\ SZ.v nw <= Seq.length vw /\ Seq.length vb == 128)
returns r: e
ensures exists* vb'. A.pts_to coeffs #pc vc ** A.pts_to what #pw vw ** A.pts_to basis vb' **
  pure (Seq.length vb' == 128 /\ SZ.v count <= Seq.length vc /\ SZ.v nw <= Seq.length vw /\
        r == novel_eval (Seq.slice vc 0 (SZ.v count)) (Seq.slice vw 0 (SZ.v nw)))
{
  let len = novel_basis_impl count what nw basis;
  with vb1. assert (A.pts_to basis vb1);
  let n = (if SZ.lt count len then count else len);
  let cs : erased (Seq.seq e) = hide (Seq.slice vc 0 (SZ.v count));
  let nb : erased (Seq.seq k) = hide (novel_basis (Seq.slice vw 0 (SZ.v nw)) (SZ.v count));
  assert (pure (Seq.equal nb (Seq.slice vb1 0 (SZ.v n))));
  let terms : erased (Seq.seq e) = hide (mul_by_k cs nb);
  assert (pure (Seq.length terms == SZ.v n));
  sum_prefix_zero terms;
  let mut acc = zero;
  let mut c = 0sz;
  while (let vc' = !c; SZ.lt vc' n)
  invariant exists* (vc': SZ.t) (vacc: e).
    R.pts_to c vc' ** R.pts_to acc vacc ** A.pts_to coeffs #pc vc ** A.pts_to basis vb1 **
    pure (SZ.v vc' <= SZ.v n /\ vacc == sum_e (Seq.slice terms 0 (SZ.v vc')))
  decreases (SZ.v n - SZ.v (!c))
  {
    let vc' = !c;
    let vacc = !acc;
    sum_prefix_step terms (SZ.v vc');
    let p = A.(coeffs.(vc'));
    let b = A.(basis.(vc'));
    acc := eadd vacc (emul p (of_k b));
    c := SZ.add vc' 1sz;
  };
  with vc'. assert (R.pts_to c vc');
  assert (pure (SZ.v vc' == SZ.v n));
  sum_prefix_all terms;
  !acc
}
#pop-options

/// {2 `foldRow`}

let rec ext_row_index (w: Seq.seq k)
  : Lemma (ensures Seq.length (ext_row w) == Seq.length w / 2 /\
                   (forall (i: nat). i < Seq.length w / 2 ==>
                      Seq.index (ext_row w) i == e_of_limbs (Seq.index w (2 * i)) (Seq.index w (2 * i + 1))))
          (decreases Seq.length w)
  = if Seq.length w < 2 then ()
    else begin
      let rest = Seq.slice w 2 (Seq.length w) in
      ext_row_index rest;
      let f = ext_row w in
      assert (f == Seq.cons (e_of_limbs (Seq.index w 0) (Seq.index w 1)) (ext_row rest));
      let aux (i: nat { i < Seq.length w / 2 })
        : Lemma (Seq.index f i == e_of_limbs (Seq.index w (2 * i)) (Seq.index w (2 * i + 1))) =
        if i = 0 then () else begin
          assert (Seq.index f i == Seq.index (ext_row rest) (i - 1));
          assert (Seq.index rest (2 * (i - 1)) == Seq.index w (2 * i));
          assert (Seq.index rest (2 * (i - 1) + 1) == Seq.index w (2 * i + 1))
        end
      in
      FStar.Classical.forall_intro aux
    end

/// The lane of `fold_lanes` at `i`: `g + (α + β x) f`, with `ax = α + β x`.
let lane_at (ax: e) (v: Seq.seq e) (i: nat { 2 * i + 1 < Seq.length v }) : e =
  eadd (Seq.index v (2 * i + 1)) (emul ax (Seq.index v (2 * i)))

let rec fold_lanes_index (x: k) (round: fold_round) (v: Seq.seq e)
  : Lemma (ensures Seq.length (fold_lanes x round v) == Seq.length v / 2 /\
                   (forall (i: nat). i < Seq.length v / 2 ==>
                      Seq.index (fold_lanes x round v) i ==
                      lane_at (eadd round.alpha (emul round.beta (of_k x))) v i))
          (decreases Seq.length v)
  = if Seq.length v < 2 then ()
    else begin
      let ax = eadd round.alpha (emul round.beta (of_k x)) in
      let rest = Seq.slice v 2 (Seq.length v) in
      fold_lanes_index x round rest;
      let f = fold_lanes x round v in
      assert (f == Seq.cons (lane_at ax v 0) (fold_lanes x round rest));
      let aux (i: nat { i < Seq.length v / 2 }) : Lemma (Seq.index f i == lane_at ax v i) =
        if i = 0 then () else begin
          assert (Seq.index f i == Seq.index (fold_lanes x round rest) (i - 1));
          assert (2 * (i - 1) + 2 == 2 * i);
          assert (Seq.index rest (2 * (i - 1)) == Seq.index v (2 * i));
          assert (Seq.index rest (2 * (i - 1) + 1) == Seq.index v (2 * i + 1))
        end
      in
      FStar.Classical.forall_intro aux
    end

let load_done0 (vrow: Seq.seq U64.t) (vl: Seq.seq e) (w: nat)
  : Lemma (requires w <= Seq.length vrow /\ w <= Seq.length vl /\
                    (forall (i: nat). i < w ==> Seq.index vl i == of_k (Seq.index vrow (w - 1 - i))))
          (ensures Seq.slice vl 0 w == lanes_of 0 (Seq.slice vrow 0 w))
  = assert (Seq.equal (Seq.slice vl 0 w) (lanes_of 0 (Seq.slice vrow 0 w)))

let load_done1 (index: nat) (vrow: Seq.seq U64.t) (vl: Seq.seq e) (w: nat)
  : Lemma (requires index > 0 /\ w <= Seq.length vrow /\ w / 2 <= Seq.length vl /\
                    (forall (i: nat). i < w / 2 ==>
                       Seq.index vl i == e_of_limbs (Seq.index vrow (2 * i)) (Seq.index vrow (2 * i + 1))))
          (ensures Seq.slice vl 0 (w / 2) == lanes_of index (Seq.slice vrow 0 w))
  = let row = Seq.slice vrow 0 w in
    ext_row_index row;
    assert (lanes_of index row == ext_row row);
    let aux (i: nat { i < w / 2 }) : Lemma (Seq.index (Seq.slice vl 0 (w / 2)) i == Seq.index (ext_row row) i) =
      assert (Seq.index row (2 * i) == Seq.index vrow (2 * i));
      assert (Seq.index row (2 * i + 1) == Seq.index vrow (2 * i + 1))
    in
    FStar.Classical.forall_intro aux;
    assert (Seq.equal (Seq.slice vl 0 (w / 2)) (ext_row row))

#push-options "--z3rlimit 60"
/// `lanes_of index row[0, w)` into `lanes[0, len)`.
fn load_lanes (index: SZ.t) (row: A.array U64.t) (w: SZ.t) (lanes: A.array e)
              (#pr: perm) (#vrow: erased (Seq.seq U64.t)) (#vl: erased (Seq.seq e))
requires A.pts_to row #pr vrow ** A.pts_to lanes vl ** pure (SZ.v w <= Seq.length vrow /\ SZ.v w <= Seq.length vl)
returns len: SZ.t
ensures exists* vl'. A.pts_to row #pr vrow ** A.pts_to lanes vl' **
  pure (Seq.length vl' == Seq.length vl /\ SZ.v len <= SZ.v w /\ SZ.v w <= Seq.length vrow /\ SZ.v w <= Seq.length vl /\
        Seq.slice vl' 0 (SZ.v len) == lanes_of (SZ.v index) (Seq.slice vrow 0 (SZ.v w)))
{
  A.pts_to_len lanes;
  if (index = 0sz) {
    let mut i = 0sz;
    while (let vi = !i; SZ.lt vi w)
    invariant exists* (vi: SZ.t) (vl1: Seq.seq e).
      R.pts_to i vi ** A.pts_to row #pr vrow ** A.pts_to lanes vl1 **
      pure (SZ.v vi <= SZ.v w /\ Seq.length vl1 == Seq.length vl /\
            (forall (t: nat). t < SZ.v vi ==> Seq.index vl1 t == of_k (Seq.index vrow (SZ.v w - 1 - t))))
    decreases (SZ.v w - SZ.v (!i))
    {
      let vi = !i;
      let x = A.(row.(SZ.sub (SZ.sub w 1sz) vi));
      A.(lanes.(vi) <- of_k x);
      i := SZ.add vi 1sz;
    };
    with vi. assert (R.pts_to i vi);
    assert (pure (SZ.v vi == SZ.v w));
    with vl1. assert (A.pts_to lanes vl1);
    load_done0 vrow vl1 (SZ.v w);
    w
  } else {
    let h = SZ.div w 2sz;
    let mut i = 0sz;
    while (let vi = !i; SZ.lt vi h)
    invariant exists* (vi: SZ.t) (vl1: Seq.seq e).
      R.pts_to i vi ** A.pts_to row #pr vrow ** A.pts_to lanes vl1 **
      pure (SZ.v vi <= SZ.v h /\ Seq.length vl1 == Seq.length vl /\
            (forall (t: nat). t < SZ.v vi ==>
               Seq.index vl1 t == e_of_limbs (Seq.index vrow (2 * t)) (Seq.index vrow (2 * t + 1))))
    decreases (SZ.v h - SZ.v (!i))
    {
      let vi = !i;
      let j = SZ.add vi vi;
      let a = A.(row.(j));
      let b = A.(row.(SZ.add j 1sz));
      A.(lanes.(vi) <- e_of_limbs a b);
      i := SZ.add vi 1sz;
    };
    with vi. assert (R.pts_to i vi);
    assert (pure (SZ.v vi == SZ.v h));
    with vl1. assert (A.pts_to lanes vl1);
    load_done1 (SZ.v index) vrow vl1 (SZ.v w);
    h
  }
}
#pop-options

let fold_lanes_done (x: k) (round: fold_round) (prev vo: Seq.seq e) (h: nat)
  : Lemma (requires Seq.length prev / 2 == h /\ h <= Seq.length vo /\
                    (forall (u: nat). u < h ==> Seq.index vo u == lane_at (eadd round.alpha (emul round.beta (of_k x))) prev u))
          (ensures Seq.slice vo 0 h == fold_lanes x round prev)
  = fold_lanes_index x round prev;
    assert (Seq.equal (Seq.slice vo 0 h) (fold_lanes x round prev))

#push-options "--z3rlimit 80"
/// One fold round in place: `lanes[0, len)` folds into `lanes[0, len / 2)`.
fn fold_lanes_impl (lanes: A.array e) (len: SZ.t) (ax: e) (x: erased k) (round: erased fold_round)
                   (#vl: erased (Seq.seq e))
requires A.pts_to lanes vl **
         pure (SZ.v len <= Seq.length vl /\ ax == eadd round.alpha (emul round.beta (of_k x)))
returns h: SZ.t
ensures exists* vl'. A.pts_to lanes vl' **
  pure (Seq.length vl' == Seq.length vl /\ SZ.v len <= Seq.length vl /\ SZ.v h == SZ.v len / 2 /\
        Seq.slice vl' 0 (SZ.v h) == fold_lanes x round (Seq.slice vl 0 (SZ.v len)))
{
  A.pts_to_len lanes;
  let prev : erased (Seq.seq e) = hide (Seq.slice vl 0 (SZ.v len));
  let h = SZ.div len 2sz;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi h)
  invariant exists* (vi: SZ.t) (vo: Seq.seq e).
    R.pts_to i vi ** A.pts_to lanes vo **
    pure (SZ.v vi <= SZ.v h /\ Seq.length vo == Seq.length vl /\
          (forall (u: nat). u < SZ.v vi ==> Seq.index vo u == lane_at ax prev u) /\
          (forall (u: nat). 2 * SZ.v vi <= u /\ u < SZ.v len ==> Seq.index vo u == Seq.index prev u))
  decreases (SZ.v h - SZ.v (!i))
  {
    let vi = !i;
    let j = SZ.add vi vi;
    let f = A.(lanes.(j));
    let g = A.(lanes.(SZ.add j 1sz));
    A.(lanes.(vi) <- eadd g (emul ax f));
    i := SZ.add vi 1sz;
  };
  with vi. assert (R.pts_to i vi);
  assert (pure (SZ.v vi == SZ.v h));
  with vo. assert (A.pts_to lanes vo);
  fold_lanes_done x round prev vo (SZ.v h);
  h
}
#pop-options

/// The rounds are `(ra[i], rb[i])` for `i < nr`.
let rounds_rep (vra vrb: Seq.seq e) (nr: nat) (rounds: Seq.seq fold_round) : prop =
  Seq.length rounds == nr /\ nr <= Seq.length vra /\ nr <= Seq.length vrb /\
  (forall (i: nat). i < nr ==> Seq.index rounds i == { alpha = Seq.index vra i; beta = Seq.index vrb i })

let fold_all_step (x: k) (v: Seq.seq e) (rounds: Seq.seq fold_round) (r: nat { r < Seq.length rounds })
  : Lemma (fold_all x v (Seq.slice rounds r (Seq.length rounds)) ==
           fold_all x (fold_lanes x (Seq.index rounds r) v) (Seq.slice rounds (r + 1) (Seq.length rounds)))
  = let sl = Seq.slice rounds r (Seq.length rounds) in
    assert (Seq.head sl == Seq.index rounds r);
    assert (Seq.equal (Seq.tail sl) (Seq.slice rounds (r + 1) (Seq.length rounds)))

#push-options "--z3rlimit 80"
/// `fold_row lanes[0, len) x rounds`; `lanes` is overwritten.
fn fold_all_impl (lanes: A.array e) (len: SZ.t) (x: k) (ra rb: A.array e) (nr: SZ.t)
                 (#vl: erased (Seq.seq e)) (#pa #pb: perm) (#vra #vrb: erased (Seq.seq e))
                 (#rounds: erased (Seq.seq fold_round))
requires A.pts_to lanes vl ** A.pts_to ra #pa vra ** A.pts_to rb #pb vrb **
         pure (SZ.v len <= Seq.length vl /\ rounds_rep vra vrb (SZ.v nr) rounds)
returns r: e
ensures exists* vl'. A.pts_to lanes vl' ** A.pts_to ra #pa vra ** A.pts_to rb #pb vrb **
  pure (Seq.length vl' == Seq.length vl /\ SZ.v len <= Seq.length vl /\
        r == fold_row (Seq.slice vl 0 (SZ.v len)) x rounds)
{
  A.pts_to_len lanes;
  assert (pure (Seq.equal (Seq.slice rounds 0 (SZ.v nr)) rounds));
  let mut l = len;
  let mut ri = 0sz;
  while (let vri = !ri; SZ.lt vri nr)
  invariant exists* (vri vl': SZ.t) (vo: Seq.seq e).
    R.pts_to ri vri ** R.pts_to l vl' ** A.pts_to lanes vo ** A.pts_to ra #pa vra ** A.pts_to rb #pb vrb **
    pure (SZ.v vri <= SZ.v nr /\ Seq.length vo == Seq.length vl /\ SZ.v vl' <= Seq.length vo /\
          fold_all x (Seq.slice vl 0 (SZ.v len)) rounds ==
          fold_all x (Seq.slice vo 0 (SZ.v vl')) (Seq.slice rounds (SZ.v vri) (SZ.v nr)))
  decreases (SZ.v nr - SZ.v (!ri))
  {
    let vri = !ri;
    let vl' = !l;
    with vo. assert (A.pts_to lanes vo);
    let alpha = A.(ra.(vri));
    let beta = A.(rb.(vri));
    fold_all_step x (Seq.slice vo 0 (SZ.v vl')) rounds (SZ.v vri);
    let h = fold_lanes_impl lanes vl' (eadd alpha (emul beta (of_k x))) x (Seq.index rounds (SZ.v vri));
    l := h;
    ri := SZ.add vri 1sz;
  };
  with vri. assert (R.pts_to ri vri);
  assert (pure (SZ.v vri == SZ.v nr));
  with vo. assert (A.pts_to lanes vo);
  let vl' = !l;
  assert (pure (Seq.length (Seq.slice rounds (SZ.v nr) (SZ.v nr)) == 0));
  if (vl' = 0sz) { zero } else { A.(lanes.(0sz)) }
}
#pop-options
