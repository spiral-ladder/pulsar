module LeanVm.Whir.Glue

/// The glued claims in memory and the sums over the opened rows: a non-final level's `batched`, the final level's
/// query check (`final_queries_ok`), and the glued weight the terminal check needs (`glued_weight`).
///
/// Glued level `l` keeps `λ` at `lam[l]`, its out-of-domain point at `oz[30 l]` and its queries at `gq[256 l]`; its
/// fold start, variable count and query count follow from `l` and the ladder (`LeanVm.Whir.Config`).

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.Program
open LeanVm.Spec.Whir
open LeanVm.Whir.Config
open LeanVm.Whir.World

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module ML = LeanVm.Spec.Multilinear
module MK = LeanVm.Merkle
module K = LeanVm.Whir.Kernels

/// {2 The glued claims}

/// The alphas after level `l`'s fold rounds, and the variables left.
let fs_of (l: nat) : nat = 4 * l + 6
let mu_of (log_n l: nat) : nat = sub log_n (fs_of l)

/// Total `index` and `slice`.
let gidx (s: Seq.seq e) (i: nat) : e = if i < Seq.length s then Seq.index s i else zero
let gsl (#a: Type) (s: Seq.seq a) (lo hi: nat) : Seq.seq a =
  if lo <= hi && hi <= Seq.length s then Seq.slice s lo hi else Seq.empty

let ood_of (voz: Seq.seq e) (log_n l: nat) : Seq.seq e = gsl voz (30 * l) (30 * l + mu_of log_n l)

let queries_of (vgq: Seq.seq U64.t) (log_n rate l: nat) : Seq.seq nat =
  MK.positions_nat (gsl vgq (256 * l) (256 * l + lqueries log_n rate l))

let eq_claim (log_n: nat) (vlam voz: Seq.seq e) (l: nat) : glued_claim =
  { scalar = gidx vlam l; fold_start = fs_of l; weight_at = ML.eq_eval (ood_of voz log_n l) }

let ind_claim (log_n rate: nat) (vlam: Seq.seq e) (vgq: Seq.seq U64.t) (l: nat) : glued_claim =
  let lam = gidx vlam l in
  { scalar = emul lam lam; fold_start = fs_of l;
    weight_at = induced_weight (mu_of log_n l) (queries_of vgq log_n rate l) (ML.powers lam (lqueries log_n rate l)) }

let glued_pair (log_n rate: nat) (vlam voz: Seq.seq e) (vgq: Seq.seq U64.t) (l: nat) : Seq.seq glued_claim =
  Seq.cons (eq_claim log_n vlam voz l) (Seq.create 1 (ind_claim log_n rate vlam vgq l))

/// The claims of the first `n` levels.
let rec glued_of (log_n rate: nat) (vlam voz: Seq.seq e) (vgq: Seq.seq U64.t) (n: nat)
  : Tot (Seq.seq glued_claim) (decreases n)
  = if n = 0 then Seq.empty
    else Seq.append (glued_of log_n rate vlam voz vgq (n - 1)) (glued_pair log_n rate vlam voz vgq (n - 1))

/// The slots below `n` agree.
let same_slots (log_n rate: nat) (vlam voz: Seq.seq e) (vgq: Seq.seq U64.t) (vlam' voz': Seq.seq e)
               (vgq': Seq.seq U64.t) (n: nat) : prop =
  forall (l: nat). l < n ==>
    gidx vlam l == gidx vlam' l /\ ood_of voz log_n l == ood_of voz' log_n l /\
    queries_of vgq log_n rate l == queries_of vgq' log_n rate l

let rec glued_frame (log_n rate: nat) (vlam voz: Seq.seq e) (vgq: Seq.seq U64.t) (vlam' voz': Seq.seq e)
                    (vgq': Seq.seq U64.t) (n: nat)
  : Lemma (requires same_slots log_n rate vlam voz vgq vlam' voz' vgq' n)
          (ensures glued_of log_n rate vlam voz vgq n == glued_of log_n rate vlam' voz' vgq' n)
          (decreases n)
  = if n = 0 then () else glued_frame log_n rate vlam voz vgq vlam' voz' vgq' (n - 1)

let slot_eq (#a: Type) (v v': Seq.seq a) (lo hi: nat)
  : Lemma (requires Seq.length v' == Seq.length v /\
                    (forall (k: nat). k < hi /\ k < Seq.length v ==> Seq.index v' k == Seq.index v k))
          (ensures gsl v lo hi == gsl v' lo hi)
  = if lo <= hi && hi <= Seq.length v then assert (Seq.equal (Seq.slice v lo hi) (Seq.slice v' lo hi))

/// The slots below `n` are unchanged when `lam`, `oz`, `gq` agree below `n`, `30 n`, `256 n`.
let same_slots_intro (log_n rate: nat) (vlam voz: Seq.seq e) (vgq: Seq.seq U64.t) (vlam' voz': Seq.seq e)
                     (vgq': Seq.seq U64.t) (n: nat)
  : Lemma (requires Seq.length vlam' == Seq.length vlam /\ Seq.length voz' == Seq.length voz /\
                    Seq.length vgq' == Seq.length vgq /\ log_n <= 30 /\
                    (forall (k: nat). k < n /\ k < Seq.length vlam ==> Seq.index vlam' k == Seq.index vlam k) /\
                    (forall (k: nat). k < 30 * n /\ k < Seq.length voz ==> Seq.index voz' k == Seq.index voz k) /\
                    (forall (k: nat). k < 256 * n /\ k < Seq.length vgq ==> Seq.index vgq' k == Seq.index vgq k))
          (ensures same_slots log_n rate vlam voz vgq vlam' voz' vgq' n)
  = let aux (l: nat)
      : Lemma (l < n ==> (gidx vlam l == gidx vlam' l /\ ood_of voz log_n l == ood_of voz' log_n l /\
                          queries_of vgq log_n rate l == queries_of vgq' log_n rate l)) =
      if l < n then begin
        let mu = mu_of log_n l in
        let nq = lqueries log_n rate l in
        slot_eq voz voz' (30 * l) (30 * l + mu);
        qc_bound (sub rate 1) (sub log_n 16) l;
        slot_eq vgq vgq' (256 * l) (256 * l + nq)
      end
    in
    FStar.Classical.forall_intro aux

/// {2 The glued weight}

let rec glued_weight_append (w: e) (g1 g2: Seq.seq glued_claim) (p: Seq.seq e)
  : Lemma (ensures glued_weight w (Seq.append g1 g2) p == glued_weight (glued_weight w g1 p) g2 p)
          (decreases Seq.length g1)
  = if Seq.length g1 = 0 then assert (Seq.equal (Seq.append g1 g2) g2)
    else begin
      let g = Seq.head g1 in
      assert (Seq.equal (Seq.tail (Seq.append g1 g2)) (Seq.append (Seq.tail g1) g2));
      glued_weight_append (eadd w (emul g.scalar (g.weight_at (drop g.fold_start p)))) (Seq.tail g1) g2 p
    end

/// Two claims.
let glued_weight_pair (w: e) (g0 g1: glued_claim) (p: Seq.seq e)
  : Lemma (glued_weight w (Seq.cons g0 (Seq.create 1 g1)) p ==
           eadd (eadd w (emul g0.scalar (g0.weight_at (drop g0.fold_start p))))
                (emul g1.scalar (g1.weight_at (drop g1.fold_start p))))
  = let gs = Seq.cons g0 (Seq.create 1 g1) in
    assert (Seq.head gs == g0);
    assert (Seq.equal (Seq.tail gs) (Seq.create 1 g1));
    assert (Seq.head (Seq.create 1 g1) == g1);
    assert (Seq.equal (Seq.tail (Seq.create 1 g1)) Seq.empty)

/// The scratch of the kernels: subspace roots, inverses and values, the novel basis, the roots' layer, the lanes of a
/// row, and the row.
noeq type kscr = {
  roots: A.array k;
  invs: A.array k;
  what: A.array k;
  basis: A.array k;
  layer: A.array k;
  lanes: A.array e;
  row: A.array U64.t;
}

let kscratch (t: kscr) : slprop =
  exists* (vr vi vw vb vl: Seq.seq k) (vla: Seq.seq e) (vro: Seq.seq U64.t).
    A.pts_to t.roots vr ** A.pts_to t.invs vi ** A.pts_to t.what vw ** A.pts_to t.basis vb **
    A.pts_to t.layer vl ** A.pts_to t.lanes vla ** A.pts_to t.row vro **
    pure (Seq.length vr == 31 /\ Seq.length vi == 31 /\ Seq.length vw == 31 /\ Seq.length vb == 128 /\
          Seq.length vl == 30 /\ Seq.length vla == 64 /\ Seq.length vro == 64)

/// {2 Equality weight and induced weight}

#push-options "--z3rlimit 40"
/// `eq_eval a[ao, ao + n) b[bo, bo + n)`.
fn eq_eval_at (a: A.array e) (ao: SZ.t) (b: A.array e) (bo n: SZ.t)
              (#pa #pb: perm) (#va #vb: erased (Seq.seq e))
requires A.pts_to a #pa va ** A.pts_to b #pb vb **
         pure (SZ.v ao + SZ.v n <= Seq.length va /\ SZ.v bo + SZ.v n <= Seq.length vb /\
               SZ.fits (SZ.v ao + SZ.v n) /\ SZ.fits (SZ.v bo + SZ.v n))
returns r: e
ensures A.pts_to a #pa va ** A.pts_to b #pb vb **
  pure (SZ.v ao + SZ.v n <= Seq.length va /\ SZ.v bo + SZ.v n <= Seq.length vb /\
        r == ML.eq_eval (Seq.slice va (SZ.v ao) (SZ.v ao + SZ.v n)) (Seq.slice vb (SZ.v bo) (SZ.v bo + SZ.v n)))
{
  let x : erased (Seq.seq e) = hide (Seq.slice va (SZ.v ao) (SZ.v ao + SZ.v n));
  let y : erased (Seq.seq e) = hide (Seq.slice vb (SZ.v bo) (SZ.v bo + SZ.v n));
  let mut acc = one;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi n)
  invariant exists* (vi: SZ.t) (vacc: e).
    R.pts_to i vi ** R.pts_to acc vacc ** A.pts_to a #pa va ** A.pts_to b #pb vb **
    pure (SZ.v vi <= SZ.v n /\ vacc == ML.eq_eval_n x y (SZ.v vi))
  decreases (SZ.v n - SZ.v (!i))
  {
    let vi = !i;
    let p = A.(a.(SZ.add ao vi));
    let q = A.(b.(SZ.add bo vi));
    let vacc = !acc;
    acc := emul vacc (eadd (eadd one p) q);
    i := SZ.add vi 1sz;
  };
  with vi. assert (R.pts_to i vi);
  assert (pure (SZ.v vi == SZ.v n));
  !acc
}
#pop-options

let induced_product_step (acc: e) (pt: Seq.seq k) (wt: Seq.seq k) (ps: Seq.seq e) (i: nat)
  : Lemma (requires i < Seq.length ps /\ i < Seq.length wt)
          (ensures induced_product acc (Seq.slice ps i (Seq.length ps)) (Seq.slice wt i (Seq.length wt)) ==
                   induced_product (emul acc (eadd one (emul (Seq.index ps i) (of_k (kadd 1uL (Seq.index wt i))))))
                                   (Seq.slice ps (i + 1) (Seq.length ps)) (Seq.slice wt (i + 1) (Seq.length wt)))
  = let a = Seq.slice ps i (Seq.length ps) in
    let b = Seq.slice wt i (Seq.length wt) in
    assert (Seq.head a == Seq.index ps i);
    assert (Seq.head b == Seq.index wt i);
    assert (Seq.equal (Seq.tail a) (Seq.slice ps (i + 1) (Seq.length ps)));
    assert (Seq.equal (Seq.tail b) (Seq.slice wt (i + 1) (Seq.length wt)))

#push-options "--z3rlimit 60"
/// `induced_product p0 b[bo, bo + n) what[0, nw)`.
fn induced_product_impl (p0: e) (b: A.array e) (bo n: SZ.t) (what: A.array k) (nw: SZ.t)
                        (#pb #pw: perm) (#vb: erased (Seq.seq e)) (#vw: erased (Seq.seq k))
requires A.pts_to b #pb vb ** A.pts_to what #pw vw **
         pure (SZ.v bo + SZ.v n <= Seq.length vb /\ SZ.v nw <= Seq.length vw /\ SZ.fits (SZ.v bo + SZ.v n))
returns r: e
ensures A.pts_to b #pb vb ** A.pts_to what #pw vw **
  pure (SZ.v bo + SZ.v n <= Seq.length vb /\ SZ.v nw <= Seq.length vw /\
        r == induced_product p0 (Seq.slice vb (SZ.v bo) (SZ.v bo + SZ.v n)) (Seq.slice vw 0 (SZ.v nw)))
{
  let ps : erased (Seq.seq e) = hide (Seq.slice vb (SZ.v bo) (SZ.v bo + SZ.v n));
  let ws : erased (Seq.seq k) = hide (Seq.slice vw 0 (SZ.v nw));
  assert (pure (Seq.equal (Seq.slice ps 0 (SZ.v n)) ps /\ Seq.equal (Seq.slice ws 0 (SZ.v nw)) ws));
  let m = (if SZ.lt n nw then n else nw);
  let mut acc = p0;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi m)
  invariant exists* (vi: SZ.t) (vacc: e).
    R.pts_to i vi ** R.pts_to acc vacc ** A.pts_to b #pb vb ** A.pts_to what #pw vw **
    pure (SZ.v vi <= SZ.v m /\
          induced_product p0 ps ws ==
          induced_product vacc (Seq.slice ps (SZ.v vi) (SZ.v n)) (Seq.slice ws (SZ.v vi) (SZ.v nw)))
  decreases (SZ.v m - SZ.v (!i))
  {
    let vi = !i;
    let vacc = !acc;
    induced_product_step vacc (Seq.empty #k) ws ps (SZ.v vi);
    let p = A.(b.(SZ.add bo vi));
    let x = A.(what.(vi));
    acc := emul vacc (eadd one (emul p (of_k (kadd 1uL x))));
    i := SZ.add vi 1sz;
  };
  with vi. assert (R.pts_to i vi);
  assert (pure (SZ.v vi == SZ.v m));
  assert (pure (Seq.length (Seq.slice ps (SZ.v vi) (SZ.v n)) == 0 \/ Seq.length (Seq.slice ws (SZ.v vi) (SZ.v nw)) == 0));
  !acc
}
#pop-options

/// A position as the polynomial with its bits.
let k_of_bits_u64 (x: U64.t) : Lemma (k_of_bits (U64.v x) == x) =
  FStar.Math.Lemmas.small_mod (U64.v x) (pow2 64)

let induced_sum_step (mu: nat) (acc: e) (wq: Seq.seq e) (qs: Seq.seq nat) (p: Seq.seq e) (i: nat)
  : Lemma (requires i < Seq.length wq /\ i < Seq.length qs)
          (ensures induced_sum mu acc (Seq.slice wq i (Seq.length wq)) (Seq.slice qs i (Seq.length qs)) p ==
                   induced_sum mu (eadd acc (induced_product (Seq.index wq i) p (subspace_at mu (k_of_bits (Seq.index qs i)))))
                               (Seq.slice wq (i + 1) (Seq.length wq)) (Seq.slice qs (i + 1) (Seq.length qs)) p)
  = let a = Seq.slice wq i (Seq.length wq) in
    let b = Seq.slice qs i (Seq.length qs) in
    assert (Seq.head a == Seq.index wq i);
    assert (Seq.head b == Seq.index qs i);
    assert (Seq.equal (Seq.tail a) (Seq.slice wq (i + 1) (Seq.length wq)));
    assert (Seq.equal (Seq.tail b) (Seq.slice qs (i + 1) (Seq.length qs)))

let rec powers_from_len (acc base: e) (n: nat) : Lemma (ensures Seq.length (ML.powers_from acc base n) == n) (decreases n) =
  if n = 0 then () else powers_from_len (emul acc base) base (n - 1)

let powers_step (wq lam: e) (pw: Seq.seq e) (m: pos)
  : Lemma (requires ML.powers_from wq lam m == pw)
          (ensures Seq.length pw == m /\ Seq.index pw 0 == wq /\
                   ML.powers_from (emul wq lam) lam (m - 1) == Seq.slice pw 1 m)
  = powers_from_len wq lam m;
    powers_from_len (emul wq lam) lam (m - 1);
    let rest = ML.powers_from (emul wq lam) lam (m - 1) in
    assert (pw == Seq.cons wq rest);
    assert (Seq.equal (Seq.slice (Seq.cons wq rest) 1 m) rest)

let powers_slice (pw: Seq.seq e) (i n: nat)
  : Lemma (requires i < n /\ Seq.length pw == n)
          (ensures Seq.slice (Seq.slice pw i n) 1 (n - i) == Seq.slice pw (i + 1) n /\
                   Seq.index (Seq.slice pw i n) 0 == Seq.index pw i)
  = assert (Seq.equal (Seq.slice (Seq.slice pw i n) 1 (n - i)) (Seq.slice pw (i + 1) n))

#push-options "--z3rlimit 100"
/// `induced_weight mu queries (powers lam nq) b[bo, bo + mu)`, the queries `gq[qo, qo + nq)`.
fn induced_slot (mu: SZ.t) (lam: e) (gq: A.array U64.t) (qo nq: SZ.t) (b: A.array e) (bo: SZ.t) (t: kscr)
                (#pq #pb: perm) (#vgq: erased (Seq.seq U64.t)) (#vb: erased (Seq.seq e))
requires kscratch t ** A.pts_to gq #pq vgq ** A.pts_to b #pb vb **
         pure (SZ.v mu <= 30 /\ SZ.v qo + SZ.v nq <= Seq.length vgq /\ SZ.v bo + SZ.v mu <= Seq.length vb /\
               SZ.fits (SZ.v qo + SZ.v nq) /\ SZ.fits (SZ.v bo + SZ.v mu))
returns r: e
ensures kscratch t ** A.pts_to gq #pq vgq ** A.pts_to b #pb vb **
  pure (SZ.v qo + SZ.v nq <= Seq.length vgq /\ SZ.v bo + SZ.v mu <= Seq.length vb /\
        r == induced_weight (SZ.v mu) (MK.positions_nat (Seq.slice vgq (SZ.v qo) (SZ.v qo + SZ.v nq)))
                            (ML.powers lam (SZ.v nq)) (Seq.slice vb (SZ.v bo) (SZ.v bo + SZ.v mu)))
{
  unfold (kscratch t);
  K.subspace_impl mu t.roots t.invs t.layer;
  let qs : erased (Seq.seq nat) = hide (MK.positions_nat (Seq.slice vgq (SZ.v qo) (SZ.v qo + SZ.v nq)));
  let wq : erased (Seq.seq e) = hide (ML.powers lam (SZ.v nq));
  let p : erased (Seq.seq e) = hide (Seq.slice vb (SZ.v bo) (SZ.v bo + SZ.v mu));
  powers_from_len one lam (SZ.v nq);
  assert (pure (Seq.equal (Seq.slice wq 0 (SZ.v nq)) wq /\ Seq.equal (Seq.slice qs 0 (SZ.v nq)) qs));
  let mut acc = zero;
  let mut w = one;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi nq)
  invariant exists* (vi: SZ.t) (vacc vw: e) (vr vin vwh: Seq.seq k).
    R.pts_to i vi ** R.pts_to acc vacc ** R.pts_to w vw ** A.pts_to gq #pq vgq ** A.pts_to b #pb vb **
    A.pts_to t.roots vr ** A.pts_to t.invs vin ** A.pts_to t.what vwh **
    pure (SZ.v vi <= SZ.v nq /\ K.subspace_ready (SZ.v mu) vr vin /\ Seq.length vwh == 31 /\
          Seq.length wq == SZ.v nq /\ Seq.length qs == SZ.v nq /\
          ML.powers_from vw lam (SZ.v nq - SZ.v vi) == Seq.slice wq (SZ.v vi) (SZ.v nq) /\
          induced_sum (SZ.v mu) zero wq qs p ==
          induced_sum (SZ.v mu) vacc (Seq.slice wq (SZ.v vi) (SZ.v nq)) (Seq.slice qs (SZ.v vi) (SZ.v nq)) p)
  decreases (SZ.v nq - SZ.v (!i))
  {
    let vi = !i;
    let vacc = !acc;
    let vw = !w;
    let x = A.(gq.(SZ.add qo vi));
    k_of_bits_u64 x;
    assert (pure (Seq.index qs (SZ.v vi) == U64.v x));
    powers_step vw lam (Seq.slice wq (SZ.v vi) (SZ.v nq)) (SZ.v nq - SZ.v vi);
    powers_slice wq (SZ.v vi) (SZ.v nq);
    induced_sum_step (SZ.v mu) vacc wq qs p (SZ.v vi);
    K.subspace_at_impl mu t.roots t.invs x t.what;
    with vwh. assert (A.pts_to t.what vwh);
    let pr = induced_product_impl vw b bo mu t.what (SZ.add mu 1sz);
    acc := eadd vacc pr;
    w := emul vw lam;
    i := SZ.add vi 1sz;
  };
  with vi. assert (R.pts_to i vi);
  assert (pure (SZ.v vi == SZ.v nq));
  fold (kscratch t);
  !acc
}
#pop-options
