module LeanVm.Whir.Sums

/// The sums over the opened rows and the glued claims: a non-final level's `batched`, the final level's
/// `final_queries_ok`, and the glued weight the terminal check needs.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.Program
open LeanVm.Spec.Whir
open LeanVm.Whir.Config
open LeanVm.Whir.World
open LeanVm.Whir.Glue

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module ML = LeanVm.Spec.Multilinear
module MK = LeanVm.Merkle
module K = LeanVm.Whir.Kernels

/// {2 The glued weight}

let drop_slice (vpt: Seq.seq e) (fs n: nat)
  : Lemma (requires fs <= n /\ n <= Seq.length vpt)
          (ensures drop fs (Seq.slice vpt 0 n) == Seq.slice vpt fs n)
  = assert (Seq.equal (drop fs (Seq.slice vpt 0 n)) (Seq.slice vpt fs n))

#push-options "--z3rlimit 60"
/// One more glued level.
let glued_step (log_n rate: nat) (vlam voz: Seq.seq e) (vgq: Seq.seq U64.t) (vpt: Seq.seq e) (b0 acc: e) (l: nat)
               (eqv indv: e)
  : Lemma (requires log_n <= Seq.length vpt /\ fs_of l <= log_n /\
                    acc == glued_weight b0 (glued_of log_n rate vlam voz vgq l) (Seq.slice vpt 0 log_n) /\
                    eqv == ML.eq_eval (ood_of voz log_n l) (Seq.slice vpt (fs_of l) log_n) /\
                    indv == induced_weight (mu_of log_n l) (queries_of vgq log_n rate l)
                              (ML.powers (gidx vlam l) (lqueries log_n rate l)) (Seq.slice vpt (fs_of l) log_n))
          (ensures glued_weight b0 (glued_of log_n rate vlam voz vgq (l + 1)) (Seq.slice vpt 0 log_n) ==
                   eadd (eadd acc (emul (gidx vlam l) eqv)) (emul (emul (gidx vlam l) (gidx vlam l)) indv))
  = let p = Seq.slice vpt 0 log_n in
    glued_weight_append b0 (glued_of log_n rate vlam voz vgq l) (glued_pair log_n rate vlam voz vgq l) p;
    glued_weight_pair acc (eq_claim log_n vlam voz l) (ind_claim log_n rate vlam vgq l) p;
    drop_slice vpt (fs_of l) log_n
#pop-options

#push-options "--z3rlimit 100"
/// `glued_weight b0 (glued_of ... nl) pt[0, log_n)`: the weight of the glued claims at the terminal point, from
/// `b0`.
fn glued_weight_impl (log_n rate nl: SZ.t) (b0: e) (pt lam oz: A.array e) (gq: A.array U64.t) (t: kscr)
                     (#ppt #plam #poz #pgq: perm) (#vpt #vlam #voz: erased (Seq.seq e)) (#vgq: erased (Seq.seq U64.t))
requires kscratch t ** A.pts_to pt #ppt vpt ** A.pts_to lam #plam vlam ** A.pts_to oz #poz voz ** A.pts_to gq #pgq vgq **
         pure (admissible (SZ.v log_n) (SZ.v rate) /\ SZ.v nl < n_levels (SZ.v log_n) /\ Seq.length vpt == 30 /\
               Seq.length vlam == 5 /\ Seq.length voz == 150 /\ Seq.length vgq == 1536)
returns r: e
ensures kscratch t ** A.pts_to pt #ppt vpt ** A.pts_to lam #plam vlam ** A.pts_to oz #poz voz ** A.pts_to gq #pgq vgq **
  pure (SZ.v log_n <= Seq.length vpt /\
        r == glued_weight b0 (glued_of (SZ.v log_n) (SZ.v rate) vlam voz vgq (SZ.v nl)) (Seq.slice vpt 0 (SZ.v log_n)))
{
  let mut acc = b0;
  let mut l = 0sz;
  while (let vl = !l; SZ.lt vl nl)
  invariant exists* (vl: SZ.t) (vacc: e).
    R.pts_to l vl ** R.pts_to acc vacc ** kscratch t **
    A.pts_to pt #ppt vpt ** A.pts_to lam #plam vlam ** A.pts_to oz #poz voz ** A.pts_to gq #pgq vgq **
    pure (SZ.v vl <= SZ.v nl /\
          vacc == glued_weight b0 (glued_of (SZ.v log_n) (SZ.v rate) vlam voz vgq (SZ.v vl)) (Seq.slice vpt 0 (SZ.v log_n)))
  decreases (SZ.v nl - SZ.v (!l))
  {
    let vl = !l;
    let vacc = !acc;
    level_bounds (SZ.v log_n) (SZ.v rate) (SZ.v vl);
    let fs = SZ.add (SZ.mul 4sz vl) 6sz;
    let mu = SZ.sub log_n fs;
    let eqv = eq_eval_at oz (SZ.mul 30sz vl) pt fs mu;
    let nq = qc_impl (SZ.sub rate 1sz) (SZ.sub log_n 16sz) vl;
    let lm = A.(lam.(vl));
    let indv = induced_slot mu lm gq (SZ.mul 256sz vl) nq pt fs t;
    glued_step (SZ.v log_n) (SZ.v rate) vlam voz vgq vpt b0 vacc (SZ.v vl) eqv indv;
    acc := eadd (eadd vacc (emul lm eqv)) (emul (emul lm lm) indv);
    l := SZ.add vl 1sz;
  };
  with vl. assert (R.pts_to l vl);
  assert (pure (SZ.v vl == SZ.v nl));
  !acc
}
#pop-options

/// {2 `batched`}

let bterm (index mu: nat) (high: Seq.seq e) (rounds: Seq.seq fold_round) (qs: Seq.seq nat)
          (ws: Seq.seq (Seq.seq k)) (qw: Seq.seq e) (i: nat) : e =
  if i < Seq.length qs && i < Seq.length ws && i < Seq.length qw
  then batched_term index mu high rounds (Seq.index qs i) (Seq.index ws i) (Seq.index qw i)
  else zero

let bterms (index mu: nat) (high: Seq.seq e) (rounds: Seq.seq fold_round) (qs: Seq.seq nat)
           (ws: Seq.seq (Seq.seq k)) (qw: Seq.seq e) (n: nat) : Seq.seq e =
  Seq.init n (bterm index mu high rounds qs ws qw)

let sum_e_ext (s1 s2: Seq.seq e) : Lemma (requires Seq.equal s1 s2) (ensures sum_e s1 == sum_e s2) =
  Seq.lemma_eq_elim s1 s2

let batched_sum (index mu: nat) (high: Seq.seq e) (rounds: Seq.seq fold_round) (qs: Seq.seq nat)
                (ws: Seq.seq (Seq.seq k)) (qw: Seq.seq e) (n: nat)
  : Lemma (requires Seq.length qs == n /\ Seq.length ws == n /\ Seq.length qw == n)
          (ensures batched index mu high rounds qs ws qw == sum_e (bterms index mu high rounds qs ws qw n))
  = FStar.Classical.forall_intro_2 (FStar.Classical.move_requires_2 sum_e_ext);
    assert (forall (s1 s2: Seq.seq e). {:pattern (sum_e s1); (sum_e s2)} Seq.equal s1 s2 ==> sum_e s1 == sum_e s2);
    assert (batched index mu high rounds qs ws qw == sum_e (bterms index mu high rounds qs ws qw n))

#push-options "--z3rlimit 150"
/// `batched index mu hi[0, nh) rounds queries rows (powers lam nq)`: the queries `gq[qo, qo + nq)`, the rows those
/// phase `p` opened.
fn batched_impl (w: warr) (index mu: SZ.t) (lam: e) (p: SZ.t) (gq: A.array U64.t) (qo nq: SZ.t)
                (hi: A.array e) (nh: SZ.t) (ra rb: A.array e) (nr: SZ.t) (t: kscr)
                (#pd: erased pdata) (#o: erased (option pstate)) (#pq #ph #pa #pb: perm)
                (#vgq: erased (Seq.seq U64.t)) (#vhi #vra #vrb: erased (Seq.seq e))
                (#rounds: erased (Seq.seq fold_round))
requires world w pd o ** kscratch t ** A.pts_to gq #pq vgq ** A.pts_to hi #ph vhi ** A.pts_to ra #pa vra **
         A.pts_to rb #pb vrb **
         pure (pdata_ok w pd /\ SZ.v p < SZ.v w.nph /\ SZ.v nq == Seq.length (rows_of pd (SZ.v w.nph) (SZ.v p)) /\
               SZ.v mu <= 30 /\ SZ.v nh <= 64 /\ SZ.v nh <= Seq.length vhi /\ SZ.v qo + SZ.v nq <= Seq.length vgq /\
               SZ.fits (SZ.v qo + SZ.v nq) /\ K.rounds_rep vra vrb (SZ.v nr) rounds)
returns r: e
ensures world w pd o ** kscratch t ** A.pts_to gq #pq vgq ** A.pts_to hi #ph vhi ** A.pts_to ra #pa vra **
        A.pts_to rb #pb vrb **
  pure (pdata_ok w pd /\ SZ.v p < SZ.v w.nph /\ SZ.v nh <= Seq.length vhi /\ SZ.v qo + SZ.v nq <= Seq.length vgq /\
        r == batched (SZ.v index) (SZ.v mu) (Seq.slice vhi 0 (SZ.v nh)) rounds
                     (MK.positions_nat (Seq.slice vgq (SZ.v qo) (SZ.v qo + SZ.v nq)))
                     (rows_of pd (SZ.v w.nph) (SZ.v p)) (ML.powers lam (SZ.v nq)))
{
  let high : erased (Seq.seq e) = hide (Seq.slice vhi 0 (SZ.v nh));
  let qs : erased (Seq.seq nat) = hide (MK.positions_nat (Seq.slice vgq (SZ.v qo) (SZ.v qo + SZ.v nq)));
  let ws : erased (Seq.seq (Seq.seq k)) = hide (rows_of pd (SZ.v w.nph) (SZ.v p));
  let qw : erased (Seq.seq e) = hide (ML.powers lam (SZ.v nq));
  powers_from_len one lam (SZ.v nq);
  batched_sum (SZ.v index) (SZ.v mu) high rounds qs ws qw (SZ.v nq);
  let terms : erased (Seq.seq e) = hide (bterms (SZ.v index) (SZ.v mu) high rounds qs ws qw (SZ.v nq));
  K.sum_prefix_zero terms;
  assert (pure (Seq.equal (Seq.slice qw 0 (SZ.v nq)) qw));
  unfold (kscratch t);
  K.subspace_impl mu t.roots t.invs t.layer;
  let mut acc = zero;
  let mut wq = one;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi nq)
  invariant exists* (vi: SZ.t) (vacc vwq: e) (vr vin vwh vb: Seq.seq k) (vla: Seq.seq e) (vro: Seq.seq U64.t).
    R.pts_to i vi ** R.pts_to acc vacc ** R.pts_to wq vwq ** world w pd o **
    A.pts_to gq #pq vgq ** A.pts_to hi #ph vhi ** A.pts_to ra #pa vra ** A.pts_to rb #pb vrb **
    A.pts_to t.roots vr ** A.pts_to t.invs vin ** A.pts_to t.what vwh ** A.pts_to t.basis vb **
    A.pts_to t.lanes vla ** A.pts_to t.row vro **
    pure (SZ.v vi <= SZ.v nq /\ K.subspace_ready (SZ.v mu) vr vin /\ Seq.length vwh == 31 /\
          Seq.length vb == 128 /\ Seq.length vla == 64 /\ Seq.length vro == 64 /\
          Seq.length qw == SZ.v nq /\ Seq.length terms == SZ.v nq /\
          ML.powers_from vwq lam (SZ.v nq - SZ.v vi) == Seq.slice qw (SZ.v vi) (SZ.v nq) /\
          vacc == sum_e (Seq.slice terms 0 (SZ.v vi)))
  decreases (SZ.v nq - SZ.v (!i))
  {
    let vi = !i;
    let vacc = !acc;
    let vwq = !wq;
    let x = A.(gq.(SZ.add qo vi));
    k_of_bits_u64 x;
    powers_step vwq lam (Seq.slice qw (SZ.v vi) (SZ.v nq)) (SZ.v nq - SZ.v vi);
    powers_slice qw (SZ.v vi) (SZ.v nq);
    K.sum_prefix_step terms (SZ.v vi);
    let wd = w_load_row w p vi t.row;
    let len = K.load_lanes index t.row wd t.lanes;
    let fr = K.fold_all_impl t.lanes len x ra rb nr #_ #_ #_ #_ #_ #rounds;
    K.subspace_at_impl mu t.roots t.invs x t.what;
    let ne = K.novel_eval_impl hi nh t.what (SZ.add mu 1sz) t.basis;
    let wm = A.(t.what.(mu));
    with vwh. assert (A.pts_to t.what vwh);
    assert (pure (Seq.index (Seq.slice vwh 0 (SZ.v mu + 1)) (SZ.v mu) == wm));
    assert (pure (Seq.index qs (SZ.v vi) == U64.v x));
    acc := eadd vacc (emul vwq (eadd fr (emul ne (of_k wm))));
    wq := emul vwq lam;
    i := SZ.add vi 1sz;
  };
  with vi. assert (R.pts_to i vi);
  assert (pure (SZ.v vi == SZ.v nq));
  K.sum_prefix_all terms;
  fold (kscratch t);
  !acc
}
#pop-options

/// {2 The final level's query check}

/// Equality of `E` values, limb by limb.
inline_for_extraction
let e_eq (a b: e) : r: bool { r == (a = b) } = U64.eq a.c0 b.c0 && U64.eq a.c1 b.c1

let fqo_step (index mu: nat) (folded: Seq.seq e) (rounds: Seq.seq fold_round) (qs: Seq.seq nat)
             (ws: Seq.seq (Seq.seq k)) (i: nat)
  : Lemma (requires i < Seq.length qs /\ i < Seq.length ws)
          (ensures final_queries_ok index mu folded rounds (Seq.slice qs i (Seq.length qs)) (Seq.slice ws i (Seq.length ws)) ==
                   (fold_row (lanes_of index (Seq.index ws i)) (k_of_bits (Seq.index qs i)) rounds =
                      novel_eval folded (subspace_at mu (k_of_bits (Seq.index qs i))) &&
                    final_queries_ok index mu folded rounds (Seq.slice qs (i + 1) (Seq.length qs))
                                     (Seq.slice ws (i + 1) (Seq.length ws))))
  = let a = Seq.slice qs i (Seq.length qs) in
    let b = Seq.slice ws i (Seq.length ws) in
    assert (Seq.head a == Seq.index qs i);
    assert (Seq.head b == Seq.index ws i);
    assert (Seq.equal (Seq.tail a) (Seq.slice qs (i + 1) (Seq.length qs)));
    assert (Seq.equal (Seq.tail b) (Seq.slice ws (i + 1) (Seq.length ws)))

let fqo_done (index mu: nat) (folded: Seq.seq e) (rounds: Seq.seq fold_round) (qs: Seq.seq nat)
             (ws: Seq.seq (Seq.seq k)) (i: nat)
  : Lemma (requires i <= Seq.length qs /\ i <= Seq.length ws /\ (i == Seq.length qs \/ i == Seq.length ws))
          (ensures final_queries_ok index mu folded rounds (Seq.slice qs i (Seq.length qs)) (Seq.slice ws i (Seq.length ws)))
  = ()

#push-options "--z3rlimit 150"
/// `final_queries_ok index mu fo[0, nf) rounds queries rows`: the queries `gq[qo, qo + nq)`, the rows those phase
/// `p` opened.
fn final_check_impl (w: warr) (index mu: SZ.t) (p: SZ.t) (gq: A.array U64.t) (qo nq: SZ.t)
                    (fo: A.array e) (nf: SZ.t) (ra rb: A.array e) (nr: SZ.t) (t: kscr)
                    (#pd: erased pdata) (#o: erased (option pstate)) (#pq #pf #pa #pb: perm)
                    (#vgq: erased (Seq.seq U64.t)) (#vfo #vra #vrb: erased (Seq.seq e))
                    (#rounds: erased (Seq.seq fold_round))
requires world w pd o ** kscratch t ** A.pts_to gq #pq vgq ** A.pts_to fo #pf vfo ** A.pts_to ra #pa vra **
         A.pts_to rb #pb vrb **
         pure (pdata_ok w pd /\ SZ.v p < SZ.v w.nph /\ SZ.v nq == Seq.length (rows_of pd (SZ.v w.nph) (SZ.v p)) /\
               SZ.v mu <= 30 /\ SZ.v nf <= 64 /\ SZ.v nf <= Seq.length vfo /\ SZ.v qo + SZ.v nq <= Seq.length vgq /\
               SZ.fits (SZ.v qo + SZ.v nq) /\ K.rounds_rep vra vrb (SZ.v nr) rounds)
returns ok: bool
ensures world w pd o ** kscratch t ** A.pts_to gq #pq vgq ** A.pts_to fo #pf vfo ** A.pts_to ra #pa vra **
        A.pts_to rb #pb vrb **
  pure (pdata_ok w pd /\ SZ.v p < SZ.v w.nph /\ SZ.v nf <= Seq.length vfo /\ SZ.v qo + SZ.v nq <= Seq.length vgq /\
        ok == final_queries_ok (SZ.v index) (SZ.v mu) (Seq.slice vfo 0 (SZ.v nf)) rounds
                               (MK.positions_nat (Seq.slice vgq (SZ.v qo) (SZ.v qo + SZ.v nq)))
                               (rows_of pd (SZ.v w.nph) (SZ.v p)))
{
  let folded : erased (Seq.seq e) = hide (Seq.slice vfo 0 (SZ.v nf));
  let qs : erased (Seq.seq nat) = hide (MK.positions_nat (Seq.slice vgq (SZ.v qo) (SZ.v qo + SZ.v nq)));
  let ws : erased (Seq.seq (Seq.seq k)) = hide (rows_of pd (SZ.v w.nph) (SZ.v p));
  assert (pure (Seq.equal (Seq.slice qs 0 (SZ.v nq)) qs /\ Seq.equal (Seq.slice ws 0 (SZ.v nq)) ws));
  unfold (kscratch t);
  K.subspace_impl mu t.roots t.invs t.layer;
  let mut ok = true;
  let mut i = 0sz;
  while (let vok = !ok; let vi = !i; vok && SZ.lt vi nq)
  invariant exists* (vok: bool) (vi: SZ.t) (vr vin vwh vb: Seq.seq k) (vla: Seq.seq e) (vro: Seq.seq U64.t).
    R.pts_to ok vok ** R.pts_to i vi ** world w pd o **
    A.pts_to gq #pq vgq ** A.pts_to fo #pf vfo ** A.pts_to ra #pa vra ** A.pts_to rb #pb vrb **
    A.pts_to t.roots vr ** A.pts_to t.invs vin ** A.pts_to t.what vwh ** A.pts_to t.basis vb **
    A.pts_to t.lanes vla ** A.pts_to t.row vro **
    pure (SZ.v vi <= SZ.v nq /\ K.subspace_ready (SZ.v mu) vr vin /\ Seq.length vwh == 31 /\
          Seq.length vb == 128 /\ Seq.length vla == 64 /\ Seq.length vro == 64 /\
          Seq.length qs == SZ.v nq /\ Seq.length ws == SZ.v nq /\
          (vok ==> final_queries_ok (SZ.v index) (SZ.v mu) folded rounds qs ws ==
                   final_queries_ok (SZ.v index) (SZ.v mu) folded rounds (Seq.slice qs (SZ.v vi) (SZ.v nq))
                                    (Seq.slice ws (SZ.v vi) (SZ.v nq))) /\
          (not vok ==> final_queries_ok (SZ.v index) (SZ.v mu) folded rounds qs ws == false))
  decreases (SZ.v nq - SZ.v (!i) + (if !ok then 1 else 0))
  {
    let vi = !i;
    let x = A.(gq.(SZ.add qo vi));
    k_of_bits_u64 x;
    assert (pure (Seq.index qs (SZ.v vi) == U64.v x));
    fqo_step (SZ.v index) (SZ.v mu) folded rounds qs ws (SZ.v vi);
    let wd = w_load_row w p vi t.row;
    let len = K.load_lanes index t.row wd t.lanes;
    let fr = K.fold_all_impl t.lanes len x ra rb nr #_ #_ #_ #_ #_ #rounds;
    K.subspace_at_impl mu t.roots t.invs x t.what;
    let ne = K.novel_eval_impl fo nf t.what (SZ.add mu 1sz) t.basis;
    if (e_eq fr ne) {
      i := SZ.add vi 1sz;
    } else {
      ok := false;
    }
  };
  let vok = !ok;
  with vi. assert (R.pts_to i vi);
  if (vok) { fqo_done (SZ.v index) (SZ.v mu) folded rounds qs ws (SZ.v vi); () } else { () };
  fold (kscratch t);
  vok
}
#pop-options
