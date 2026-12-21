module LeanVm.Whir.Final

/// The final level of `whirLevels` after its fold rounds: the folded lane, the query grind, the queries and their
/// check (`final_head`); then the sumcheck over the low part and the folded lane's value at its point (`final_tail`),
/// which stops before the terminal check: that needs `evaluate_basis` at the rotated point, which only the caller can
/// compute.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.Whir
open LeanVm.Whir.Config
open LeanVm.Whir.World
open LeanVm.Whir.Glue
open LeanVm.Whir.Rounds
open LeanVm.Whir.Sums
open LeanVm.Whir.Levels

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module ML = LeanVm.Spec.Multilinear
module MK = LeanVm.Merkle
module K = LeanVm.Whir.Kernels
module Sub = Hacl.Impl.Sub
module MI = LeanVm.Multilinear

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// The folded lane into `fo[0, 2^mu + fold)`, the query grind, the queries into `gq[256 i, 256 i + nq)`, the
/// openings and their check.
fn final_head (w: warr) (log_n rate i: SZ.t) (fo: A.array e) (gq: A.array U64.t) (ra rb: A.array e) (t: kscr)
              (#pd: erased pdata) (#o: erased (option pstate)) (#s: erased whir_state)
              (#rounds: erased (Seq.seq fold_round)) (#eb: erased (Seq.seq e -> e))
              (#vfo: erased (Seq.seq e)) (#vgq: erased (Seq.seq U64.t)) (#vra #vrb: erased (Seq.seq e))
requires world w pd o ** A.pts_to fo vfo ** A.pts_to gq vgq ** A.pts_to ra vra ** A.pts_to rb vrb ** kscratch t **
         pure (Some? o /\ admissible (SZ.v log_n) (SZ.v rate) /\ SZ.v i + 1 == n_levels (SZ.v log_n) /\
               Seq.length vfo == 64 /\ Seq.length vgq == 1536 /\ Seq.length vra == 6 /\ Seq.length vrb == 6 /\
               K.rounds_rep vra vrb (lfold (SZ.v i)) rounds)
returns ok: bool
ensures exists* o' vfo' vgq'. world w pd o' ** A.pts_to fo vfo' ** A.pts_to gq vgq' ** A.pts_to ra vra **
        A.pts_to rb vrb ** kscratch t **
  pure (Some? o /\ Seq.length vfo' == 64 /\ Seq.length vgq' == 1536 /\ Seq.length vgq == 1536 /\ SZ.v i <= 5 /\
        mu_of (SZ.v log_n) (SZ.v i) <= 5 /\
        pow2 (mu_of (SZ.v log_n) (SZ.v i)) + lfold (SZ.v i) <= 64 /\
        (forall (k: nat). k < 256 * SZ.v i ==> Seq.index vgq' k == Seq.index vgq k) /\
        (ok ==> nroots o' == nroots o) /\
        continues (final_level 6 eb (SZ.v i) (mu_of (SZ.v log_n) (SZ.v i)) (level_at (SZ.v log_n) (SZ.v rate) (SZ.v i))
                     s rounds) (Some?.v o) ok
                  (final_after_check 6 eb (mu_of (SZ.v log_n) (SZ.v i)) s
                     (Seq.slice vfo' 0 (pow2 (mu_of (SZ.v log_n) (SZ.v i)) + lfold (SZ.v i))) ()) o')
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  level_bounds (SZ.v log_n) (SZ.v rate) (SZ.v i);
  A.pts_to_len fo;
  A.pts_to_len gq;
  let ix : erased nat = hide (SZ.v i);
  let mu = SZ.sub log_n (SZ.add (SZ.mul 4sz i) 6sz);
  let lv : erased level = hide (level_at (SZ.v log_n) (SZ.v rate) (SZ.v i));
  let fd = (if i = 0sz then 6sz else 4sz);
  let nf = SZ.add (pow2_sz mu) fd;
  let nq = qc_impl (SZ.sub rate 1sz) (SZ.sub log_n 16sz) i;
  let d = SZ.add mu (SZ.add rate (SZ.mul 3sz i));
  let qo = SZ.mul 256sz i;
  run_bind (read_scalars (SZ.v nf)) (final_after_folded 6 eb ix (SZ.v mu) lv s rounds) s0;
  let ok1 = w_read w fo 0sz nf;
  if (not ok1) {
    false
  } else {
    with o1 vfo1. assert (world w pd o1 ** A.pts_to fo vfo1);
    let folded : erased (Seq.seq e) = hide (Seq.slice vfo1 0 (SZ.v nf));
    run_bind (grind_pow query_grinding_bits) (final_after_grind 6 eb ix (SZ.v mu) lv s rounds folded) (Some?.v o1);
    let ok2 = w_grind w 17ul;
    if (not ok2) {
      false
    } else {
      with o2. assert (world w pd o2);
      run_bind (sample_queries (SZ.v d) (SZ.v nq)) (final_after_queries 6 eb ix (SZ.v mu) s rounds folded)
               (Some?.v o2);
      sample_queries_impl w d nq gq qo;
      with o3 vgq3. assert (world w pd o3 ** A.pts_to gq vgq3);
      let qs : erased (Seq.seq nat) = hide (MK.positions_nat (Seq.slice vgq3 (SZ.v qo) (SZ.v qo + SZ.v nq)));
      run_bind (query_openings (SZ.v i) qs) (final_after_words 6 eb ix (SZ.v mu) s rounds folded qs) (Some?.v o3);
      let q = query_slot w i gq qo nq;
      if (not q.qok) {
        false
      } else {
        with o4. assert (world w pd o4);
        let b = final_check_impl w i mu q.qphase gq qo nq fo nf ra rb fd t #_ #_ #_ #_ #_ #_ #_ #_ #_ #_ #rounds;
        run_bind (require b) (final_after_check 6 eb (SZ.v mu) s folded) (Some?.v o4);
        b
      }
    }
  }
}
#pop-options

/// What the WHIR opening returns: whether it ran up to the terminal check, the sumcheck's final claim and the
/// folded lane's value at the sumcheck's point.
type wres = { wok: bool; wclaim: e; wmv: e }

/// The run is the terminal check: it succeeds, ending in the state `o` holds, exactly when
/// `final_weight s p 6 eb * mv = cl`.
let pending (res: option (unit & pstate)) (ok: bool) (mv cl: e) (s: whir_state) (p: Seq.seq e)
            (eb: Seq.seq e -> e) (o: option pstate) : prop =
  (not ok ==> res == None) /\
  (ok ==> Some? o /\ res == (if emul (final_weight s p 6 eb) mv = cl then Some ((), Some?.v o) else None))

/// The point `evaluate_basis` is taken at: level 0's six lane folds moved to the end.
let rot (p: Seq.seq e) : Seq.seq e = Seq.append (drop 6 p) (take 6 p)

let point_eq (vpt vpt': Seq.seq e) (alphas tail: Seq.seq e) (fs n: nat)
  : Lemma (requires fs <= n /\ n <= Seq.length vpt /\ Seq.length vpt' == Seq.length vpt /\
                    alphas == Seq.slice vpt 0 fs /\ tail == Seq.slice vpt' fs n /\
                    (forall (k: nat). k < fs ==> Seq.index vpt' k == Seq.index vpt k))
          (ensures Seq.append alphas tail == Seq.slice vpt' 0 n)
  = assert (Seq.equal (Seq.append alphas tail) (Seq.slice vpt' 0 n))

let rot_eq (p vb: Seq.seq e) (n: nat)
  : Lemma (requires 6 <= n /\ Seq.length p == n /\ n <= Seq.length vb /\
                    (forall (t: nat). t < n ==>
                       Seq.index vb t == (if t < n - 6 then Seq.index p (t + 6) else Seq.index p (t - (n - 6)))))
          (ensures Seq.slice vb 0 n == rot p)
  = assert (Seq.equal (Seq.slice vb 0 n) (rot p))

#push-options "--z3rlimit 60"
/// `bpt[0, n)` is `pt[0, n)` with its first six entries moved to the end.
fn rotate_impl (pt bpt: A.array e) (n: SZ.t) (#ppt: perm) (#vpt #vb: erased (Seq.seq e))
requires A.pts_to pt #ppt vpt ** A.pts_to bpt vb **
         pure (6 <= SZ.v n /\ SZ.v n <= Seq.length vpt /\ SZ.v n <= Seq.length vb)
ensures exists* vb'. A.pts_to pt #ppt vpt ** A.pts_to bpt vb' **
  pure (Seq.length vb' == Seq.length vb /\ SZ.v n <= Seq.length vpt /\ SZ.v n <= Seq.length vb /\
        Seq.slice vb' 0 (SZ.v n) == rot (Seq.slice vpt 0 (SZ.v n)))
{
  let m = SZ.sub n 6sz;
  let mut t = 0sz;
  while (let vt = !t; SZ.lt vt n)
  invariant exists* (vt: SZ.t) (vb1: Seq.seq e).
    R.pts_to t vt ** A.pts_to pt #ppt vpt ** A.pts_to bpt vb1 **
    pure (SZ.v vt <= SZ.v n /\ Seq.length vb1 == Seq.length vb /\
          (forall (u: nat). u < SZ.v vt ==>
             Seq.index vb1 u == (if u < SZ.v m then Seq.index vpt (u + 6) else Seq.index vpt (u - SZ.v m))))
  decreases (SZ.v n - SZ.v (!t))
  {
    let vt = !t;
    let src = (if SZ.lt vt m then SZ.add vt 6sz else SZ.sub vt m);
    let x = A.(pt.(src));
    A.(bpt.(vt) <- x);
    t := SZ.add vt 1sz;
  };
  with vt. assert (R.pts_to t vt);
  assert (pure (SZ.v vt == SZ.v n));
  with vb1. assert (A.pts_to bpt vb1);
  rot_eq (Seq.slice vpt 0 (SZ.v n)) vb1 (SZ.v n);
  ()
}
#pop-options

#push-options "--z3rlimit 60"
/// `cur[0, n) = fo[0, n)`.
fn copy_prefix (fo cur: A.array e) (n: SZ.t) (#pf: perm) (#vfo #vc: erased (Seq.seq e))
requires A.pts_to fo #pf vfo ** A.pts_to cur vc ** pure (SZ.v n <= Seq.length vfo /\ Seq.length vc == SZ.v n)
ensures exists* vc'. A.pts_to fo #pf vfo ** A.pts_to cur vc' **
  pure (SZ.v n <= Seq.length vfo /\ vc' == Seq.slice vfo 0 (SZ.v n))
{
  let mut t = 0sz;
  while (let vt = !t; SZ.lt vt n)
  invariant exists* (vt: SZ.t) (vc1: Seq.seq e).
    R.pts_to t vt ** A.pts_to fo #pf vfo ** A.pts_to cur vc1 **
    pure (SZ.v vt <= SZ.v n /\ Seq.length vc1 == SZ.v n /\
          (forall (u: nat). u < SZ.v vt ==> Seq.index vc1 u == Seq.index vfo u))
  decreases (SZ.v n - SZ.v (!t))
  {
    let vt = !t;
    let x = A.(fo.(vt));
    A.(cur.(vt) <- x);
    t := SZ.add vt 1sz;
  };
  with vt. assert (R.pts_to t vt);
  assert (pure (SZ.v vt == SZ.v n));
  with vc1. assert (A.pts_to cur vc1);
  assert (pure (Seq.equal vc1 (Seq.slice vfo 0 (SZ.v n))));
  ()
}
#pop-options

/// `flags[0, 5)` all false.
fn clear_flags (flags: A.array bool) (#vf: erased (Seq.seq bool))
requires A.pts_to flags vf ** pure (Seq.length vf == 5)
ensures exists* vf'. A.pts_to flags vf' **
  pure (Seq.length vf' == 5 /\ (forall (k: nat). k < 5 ==> Seq.index vf' k == false))
{
  A.(flags.(0sz) <- false);
  A.(flags.(1sz) <- false);
  A.(flags.(2sz) <- false);
  A.(flags.(3sz) <- false);
  A.(flags.(4sz) <- false);
  ()
}

let unsub_slice (vpt vtp vpt': Seq.seq e) (lo hi: nat)
  : Lemma (requires lo <= hi /\ hi <= Seq.length vpt /\ Seq.length vpt' == Seq.length vpt /\
                    Seq.length vtp == hi - lo /\
                    (forall (k: nat). k < Seq.length vpt' ==>
                       Seq.index vpt' k == (if lo <= k && k < hi then Seq.index vtp (k - lo) else Seq.index vpt k)))
          (ensures Seq.slice vpt' lo hi == vtp /\ (forall (k: nat). k < lo ==> Seq.index vpt' k == Seq.index vpt k))
  = assert (Seq.equal (Seq.slice vpt' lo hi) vtp)

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// The sumcheck over the low part (its point into `pt[fs, log_n)`), the folded lane's value there, and the rotated
/// point into `bpt[0, log_n)`; everything but the terminal check.
fn final_tail (w: warr) (log_n rate i: SZ.t) (claim: e) (pt fo mle vals bpt: A.array e) (flags: A.array bool)
              (#pd: erased pdata) (#o: erased (option pstate)) (#s: erased whir_state) (#eb: erased (Seq.seq e -> e))
              (#vpt #vfo #vmle #vvals #vbpt: erased (Seq.seq e)) (#vflags: erased (Seq.seq bool))
requires world w pd o ** A.pts_to pt vpt ** A.pts_to fo vfo ** A.pts_to mle vmle ** A.pts_to vals vvals **
         A.pts_to bpt vbpt ** A.pts_to flags vflags **
         pure (Some? o /\ admissible (SZ.v log_n) (SZ.v rate) /\ SZ.v i + 1 == n_levels (SZ.v log_n) /\
               s.claim == claim /\ Seq.length vpt == 30 /\ s.alphas == Seq.slice vpt 0 (fs_of (SZ.v i)) /\
               Seq.length vfo == 64 /\ Seq.length vmle == 32 /\ Seq.length vvals == 5 /\ Seq.length vbpt == 30 /\
               Seq.length vflags == 5)
returns r: wres
ensures exists* o' vpt' vmle' vbpt' vflags'. world w pd o' ** A.pts_to pt vpt' ** A.pts_to fo vfo **
        A.pts_to mle vmle' ** A.pts_to vals vvals ** A.pts_to bpt vbpt' ** A.pts_to flags vflags' **
  pure (Some? o /\ Seq.length vpt' == 30 /\ Seq.length vpt == 30 /\ Seq.length vfo == 64 /\ fs_of (SZ.v i) <= 30 /\
        Seq.length vmle' == 32 /\ Seq.length vbpt' == 30 /\
        Seq.length vflags' == 5 /\ SZ.v log_n <= 30 /\ mu_of (SZ.v log_n) (SZ.v i) <= 5 /\
        pow2 (mu_of (SZ.v log_n) (SZ.v i)) + lfold (SZ.v i) <= 64 /\
        (forall (k: nat). k < fs_of (SZ.v i) ==> Seq.index vpt' k == Seq.index vpt k) /\
        (r.wok ==> nroots o' == nroots o) /\
        pending (run (final_after_check 6 eb (mu_of (SZ.v log_n) (SZ.v i)) s
                        (Seq.slice vfo 0 (pow2 (mu_of (SZ.v log_n) (SZ.v i)) + lfold (SZ.v i))) ()) (Some?.v o))
                r.wok r.wmv r.wclaim s (Seq.slice vpt' 0 (SZ.v log_n)) eb o' /\
        (r.wok ==> Seq.slice vbpt' 0 (SZ.v log_n) == rot (Seq.slice vpt' 0 (SZ.v log_n))))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  level_bounds (SZ.v log_n) (SZ.v rate) (SZ.v i);
  A.pts_to_len pt;
  A.pts_to_len vals;
  A.pts_to_len mle;
  let fs = SZ.add (SZ.mul 4sz i) 6sz;
  let mu = SZ.sub log_n fs;
  let fd = (if i = 0sz then 6sz else 4sz);
  let n2 = pow2_sz mu;
  let folded : erased (Seq.seq e) = hide (Seq.slice vfo 0 (SZ.v n2 + SZ.v fd));
  clear_flags flags;
  A.pts_to_len flags;
  run_bind (sumcheck claim 3 (Seq.create (SZ.v mu) None)) (final_after_sumcheck 6 eb (SZ.v mu) s folded) s0;
  let fl = Sub.sub flags 0sz mu;
  let vl = Sub.sub vals 0sz mu;
  let tp = Sub.sub pt fs log_n;
  let sc = w_sumcheck w claim 3sz fl vl mu tp;
  Sub.unsub_id flags 0 (SZ.v mu) fl;
  Sub.unsub_id vals 0 (SZ.v mu) vl;
  with vtp. assert (A.pts_to tp vtp);
  Sub.unsub pt (SZ.v fs) (SZ.v log_n) tp;
  with vpt1. assert (A.pts_to pt vpt1);
  unsub_slice vpt vtp vpt1 (SZ.v fs) (SZ.v log_n);
  if (not sc.ok) {
    Mkwres false zero zero
  } else {
    let cur = Sub.sub mle 0sz n2;
    A.pts_to_len cur;
    copy_prefix fo cur n2;
    let tp2 = Sub.sub pt fs log_n;
    let mv = MI.multilinear_eval_impl cur n2 tp2 mu;
    Sub.unsub_id pt (SZ.v fs) (SZ.v log_n) tp2;
    A.pts_to_len cur;
    Sub.unsub mle 0 (SZ.v n2) cur;
    rotate_impl pt bpt log_n;
    point_eq vpt vpt1 s.alphas vtp (SZ.v fs) (SZ.v log_n);
    assert (pure (Seq.equal (take (SZ.v n2) folded) (Seq.slice vfo 0 (SZ.v n2))));
    Mkwres true sc.value mv
  }
}
#pop-options
