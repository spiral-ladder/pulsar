module LeanVm.Bus.Table

/// The table sumcheck (`tableSumcheck`), proved against `run` of `LeanVm.Spec.Bus.table_sumcheck` over the generated
/// tables. The bus forms are not taken as data: the caller hands the slot weights, `beta` and the selectors with
/// `forms_rep` of the forms, which is what the forms evaluate to (`LeanVm.Bus.Totals.bus_tail_impl` proves it).

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.Bus
open LeanVm.Whir.World
open LeanVm.Bus.Steps
open LeanVm.Bus.Laws
open LeanVm.Bus.Forms
open LeanVm.Bus.Eval
open LeanVm.Bus.TableSpec

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module R = Pulse.Lib.Reference
module ML = LeanVm.Spec.Multilinear
module LD = LeanVm.Spec.LayoutData
module L = LeanVm.Layout
module D = LeanVm.Bus.Data
module G = LeanVm.Bus.Gkr
module Sub = Hacl.Impl.Sub

#set-options "--using_facts_from '* -LeanVm.Spec.Layout -LeanVm.Spec.LayoutData.term_a -LeanVm.Spec.LayoutData.term_b -LeanVm.Spec.LayoutData.term_c'"

/// {2 Pieces}

#push-options "--z3rlimit 60"
/// `heights.foldl max 0`.
fn max_height (heights: A.array U32.t) (#ph: perm) (#vh: erased (Seq.seq U32.t))
requires A.pts_to heights #ph vh **
         pure (Seq.length vh == 6 /\ (forall (i: nat). i < 6 ==> U32.v (Seq.index vh i) <= 30))
returns n: SZ.t
ensures A.pts_to heights #ph vh ** pure (SZ.v n == max_from 0 (L.nats32 vh) /\ SZ.v n <= 30)
{
  let mut m = 0ul;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi 6sz)
  invariant exists* (vi: SZ.t) (vm: U32.t).
    R.pts_to i vi ** R.pts_to m vm ** A.pts_to heights #ph vh **
    pure (SZ.v vi <= 6 /\ U32.v vm <= 30 /\
          max_from 0 (L.nats32 vh) == max_from (U32.v vm) (Seq.slice (L.nats32 vh) (SZ.v vi) 6))
  decreases (6 - SZ.v (!i))
  {
    let vi = !i;
    let vm = !m;
    let h = A.(heights.(vi));
    let sl : erased (Seq.seq nat) = hide (Seq.slice (L.nats32 vh) (SZ.v vi) 6);
    assert (pure (Seq.head sl == U32.v h /\ Seq.equal (Seq.tail sl) (Seq.slice (L.nats32 vh) (SZ.v vi + 1) 6)));
    m := (if U32.gte vm h then vm else h);
    i := SZ.add vi 1sz;
  };
  assert (pure (Seq.equal (Seq.slice (L.nats32 vh) 6 6) Seq.empty));
  SZ.uint32_to_sizet (!m)
}
#pop-options

#push-options "--z3rlimit 60"
/// `tpt[0, n)` the challenges `ch[0, n)` reversed.
fn reverse_into (ch tpt: A.array e) (n: SZ.t) (#pc: perm) (#vch: erased (Seq.seq e)) (#vt: erased (Seq.seq e))
requires A.pts_to ch #pc vch ** A.pts_to tpt vt ** pure (SZ.v n <= Seq.length vch /\ SZ.v n <= Seq.length vt)
ensures exists* vt'. A.pts_to ch #pc vch ** A.pts_to tpt vt' **
  pure (Seq.length vt' == Seq.length vt /\ SZ.v n <= Seq.length vch /\ SZ.v n <= Seq.length vt /\
        Seq.slice vt' 0 (SZ.v n) == reverse_s (Seq.slice vch 0 (SZ.v n)))
{
  A.pts_to_len tpt;
  let mut v = 0sz;
  while (let vv = !v; SZ.lt vv n)
  invariant exists* (vv: SZ.t) (vt1: Seq.seq e).
    R.pts_to v vv ** A.pts_to ch #pc vch ** A.pts_to tpt vt1 **
    pure (SZ.v vv <= SZ.v n /\ Seq.length vt1 == Seq.length vt /\
          (forall (k: nat). k < SZ.v vv ==> Seq.index vt1 k == Seq.index vch (SZ.v n - 1 - k)))
  decreases (SZ.v n - SZ.v (!v))
  {
    let vv = !v;
    let x = A.(ch.(SZ.sub (SZ.sub n vv) 1sz));
    A.(tpt.(vv) <- x);
    v := SZ.add vv 1sz;
  };
  with vt1. assert (A.pts_to tpt vt1);
  assert (pure (Seq.equal (Seq.slice vt1 0 (SZ.v n)) (reverse_s (Seq.slice vch 0 (SZ.v n)))));
  ()
}
#pop-options

#push-options "--z3rlimit 60"
/// Table weight `tw_from h ep pt 0 one`: the point `tpt[0, n)`, the equality point `bpt[0, depth)`.
fn table_weight (h: U32.t) (tpt bpt: A.array e) (n: SZ.t) (depth: U32.t)
                (#ptp: perm) (#vt: erased (Seq.seq e)) (#pb: perm) (#vb: erased (Seq.seq e))
requires A.pts_to tpt #ptp vt ** A.pts_to bpt #pb vb **
         pure (SZ.v n <= Seq.length vt /\ Seq.length vb == 63 /\ U32.v depth <= 63 /\ U32.v h <= 30)
returns r: e
ensures A.pts_to tpt #ptp vt ** A.pts_to bpt #pb vb **
  pure (SZ.v n <= Seq.length vt /\
        r == tw_from (U32.v h) (G.gsl vb (U32.v depth)) (Seq.slice vt 0 (SZ.v n)) 0 one)
{
  A.pts_to_len bpt;
  let ep : erased (Seq.seq e) = hide (G.gsl vb (U32.v depth));
  let pt : erased (Seq.seq e) = hide (Seq.slice vt 0 (SZ.v n));
  let dz = SZ.uint32_to_sizet depth;
  let hz = SZ.uint32_to_sizet h;
  let mut acc = one;
  let mut v = 0sz;
  while (let vv = !v; SZ.lt vv n)
  invariant exists* (vv: SZ.t) (vacc: e).
    R.pts_to v vv ** R.pts_to acc vacc ** A.pts_to tpt #ptp vt ** A.pts_to bpt #pb vb **
    pure (SZ.v vv <= SZ.v n /\ tw_from (U32.v h) ep pt 0 one == tw_from (U32.v h) ep pt (SZ.v vv) vacc)
  decreases (SZ.v n - SZ.v (!v))
  {
    let vv = !v;
    let x = A.(tpt.(vv));
    let z = (if SZ.lt vv dz then A.(bpt.(vv)) else zero);
    let f = (if SZ.lt vv hz then eadd (eadd one z) x else x);
    let vacc = !acc;
    acc := emul vacc f;
    v := SZ.add vv 1sz;
  };
  !acc
}
#pop-options

#push-options "--z3rlimit 100"
/// Table `t`'s form on `side` at the row `row[0, wd)`: `fv`.
fn forms_value (side t: SZ.t) (wts: A.array e) (beta: e) (sel row: A.array e) (wd: SZ.t)
               (#pw: perm) (#vw: erased (Seq.seq e)) (#ps: perm) (#vsel: erased (Seq.seq e))
               (#pr: perm) (#vrow: erased (Seq.seq e))
requires A.pts_to wts #pw vw ** A.pts_to sel #ps vsel ** A.pts_to row #pr vrow **
         pure (SZ.v side < 3 /\ Seq.length vw == 16 /\ Seq.length vsel == 153 /\ SZ.v wd <= Seq.length vrow)
returns r: e
ensures A.pts_to wts #pw vw ** A.pts_to sel #ps vsel ** A.pts_to row #pr vrow **
  pure (r == fv (SZ.v side) (SZ.v t) (side_w vw (SZ.v side)) (side_b beta (SZ.v side)) (tsel vsel (SZ.v side))
               (colf vrow (SZ.v wd)) 0 zero)
{
  LD.n_blocks_values ();
  let nb = (if side = 2sz then 45sz else 51sz);
  let lo = (if side = 0sz then 3sz else if side = 1sz then 57sz else 108sz);
  A.pts_to_len sel;
  let mut acc = zero;
  let mut b = 0sz;
  while (let vb = !b; SZ.lt vb nb)
  invariant exists* (vb: SZ.t) (vacc: e).
    R.pts_to b vb ** R.pts_to acc vacc ** A.pts_to wts #pw vw ** A.pts_to sel #ps vsel ** A.pts_to row #pr vrow **
    pure (SZ.v vb <= SZ.v nb /\ Seq.length (tsel vsel (SZ.v side)) == SZ.v nb /\
          fv (SZ.v side) (SZ.v t) (side_w vw (SZ.v side)) (side_b beta (SZ.v side)) (tsel vsel (SZ.v side))
             (colf vrow (SZ.v wd)) 0 zero ==
          fv (SZ.v side) (SZ.v t) (side_w vw (SZ.v side)) (side_b beta (SZ.v side)) (tsel vsel (SZ.v side))
             (colf vrow (SZ.v wd)) (SZ.v vb) vacc)
  decreases (SZ.v nb - SZ.v (!b))
  {
    let vb = !b;
    LD.side_le (SZ.v side) (SZ.v vb);
    let o = D.owner side vb;
    let vacc = !acc;
    if (SZ.uint32_to_sizet o = t) {
      let s = A.(sel.(SZ.add lo vb));
      let bv = block_value_impl wts beta side vb row wd;
      acc := eadd vacc (emul s bv);
      b := SZ.add vb 1sz;
    } else {
      b := SZ.add vb 1sz;
    }
  };
  !acc
}
#pop-options

/// {2 One table}

/// The constraints' sum of table `t` at the row `row`, of exactly `wd` entries.
fn summand_impl (t: SZ.t) (row: A.array e) (wd: SZ.t) (cp: A.array e)
                (#pr: perm) (#vrow: erased (Seq.seq e)) (#pc: perm) (#vcp: erased (Seq.seq e))
requires A.pts_to row #pr vrow ** A.pts_to cp #pc vcp ** pure (Seq.length vrow == SZ.v wd /\ Seq.length vcp == 2)
returns r: e
ensures A.pts_to row #pr vrow ** A.pts_to cp #pc vcp ** pure (r == summand vcp (SZ.v t) vrow)
{
  if (t = 4sz) {
    assert (pure (Seq.equal (Seq.slice vrow 0 (SZ.v wd)) vrow));
    A.pts_to_len cp;
    let c0 = A.(cp.(0sz));
    let c1 = A.(cp.(1sz));
    let condition = col_at row wd 5ul;
    let inverse = col_at row wd 12ul;
    let flag = col_at row wd 13ul;
    eadd (eadd zero (emul c0 (eadd flag (emul condition inverse)))) (emul c1 (emul condition (eadd flag one)))
  } else {
    zero
  }
}

/// What `table_one` returns: whether the read ran, and the new terminal sum.
type tres = { tok: bool; tfinal: e }

let row_colf (vev: Seq.seq e) (base wd: nat)
  : Lemma (requires base + wd <= Seq.length vev)
          (ensures colf (Seq.slice vev base (base + wd)) wd == col_of (Seq.slice vev base (base + wd)))
  = let x = Seq.slice vev base (base + wd) in
    Seq.lemma_eq_elim (Seq.slice x 0 wd) x;
    assert (colf x wd == col_of (Seq.slice x 0 wd))
      by (FStar.Tactics.V2.norm [delta_only [`%colf]; iota; zeta; primops]; FStar.Tactics.V2.smt ())

let forms_rep_at (bf: Seq.seq (Seq.seq form)) (vw: Seq.seq e) (beta: e) (vsel: Seq.seq e) (t s: nat) (col: nat -> e)
  : Lemma (requires forms_rep bf vw beta vsel /\ t < 6 /\ s < 3)
          (ensures Seq.length bf == 6 /\ Seq.length (Seq.index bf t) == 3 /\
                   form_evaluate (Seq.index (Seq.index bf t) s) col ==
                   fv s t (side_w vw s) (side_b beta s) (tsel vsel s) col 0 zero)
  = ()

let row_colf_exact (vrow: Seq.seq e) (wd: nat)
  : Lemma (requires Seq.length vrow == wd) (ensures colf vrow wd == col_of vrow)
  = Seq.lemma_eq_elim (Seq.slice vrow 0 wd) vrow;
    assert (colf vrow wd == col_of (Seq.slice vrow 0 wd))
      by (FStar.Tactics.V2.norm [delta_only [`%colf]; iota; zeta; primops]; FStar.Tactics.V2.smt ())

#push-options "--z3rlimit 100"
/// Table `t`'s forms' sum at the row: `dot fp` of its three forms' values.
fn table_forms (t: SZ.t) (row: A.array e) (wd: SZ.t) (fp wts sel: A.array e) (beta: e)
               (bf: erased (Seq.seq (Seq.seq form)))
               (#pr: perm) (#vrow: erased (Seq.seq e)) (#pf: perm) (#vfp: erased (Seq.seq e))
               (#pw: perm) (#vw: erased (Seq.seq e)) (#ps: perm) (#vsel: erased (Seq.seq e))
requires A.pts_to row #pr vrow ** A.pts_to fp #pf vfp ** A.pts_to wts #pw vw ** A.pts_to sel #ps vsel **
         pure (SZ.v t < 6 /\ Seq.length vrow == SZ.v wd /\ Seq.length vfp == 3 /\ Seq.length vw == 16 /\
               forms_rep bf vw beta vsel)
returns r: e
ensures A.pts_to row #pr vrow ** A.pts_to fp #pf vfp ** A.pts_to wts #pw vw ** A.pts_to sel #ps vsel **
  pure (Seq.length bf == 6 /\ SZ.v t < 6 /\
        r == ML.dot vfp (Seq.init (Seq.length (Seq.index bf (SZ.v t))) (form_value_at (Seq.index bf (SZ.v t)) vrow)))
{
  row_colf_exact vrow (SZ.v wd);
  forms_rep_at bf vw beta vsel (SZ.v t) 0 (col_of vrow);
  forms_rep_at bf vw beta vsel (SZ.v t) 1 (col_of vrow);
  forms_rep_at bf vw beta vsel (SZ.v t) 2 (col_of vrow);
  forms_dot_eq vfp (Seq.index bf (SZ.v t)) vrow;
  A.pts_to_len sel;
  let v0 = forms_value 0sz t wts beta sel row wd;
  let v1 = forms_value 1sz t wts beta sel row wd;
  let v2 = forms_value 2sz t wts beta sel row wd;
  A.pts_to_len fp;
  let f0 = A.(fp.(0sz));
  let f1 = A.(fp.(1sz));
  let f2 = A.(fp.(2sz));
  eadd (eadd (eadd zero (emul f0 v0)) (emul f1 v1)) (emul f2 v2)
}
#pop-options

let table_final_eq (cp fp: Seq.seq e) (t: nat) (bft: Seq.seq form) (w final: e) (ev: Seq.seq e) (sm fd: e)
  : Lemma (requires Seq.length cp == 2 /\ sm == summand cp t ev /\
                    fd == ML.dot fp (Seq.init (Seq.length bft) (form_value_at bft ev)))
          (ensures table_final cp fp (table_at t) bft w (cursor_at t) final ev == eadd final (emul w (eadd sm fd)))
  = summand_eq cp t ev

#push-options "--z3rlimit 200"
/// Table `t`: its evaluations read into `ev[base, base + width)`, and the terminal sum with its terms added
/// (`table_final`).
fn table_one (w: warr) (t base: SZ.t) (ev tpt bpt cp fp wts sel: A.array e) (heights: A.array U32.t)
             (n: SZ.t) (depth: U32.t) (beta final: e) (bf: erased (Seq.seq (Seq.seq form)))
             (#pd: erased pdata) (#o: erased (option pstate)) (#vev: erased (Seq.seq e))
             (#ptp: perm) (#vt: erased (Seq.seq e)) (#pb: perm) (#vb: erased (Seq.seq e))
             (#pc: perm) (#vcp: erased (Seq.seq e)) (#pf: perm) (#vfp: erased (Seq.seq e))
             (#pw: perm) (#vw: erased (Seq.seq e)) (#ps: perm) (#vsel: erased (Seq.seq e))
             (#ph: perm) (#vh: erased (Seq.seq U32.t))
requires world w pd o ** A.pts_to ev vev ** A.pts_to tpt #ptp vt ** A.pts_to bpt #pb vb ** A.pts_to cp #pc vcp **
         A.pts_to fp #pf vfp ** A.pts_to wts #pw vw ** A.pts_to sel #ps vsel ** A.pts_to heights #ph vh **
         pure (Some? o /\ SZ.v t < 6 /\ SZ.v base == LD.padding_base (SZ.v t) /\ Seq.length vev == 153 /\
               SZ.v n <= Seq.length vt /\ Seq.length vb == 63 /\ U32.v depth <= 63 /\ Seq.length vcp == 2 /\
               Seq.length vfp == 3 /\ Seq.length vw == 16 /\ Seq.length vh == 6 /\ forms_rep bf vw beta vsel /\
               (forall (i: nat). i < 6 ==> U32.v (Seq.index vh i) <= 30))
returns r: tres
ensures exists* o' vev'. world w pd o' ** A.pts_to ev vev' ** A.pts_to tpt #ptp vt ** A.pts_to bpt #pb vb **
  A.pts_to cp #pc vcp ** A.pts_to fp #pf vfp ** A.pts_to wts #pw vw ** A.pts_to sel #ps vsel **
  A.pts_to heights #ph vh **
  pure (Some? o /\ SZ.v t < 6 /\ Seq.length vev == 153 /\ Seq.length vev' == 153 /\
        SZ.v base + LD.width_of (SZ.v t) <= 153 /\ Seq.length bf == 6 /\ SZ.v n <= Seq.length vt /\
        (forall (k: nat). k < 153 /\ (k < SZ.v base \/ SZ.v base + LD.width_of (SZ.v t) <= k) ==>
           Seq.index vev' k == Seq.index vev k) /\
        r.tok == Some? (run (read_scalars (LD.width_of (SZ.v t))) (Some?.v o)) /\
        (r.tok ==> Some? o' /\ nroots o' == nroots o /\
           run (read_scalars (LD.width_of (SZ.v t))) (Some?.v o) ==
             Some (Seq.slice vev' (SZ.v base) (SZ.v base + LD.width_of (SZ.v t)), Some?.v o') /\
           r.tfinal == table_final vcp vfp (table_at (SZ.v t)) (Seq.index bf (SZ.v t))
                         (get_d (table_weights (L.nats32 vh) (G.gsl vb (U32.v depth)) (Seq.slice vt 0 (SZ.v n)))
                                    (SZ.v t) zero)
                         (cursor_at (SZ.v t)) final (Seq.slice vev' (SZ.v base) (SZ.v base + LD.width_of (SZ.v t)))))
{
  LD.padding_fits (SZ.v t);
  let wd = SZ.uint32_to_sizet (D.width t);
  A.pts_to_len ev;
  let ok = w_read w ev base wd;
  if (not ok) {
    Mktres false zero
  } else {
    with vev1. assert (A.pts_to ev vev1);
    let pt : erased (Seq.seq e) = hide (Seq.slice vt 0 (SZ.v n));
    let ep : erased (Seq.seq e) = hide (G.gsl vb (U32.v depth));
    A.pts_to_len heights;
    let h = A.(heights.(t));
    table_weight_at (L.nats32 vh) ep pt (SZ.v t);
    let wt = table_weight h tpt bpt n depth;
    let row = Sub.sub ev base (SZ.add base wd);
    let sm = summand_impl t row wd cp;
    let fd = table_forms t row wd fp wts sel beta bf;
    Sub.unsub_id ev (SZ.v base) (SZ.v (SZ.add base wd)) row;
    table_final_eq vcp vfp (SZ.v t) (Seq.index bf (SZ.v t)) wt final
      (Seq.slice vev1 (SZ.v base) (SZ.v base + SZ.v wd)) sm fd;
    Mktres true (eadd final (emul wt (eadd sm fd)))
  }
}
#pop-options
