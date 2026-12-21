module LeanVm.Bus.TableRun

/// `table_sumcheck_impl`: the table sumcheck over the generated tables, proved against `run` of
/// `LeanVm.Spec.Bus.table_sumcheck`: it succeeds exactly when the run does, ends in its state, and returns its rows.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.Bus
open LeanVm.Whir.World
open LeanVm.Bus.Steps
open LeanVm.Bus.Forms
open LeanVm.Bus.TableSpec
open LeanVm.Bus.Table

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U32 = FStar.UInt32
module R = Pulse.Lib.Reference
module LD = LeanVm.Spec.LayoutData
module L = LeanVm.Layout
module D = LeanVm.Bus.Data
module G = LeanVm.Bus.Gkr
module Sub = Hacl.Impl.Sub

#set-options "--using_facts_from '* -LeanVm.Spec.Layout -LeanVm.Spec.LayoutData.term_a -LeanVm.Spec.LayoutData.term_b -LeanVm.Spec.LayoutData.term_c'"

/// The table sumcheck's arrays: the challenges, the point, the rounds' flags (clear) and factors (30 each), the
/// tables' evaluations (153, table `t` at `padding_base t`).
noeq type sbuf = {
  ch: A.array e;
  tpt: A.array e;
  tfl: A.array bool;
  tvl: A.array e;
  ev: A.array e;
}

let all_false (v: Seq.seq bool) : prop = forall (i: nat). i < Seq.length v ==> Seq.index v i == false

/// The loop's state after table `t`: the rows so far in front of the rest's run equal the whole run.
let terms_inv (cp fp pt: Seq.seq e) (hh: Seq.seq nat) (bf: Seq.seq (Seq.seq form)) (ws: Seq.seq e) (s1: pstate)
              (t: nat) (vev: Seq.seq e) (fin: e) (st: pstate) : prop =
  prepend_rows (out_upto pt hh vev t) (run (table_terms cp fp pt (rows_from hh bf ws t) (cursor_at t) fin) st) ==
  run (table_terms cp fp pt (rows_from hh bf ws 0) 0 zero) s1

let prepend_nil (r: option ((e & list (Seq.seq e & Seq.seq e)) & pstate)) : Lemma (prepend_rows [] r == r) =
  match r with None -> () | Some ((f, rs), s) -> ()

/// The rows' arrays' shared facts.
let run_ok (vh: Seq.seq U32.t) (vcp vfp vb vw: Seq.seq e) (depth: U32.t) (n: nat) (vt: Seq.seq e) : prop =
  Seq.length vh == 6 /\ (forall (i: nat). i < 6 ==> U32.v (Seq.index vh i) <= 30) /\ Seq.length vcp == 2 /\
  Seq.length vfp == 3 /\ Seq.length vb == 63 /\ U32.v depth <= 63 /\ Seq.length vw == 16 /\ n <= Seq.length vt

let step_lemmas (cp fp pt: Seq.seq e) (hh: Seq.seq nat) (bf: Seq.seq (Seq.seq form)) (ep: Seq.seq e) (t: nat)
                (fin: e) (pre: list (Seq.seq e & Seq.seq e)) (s: pstate)
  : Lemma (requires t < 6 /\ Seq.length hh == 6 /\ Seq.length bf == 6)
          (ensures (let ws = table_weights hh ep pt in
                    Seq.length ws == 6 /\
                    get_d ws t zero == Seq.index ws t /\
                    cursor_at t + n_constraints (table_at t) == cursor_at (t + 1) /\
                    prepend_rows pre (run (table_terms cp fp pt (rows_from hh bf ws t) (cursor_at t) fin) s) ==
                    (match run (read_scalars (LD.width_of t)) s with
                     | None -> None
                     | Some (ev, s1) ->
                       prepend_rows (pre @ [(take_s pt (Seq.index hh t), ev)])
                         (run (table_terms cp fp pt (rows_from hh bf ws (t + 1)) (cursor_at (t + 1))
                                 (table_final cp fp (table_at t) (Seq.index bf t) (Seq.index ws t) (cursor_at t) fin ev))
                              s1))))
  = let ws = table_weights hh ep pt in
    table_weight_at hh ep pt t;
    rows_from_cons hh bf ws t;
    cursor_step t;
    table_terms_step cp fp pt (table_at t) (Seq.index hh t) (Seq.index bf t) (Seq.index ws t)
      (rows_from hh bf ws (t + 1)) (cursor_at t) fin pre s

/// Table `t`'s evaluations in the array.
let row_of (v: Seq.seq e) (t: nat) : Seq.seq e =
  let b = LD.padding_base t in
  let w = LD.width_of t in
  if b + w <= Seq.length v then Seq.slice v b (b + w) else Seq.empty

let out_upto_step (pt: Seq.seq e) (hh: Seq.seq nat) (v: Seq.seq e) (t: nat)
  : Lemma (requires t < 6 /\ Seq.length v == 153 /\ Seq.length hh == 6)
          (ensures LD.padding_base t + LD.width_of t <= 153 /\
                   row_of v t == Seq.slice v (LD.padding_base t) (LD.padding_base t + LD.width_of t) /\
                   out_upto pt hh v (t + 1) == out_upto pt hh v t @ [(take_s pt (Seq.index hh t), row_of v t)])
  = LD.padding_fits t

#push-options "--z3rlimit 150"
/// One table of the loop: `terms_inv` from `t` to `t + 1`, or the whole run fails.
fn terms_step (w: warr) (b: sbuf) (heights: A.array U32.t) (cp fp bpt wts sel: A.array e) (depth: U32.t)
              (beta: e) (n t base: SZ.t) (fin: e) (bf: erased (Seq.seq (Seq.seq form)))
              (s1: erased pstate) (s0: erased pstate)
              (#pd: erased pdata) (#o: erased (option pstate)) (#vev #vt: erased (Seq.seq e))
              (#ph: perm) (#vh: erased (Seq.seq U32.t)) (#pc: perm) (#vcp: erased (Seq.seq e))
              (#pf: perm) (#vfp: erased (Seq.seq e)) (#pb: perm) (#vb: erased (Seq.seq e))
              (#pw: perm) (#vw: erased (Seq.seq e)) (#ps: perm) (#vsel: erased (Seq.seq e))
requires world w pd o ** A.pts_to b.ev vev ** A.pts_to b.tpt vt ** A.pts_to heights #ph vh ** A.pts_to cp #pc vcp **
         A.pts_to fp #pf vfp ** A.pts_to bpt #pb vb ** A.pts_to wts #pw vw ** A.pts_to sel #ps vsel **
         pure (Some? o /\ SZ.v t < 6 /\ SZ.v base == LD.padding_base (SZ.v t) /\ Seq.length vev == 153 /\
               run_ok vh vcp vfp vb vw depth (SZ.v n) vt /\ forms_rep bf vw beta vsel /\
               terms_inv vcp vfp (Seq.slice vt 0 (SZ.v n)) (L.nats32 vh) bf
                 (table_weights (L.nats32 vh) (G.gsl vb (U32.v depth)) (Seq.slice vt 0 (SZ.v n))) s1 (SZ.v t) vev fin
                 (Some?.v o))
returns r: tres
ensures exists* o' vev'. world w pd o' ** A.pts_to b.ev vev' ** A.pts_to b.tpt vt ** A.pts_to heights #ph vh **
  A.pts_to cp #pc vcp ** A.pts_to fp #pf vfp ** A.pts_to bpt #pb vb ** A.pts_to wts #pw vw ** A.pts_to sel #ps vsel **
  pure (Seq.length vev' == 153 /\ SZ.v t < 6 /\ SZ.v n <= Seq.length vt /\
        (r.tok ==> Some? o' /\ nroots o' == nroots o /\
           terms_inv vcp vfp (Seq.slice vt 0 (SZ.v n)) (L.nats32 vh) bf
             (table_weights (L.nats32 vh) (G.gsl vb (U32.v depth)) (Seq.slice vt 0 (SZ.v n))) s1 (SZ.v t + 1) vev'
             r.tfinal (Some?.v o')) /\
        (not r.tok ==> run (table_terms vcp vfp (Seq.slice vt 0 (SZ.v n)) (rows_from (L.nats32 vh) bf
                          (table_weights (L.nats32 vh) (G.gsl vb (U32.v depth)) (Seq.slice vt 0 (SZ.v n))) 0) 0 zero) s1
                       == None))
{
  let pt : erased (Seq.seq e) = hide (Seq.slice vt 0 (SZ.v n));
  let hh : erased (Seq.seq nat) = hide (L.nats32 vh);
  let ep : erased (Seq.seq e) = hide (G.gsl vb (U32.v depth));
  step_lemmas vcp vfp pt hh bf ep (SZ.v t) fin (out_upto pt hh vev (SZ.v t)) (Some?.v o);
  let r = table_one w t base b.ev b.tpt bpt cp fp wts sel heights n depth beta fin bf;
  with vev2. assert (A.pts_to b.ev vev2);
  out_upto_frame pt hh vev vev2 (SZ.v t);
  out_upto_step pt hh vev2 (SZ.v t);
  r
}
#pop-options

#push-options "--z3rlimit 150"
/// The six tables after the sumcheck: the run of `table_terms` from table 0, its rows the arrays' (`out_upto`).
fn tables_loop (w: warr) (b: sbuf) (heights: A.array U32.t) (cp fp bpt wts sel: A.array e) (depth: U32.t)
               (beta: e) (n: SZ.t) (bf: erased (Seq.seq (Seq.seq form))) (s0: erased pstate)
               (#pd: erased pdata) (#o: erased (option pstate)) (#vev #vt: erased (Seq.seq e))
               (#ph: perm) (#vh: erased (Seq.seq U32.t)) (#pc: perm) (#vcp: erased (Seq.seq e))
               (#pf: perm) (#vfp: erased (Seq.seq e)) (#pb: perm) (#vb: erased (Seq.seq e))
               (#pw: perm) (#vw: erased (Seq.seq e)) (#ps: perm) (#vsel: erased (Seq.seq e))
requires world w pd o ** A.pts_to b.ev vev ** A.pts_to b.tpt vt ** A.pts_to heights #ph vh ** A.pts_to cp #pc vcp **
         A.pts_to fp #pf vfp ** A.pts_to bpt #pb vb ** A.pts_to wts #pw vw ** A.pts_to sel #ps vsel **
         pure (Some? o /\ Seq.length vev == 153 /\ run_ok vh vcp vfp vb vw depth (SZ.v n) vt /\
               forms_rep bf vw beta vsel)
returns r: tres
ensures exists* o' vev'. world w pd o' ** A.pts_to b.ev vev' ** A.pts_to b.tpt vt ** A.pts_to heights #ph vh **
  A.pts_to cp #pc vcp ** A.pts_to fp #pf vfp ** A.pts_to bpt #pb vb ** A.pts_to wts #pw vw ** A.pts_to sel #ps vsel **
  pure (Seq.length vev' == 153 /\ SZ.v n <= Seq.length vt /\
        r.tok == Some? (run (table_terms vcp vfp (Seq.slice vt 0 (SZ.v n)) (rows_from (L.nats32 vh) bf
                          (table_weights (L.nats32 vh) (G.gsl vb (U32.v depth)) (Seq.slice vt 0 (SZ.v n))) 0) 0 zero)
                        (st_of o s0)) /\
        (r.tok ==> Some? o' /\ nroots o' == nroots o /\
           run (table_terms vcp vfp (Seq.slice vt 0 (SZ.v n)) (rows_from (L.nats32 vh) bf
                  (table_weights (L.nats32 vh) (G.gsl vb (U32.v depth)) (Seq.slice vt 0 (SZ.v n))) 0) 0 zero)
               (st_of o s0) ==
           Some ((r.tfinal, out_upto (Seq.slice vt 0 (SZ.v n)) (L.nats32 vh) vev' 6), Some?.v o')))
{
  let s1 : erased pstate = hide (st_of o s0);
  let pt : erased (Seq.seq e) = hide (Seq.slice vt 0 (SZ.v n));
  let hh : erased (Seq.seq nat) = hide (L.nats32 vh);
  let ws : erased (Seq.seq e) = hide (table_weights hh (G.gsl vb (U32.v depth)) pt);
  prepend_nil (run (table_terms vcp vfp pt (rows_from hh bf ws 0) 0 zero) s1);
  let mut t = 0sz;
  let mut base = 0sz;
  let mut fin = zero;
  let mut ok = true;
  while (let vtt = !t; let vok = !ok; vok && SZ.lt vtt 6sz)
  invariant exists* (vtt vbase: SZ.t) (vfin: e) (vok: bool) (o2: option pstate) (vev1: Seq.seq e).
    R.pts_to t vtt ** R.pts_to base vbase ** R.pts_to fin vfin ** R.pts_to ok vok ** world w pd o2 **
    A.pts_to b.ev vev1 ** A.pts_to b.tpt vt ** A.pts_to heights #ph vh ** A.pts_to cp #pc vcp **
    A.pts_to fp #pf vfp ** A.pts_to bpt #pb vb ** A.pts_to wts #pw vw ** A.pts_to sel #ps vsel **
    pure (SZ.v vtt <= 6 /\ Seq.length vev1 == 153 /\
          (vok ==> Some? o2 /\ nroots o2 == nroots o /\ SZ.v vbase == LD.padding_base (SZ.v vtt) /\
                   terms_inv vcp vfp pt hh bf ws s1 (SZ.v vtt) vev1 vfin (Some?.v o2)) /\
          (not vok ==> run (table_terms vcp vfp pt (rows_from hh bf ws 0) 0 zero) s1 == None))
  decreases (6 - SZ.v (!t) + (if !ok then 1 else 0))
  {
    let vtt = !t;
    let vbase = !base;
    let vfin = !fin;
    let r = terms_step w b heights cp fp bpt wts sel depth beta n vtt vbase vfin bf s1 s0;
    if (r.tok) {
      LD.padding_fits (SZ.v vtt);
      let wd = SZ.uint32_to_sizet (D.width vtt);
      let lim = 153sz;
      SZ.fits_lte (SZ.v vbase + SZ.v wd) (SZ.v lim);
      fin := r.tfinal;
      base := SZ.add vbase wd;
      t := SZ.add vtt 1sz;
    } else {
      ok := false;
    }
  };
  let vok = !ok;
  let vfin = !fin;
  if (vok) {
    with o2. assert (world w pd o2);
    with vev1. assert (A.pts_to b.ev vev1);
    rows_from_end hh bf ws;
    table_terms_nil vcp vfp pt (cursor_at 6) vfin (out_upto pt hh vev1 6) (st_of o2 s0);
    Mktres true vfin
  } else {
    Mktres false zero
  }
}
#pop-options

#push-options "--z3rlimit 200"
/// `table_sumcheck tables heights bf cp fp ep target`, `ep` the bus point `bpt[0, depth)`: the point into
/// `tpt[0, n)`, `n` the largest height, and each table's evaluations into `ev`.
fn table_sumcheck_impl (w: warr) (b: sbuf) (heights: A.array U32.t) (cp fp bpt wts sel: A.array e) (depth: U32.t)
                       (beta target: e) (bf: erased (Seq.seq (Seq.seq form)))
                       (#pd: erased pdata) (#o: erased (option pstate))
                       (#vch #vtpt: erased (Seq.seq e)) (#vfl: erased (Seq.seq bool)) (#vvl #vev: erased (Seq.seq e))
                       (#ph: perm) (#vh: erased (Seq.seq U32.t)) (#pc: perm) (#vcp: erased (Seq.seq e))
                       (#pf: perm) (#vfp: erased (Seq.seq e)) (#pb: perm) (#vb: erased (Seq.seq e))
                       (#pw: perm) (#vw: erased (Seq.seq e)) (#ps: perm) (#vsel: erased (Seq.seq e))
requires world w pd o ** A.pts_to b.ch vch ** A.pts_to b.tpt vtpt ** A.pts_to b.tfl vfl ** A.pts_to b.tvl vvl **
         A.pts_to b.ev vev ** A.pts_to heights #ph vh ** A.pts_to cp #pc vcp ** A.pts_to fp #pf vfp **
         A.pts_to bpt #pb vb ** A.pts_to wts #pw vw ** A.pts_to sel #ps vsel **
         pure (Some? o /\ Seq.length vch == 30 /\ Seq.length vtpt == 30 /\ Seq.length vfl == 30 /\ all_false vfl /\
               Seq.length vvl == 30 /\ Seq.length vev == 153 /\ Seq.length vh == 6 /\
               (forall (i: nat). i < 6 ==> U32.v (Seq.index vh i) <= 30) /\
               Seq.length vcp == 2 /\ Seq.length vfp == 3 /\ Seq.length vb == 63 /\ U32.v depth <= 63 /\
               Seq.length vw == 16 /\ forms_rep bf vw beta vsel)
returns ok: bool
ensures exists* o' vch' vtpt' vev'. world w pd o' ** A.pts_to b.ch vch' ** A.pts_to b.tpt vtpt' **
  A.pts_to b.tfl vfl ** A.pts_to b.tvl vvl ** A.pts_to b.ev vev' ** A.pts_to heights #ph vh ** A.pts_to cp #pc vcp **
  A.pts_to fp #pf vfp ** A.pts_to bpt #pb vb ** A.pts_to wts #pw vw ** A.pts_to sel #ps vsel **
  pure (Some? o /\ Seq.length vch' == 30 /\ Seq.length vtpt' == 30 /\ Seq.length vev' == 153 /\
        ran_to (table_sumcheck tables (L.nats32 vh) bf vcp vfp (G.gsl vb (U32.v depth)) target) (Some?.v o) ok
               (out_upto (G.gsl vtpt' (max_from 0 (L.nats32 vh))) (L.nats32 vh) vev' 6) o' /\
        (ok ==> nroots o' == nroots o))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  let hh : erased (Seq.seq nat) = hide (L.nats32 vh);
  let ep : erased (Seq.seq e) = hide (G.gsl vb (U32.v depth));
  table_sumcheck_unfold tables hh bf vcp vfp ep target s0;
  let n = max_height heights;
  A.pts_to_len b.ch;
  A.pts_to_len b.tpt;
  A.pts_to_len b.tfl;
  A.pts_to_len b.tvl;
  let fl = Sub.sub b.tfl 0sz n;
  let vl = Sub.sub b.tvl 0sz n;
  let cs = Sub.sub b.ch 0sz n;
  let sc = w_sumcheck_plain w target 4sz fl vl n cs;
  Sub.unsub_id b.tfl 0 (SZ.v n) fl;
  Sub.unsub_id b.tvl 0 (SZ.v n) vl;
  with vcs. assert (A.pts_to cs vcs);
  Sub.unsub b.ch 0 (SZ.v n) cs;
  with vch1. assert (A.pts_to b.ch vch1);
  assert (pure (Seq.equal (Seq.slice vch1 0 (SZ.v n)) vcs));
  if (not sc.ok) {
    false
  } else {
    reverse_into b.ch b.tpt n;
    let r = tables_loop w b heights cp fp bpt wts sel depth beta n bf s0;
    if (r.tok) {
      e_eq r.tfinal sc.value
    } else {
      false
    }
  }
}
#pop-options
