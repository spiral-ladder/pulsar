module LeanVm.Bus.Gkr

/// The bus GKR (`verify_gkr_grand_products`), proved against `run` of `LeanVm.Spec.Bus.verify_gkr_grand_products`.
/// A step is split where the spec's sumcheck ends: `gkr_round` runs the combiner and the sumcheck, `gkr_children`
/// what is left (`gkr_tail`). The layer loop follows `gkr_walk`.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.Bus
open LeanVm.Whir.World
open LeanVm.Bus.Steps

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module R = Pulse.Lib.Reference
module SC = LeanVm.Sumcheck
module RS = LeanVm.Spec.RingSwitch
module ML = LeanVm.Spec.Multilinear
module MI = LeanVm.Multilinear
module Sub = Hacl.Impl.Sub

/// The GKR's arrays: the trees' values (3), the point (63), a sumcheck's challenges (63), its equality flags (63,
/// all set), the children (three of up to 4), `y` (2) and the products (3).
noeq type gbuf = {
  vals: A.array e;
  pt: A.array e;
  x: A.array e;
  flags: A.array bool;
  ch: A.array e;
  y: A.array e;
  prods: A.array e;
}

/// The scratch arrays, with their sizes.
let gscratch (g: gbuf) : slprop =
  exists* (vx: Seq.seq e) (vflags: Seq.seq bool) (vch vy vprods: Seq.seq e).
    A.pts_to g.x vx ** A.pts_to g.flags vflags ** A.pts_to g.ch vch ** A.pts_to g.y vy ** A.pts_to g.prods vprods **
    pure (Seq.length vx == 63 /\ Seq.length vflags == 63 /\ all_true vflags /\ Seq.length vch == 12 /\
          Seq.length vy == 2 /\ Seq.length vprods == 3)

/// The first `n` entries, or all of them.
let gsl (s: Seq.seq e) (n: nat) : Seq.seq e = if n <= Seq.length s then Seq.slice s 0 n else s

/// The walk's state in memory.
let gst (vvals vpt: Seq.seq e) (n: nat) : gkr_state = { values = vvals; point = gsl vpt n }

/// What a step does after its sumcheck: the children, the check, `y`.
let gkr_tail (step: nat) (comb: e) (xc: Seq.seq e & e) (s3: pstate) : option (gkr_state & pstate) =
  match read3 (pow2 step) s3 with
  | None -> None
  | Some (c, s6) ->
    if snd xc = poly_eval (products (ch0 c) (ch1 c) (ch2 c)) comb then
      let (y, s8) = RS.samples s6 step in
      Some ({ values = child_values (ch0 c) (ch1 c) (ch2 c) y; point = Seq.append y (fst xc) }, s8)
    else None

let gkr_step_tail (step: nat { step == 1 \/ step == 2 }) (last: bool) (st: gkr_state) (s: pstate)
  : Lemma (run (gkr_step step last st) s ==
           (let (comb, sp) = LeanVm.Spec.Sponge.squeeze s.sponge in
            match run (sumcheck (poly_eval st.values comb) (pow2 step + 1) (as_equalities st.point))
                      { s with sponge = sp } with
            | None -> None
            | Some (xc, s3) -> gkr_tail step comb xc s3))
  = run_gkr_step step last st s

let pow2_steps () : Lemma (pow2 1 == 2 /\ pow2 2 == 4) = assert_norm (pow2 1 == 2 /\ pow2 2 == 4)

/// `prodE` of `ch[lo, lo + n)`.
fn prod_at (ch: A.array e) (lo n: SZ.t) (#vch: erased (Seq.seq e))
requires A.pts_to ch vch ** pure (SZ.v lo + SZ.v n <= Seq.length vch)
returns r: e
ensures A.pts_to ch vch ** pure (SZ.v lo + SZ.v n <= Seq.length vch /\
                                 r == ML.prod_e (Seq.slice vch (SZ.v lo) (SZ.v lo + SZ.v n)))
{
  A.pts_to_len ch;
  let hi = SZ.add lo n;
  let c = Sub.sub ch lo hi;
  let r = MI.prod_impl c n;
  Sub.unsub_id ch (SZ.v lo) (SZ.v hi) c;
  r
}

#push-options "--z3rlimit 40"
/// `multilinearEval ch[lo, lo + 2^n) y[0, n)`; `ch` is overwritten there.
fn mle_at (ch: A.array e) (lo len: SZ.t) (y: A.array e) (n: SZ.t) (#vch #vy: erased (Seq.seq e))
requires A.pts_to ch vch ** A.pts_to y vy **
         pure (SZ.v lo + SZ.v len <= Seq.length vch /\ SZ.v len == pow2 (SZ.v n) /\ SZ.v n <= Seq.length vy)
returns r: e
ensures exists* vch'. A.pts_to ch vch' ** A.pts_to y vy **
  pure (SZ.v lo + SZ.v len <= Seq.length vch /\ SZ.v n <= Seq.length vy /\ Seq.length vch' == Seq.length vch /\
        r == ML.multilinear_eval (Seq.slice vch (SZ.v lo) (SZ.v lo + SZ.v len)) (Seq.slice vy 0 (SZ.v n)) /\
        (forall (k: nat). k < Seq.length vch /\ (k < SZ.v lo \/ SZ.v lo + SZ.v len <= k) ==>
           Seq.index vch' k == Seq.index vch k))
{
  A.pts_to_len ch;
  A.pts_to_len y;
  let hi = SZ.add lo len;
  let c = Sub.sub ch lo hi;
  let yy = Sub.sub y 0sz n;
  let r = MI.multilinear_eval_impl c len yy n;
  Sub.unsub_id y 0 (SZ.v n) yy;
  A.pts_to_len c;
  Sub.unsub ch (SZ.v lo) (SZ.v hi) c;
  r
}
#pop-options

#push-options "--z3rlimit 60"
/// The new point `y[0, step) ++ x[0, plen)` into `pt[0, step + plen)`.
fn set_point (pt x y: A.array e) (step plen: SZ.t) (#vpt #vx #vy: erased (Seq.seq e))
requires A.pts_to pt vpt ** A.pts_to x vx ** A.pts_to y vy **
         pure (SZ.v step <= Seq.length vy /\ SZ.v plen <= Seq.length vx /\ SZ.v step + SZ.v plen <= Seq.length vpt)
ensures exists* vpt'. A.pts_to pt vpt' ** A.pts_to x vx ** A.pts_to y vy **
  pure (Seq.length vpt' == Seq.length vpt /\ SZ.v step <= Seq.length vy /\ SZ.v plen <= Seq.length vx /\
        SZ.v step + SZ.v plen <= Seq.length vpt /\
        Seq.slice vpt' 0 (SZ.v step + SZ.v plen) ==
        Seq.append (Seq.slice vy 0 (SZ.v step)) (Seq.slice vx 0 (SZ.v plen)))
{
  A.pts_to_len pt;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi plen)
  invariant exists* (vi: SZ.t) (vp1: Seq.seq e).
    R.pts_to i vi ** A.pts_to pt vp1 ** A.pts_to x vx **
    pure (SZ.v vi <= SZ.v plen /\ Seq.length vp1 == Seq.length vpt /\
          (forall (k: nat). k < SZ.v vi ==> Seq.index vp1 (SZ.v step + k) == Seq.index vx k))
  decreases (SZ.v plen - SZ.v (!i))
  {
    let vi = !i;
    let c = A.(x.(vi));
    A.(pt.(SZ.add step vi) <- c);
    i := SZ.add vi 1sz;
  };
  let mut j = 0sz;
  while (let vj = !j; SZ.lt vj step)
  invariant exists* (vj: SZ.t) (vp1: Seq.seq e).
    R.pts_to j vj ** A.pts_to pt vp1 ** A.pts_to y vy **
    pure (SZ.v vj <= SZ.v step /\ Seq.length vp1 == Seq.length vpt /\
          (forall (k: nat). k < SZ.v plen ==> Seq.index vp1 (SZ.v step + k) == Seq.index vx k) /\
          (forall (k: nat). k < SZ.v vj ==> Seq.index vp1 k == Seq.index vy k))
  decreases (SZ.v step - SZ.v (!j))
  {
    let vj = !j;
    let c = A.(y.(vj));
    A.(pt.(vj) <- c);
    j := SZ.add vj 1sz;
  };
  with vp1. assert (A.pts_to pt vp1);
  assert (pure (Seq.equal (Seq.slice vp1 0 (SZ.v step + SZ.v plen))
                          (Seq.append (Seq.slice vy 0 (SZ.v step)) (Seq.slice vx 0 (SZ.v plen)))));
  ()
}
#pop-options

/// The three children read: `read3` is the three reads in turn.
let read3_some (w: nat) (s3 s4 s5 s6: pstate) (c0 c1 c2: Seq.seq e)
  : Lemma (requires run (read_scalars w) s3 == Some (c0, s4) /\ run (read_scalars w) s4 == Some (c1, s5) /\
                    run (read_scalars w) s5 == Some (c2, s6))
          (ensures read3 w s3 == Some ((c0, c1, c2), s6))
  = ()

let products_eq (vp: Seq.seq e) (c0 c1 c2: Seq.seq e)
  : Lemma (requires Seq.length vp == 3 /\ Seq.index vp 0 == ML.prod_e c0 /\ Seq.index vp 1 == ML.prod_e c1 /\
                    Seq.index vp 2 == ML.prod_e c2)
          (ensures Seq.slice vp 0 3 == products c0 c1 c2)
  = assert (Seq.equal (Seq.slice vp 0 3) (products c0 c1 c2))

let values_eq (vv: Seq.seq e) (c0 c1 c2 y: Seq.seq e)
  : Lemma (requires Seq.length vv == 3 /\ Seq.index vv 0 == ML.multilinear_eval c0 y /\
                    Seq.index vv 1 == ML.multilinear_eval c1 y /\ Seq.index vv 2 == ML.multilinear_eval c2 y)
          (ensures vv == child_values c0 c1 c2 y)
  = assert (Seq.equal vv (child_values c0 c1 c2 y))

/// A child's entries, unchanged by the writes after the reads.
let child_of (vch: Seq.seq e) (lo wd: nat) : Seq.seq e =
  if lo + wd <= Seq.length vch then Seq.slice vch lo (lo + wd) else Seq.empty

#push-options "--z3rlimit 200"
/// The children, the check, `y` and the new state: `gkr_tail`. `x[0, plen)` holds the sumcheck's challenges.
fn gkr_children (w: warr) (g: gbuf) (step plen: SZ.t) (comb claim: e)
                (#pd: erased pdata) (#o: erased (option pstate))
                (#vvals #vpt #vx #vch #vy #vprods: erased (Seq.seq e)) (#xc: erased (Seq.seq e & e))
requires world w pd o ** A.pts_to g.vals vvals ** A.pts_to g.pt vpt ** A.pts_to g.x vx ** A.pts_to g.ch vch **
         A.pts_to g.y vy ** A.pts_to g.prods vprods **
         pure (Some? o /\ (SZ.v step == 1 \/ SZ.v step == 2) /\ SZ.v plen + SZ.v step <= 63 /\
               Seq.length vvals == 3 /\ Seq.length vpt == 63 /\ Seq.length vx == 63 /\ Seq.length vch == 12 /\
               Seq.length vy == 2 /\ Seq.length vprods == 3 /\
               snd xc == claim /\ Seq.slice vx 0 (SZ.v plen) == fst xc)
returns ok: bool
ensures exists* o' vvals' vpt' vch' vy' vprods'.
  world w pd o' ** A.pts_to g.vals vvals' ** A.pts_to g.pt vpt' ** A.pts_to g.x vx ** A.pts_to g.ch vch' **
  A.pts_to g.y vy' ** A.pts_to g.prods vprods' **
  pure (Some? o /\ Seq.length vvals' == 3 /\ Seq.length vpt' == 63 /\ Seq.length vch' == 12 /\
        Seq.length vy' == 2 /\ Seq.length vprods' == 3 /\
        ok == Some? (gkr_tail (SZ.v step) comb xc (Some?.v o)) /\
        (ok ==> Some? o' /\ nroots o' == nroots o /\
                gkr_tail (SZ.v step) comb xc (Some?.v o) ==
                Some (gst vvals' vpt' (SZ.v plen + SZ.v step), Some?.v o')))
{
  let s3 : erased pstate = hide (Some?.v (reveal o));
  pow2_steps ();
  A.pts_to_len g.ch;
  let wd = (if step = 1sz then 2sz else 4sz);
  let ok0 = w_read w g.ch 0sz wd;
  if (not ok0) {
    false
  } else {
    with o4. assert (world w pd o4);
    with vch1. assert (A.pts_to g.ch vch1);
    let ok1 = w_read w g.ch 4sz wd;
    if (not ok1) {
      false
    } else {
      with o5. assert (world w pd o5);
      with vch2. assert (A.pts_to g.ch vch2);
      let ok2 = w_read w g.ch 8sz wd;
      if (not ok2) {
        false
      } else {
        with o6. assert (world w pd o6);
        with vch3. assert (A.pts_to g.ch vch3);
        let c0 : erased (Seq.seq e) = hide (Seq.slice vch3 0 (SZ.v wd));
        let c1 : erased (Seq.seq e) = hide (Seq.slice vch3 4 (4 + SZ.v wd));
        let c2 : erased (Seq.seq e) = hide (Seq.slice vch3 8 (8 + SZ.v wd));
        assert (pure (Seq.equal c0 (Seq.slice vch1 0 (SZ.v wd))));
        assert (pure (Seq.equal c1 (Seq.slice vch2 4 (4 + SZ.v wd))));
        read3_some (pow2 (SZ.v step)) s3 (Some?.v o4) (Some?.v o5) (Some?.v o6) c0 c1 c2;
        let p0 = prod_at g.ch 0sz wd;
        let p1 = prod_at g.ch 4sz wd;
        let p2 = prod_at g.ch 8sz wd;
        A.pts_to_len g.prods;
        A.(g.prods.(0sz) <- p0);
        A.(g.prods.(1sz) <- p1);
        A.(g.prods.(2sz) <- p2);
        with vp1. assert (A.pts_to g.prods vp1);
        products_eq vp1 c0 c1 c2;
        let chk = SC.horner g.prods 3sz comb;
        if (not (e_eq claim chk)) {
          false
        } else {
          w_samples w g.y 0sz step;
          with vy1. assert (A.pts_to g.y vy1);
          let yv : erased (Seq.seq e) = hide (Seq.slice vy1 0 (SZ.v step));
          let v0 = mle_at g.ch 0sz wd g.y step;
          with vch4. assert (A.pts_to g.ch vch4);
          assert (pure (Seq.equal (Seq.slice vch4 4 (4 + SZ.v wd)) c1));
          assert (pure (Seq.equal (Seq.slice vch4 8 (8 + SZ.v wd)) c2));
          let v1 = mle_at g.ch 4sz wd g.y step;
          with vch5. assert (A.pts_to g.ch vch5);
          assert (pure (Seq.equal (Seq.slice vch5 8 (8 + SZ.v wd)) c2));
          let v2 = mle_at g.ch 8sz wd g.y step;
          A.pts_to_len g.vals;
          A.(g.vals.(0sz) <- v0);
          A.(g.vals.(1sz) <- v1);
          A.(g.vals.(2sz) <- v2);
          with vv1. assert (A.pts_to g.vals vv1);
          values_eq vv1 c0 c1 c2 yv;
          set_point g.pt g.x g.y step plen;
          true
        }
      }
    }
  }
}
#pop-options

#push-options "--z3rlimit 200"
/// One step of `step` levels at point length `plen`: `gkr_step`.
fn gkr_step_impl (w: warr) (g: gbuf) (step plen: SZ.t) (last: bool)
                 (#pd: erased pdata) (#o: erased (option pstate)) (#vvals #vpt: erased (Seq.seq e))
requires world w pd o ** A.pts_to g.vals vvals ** A.pts_to g.pt vpt ** gscratch g **
         pure (Some? o /\ (SZ.v step == 1 \/ SZ.v step == 2) /\ SZ.v plen + SZ.v step <= 63 /\
               Seq.length vvals == 3 /\ Seq.length vpt == 63)
returns ok: bool
ensures exists* o' vvals' vpt'. world w pd o' ** A.pts_to g.vals vvals' ** A.pts_to g.pt vpt' ** gscratch g **
  pure (Some? o /\ Seq.length vvals' == 3 /\ Seq.length vpt' == 63 /\
        ran_to (gkr_step (SZ.v step) last (gst vvals vpt (SZ.v plen))) (Some?.v o) ok
               (gst vvals' vpt' (SZ.v plen + SZ.v step)) o' /\
        (ok ==> nroots o' == nroots o))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  gkr_step_tail (SZ.v step) last (gst vvals vpt (SZ.v plen)) s0;
  unfold (gscratch g);
  with vx vflags vch vy vprods. assert (A.pts_to g.x vx ** A.pts_to g.flags vflags ** A.pts_to g.ch vch **
                                        A.pts_to g.y vy ** A.pts_to g.prods vprods);
  pow2_steps ();
  A.pts_to_len g.vals;
  A.pts_to_len g.pt;
  A.pts_to_len g.x;
  A.pts_to_len g.flags;
  let comb = w_sample w;
  let claim = SC.horner g.vals 3sz comb;
  assert (pure (Seq.equal (Seq.slice vvals 0 3) vvals));
  let cnt = (if step = 1sz then 3sz else 5sz);
  assert (pure (all_true (Seq.slice vflags 0 (SZ.v plen))));
  let fl = Sub.sub g.flags 0sz plen;
  let vl = Sub.sub g.pt 0sz plen;
  let xp = Sub.sub g.x 0sz plen;
  let r = w_sumcheck_eq w claim cnt fl vl plen xp;
  Sub.unsub_id g.flags 0 (SZ.v plen) fl;
  Sub.unsub_id g.pt 0 (SZ.v plen) vl;
  with vxp. assert (A.pts_to xp vxp);
  Sub.unsub g.x 0 (SZ.v plen) xp;
  with vx1. assert (A.pts_to g.x vx1);
  assert (pure (Seq.equal (Seq.slice vx1 0 (SZ.v plen)) vxp));
  if (not r.ok) {
    fold (gscratch g);
    false
  } else {
    let ok = gkr_children w g step plen comb r.value #_ #_ #_ #_ #_ #_ #_ #_ #(hide (reveal vxp, r.value));
    fold (gscratch g);
    ok
  }
}
#pop-options

/// What `gkr_impl` returns: whether the walk ran, and the count root.
type gres = { gok: bool; gcount: e }

let init_state (vv vpt: Seq.seq e) (shared count: e)
  : Lemma (requires Seq.length vv == 3 /\ Seq.index vv 0 == shared /\ Seq.index vv 1 == shared /\
                    Seq.index vv 2 == count /\ Seq.length vpt == 63)
          (ensures gst vv vpt 0 == gkr_init shared count)
  = assert (Seq.equal vv (three shared shared count));
    assert (Seq.equal (gsl vpt 0) Seq.empty)

#push-options "--z3rlimit 200"
/// `verify_gkr_grand_products depth`: the count root returned, the point in `pt[0, depth)`, the values in `vals`.
fn gkr_impl (w: warr) (g: gbuf) (depth: SZ.t)
            (#pd: erased pdata) (#o: erased (option pstate)) (#vvals #vpt: erased (Seq.seq e))
requires world w pd o ** A.pts_to g.vals vvals ** A.pts_to g.pt vpt ** gscratch g **
         pure (Some? o /\ SZ.v depth <= 63 /\ Seq.length vvals == 3 /\ Seq.length vpt == 63)
returns r: gres
ensures exists* o' vvals' vpt'. world w pd o' ** A.pts_to g.vals vvals' ** A.pts_to g.pt vpt' ** gscratch g **
  pure (Some? o /\ Seq.length vvals' == 3 /\ Seq.length vpt' == 63 /\ SZ.v depth <= 63 /\
        ran_to (verify_gkr_grand_products (SZ.v depth)) (Some?.v o) r.gok
               (r.gcount, Seq.slice vpt' 0 (SZ.v depth), vvals') o' /\
        (r.gok ==> nroots o' == nroots o))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  run_verify_gkr (SZ.v depth) s0;
  let r1 = w_read1 w;
  if (not r1.rok) {
    Mkgres false zero
  } else {
    let r2 = w_read1 w;
    if (not r2.rok) {
      Mkgres false zero
    } else {
      with o2. assert (world w pd o2);
      let s2 : erased pstate = hide (st_of o2 s0);
      A.pts_to_len g.vals;
      A.(g.vals.(0sz) <- r1.rval);
      A.(g.vals.(1sz) <- r1.rval);
      A.(g.vals.(2sz) <- r2.rval);
      with vv0. assert (A.pts_to g.vals vv0);
      init_state vv0 vpt r1.rval r2.rval;
      let st0 : erased gkr_state = hide (gkr_init r1.rval r2.rval);
      let mut layer = depth;
      let mut ok = true;
      while (let vl = !layer; let vok = !ok; vok && SZ.gt vl 0sz)
      invariant exists* (vl: SZ.t) (vok: bool) (o1: option pstate) (vv vp: Seq.seq e).
        R.pts_to layer vl ** R.pts_to ok vok ** world w pd o1 ** A.pts_to g.vals vv ** A.pts_to g.pt vp **
        gscratch g **
        pure (SZ.v vl <= SZ.v depth /\ Seq.length vv == 3 /\ Seq.length vp == 63 /\
              (vok ==> Some? o1 /\ nroots o1 == nroots o /\ on_walk (SZ.v depth) (SZ.v vl) /\
                       gkr_walk (SZ.v depth) (SZ.v vl) st0 s2 ==
                       Some (gst vv vp (SZ.v depth - SZ.v vl), Some?.v o1)) /\
              (not vok ==> run (gkr_layers (SZ.v depth) st0) s2 == None))
      decreases (SZ.v (!layer) + (if !ok then 1 else 0))
      {
        let vl = !layer;
        let step = (if SZ.rem vl 2sz = 1sz then 1sz else 2sz);
        let plen = SZ.sub depth vl;
        gkr_walk_step (SZ.v depth) (SZ.v vl) st0 s2;
        let okk = gkr_step_impl w g step plen (vl = step);
        if (okk) {
          layer := SZ.sub vl step;
        } else {
          gkr_walk_split (SZ.v depth) (SZ.v vl - SZ.v step) st0 s2;
          ok := false;
        }
      };
      let vok = !ok;
      with vl. assert (R.pts_to layer vl);
      if (vok) {
        gkr_walk_split (SZ.v depth) 0 st0 s2;
        Mkgres true r2.rval
      } else {
        Mkgres false zero
      }
    }
  }
}
#pop-options
