module LeanVm.KeccakGkr.Layer

/// One layer of the Keccak GKR (`verifyKeccakLayer`), proved against `run` of the spec program: `layer_front` up to
/// the pack sumcheck (`run_layer_front`), `layer_back` the rest (`run_layer_back`). A claim lives in three arrays,
/// `mu` (16), `pt` (the point, `log_steps - 3`) and `w` (1600), and its value; a layer replaces them by the next
/// claim's.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.RingSwitch
open LeanVm.Spec.Multilinear
open LeanVm.Spec.KeccakGkr
open LeanVm.Whir.World
open LeanVm.Bus.Steps
open LeanVm.KeccakGkr.Kernels
open LeanVm.KeccakGkr.Unfold

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module R = Pulse.Lib.Reference
module SC = LeanVm.Sumcheck
module MI = LeanVm.Multilinear
module B = LeanVm.Spec.Bus
module Ly = LeanVm.Spec.Layout
module W = LeanVm.Wire

/// A step that continues as `q`: `ok` says whether the run gets there, and then the world holds the state `q`
/// runs from.
let continues (#a: Type) (p: prog a) (st: pstate) (ok: bool) (q: prog a) (o: option pstate) : prop =
  (not ok ==> run p st == None) /\ (ok ==> Some? o /\ run p st == run q (Some?.v o))

/// The claim in memory.
let claim_of (value: e) (vmu vpt vw: Seq.seq e) : keccak_claim =
  { value = value; mu = vmu; point = vpt; weights = vw }

/// A layer's scratch arrays: the product (47), the equality flags of the pack sumcheck (`np`, all set), the local
/// point (11), its flags (11, all clear) and unused factors (11), the local eq table (2048), `t` (3), the powers of
/// `s` (24), the next weights before the transpose (1600), and the transpose's `g` (1600) and column sums (320).
noeq type lbuf = {
  prod: A.array e;
  pfl: A.array bool;
  loc: A.array e;
  lfl: A.array bool;
  lvl: A.array e;
  eq: A.array e;
  t: A.array e;
  pw: A.array e;
  nw: A.array e;
  g: A.array e;
  cols: A.array e;
}

let all_false (v: Seq.seq bool) : prop = forall (i: nat). i < Seq.length v ==> Seq.index v i == false

/// The scratch arrays, with their sizes; `np` the point's length.
let lscratch (b: lbuf) (np: nat) : slprop =
  exists* (vprod: Seq.seq e) (vpfl: Seq.seq bool) (vloc: Seq.seq e) (vlfl: Seq.seq bool)
          (vlvl veq vt vpw vnw vg vcols: Seq.seq e).
    A.pts_to b.prod vprod ** A.pts_to b.pfl vpfl ** A.pts_to b.loc vloc **
    A.pts_to b.lfl vlfl ** A.pts_to b.lvl vlvl ** A.pts_to b.eq veq ** A.pts_to b.t vt ** A.pts_to b.pw vpw **
    A.pts_to b.nw vnw ** A.pts_to b.g vg ** A.pts_to b.cols vcols **
    pure (Seq.length vprod == 47 /\ Seq.length vpfl == np /\ all_true vpfl /\
          Seq.length vloc == 11 /\ Seq.length vlfl == 11 /\ all_false vlfl /\ Seq.length vlvl == 11 /\
          Seq.length veq == 2048 /\ Seq.length vt == 3 /\ Seq.length vpw == 24 /\ Seq.length vnw == 1600 /\
          Seq.length vg == 1600 /\ Seq.length vcols == 320)

inline_for_extraction
let fail_r : SC.result = SC.Mkresult false zero

/// {2 Facts}

#push-options "--fuel 2 --ifuel 1"
/// The segments' eq table of a point: its last coordinate `r` gives `[1 + r, r]`, each times `one`.
let segs_of (p: Seq.seq e) (k: nat)
  : Lemma (requires Seq.length p == k + 1)
          (ensures get_d (eq_kernel (drop p k)) 0 == emul one (eadd one (Seq.index p k)) /\
                   get_d (eq_kernel (drop p k)) 1 == emul one (Seq.index p k))
  = let q = drop p k in
    assert (Seq.length q == 1);
    assert (Seq.index q 0 == Seq.index p k);
    let k1 = eq_kernel_n q 1 in
    assert (k1 == kernel_step (Seq.create 1 one) (Seq.index q 0));
    assert (Seq.length k1 == 2)
#pop-options

let product_ok_eq (log_steps step: nat) (value: e) (vmu vpt vw prod: Seq.seq e)
  : Lemma (product_ok log_steps step (claim_of value vmu vpt vw) prod ==
           (eadd (projected vmu prod)
                 (emul (sum_range 2 (iota_term (eq_kernel (drop vpt (Ly.sub log_steps 4))) vw step)) (sum_e vmu)) = value))
  = keccak_constants ()

let as_eq_some (p: Seq.seq e) : Lemma (B.as_equalities p == some_point p) =
  assert (Seq.equal (B.as_equalities p) (some_point p))

let local_ok_eq (c: keccak_claim) (kappa: e) (eq: Seq.seq e) (value: e) (t: Seq.seq e)
  : Lemma (requires Seq.length t == 3)
          (ensures local_ok c kappa eq value t ==
                   (emul (dot (take eq keccak_bits) c.weights)
                         (eadd (emul kappa (Seq.index t 0)) (emul (eadd kappa (Seq.index t 1)) (Seq.index t 2))) = value))
  = ()

let next_claim_eq (mu point eq t: Seq.seq e) (beta: e) (w': Seq.seq e)
  : Lemma (requires Seq.length t == 3 /\ w' == keccak_linear_transpose (Seq.init keccak_bits (next_weight eq beta)))
          (ensures next_claim mu point eq t beta ==
                   claim_of (eadd (Seq.index t 0) (emul beta (eadd (Seq.index t 1) (emul beta (Seq.index t 2))))) mu point w')
  = ()

let full_slice (v: Seq.seq e) (n: nat) : Lemma (requires Seq.length v == n) (ensures Seq.slice v 0 n == v) =
  assert (Seq.equal (Seq.slice v 0 n) v)

/// {2 The front: the product, its check, `s` and the pack sumcheck}

/// What the front returns: whether it ran, the pack sumcheck's final claim, and `s`.
type fres = { fok: bool; fval: e; fs: e }

inline_for_extraction
let fail_f : fres = Mkfres false zero zero

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// Up to the pack sumcheck: the next instance weights into `mu`, the sumcheck's point into `npt`.
fn layer_front (w: warr) (b: lbuf) (mu pt wt npt: A.array e) (log_steps step np: SZ.t) (value: e)
               (#pd: erased pdata) (#o: erased (option pstate)) (#vmu #vpt #vw #vnpt: erased (Seq.seq e))
requires world w pd o ** A.pts_to mu vmu ** A.pts_to pt vpt ** A.pts_to wt vw ** A.pts_to npt vnpt **
         lscratch b (SZ.v np) **
         pure (Some? o /\ 4 <= SZ.v log_steps /\ SZ.v log_steps <= 30 /\ SZ.v np == SZ.v log_steps - 3 /\
               SZ.v step < 12 /\ Seq.length vmu == 16 /\ Seq.length vpt == SZ.v np /\ Seq.length vw == 1600 /\
               Seq.length vnpt == SZ.v np)
returns r: fres
ensures exists* o' vmu' vnpt'. world w pd o' ** A.pts_to mu vmu' ** A.pts_to pt vpt ** A.pts_to wt vw **
  A.pts_to npt vnpt' ** lscratch b (SZ.v np) **
  pure (Some? o /\ Seq.length vmu' == 16 /\ Seq.length vnpt' == SZ.v np /\
        (r.fok ==> vmu' == keccak_instance_weights r.fs) /\
        continues (verify_keccak_layer (SZ.v log_steps) (SZ.v step) (claim_of value vmu vpt vw)) (Some?.v o) r.fok
                  (layer_after_point (claim_of value vmu vpt vw) vmu' (vnpt', r.fval)) o' /\
        (r.fok ==> nroots o' == nroots o))
{
  let s : erased pstate = hide (Some?.v (reveal o));
  let c : erased keccak_claim = hide (claim_of value vmu vpt vw);
  run_layer_front (SZ.v log_steps) (SZ.v step) c s;
  keccak_constants ();
  unfold (lscratch b (SZ.v np));
  A.pts_to_len b.prod;
  A.pts_to_len pt;
  let ok1 = w_read w b.prod 0sz 47sz;
  if (not ok1) {
    fold (lscratch b (SZ.v np));
    fail_f
  } else {
    with vprod. assert (A.pts_to b.prod vprod);
    full_slice vprod 47;
    let proj = projected_impl mu b.prod;
    let pb = SZ.sub log_steps 4sz;
    let r = A.(pt.(pb));
    segs_of vpt (SZ.v pb);
    let seg0 = emul one (eadd one r);
    let seg1 = emul one r;
    let io = iota_impl wt seg0 seg1 step #_ #_ #(hide (eq_kernel (drop vpt (SZ.v pb))));
    let smu = sum16 mu;
    product_ok_eq (SZ.v log_steps) (SZ.v step) value vmu vpt vw vprod;
    if (not (e_eq (eadd proj (emul io smu)) value)) {
      fold (lscratch b (SZ.v np));
      fail_f
    } else {
      let ok2 = w_grind w 3ul;
      if (not ok2) {
        fold (lscratch b (SZ.v np));
        fail_f
      } else {
        let sv = w_sample w;
        instance_weights_impl sv b.pw mu;
        instance_weights_index sv 0;
        let pe = SC.horner b.prod 47sz sv;
        as_eq_some vpt;
        A.pts_to_len b.pfl;
        let r1 = w_sumcheck_eq w pe 3sz b.pfl pt np npt;
        fold (lscratch b (SZ.v np));
        Mkfres r1.ok r1.value sv
      }
    }
  }
}
#pop-options

/// {2 The back: the local sumcheck, `t`, the local check, `beta` and the next claim}

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// From `layer_after_point c mu (npt, v)`: the next claim's weights into `wt`, its point (`npt`) into `pt`; `mu` is
/// already the next claim's.
fn layer_back (w: warr) (b: lbuf) (mu pt wt npt: A.array e) (np: SZ.t) (c: erased keccak_claim) (v: e)
              (#pd: erased pdata) (#o: erased (option pstate)) (#vmu #vpt #vw #vnpt: erased (Seq.seq e))
requires world w pd o ** A.pts_to mu vmu ** A.pts_to pt vpt ** A.pts_to wt vw ** A.pts_to npt vnpt **
         lscratch b (SZ.v np) **
         pure (Some? o /\ Seq.length vmu == 16 /\ Seq.length vpt == SZ.v np /\ Seq.length vw == 1600 /\
               Seq.length vnpt == SZ.v np /\ (reveal c).weights == reveal vw)
returns r: SC.result
ensures exists* o' vpt' vw'. world w pd o' ** A.pts_to mu vmu ** A.pts_to pt vpt' ** A.pts_to wt vw' **
  A.pts_to npt vnpt ** lscratch b (SZ.v np) **
  pure (Some? o /\ Seq.length vpt' == SZ.v np /\ Seq.length vw' == 1600 /\
        ran_to (layer_after_point c vmu (vnpt, v)) (Some?.v o) r.ok (claim_of r.value vmu vpt' vw') o' /\
        (r.ok ==> nroots o' == nroots o))
{
  let s4 : erased pstate = hide (Some?.v (reveal o));
  run_layer_back c vmu (reveal vnpt, v) s4;
  keccak_constants ();
  unfold (lscratch b (SZ.v np));
  A.pts_to_len b.lfl;
  A.pts_to_len b.lvl;
  A.pts_to_len b.loc;
  let r2 = w_sumcheck_plain w v 4sz b.lfl b.lvl 11sz b.loc;
  if (not r2.ok) {
    fold (lscratch b (SZ.v np));
    fail_r
  } else {
    with vloc. assert (A.pts_to b.loc vloc);
    A.pts_to_len b.t;
    let ok3 = w_read w b.t 0sz 3sz;
    if (not ok3) {
      fold (lscratch b (SZ.v np));
      fail_r
    } else {
      with vt. assert (A.pts_to b.t vt);
      full_slice vt 3;
      assert_norm (pow2 11 == 2048);
      A.pts_to_len b.eq;
      MI.eq_kernel_impl b.loc 11sz b.eq;
      with veq. assert (A.pts_to b.eq veq);
      A.pts_to_len b.eq;
      let kappa = sum16 mu;
      let dl = local_dot b.eq wt;
      let t0 = A.(b.t.(0sz));
      let t1 = A.(b.t.(1sz));
      let t2 = A.(b.t.(2sz));
      local_ok_eq c kappa veq r2.value vt;
      if (not (e_eq (emul dl (eadd (emul kappa t0) (emul (eadd kappa t1) t2))) r2.value)) {
        fold (lscratch b (SZ.v np));
        fail_r
      } else {
        with o6. assert (world w pd o6);
        let beta = w_sample w;
        next_weights_impl b.eq beta b.nw;
        transpose_impl b.nw b.g b.cols wt;
        with vw'. assert (A.pts_to wt vw');
        A.pts_to_len pt;
        A.pts_to_len npt;
        W.copy_into pt 0sz npt 0sz np;
        with vpt'. assert (A.pts_to pt vpt');
        full_slice vpt' (SZ.v np);
        full_slice vnpt (SZ.v np);
        run_layer_finish vmu vnpt veq vt beta (snd (Some?.v (run sample_challenge (st_of o6 s4))));
        next_claim_eq vmu vnpt veq vt beta vw';
        fold (lscratch b (SZ.v np));
        SC.Mkresult true (eadd t0 (emul beta (eadd t1 (emul beta t2))))
      }
    }
  }
}
#pop-options

#push-options "--z3rlimit 100 --fuel 1 --ifuel 1"
/// `verifyKeccakLayer log_steps step` on the claim in `value`, `mu`, `pt`, `wt`: on success the next claim is the
/// one returned and left in the arrays.
fn layer_impl (w: warr) (b: lbuf) (mu pt wt npt: A.array e) (log_steps step np: SZ.t) (value: e)
              (#pd: erased pdata) (#o: erased (option pstate)) (#vmu #vpt #vw #vnpt: erased (Seq.seq e))
requires world w pd o ** A.pts_to mu vmu ** A.pts_to pt vpt ** A.pts_to wt vw ** A.pts_to npt vnpt **
         lscratch b (SZ.v np) **
         pure (Some? o /\ 4 <= SZ.v log_steps /\ SZ.v log_steps <= 30 /\ SZ.v np == SZ.v log_steps - 3 /\
               SZ.v step < 12 /\ Seq.length vmu == 16 /\ Seq.length vpt == SZ.v np /\ Seq.length vw == 1600 /\
               Seq.length vnpt == SZ.v np)
returns r: SC.result
ensures exists* o' vmu' vpt' vw' vnpt'. world w pd o' ** A.pts_to mu vmu' ** A.pts_to pt vpt' ** A.pts_to wt vw' **
  A.pts_to npt vnpt' ** lscratch b (SZ.v np) **
  pure (Some? o /\ Seq.length vmu' == 16 /\ Seq.length vpt' == SZ.v np /\ Seq.length vw' == 1600 /\
        Seq.length vnpt' == SZ.v np /\
        ran_to (verify_keccak_layer (SZ.v log_steps) (SZ.v step) (claim_of value vmu vpt vw)) (Some?.v o) r.ok
               (claim_of r.value vmu' vpt' vw') o' /\
        (r.ok ==> nroots o' == nroots o))
{
  let f = layer_front w b mu pt wt npt log_steps step np value;
  if (not f.fok) {
    fail_r
  } else {
    let r = layer_back w b mu pt wt npt np (hide (claim_of value vmu vpt vw)) f.fval;
    r
  }
}
#pop-options
