module LeanVm.Whir

/// The WHIR opening, proved against `run` of `LeanVm.Spec.Whir`'s programs: `verify_whir` (the level loop),
/// `commit_stack`, `read_ood` and `verify_stacked_opening`.
///
/// `verify_whir` takes `evaluate_basis`, a function of the terminal point, which only its caller can compute (for
/// the stacked opening it is every claim's weight there). So `verify_whir_impl` runs everything up to the terminal
/// check and proves that the run's result is that check (`whir_pending`): it holds the run's final state, the
/// rotated point `evaluate_basis` is taken at, the sumcheck's claim and the folded value. `whir_finish` then makes
/// the check from `evaluate_basis`'s value, and `verify_whir_complete` composes the two: the result is
/// `Some? (run (verify_whir ...))`. The Low* port splits the same way (`whir_result`).

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Whir
open LeanVm.Whir.Config
open LeanVm.Whir.World
open LeanVm.Whir.Glue
open LeanVm.Whir.Rounds
open LeanVm.Whir.Sums
open LeanVm.Whir.Levels
open LeanVm.Whir.Final

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module ML = LeanVm.Spec.Multilinear
module K = LeanVm.Whir.Kernels
module MI = LeanVm.Multilinear

/// {2 The level loop's state}

/// The alphas before level `i`.
let nal_of (i: nat) : nat = if i = 0 then 0 else fs_of (i - 1)

/// The state before level `i`: the claim, the alphas in `pt`, the glued claims of the levels before.
let wstate (log_n rate: nat) (claim: e) (vpt vlam voz: Seq.seq e) (vgq: Seq.seq U64.t) (i: nat) : whir_state =
  { claim = claim; alphas = gsl vpt 0 (nal_of i); glued = glued_of log_n rate vlam voz vgq i }

/// The WHIR buffers: the point (alphas, then the final sumcheck's), the rotated point, the glued claims' `λ`,
/// out-of-domain points and queries, a level's rounds and high part, the final level's folded lane, and scratch.
noeq type wbuf = {
  pt: A.array e;
  bpt: A.array e;
  lam: A.array e;
  oz: A.array e;
  gq: A.array U64.t;
  ra: A.array e;
  rb: A.array e;
  hi: A.array e;
  fo: A.array e;
  mle: A.array e;
  vals: A.array e;
  flags: A.array bool;
  ks: kscr;
}

/// The buffers whose contents do not outlive a level.
let scr (b: wbuf) : slprop =
  exists* (vra vrb vhi vfo vmle vvals: Seq.seq e) (vflags: Seq.seq bool).
    A.pts_to b.ra vra ** A.pts_to b.rb vrb ** A.pts_to b.hi vhi ** A.pts_to b.fo vfo ** A.pts_to b.mle vmle **
    A.pts_to b.vals vvals ** A.pts_to b.flags vflags ** kscratch b.ks **
    pure (Seq.length vra == 6 /\ Seq.length vrb == 6 /\ Seq.length vhi == 6 /\ Seq.length vfo == 64 /\
          Seq.length vmle == 32 /\ Seq.length vvals == 5 /\ Seq.length vflags == 5)

let lens (vpt vlam voz: Seq.seq e) (vgq: Seq.seq U64.t) : prop =
  Seq.length vpt == 30 /\ Seq.length vlam == 5 /\ Seq.length voz == 150 /\ Seq.length vgq == 1536

/// {2 One level}

#push-options "--z3rlimit 300 --fuel 1 --ifuel 1"
/// A non-final level: its fold rounds, then `nf_head` and `nf_tail`; the next level's state.
fn nonfinal_step (w: warr) (b: wbuf) (log_n rate i: SZ.t) (claim: e)
                 (#pd: erased pdata) (#o: erased (option pstate)) (#eb: erased (Seq.seq e -> e))
                 (#vpt #vlam #voz: erased (Seq.seq e)) (#vgq: erased (Seq.seq U64.t))
requires world w pd o ** A.pts_to b.pt vpt ** A.pts_to b.lam vlam ** A.pts_to b.oz voz ** A.pts_to b.gq vgq ** scr b **
         pure (Some? o /\ admissible (SZ.v log_n) (SZ.v rate) /\ SZ.v i + 1 < n_levels (SZ.v log_n) /\
               nroots o < SZ.v w.mr /\ lens vpt vlam voz vgq)
returns r: rv
ensures exists* o' vpt' vlam' voz' vgq'. world w pd o' ** A.pts_to b.pt vpt' ** A.pts_to b.lam vlam' **
        A.pts_to b.oz voz' ** A.pts_to b.gq vgq' ** scr b **
  pure (Some? o /\ lens vpt' vlam' voz' vgq' /\ (r.rok ==> nroots o' == nroots o + 1) /\
        continues (whir_levels (SZ.v log_n) 6 eb (SZ.v i) (levels_code (SZ.v log_n) (SZ.v rate) (SZ.v i) (n_levels (SZ.v log_n)))
                     (wstate (SZ.v log_n) (SZ.v rate) claim vpt vlam voz vgq (SZ.v i))) (Some?.v o) r.rok
                  (whir_levels (SZ.v log_n) 6 eb (SZ.v i + 1)
                     (levels_code (SZ.v log_n) (SZ.v rate) (SZ.v i + 1) (n_levels (SZ.v log_n)))
                     (wstate (SZ.v log_n) (SZ.v rate) r.rval vpt' vlam' voz' vgq' (SZ.v i + 1))) o')
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  let n : erased nat = hide (n_levels (SZ.v log_n));
  level_bounds (SZ.v log_n) (SZ.v rate) (SZ.v i);
  let ws : erased whir_state = hide (wstate (SZ.v log_n) (SZ.v rate) claim vpt vlam voz vgq (SZ.v i));
  levels_code_cons (SZ.v log_n) (SZ.v rate) (SZ.v i) n;
  levels_code_cons (SZ.v log_n) (SZ.v rate) (SZ.v i + 1) n;
  let rest : erased (list level) = hide (levels_code (SZ.v log_n) (SZ.v rate) (SZ.v i + 1) n);
  whir_levels_unfold (SZ.v log_n) 6 eb (SZ.v i) (level_at (SZ.v log_n) (SZ.v rate) (SZ.v i)) rest ws s0;
  unfold (scr b);
  let nal = (if i = 0sz then 0sz else SZ.add (SZ.mul 4sz i) 2sz);
  let fd = (if i = 0sz then 6sz else 4sz);
  let fr = fold_rounds_impl w b.pt b.ra b.rb nal fd claim #_ #_ #ws;
  if (not fr.rok) {
    fold (scr b);
    Mkrv false zero
  } else {
    with vpt1. assert (A.pts_to b.pt vpt1);
    let sr : erased (whir_state & Seq.seq fold_round) = hide (value_of (fold_rounds (SZ.v fd) ws) s0);
    let next : erased (whir_state -> prog unit) =
      hide (whir_levels (SZ.v log_n) 6 eb (SZ.v i + 1) rest);
    let h = nf_head w log_n rate i b.hi b.oz #_ #_ #(fst sr) #(snd sr) #next;
    if (not h.rok) {
      fold (scr b);
      Mkrv false zero
    } else {
      with voz2. assert (A.pts_to b.oz voz2);
      same_slots_intro (SZ.v log_n) (SZ.v rate) vlam voz vgq vlam voz2 vgq (SZ.v i);
      glued_frame (SZ.v log_n) (SZ.v rate) vlam voz vgq vlam voz2 vgq (SZ.v i);
      let t = nf_tail w log_n rate i fr.rval h.rval b.lam b.gq b.ra b.rb b.hi b.oz b.ks #_ #_ #(fst sr) #(snd sr) #next;
      fold (scr b);
      t
    }
  }
}
#pop-options

/// The run of the WHIR opening is its terminal check: it succeeds, ending in the state `o` holds, exactly when
/// `glued_weight (evaluate_basis (rot p)) g p * mv = cl`.
let whir_pending (res: option (unit & pstate)) (ok: bool) (mv cl: e) (eb: Seq.seq e -> e) (p: Seq.seq e)
                 (g: Seq.seq glued_claim) (o: option pstate) : prop =
  (not ok ==> res == None) /\
  (ok ==> Some? o /\ res == (if emul (glued_weight (eb (rot p)) g p) mv = cl then Some ((), Some?.v o) else None))

#push-options "--z3rlimit 300 --fuel 1 --ifuel 1"
/// The final level: its fold rounds, then `final_head` and `final_tail`.
fn final_step (w: warr) (b: wbuf) (log_n rate i: SZ.t) (claim: e)
              (#pd: erased pdata) (#o: erased (option pstate)) (#eb: erased (Seq.seq e -> e))
              (#vpt #vlam #voz: erased (Seq.seq e)) (#vgq: erased (Seq.seq U64.t)) (#vbpt: erased (Seq.seq e))
requires world w pd o ** A.pts_to b.pt vpt ** A.pts_to b.lam vlam ** A.pts_to b.oz voz ** A.pts_to b.gq vgq **
         A.pts_to b.bpt vbpt ** scr b **
         pure (Some? o /\ admissible (SZ.v log_n) (SZ.v rate) /\ SZ.v i + 1 == n_levels (SZ.v log_n) /\
               lens vpt vlam voz vgq /\ Seq.length vbpt == 30)
returns r: wres
ensures exists* o' vpt' vgq' vbpt'. world w pd o' ** A.pts_to b.pt vpt' ** A.pts_to b.lam vlam **
        A.pts_to b.oz voz ** A.pts_to b.gq vgq' ** A.pts_to b.bpt vbpt' ** scr b **
  pure (Some? o /\ lens vpt' vlam voz vgq' /\ Seq.length vbpt' == 30 /\ SZ.v log_n <= 30 /\
        (r.wok ==> nroots o' == nroots o) /\
        whir_pending (run (whir_levels (SZ.v log_n) 6 eb (SZ.v i)
                             (levels_code (SZ.v log_n) (SZ.v rate) (SZ.v i) (n_levels (SZ.v log_n)))
                             (wstate (SZ.v log_n) (SZ.v rate) claim vpt vlam voz vgq (SZ.v i))) (Some?.v o))
                     r.wok r.wmv r.wclaim eb (Seq.slice vpt' 0 (SZ.v log_n))
                     (glued_of (SZ.v log_n) (SZ.v rate) vlam voz vgq' (SZ.v i)) o' /\
        (r.wok ==> Seq.slice vbpt' 0 (SZ.v log_n) == rot (Seq.slice vpt' 0 (SZ.v log_n))))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  let n : erased nat = hide (n_levels (SZ.v log_n));
  level_bounds (SZ.v log_n) (SZ.v rate) (SZ.v i);
  let ws : erased whir_state = hide (wstate (SZ.v log_n) (SZ.v rate) claim vpt vlam voz vgq (SZ.v i));
  levels_code_cons (SZ.v log_n) (SZ.v rate) (SZ.v i) n;
  levels_code_nil (SZ.v log_n) (SZ.v rate) n;
  whir_levels_unfold (SZ.v log_n) 6 eb (SZ.v i) (level_at (SZ.v log_n) (SZ.v rate) (SZ.v i)) [] ws s0;
  unfold (scr b);
  let nal = (if i = 0sz then 0sz else SZ.add (SZ.mul 4sz i) 2sz);
  let fd = (if i = 0sz then 6sz else 4sz);
  let fr = fold_rounds_impl w b.pt b.ra b.rb nal fd claim #_ #_ #ws;
  if (not fr.rok) {
    fold (scr b);
    Mkwres false zero zero
  } else {
    let sr : erased (whir_state & Seq.seq fold_round) = hide (value_of (fold_rounds (SZ.v fd) ws) s0);
    let ok = final_head w log_n rate i b.fo b.gq b.ra b.rb b.ks #_ #_ #(fst sr) #(snd sr) #eb;
    if (not ok) {
      fold (scr b);
      Mkwres false zero zero
    } else {
      with vgq2. assert (A.pts_to b.gq vgq2);
      same_slots_intro (SZ.v log_n) (SZ.v rate) vlam voz vgq vlam voz vgq2 (SZ.v i);
      glued_frame (SZ.v log_n) (SZ.v rate) vlam voz vgq vlam voz vgq2 (SZ.v i);
      let r = final_tail w log_n rate i fr.rval b.pt b.fo b.mle b.vals b.bpt b.flags #_ #_ #(fst sr) #eb;
      fold (scr b);
      r
    }
  }
}
#pop-options

/// {2 `verify_whir`}

let initial_wstate (log_n rate: nat) (target: e) (vpt vlam voz: Seq.seq e) (vgq: Seq.seq U64.t)
  : Lemma (requires Seq.length vpt == 30)
          (ensures initial_state target == wstate log_n rate target vpt vlam voz vgq 0)
  = assert (Seq.equal (gsl vpt 0 0) Seq.empty)

#push-options "--z3rlimit 300 --fuel 1 --ifuel 1"
/// `verify_whir log_n rate target eb` up to its terminal check (`whir_pending`). The rotated point goes to
/// `bpt[0, log_n)`; there must be room for five more roots.
fn verify_whir_impl (w: warr) (b: wbuf) (log_n rate: SZ.t) (target: e)
                    (#pd: erased pdata) (#o: erased (option pstate)) (#eb: erased (Seq.seq e -> e))
                    (#vpt #vlam #voz: erased (Seq.seq e)) (#vgq: erased (Seq.seq U64.t)) (#vbpt: erased (Seq.seq e))
requires world w pd o ** A.pts_to b.pt vpt ** A.pts_to b.lam vlam ** A.pts_to b.oz voz ** A.pts_to b.gq vgq **
         A.pts_to b.bpt vbpt ** scr b **
         pure (Some? o /\ lens vpt vlam voz vgq /\ Seq.length vbpt == 30 /\ nroots o + 5 <= SZ.v w.mr)
returns r: wres
ensures exists* o' vpt' vlam' voz' vgq' vbpt'. world w pd o' ** A.pts_to b.pt vpt' ** A.pts_to b.lam vlam' **
        A.pts_to b.oz voz' ** A.pts_to b.gq vgq' ** A.pts_to b.bpt vbpt' ** scr b **
  pure (Some? o /\ lens vpt' vlam' voz' vgq' /\ Seq.length vbpt' == 30 /\
        (r.wok ==> admissible (SZ.v log_n) (SZ.v rate)) /\
        whir_pending (run (verify_whir (SZ.v log_n) (SZ.v rate) target eb) (Some?.v o)) r.wok r.wmv r.wclaim eb
                     (gsl vpt' 0 (SZ.v log_n))
                     (glued_of (SZ.v log_n) (SZ.v rate) vlam' voz' vgq' (n_levels (SZ.v log_n) - 1)) o' /\
        (r.wok ==> gsl vbpt' 0 (SZ.v log_n) == rot (gsl vpt' 0 (SZ.v log_n))))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  verify_whir_unfold (SZ.v log_n) (SZ.v rate) target eb s0;
  ladder_code (SZ.v log_n) (SZ.v rate);
  if (not (SZ.lte 16sz log_n && SZ.lte log_n 30sz && SZ.lte 1sz rate && SZ.lte rate 4sz)) {
    Mkwres false zero zero
  } else {
    initial_wstate (SZ.v log_n) (SZ.v rate) target vpt vlam voz vgq;
    let nl = SZ.add 1sz (SZ.div (SZ.sub log_n 8sz) 4sz);
    assert (pure (SZ.v nl == n_levels (SZ.v log_n)));
    let mut claim = target;
    let mut i = 0sz;
    let mut ok = true;
    while (let vok = !ok; let vi = !i; vok && SZ.lt (SZ.add vi 1sz) nl)
    invariant exists* (vok: bool) (vi: SZ.t) (vc: e) (oi: option pstate) (vpt1 vlam1 voz1: Seq.seq e)
                      (vgq1: Seq.seq U64.t).
      R.pts_to ok vok ** R.pts_to i vi ** R.pts_to claim vc ** world w pd oi **
      A.pts_to b.pt vpt1 ** A.pts_to b.lam vlam1 ** A.pts_to b.oz voz1 ** A.pts_to b.gq vgq1 **
      A.pts_to b.bpt vbpt ** scr b **
      pure (SZ.v vi + 1 <= SZ.v nl /\ lens vpt1 vlam1 voz1 vgq1 /\
            (vok ==> Some? oi /\ nroots oi == nroots o + SZ.v vi /\
                     run (verify_whir (SZ.v log_n) (SZ.v rate) target eb) s0 ==
                     run (whir_levels (SZ.v log_n) 6 eb (SZ.v vi)
                            (levels_code (SZ.v log_n) (SZ.v rate) (SZ.v vi) (SZ.v nl))
                            (wstate (SZ.v log_n) (SZ.v rate) vc vpt1 vlam1 voz1 vgq1 (SZ.v vi))) (Some?.v oi)) /\
            (not vok ==> run (verify_whir (SZ.v log_n) (SZ.v rate) target eb) s0 == None))
    decreases (SZ.v nl - SZ.v (!i) + (if !ok then 1 else 0))
    {
      let vi = !i;
      let vc = !claim;
      let r = nonfinal_step w b log_n rate vi vc #_ #_ #eb;
      if (r.rok) {
        claim := r.rval;
        i := SZ.add vi 1sz;
      } else {
        ok := false;
      }
    };
    let vok = !ok;
    if (not vok) {
      Mkwres false zero zero
    } else {
      let vi = !i;
      let vc = !claim;
      let r = final_step w b log_n rate vi vc #_ #_ #eb;
      r
    }
  }
}
#pop-options

/// {2 The terminal check}

#push-options "--z3rlimit 100"
/// `glued_weight bv g p * mv = cl`, with `g` the glued claims of the non-final levels and `p = pt[0, log_n)`.
fn whir_finish (b: wbuf) (log_n rate: SZ.t) (bv: e) (r: wres)
               (#ppt #plam #poz #pgq: perm) (#vpt #vlam #voz: erased (Seq.seq e)) (#vgq: erased (Seq.seq U64.t))
requires A.pts_to b.pt #ppt vpt ** A.pts_to b.lam #plam vlam ** A.pts_to b.oz #poz voz ** A.pts_to b.gq #pgq vgq **
         kscratch b.ks **
         pure (admissible (SZ.v log_n) (SZ.v rate) /\ lens vpt vlam voz vgq)
returns ok: bool
ensures A.pts_to b.pt #ppt vpt ** A.pts_to b.lam #plam vlam ** A.pts_to b.oz #poz voz ** A.pts_to b.gq #pgq vgq **
        kscratch b.ks **
  pure (SZ.v log_n <= Seq.length vpt /\
        ok == (emul (glued_weight bv (glued_of (SZ.v log_n) (SZ.v rate) vlam voz vgq (n_levels (SZ.v log_n) - 1))
                                  (gsl vpt 0 (SZ.v log_n))) r.wmv = r.wclaim))
{
  let nl = SZ.add 1sz (SZ.div (SZ.sub log_n 8sz) 4sz);
  let g = glued_weight_impl log_n rate (SZ.sub nl 1sz) bv b.pt b.lam b.oz b.gq b.ks;
  e_eq (emul g r.wmv) r.wclaim
}
#pop-options

/// The two halves together: with `bv = evaluate_basis (rot p)`, `whir_finish`'s answer is whether the run succeeds,
/// and on success the run ends in the state `verify_whir_impl` left.
let verify_whir_complete (res: option (unit & pstate)) (ok: bool) (mv cl bv: e) (eb: Seq.seq e -> e) (p: Seq.seq e)
                         (g: Seq.seq glued_claim) (o: option pstate) (fin: bool)
  : Lemma (requires whir_pending res ok mv cl eb p g o /\ ok /\ bv == eb (rot p) /\
                    fin == (emul (glued_weight bv g p) mv = cl))
          (ensures fin == Some? res /\ (fin ==> res == Some ((), Some?.v o)))
  = ()

/// {2 `commit_stack` and `read_ood`}

#push-options "--z3rlimit 100"
/// `commit_stack log_n rate`: the stack's root, in the shape level 0 opens it at.
fn commit_stack_impl (w: warr) (log_n rate: SZ.t) (#pd: erased pdata) (#o: erased (option pstate))
requires world w pd o ** pure (Some? o /\ nroots o < SZ.v w.mr)
returns ok: bool
ensures exists* o'. world w pd o' **
  pure (Some? o /\ stepped (commit_stack (SZ.v log_n) (SZ.v rate)) (Some?.v o) ok o' /\ (ok ==> nroots o' == nroots o + 1))
{
  commit_stack_unfold (SZ.v log_n) (SZ.v rate) (Some?.v o);
  ladder_code (SZ.v log_n) (SZ.v rate);
  if (not (SZ.lte 16sz log_n && SZ.lte log_n 30sz && SZ.lte 1sz rate && SZ.lte rate 4sz)) {
    false
  } else {
    levels_code_cons (SZ.v log_n) (SZ.v rate) 0 (n_levels (SZ.v log_n));
    assert_norm (pow2 6 == 64);
    assert_norm (pow2 32 == 4294967296);
    w_commit w (sz_u64 (SZ.add (SZ.sub log_n 6sz) rate)) 64uL
  }
}
#pop-options

#push-options "--z3rlimit 100"
/// `read_ood stack_log`: the grind, the point into `z[0, stack_log)`, the value returned; the claim is
/// `(eq_eval z, value)`.
fn read_ood_impl (w: warr) (stack_log: SZ.t) (z: A.array e)
                 (#pd: erased pdata) (#o: erased (option pstate)) (#vz: erased (Seq.seq e))
requires world w pd o ** A.pts_to z vz ** pure (Some? o /\ SZ.v stack_log <= Seq.length vz /\ SZ.fits (SZ.v stack_log))
returns r: rv
ensures exists* o' vz'. world w pd o' ** A.pts_to z vz' **
  pure (Some? o /\ Seq.length vz' == Seq.length vz /\ SZ.v stack_log <= Seq.length vz /\
        stepped (read_ood (SZ.v stack_log)) (Some?.v o) r.rok o' /\ (r.rok ==> nroots o' == nroots o) /\
        (r.rok ==> value_of (read_ood (SZ.v stack_log)) (Some?.v o) ==
                   (ML.eq_eval (Seq.slice vz' 0 (SZ.v stack_log)), r.rval)))
{
  read_ood_unfold (SZ.v stack_log) (Some?.v o);
  A.pts_to_len z;
  let ok1 = w_grind w 15ul;
  if (not ok1) {
    Mkrv false zero
  } else {
    samples_impl w z 0sz stack_log;
    let r = w_read1 w;
    r
  }
}
#pop-options

/// {2 `verify_stacked_opening`}

let dot_ext (l r r': Seq.seq e) : Lemma (requires Seq.equal r r') (ensures ML.dot l r == ML.dot l r') =
  Seq.lemma_eq_elim r r'

let dot_all (l r: Seq.seq e) (n: nat)
  : Lemma (requires Seq.length l == n /\ Seq.length r == n) (ensures ML.dot l r == ML.dot_n l r n)
  = ()

/// The values are the claims' second components.
let claim_values (claims: Seq.seq stack_claim) (vv: Seq.seq e) : prop =
  Seq.length vv == Seq.length claims /\ (forall (i: nat). i < Seq.length claims ==> Seq.index vv i == snd (Seq.index claims i))

/// The weights are the claims' weights at `p`.
let claim_weights (claims: Seq.seq stack_claim) (vw: Seq.seq e) (p: Seq.seq e) : prop =
  Seq.length vw == Seq.length claims /\
  (forall (i: nat). i < Seq.length claims ==> Seq.index vw i == fst (Seq.index claims i) p)

let target_eq (scales: Seq.seq e) (claims: Seq.seq stack_claim) (vv: Seq.seq e)
  : Lemma (requires claim_values claims vv /\ Seq.length scales == Seq.length claims)
          (ensures stacked_target scales claims == ML.dot_n scales vv (Seq.length claims))
  = FStar.Classical.forall_intro_3 (FStar.Classical.move_requires_3 dot_ext);
    assert (forall (l r r': Seq.seq e). {:pattern (ML.dot l r); (ML.dot l r')} Seq.equal r r' ==> ML.dot l r == ML.dot l r');
    assert (stacked_target scales claims == ML.dot scales vv)

let basis_eq (scales: Seq.seq e) (claims: Seq.seq stack_claim) (vw: Seq.seq e) (p: Seq.seq e)
  : Lemma (requires claim_weights claims vw p /\ Seq.length scales == Seq.length claims)
          (ensures stacked_basis scales claims p == ML.dot_n scales vw (Seq.length claims))
  = FStar.Classical.forall_intro_3 (FStar.Classical.move_requires_3 dot_ext);
    assert (forall (l r r': Seq.seq e). {:pattern (ML.dot l r); (ML.dot l r')} Seq.equal r r' ==> ML.dot l r == ML.dot l r');
    assert (stacked_basis scales claims p == ML.dot scales vw)

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
/// `verify_stacked_opening stack_log rate claims` up to its terminal check: the batching challenge's powers go to
/// `scales[0, nc)`, the claims' values are `vals`. The basis is `stacked_basis scales claims`.
fn verify_stacked_opening_impl (w: warr) (b: wbuf) (stack_log rate nc: SZ.t) (vals scales: A.array e)
                               (#pd: erased pdata) (#o: erased (option pstate)) (#claims: erased (Seq.seq stack_claim))
                               (#vpt #vlam #voz: erased (Seq.seq e)) (#vgq: erased (Seq.seq U64.t))
                               (#vbpt: erased (Seq.seq e)) (#pv: perm) (#vv #vsc: erased (Seq.seq e))
requires world w pd o ** A.pts_to b.pt vpt ** A.pts_to b.lam vlam ** A.pts_to b.oz voz ** A.pts_to b.gq vgq **
         A.pts_to b.bpt vbpt ** scr b ** A.pts_to vals #pv vv ** A.pts_to scales vsc **
         pure (Some? o /\ lens vpt vlam voz vgq /\ Seq.length vbpt == 30 /\ nroots o + 5 <= SZ.v w.mr /\
               Seq.length claims == SZ.v nc /\ claim_values claims vv /\ Seq.length vsc == SZ.v nc)
returns r: wres
ensures exists* o' vpt' vlam' voz' vgq' vbpt' vsc'. world w pd o' ** A.pts_to b.pt vpt' ** A.pts_to b.lam vlam' **
        A.pts_to b.oz voz' ** A.pts_to b.gq vgq' ** A.pts_to b.bpt vbpt' ** scr b ** A.pts_to vals #pv vv **
        A.pts_to scales vsc' **
  pure (Some? o /\ lens vpt' vlam' voz' vgq' /\ Seq.length vbpt' == 30 /\ Seq.length vsc' == SZ.v nc /\
        (r.wok ==> admissible (SZ.v stack_log) (SZ.v rate)) /\
        whir_pending (run (verify_stacked_opening (SZ.v stack_log) (SZ.v rate) claims) (Some?.v o))
                     r.wok r.wmv r.wclaim (stacked_basis vsc' claims) (gsl vpt' 0 (SZ.v stack_log))
                     (glued_of (SZ.v stack_log) (SZ.v rate) vlam' voz' vgq' (n_levels (SZ.v stack_log) - 1)) o' /\
        (r.wok ==> gsl vbpt' 0 (SZ.v stack_log) == rot (gsl vpt' 0 (SZ.v stack_log))))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  verify_stacked_opening_unfold (SZ.v stack_log) (SZ.v rate) claims s0;
  A.pts_to_len vals;
  if (SZ.gt nc 512sz) {
    Mkwres false zero zero
  } else {
    let c = w_sample w;
    MI.powers_impl c nc scales;
    with vsc1. assert (A.pts_to scales vsc1);
    powers_from_len one c (SZ.v nc);
    let tgt = MI.dot_impl scales vals nc;
    target_eq vsc1 claims vv;
    let r = verify_whir_impl w b stack_log rate tgt #_ #_ #(hide (stacked_basis vsc1 claims));
    r
  }
}
#pop-options

#push-options "--z3rlimit 100"
/// The stacked opening's basis at the rotated point, from the claims' weights there: `dot scales weights`.
fn stacked_basis_impl (scales weights: A.array e) (nc: SZ.t)
                      (#claims: erased (Seq.seq stack_claim)) (#p: erased (Seq.seq e))
                      (#ps #pw: perm) (#vsc #vw: erased (Seq.seq e))
requires A.pts_to scales #ps vsc ** A.pts_to weights #pw vw **
         pure (Seq.length claims == SZ.v nc /\ Seq.length vsc == SZ.v nc /\ claim_weights claims vw p)
returns bv: e
ensures A.pts_to scales #ps vsc ** A.pts_to weights #pw vw ** pure (bv == stacked_basis vsc claims p)
{
  A.pts_to_len weights;
  basis_eq vsc claims vw p;
  MI.dot_impl scales weights nc
}
#pop-options
