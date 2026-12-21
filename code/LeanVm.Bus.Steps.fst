module LeanVm.Bus.Steps

/// The steps the bus adds to `LeanVm.Whir.World`'s: `RS.sample_challenges` (the bus and the GKR sample with the ring
/// switch's definition, not WHIR's) and a sumcheck in equality mode, each proved against `run` of its program.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.Sponge
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Whir.World

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module U64 = FStar.UInt64
module R = Pulse.Lib.Reference
module SC = LeanVm.Sumcheck
module RS = LeanVm.Spec.RingSwitch
module B = LeanVm.Spec.Bus

/// A step that returns a value: `ok` says whether `p` runs from `s`, and on success it returns `v` and the world is
/// the state it ends in.
let ran_to (#a: Type) (p: prog a) (s: pstate) (ok: bool) (v: a) (o: option pstate) : prop =
  ok == Some? (run p s) /\ (ok ==> Some? o /\ run p s == Some (v, Some?.v o))

/// The state a world holds, `d` if none.
let st_of (o: option pstate) (d: pstate) : pstate = match o with Some s -> s | None -> d

/// Equality of field elements, as the spec's `=`.
inline_for_extraction
let e_eq (a b: e) : r: bool { r == (a = b) } = U64.eq a.c0 b.c0 && U64.eq a.c1 b.c1

let rec samples_roots (s: pstate) (n: nat)
  : Lemma (ensures (snd (RS.samples s n)).roots == s.roots /\ Seq.length (fst (RS.samples s n)) == n) (decreases n)
  = if n = 0 then () else samples_roots s (n - 1)

let samples_step (s: pstate) (j: nat)
  : Lemma (RS.samples s (j + 1) ==
           (let (xs, s1) = RS.samples s j in
            (Seq.snoc xs (value_of sample_challenge s1), snd (Some?.v (run sample_challenge s1)))))
  = let (xs, s1) = RS.samples s j in run_sample s1

#push-options "--z3rlimit 60"
/// `RS.sample_challenges n` into `dst[lo, lo + n)`: it always runs.
fn w_samples (w: warr) (dst: A.array e) (lo n: SZ.t)
             (#pd: erased pdata) (#o: erased (option pstate)) (#vdst: erased (Seq.seq e))
requires world w pd o ** A.pts_to dst vdst **
         pure (Some? o /\ SZ.v lo + SZ.v n <= Seq.length vdst /\ SZ.fits (SZ.v lo + SZ.v n))
ensures exists* o' vdst'. world w pd o' ** A.pts_to dst vdst' **
  pure (Some? o /\ o' == Some (snd (RS.samples (Some?.v o) (SZ.v n))) /\ nroots o' == nroots o /\
        run (RS.sample_challenges (SZ.v n)) (Some?.v o) == Some (RS.samples (Some?.v o) (SZ.v n)) /\
        Seq.length vdst' == Seq.length vdst /\ SZ.v lo + SZ.v n <= Seq.length vdst /\
        Seq.slice vdst' (SZ.v lo) (SZ.v lo + SZ.v n) == fst (RS.samples (Some?.v o) (SZ.v n)) /\
        (forall (k: nat). k < Seq.length vdst /\ (k < SZ.v lo \/ SZ.v lo + SZ.v n <= k) ==>
           Seq.index vdst' k == Seq.index vdst k))
{
  let s0 : erased pstate = hide (Some?.v (reveal o));
  RS.run_sample_challenges (SZ.v n) s0;
  A.pts_to_len dst;
  rewrite (world w pd o) as (world w pd (Some (snd (RS.samples s0 0))));
  let mut j = 0sz;
  while (let vj = !j; SZ.lt vj n)
  invariant exists* (vj: SZ.t) (vd1: Seq.seq e).
    R.pts_to j vj ** world w pd (Some (snd (RS.samples s0 (SZ.v vj)))) ** A.pts_to dst vd1 **
    pure (SZ.v vj <= SZ.v n /\ Seq.length vd1 == Seq.length vdst /\
          Seq.length (fst (RS.samples s0 (SZ.v vj))) == SZ.v vj /\
          (snd (RS.samples s0 (SZ.v vj))).roots == s0.roots /\
          (forall (k: nat). k < SZ.v vj ==> Seq.index vd1 (SZ.v lo + k) == Seq.index (fst (RS.samples s0 (SZ.v vj))) k) /\
          (forall (k: nat). k < Seq.length vdst /\ (k < SZ.v lo \/ SZ.v lo + SZ.v vj <= k) ==>
             Seq.index vd1 k == Seq.index vdst k))
  decreases (SZ.v n - SZ.v (!j))
  {
    let vj = !j;
    samples_step s0 (SZ.v vj);
    samples_roots s0 (SZ.v vj + 1);
    let c = w_sample w;
    let vj1 = SZ.add vj 1sz;
    with o1. assert (world w pd o1);
    rewrite (world w pd o1) as (world w pd (Some (snd (RS.samples s0 (SZ.v vj1)))));
    A.(dst.(SZ.add lo vj) <- c);
    j := vj1;
  };
  with vd1. assert (A.pts_to dst vd1);
  samples_roots s0 (SZ.v n);
  assert (pure (Seq.equal (Seq.slice vd1 (SZ.v lo) (SZ.v lo + SZ.v n)) (fst (RS.samples s0 (SZ.v n)))));
  ()
}
#pop-options

let all_true (v: Seq.seq bool) : prop = forall (i: nat). i < Seq.length v ==> Seq.index v i == true

let eq_eqs (vflags: Seq.seq bool) (vvals: Seq.seq e) (n: nat)
  : Lemma (requires Seq.length vflags == n /\ Seq.length vvals == n /\ all_true vflags)
          (ensures SC.eqs_of vflags vvals == B.as_equalities vvals)
  = assert (Seq.equal (SC.eqs_of vflags vvals) (B.as_equalities vvals))

#push-options "--z3rlimit 100"
/// `sumcheck claim count (as_equalities vals)`, `n` rounds in equality mode; the challenges into `point`.
fn w_sumcheck_eq (w: warr) (claim: e) (count: SZ.t) (flags: A.array bool) (vals: A.array e) (n: SZ.t)
                 (point: A.array e)
                 (#pd: erased pdata) (#o: erased (option pstate))
                 (#vflags: erased (Seq.seq bool)) (#vvals: erased (Seq.seq e)) (#vpoint: erased (Seq.seq e))
requires world w pd o ** A.pts_to flags vflags ** A.pts_to vals vvals ** A.pts_to point vpoint **
         pure (Some? o /\ 2 <= SZ.v count /\ SZ.v count <= SC.max_count /\
               Seq.length vflags == SZ.v n /\ Seq.length vvals == SZ.v n /\ Seq.length vpoint == SZ.v n /\
               all_true vflags)
returns r: SC.result
ensures exists* o' vpoint'. world w pd o' ** A.pts_to flags vflags ** A.pts_to vals vvals ** A.pts_to point vpoint' **
  pure (Some? o /\ 2 <= SZ.v count /\ Seq.length vpoint' == SZ.v n /\
        ran_to (sumcheck claim (SZ.v count) (B.as_equalities vvals)) (Some?.v o) r.ok (vpoint', r.value) o' /\
        (r.ok ==> nroots o' == nroots o))
{
  let s : erased pstate = hide (Some?.v (reveal o));
  unfold (world w pd o);
  eq_eqs vflags vvals (SZ.v n);
  A.pts_to_len point;
  let r = SC.sumcheck_impl w.st w.meta w.strm w.slen w.off claim count flags vals n point
            #_ #_ #_ #_ #_ #_ #_ #_ #_ #_ #s;
  sumcheck_keep claim (SZ.v count) (B.as_equalities vvals) s;
  A.pts_to_len point;
  if (r.ok) {
    fold (world w pd (Some (snd (Some?.v (run (sumcheck claim (SZ.v count) (B.as_equalities vvals)) s)))));
    r
  } else {
    fold (world w pd None);
    r
  }
}
#pop-options

#push-options "--z3rlimit 100"
/// `sumcheck claim count [None; ...]`, `n` plain rounds.
fn w_sumcheck_plain (w: warr) (claim: e) (count: SZ.t) (flags: A.array bool) (vals: A.array e) (n: SZ.t)
                    (point: A.array e)
                    (#pd: erased pdata) (#o: erased (option pstate))
                    (#vflags: erased (Seq.seq bool)) (#vvals: erased (Seq.seq e)) (#vpoint: erased (Seq.seq e))
requires world w pd o ** A.pts_to flags vflags ** A.pts_to vals vvals ** A.pts_to point vpoint **
         pure (Some? o /\ 2 <= SZ.v count /\ SZ.v count <= SC.max_count /\
               Seq.length vflags == SZ.v n /\ Seq.length vvals == SZ.v n /\ Seq.length vpoint == SZ.v n /\
               (forall (i: nat). i < SZ.v n ==> Seq.index vflags i == false))
returns r: SC.result
ensures exists* o' vpoint'. world w pd o' ** A.pts_to flags vflags ** A.pts_to vals vvals ** A.pts_to point vpoint' **
  pure (Some? o /\ 2 <= SZ.v count /\ Seq.length vpoint' == SZ.v n /\
        ran_to (sumcheck claim (SZ.v count) (Seq.create (SZ.v n) None)) (Some?.v o) r.ok (vpoint', r.value) o' /\
        (r.ok ==> nroots o' == nroots o))
{
  let r = w_sumcheck w claim count flags vals n point;
  r
}
#pop-options
