module LeanVm.RingSwitch

/// Ring switching: the field kernels, each proved to compute its `LeanVm.Spec.RingSwitch` counterpart, and
/// `ring_switch_impl`, proved to end where `run (ring_switch point s)` ends.

#lang-pulse

open Pulse.Lib.Pervasives
open LeanVm.Field
open LeanVm.Spec.RingSwitch

module A = Pulse.Lib.Array
module SZ = FStar.SizeT
module Seq = FStar.Seq
module R = Pulse.Lib.Reference

/// `n` squarings of `v`.
fn squarings_impl (v: e) (n: SZ.t)
requires emp
returns r: e
ensures pure (r == squarings v (SZ.v n))
{
  let mut x = v;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi n)
  invariant exists* (vi: SZ.t) (vx: e).
    R.pts_to i vi ** R.pts_to x vx **
    pure (SZ.v vi <= SZ.v n /\ squarings v (SZ.v n) == squarings vx (SZ.v n - SZ.v vi))
  decreases (SZ.v n - SZ.v (!i))
  {
    let vi = !i;
    let vx = !x;
    x := esq vx;
    i := SZ.add vi 1sz;
  };
  !x
}

/// `frobenius8 value p`, `p <= 8`.
fn frobenius8_impl (value: e) (p: SZ.t { SZ.v p <= 8 })
requires emp
returns r: e
ensures pure (r == frobenius8 value (SZ.v p))
{
  squarings_impl value (SZ.mul 8sz p)
}

#push-options "--z3rlimit 40"
/// `ringPsi value g` over the `n` elements of `g`.
fn ring_psi_impl (value: e) (g: A.array e) (n: SZ.t) (#pg: perm) (#vg: erased (Seq.seq e))
requires A.pts_to g #pg vg ** pure (Seq.length vg == SZ.v n)
returns r: e
ensures A.pts_to g #pg vg ** pure (r == ring_psi value vg)
{
  let mut psi = zero;
  let mut power = value;
  let mut i = 0sz;
  assert (pure (Seq.equal (Seq.slice vg 0 (Seq.length vg)) vg));
  while (let vi = !i; SZ.lt vi n)
  invariant exists* (vi: SZ.t) (vpsi vpow: e).
    R.pts_to i vi ** R.pts_to psi vpsi ** R.pts_to power vpow ** A.pts_to g #pg vg **
    pure (SZ.v vi <= SZ.v n /\ Seq.length vg == SZ.v n /\
          ring_psi value vg == ring_psi_from vpsi vpow (Seq.slice vg (SZ.v vi) (SZ.v n)))
  decreases (SZ.v n - SZ.v (!i))
  {
    let vi = !i;
    let vpsi = !psi;
    let vpow = !power;
    let gb = A.(g.(vi));
    ring_psi_from_step vpsi vpow vg (SZ.v vi);
    psi := eadd vpsi (emul gb vpow);
    power := emul vpow vpow;
    i := SZ.add vi 1sz;
  };
  let vi = !i;
  assert (pure (Seq.length (Seq.slice vg (SZ.v vi) (SZ.v n)) == 0));
  !psi
}
#pop-options

#push-options "--z3rlimit 60"
/// `ringPsi` of each of the `ns` slices, into `images`.
fn ring_images_impl (s: A.array e) (ns: SZ.t) (g: A.array e) (ng: SZ.t) (images: A.array e)
                    (#ps: perm) (#vs: erased (Seq.seq e)) (#pg: perm) (#vg: erased (Seq.seq e))
                    (#vimg: erased (Seq.seq e))
requires A.pts_to s #ps vs ** A.pts_to g #pg vg ** A.pts_to images vimg **
         pure (Seq.length vs == SZ.v ns /\ Seq.length vg == SZ.v ng /\ Seq.length vimg == SZ.v ns)
ensures exists* vimg'. A.pts_to s #ps vs ** A.pts_to g #pg vg ** A.pts_to images vimg' **
         pure (vimg' == ring_images vs vg)
{
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi ns)
  invariant exists* (vi: SZ.t) (vimg1: Seq.seq e).
    R.pts_to i vi ** A.pts_to s #ps vs ** A.pts_to g #pg vg ** A.pts_to images vimg1 **
    pure (SZ.v vi <= SZ.v ns /\ Seq.length vs == SZ.v ns /\ Seq.length vg == SZ.v ng /\
          Seq.length vimg1 == SZ.v ns /\
          (forall (k: nat). k < SZ.v vi ==> Seq.index vimg1 k == ring_psi (Seq.index vs k) vg))
  decreases (SZ.v ns - SZ.v (!i))
  {
    let vi = !i;
    let x = A.(s.(vi));
    let y = ring_psi_impl x g ng;
    A.(images.(vi) <- y);
    i := SZ.add vi 1sz;
  };
  with vimg1. assert (A.pts_to images vimg1);
  assert (pure (Seq.equal vimg1 (ring_images vs vg)));
  ()
}
#pop-options

#push-options "--z3rlimit 60"
/// `ringTarget s f g`, `f` of `ringMapWidth` challenges; `images` is scratch of the length of `s`.
fn ring_target_impl (s: A.array e) (ns: SZ.t) (f: A.array e) (g: A.array e) (ng: SZ.t) (images: A.array e)
                    (#ps: perm) (#vs: erased (Seq.seq e)) (#pf: perm) (#vf: erased (Seq.seq e))
                    (#pg: perm) (#vg: erased (Seq.seq e)) (#vimg: erased (Seq.seq e))
requires A.pts_to s #ps vs ** A.pts_to f #pf vf ** A.pts_to g #pg vg ** A.pts_to images vimg **
         pure (Seq.length vs == SZ.v ns /\ Seq.length vf == 8 /\ Seq.length vg == SZ.v ng /\
               Seq.length vimg == SZ.v ns)
returns r: e
ensures exists* vimg'. A.pts_to s #ps vs ** A.pts_to f #pf vf ** A.pts_to g #pg vg ** A.pts_to images vimg' **
         pure (Seq.length vimg' == SZ.v ns /\ r == ring_target vs vf vg)
{
  ring_images_impl s ns g ng images;
  with vimg1. assert (A.pts_to images vimg1);
  assert (pure (Seq.equal (Seq.slice vimg1 0 (SZ.v ns)) vimg1));
  let mut target = zero;
  let mut z = gen;
  let mut k = 8sz;
  while (let vk = !k; SZ.gt vk 0sz)
  invariant exists* (vk: SZ.t) (vt vz: e).
    R.pts_to k vk ** R.pts_to target vt ** R.pts_to z vz **
    A.pts_to f #pf vf ** A.pts_to images vimg1 **
    pure (SZ.v vk <= 8 /\ Seq.length vf == 8 /\ Seq.length vimg1 == SZ.v ns /\
          ring_target vs vf vg == ring_target_from vimg1 vf (SZ.v vk) vt vz)
  decreases (SZ.v (!k))
  {
    let vk = !k;
    let p = SZ.sub vk 1sz;
    let vz = !z;
    let vt = !target;
    let z' = frobenius8_impl vz 1sz;
    let ev = LeanVm.Sumcheck.horner images ns z';
    let fr = frobenius8_impl ev p;
    let fp = A.(f.(p));
    target := eadd vt (emul fp fr);
    z := z';
    k := p;
  };
  !target
}
#pop-options

#push-options "--z3rlimit 60"
/// One row of `ringCoefficients`: `out[base + b] = fp powers[b]`, then `powers[b]` raised by `frobenius8 _ 1`.
fn coefficient_row (fp: e) (powers: A.array e) (out: A.array e) (base: SZ.t)
                   (#vpow: erased (Seq.seq e)) (#vout: erased (Seq.seq e))
requires A.pts_to powers vpow ** A.pts_to out vout **
         pure (Seq.length vpow == 8 /\ SZ.v base + 8 <= Seq.length vout)
ensures exists* vpow' vout'. A.pts_to powers vpow' ** A.pts_to out vout' **
  pure (Seq.length vpow' == 8 /\ Seq.length vout' == Seq.length vout /\ SZ.v base + 8 <= Seq.length vout /\
        vpow' == frob_row vpow /\
        (forall (k: nat). k < SZ.v base ==> Seq.index vout' k == Seq.index vout k) /\
        Seq.slice vout' (SZ.v base) (SZ.v base + 8) == scale_row fp vpow)
{
  let mut b = 0sz;
  while (let vb = !b; SZ.lt vb 8sz)
  invariant exists* (vb: SZ.t) (vpow1 vout1: Seq.seq e).
    R.pts_to b vb ** A.pts_to powers vpow1 ** A.pts_to out vout1 **
    pure (SZ.v vb <= 8 /\ Seq.length vpow1 == 8 /\ Seq.length vout1 == Seq.length vout /\
          SZ.v base + 8 <= Seq.length vout /\
          (forall (j: nat). j < SZ.v vb ==> Seq.index vpow1 j == frobenius8 (Seq.index vpow j) 1) /\
          (forall (j: nat). SZ.v vb <= j /\ j < 8 ==> Seq.index vpow1 j == Seq.index vpow j) /\
          (forall (j: nat). j < SZ.v vb ==> Seq.index vout1 (SZ.v base + j) == emul fp (Seq.index vpow j)) /\
          (forall (k: nat). k < SZ.v base ==> Seq.index vout1 k == Seq.index vout k))
  decreases (8 - SZ.v (!b))
  {
    let vb = !b;
    A.pts_to_len out;
    let x = A.(powers.(vb));
    A.(out.(SZ.add base vb) <- emul fp x);
    let y = frobenius8_impl x 1sz;
    A.(powers.(vb) <- y);
    b := SZ.add vb 1sz;
  };
  with vpow1 vout1. assert (A.pts_to powers vpow1 ** A.pts_to out vout1);
  assert (pure (Seq.equal vpow1 (frob_row vpow)));
  assert (pure (Seq.equal (Seq.slice vout1 (SZ.v base) (SZ.v base + 8)) (scale_row fp vpow)));
  ()
}
#pop-options

#push-options "--z3rlimit 80"
/// `ringCoefficients f g` into `out`, 64 coefficients; `powers` is scratch of 8.
fn ring_coefficients_impl (f: A.array e) (g: A.array e) (powers: A.array e) (out: A.array e)
                          (#pf: perm) (#vf: erased (Seq.seq e)) (#pg: perm) (#vg: erased (Seq.seq e))
                          (#vpow: erased (Seq.seq e)) (#vout: erased (Seq.seq e))
requires A.pts_to f #pf vf ** A.pts_to g #pg vg ** A.pts_to powers vpow ** A.pts_to out vout **
         pure (Seq.length vf == 8 /\ Seq.length vg == 8 /\ Seq.length vpow == 8 /\ Seq.length vout == 64)
ensures exists* vpow' vout'.
  A.pts_to f #pf vf ** A.pts_to g #pg vg ** A.pts_to powers vpow' ** A.pts_to out vout' **
  pure (Seq.length vpow' == 8 /\ vout' == ring_coefficients vf vg)
{
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi 8sz)
  invariant exists* (vi: SZ.t) (vpow1: Seq.seq e).
    R.pts_to i vi ** A.pts_to g #pg vg ** A.pts_to powers vpow1 **
    pure (SZ.v vi <= 8 /\ Seq.length vg == 8 /\ Seq.length vpow1 == 8 /\
          (forall (k: nat). k < SZ.v vi ==> Seq.index vpow1 k == Seq.index vg k))
  decreases (8 - SZ.v (!i))
  {
    let vi = !i;
    let x = A.(g.(vi));
    A.(powers.(vi) <- x);
    i := SZ.add vi 1sz;
  };
  with vpow0. assert (A.pts_to powers vpow0);
  assert (pure (Seq.equal vpow0 vg));
  assert (pure (Seq.equal (Seq.slice vf 0 8) vf));
  assert (pure (Seq.equal (Seq.slice vout 0 0) Seq.empty));
  let mut p = 0sz;
  while (let vp = !p; SZ.lt vp 8sz)
  invariant exists* (vp: SZ.t) (vpow1 vout1: Seq.seq e).
    R.pts_to p vp ** A.pts_to f #pf vf ** A.pts_to powers vpow1 ** A.pts_to out vout1 **
    pure (SZ.v vp <= 8 /\ Seq.length vf == 8 /\ Seq.length vpow1 == 8 /\ Seq.length vout1 == 64 /\
          ring_coefficients vf vg ==
            ring_coefficients_from (Seq.slice vout1 0 (8 * SZ.v vp)) vpow1 (Seq.slice vf (SZ.v vp) 8))
  decreases (8 - SZ.v (!p))
  {
    let vp = !p;
    with vpow1 vout1. assert (A.pts_to powers vpow1 ** A.pts_to out vout1);
    let fp = A.(f.(vp));
    ring_coefficients_from_step (Seq.slice vout1 0 (8 * SZ.v vp)) vpow1 vf (SZ.v vp);
    coefficient_row fp powers out (SZ.mul 8sz vp);
    with vout2. assert (A.pts_to out vout2);
    assert (pure (Seq.equal (Seq.slice vout2 0 (8 * SZ.v vp + 8))
                            (Seq.append (Seq.slice vout1 0 (8 * SZ.v vp))
                                        (Seq.slice vout2 (8 * SZ.v vp) (8 * SZ.v vp + 8)))));
    p := SZ.add vp 1sz;
  };
  with vout1. assert (A.pts_to out vout1);
  assert (pure (Seq.equal (Seq.slice vout1 0 64) vout1));
  assert (pure (Seq.length (Seq.slice vf 8 8) == 0));
  ()
}
#pop-options

#push-options "--z3rlimit 80"
/// One term of `ringWeight`: `c Π_j (1 + frob[j] + rp[j])`, then each `frob[j]` squared.
fn weight_term (c: e) (frob: A.array e) (rp: A.array e) (n: SZ.t)
               (#vfrob: erased (Seq.seq e)) (#prp: perm) (#vrp: erased (Seq.seq e))
requires A.pts_to frob vfrob ** A.pts_to rp #prp vrp **
         pure (Seq.length vfrob == SZ.v n /\ Seq.length vrp == SZ.v n)
returns product: e
ensures exists* vfrob'. A.pts_to frob vfrob' ** A.pts_to rp #prp vrp **
  pure (product == weight_product c vfrob vrp /\ vfrob' == square_row vfrob)
{
  let mut product = c;
  let mut j = 0sz;
  assert (pure (Seq.equal (Seq.slice vfrob 0 (SZ.v n)) vfrob));
  assert (pure (Seq.equal (Seq.slice vrp 0 (SZ.v n)) vrp));
  while (let vj = !j; SZ.lt vj n)
  invariant exists* (vj: SZ.t) (vp: e) (vfrob1: Seq.seq e).
    R.pts_to j vj ** R.pts_to product vp ** A.pts_to frob vfrob1 ** A.pts_to rp #prp vrp **
    pure (SZ.v vj <= SZ.v n /\ Seq.length vfrob == SZ.v n /\ Seq.length vrp == SZ.v n /\
          Seq.length vfrob1 == SZ.v n /\
          weight_product c vfrob vrp ==
            weight_product vp (Seq.slice vfrob (SZ.v vj) (SZ.v n)) (Seq.slice vrp (SZ.v vj) (SZ.v n)) /\
          (forall (k: nat). k < SZ.v vj ==>
             Seq.index vfrob1 k == emul (Seq.index vfrob k) (Seq.index vfrob k)) /\
          (forall (k: nat). SZ.v vj <= k /\ k < SZ.v n ==> Seq.index vfrob1 k == Seq.index vfrob k))
  decreases (SZ.v n - SZ.v (!j))
  {
    let vj = !j;
    let vp = !product;
    let x = A.(frob.(vj));
    let y = A.(rp.(vj));
    weight_product_step vp vfrob vrp (SZ.v vj);
    product := emul vp (eadd (eadd one x) y);
    A.(frob.(vj) <- emul x x);
    j := SZ.add vj 1sz;
  };
  with vfrob1. assert (A.pts_to frob vfrob1);
  assert (pure (Seq.equal vfrob1 (square_row vfrob)));
  let vj = !j;
  assert (pure (Seq.length (Seq.slice vfrob (SZ.v vj) (SZ.v n)) == 0));
  !product
}
#pop-options

#push-options "--z3rlimit 80"
/// `ringWeight r r' cs`, `r` and `r'` of `n` challenges, `nc` coefficients; `frob` is scratch of `n`.
fn ring_weight_impl (r: A.array e) (rp: A.array e) (n: SZ.t) (cs: A.array e) (nc: SZ.t) (frob: A.array e)
                    (#pr: perm) (#vr: erased (Seq.seq e)) (#prp: perm) (#vrp: erased (Seq.seq e))
                    (#pc: perm) (#vcs: erased (Seq.seq e)) (#vfrob: erased (Seq.seq e))
requires A.pts_to r #pr vr ** A.pts_to rp #prp vrp ** A.pts_to cs #pc vcs ** A.pts_to frob vfrob **
         pure (Seq.length vr == SZ.v n /\ Seq.length vrp == SZ.v n /\ Seq.length vcs == SZ.v nc /\
               Seq.length vfrob == SZ.v n)
returns w: e
ensures exists* vfrob'. A.pts_to r #pr vr ** A.pts_to rp #prp vrp ** A.pts_to cs #pc vcs ** A.pts_to frob vfrob' **
  pure (Seq.length vfrob' == SZ.v n /\ w == ring_weight vr vrp vcs)
{
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi n)
  invariant exists* (vi: SZ.t) (vfrob1: Seq.seq e).
    R.pts_to i vi ** A.pts_to r #pr vr ** A.pts_to frob vfrob1 **
    pure (SZ.v vi <= SZ.v n /\ Seq.length vr == SZ.v n /\ Seq.length vfrob1 == SZ.v n /\
          (forall (k: nat). k < SZ.v vi ==> Seq.index vfrob1 k == Seq.index vr k))
  decreases (SZ.v n - SZ.v (!i))
  {
    let vi = !i;
    let x = A.(r.(vi));
    A.(frob.(vi) <- x);
    i := SZ.add vi 1sz;
  };
  with vfrob0. assert (A.pts_to frob vfrob0);
  assert (pure (Seq.equal vfrob0 vr));
  assert (pure (Seq.equal (Seq.slice vcs 0 (SZ.v nc)) vcs));
  let mut sum = zero;
  let mut k = 0sz;
  while (let vk = !k; SZ.lt vk nc)
  invariant exists* (vk: SZ.t) (vsum: e) (vfrob1: Seq.seq e).
    R.pts_to k vk ** R.pts_to sum vsum ** A.pts_to frob vfrob1 ** A.pts_to rp #prp vrp ** A.pts_to cs #pc vcs **
    pure (SZ.v vk <= SZ.v nc /\ Seq.length vcs == SZ.v nc /\ Seq.length vfrob1 == SZ.v n /\
          Seq.length vrp == SZ.v n /\
          ring_weight vr vrp vcs == ring_weight_from vsum vfrob1 vrp (Seq.slice vcs (SZ.v vk) (SZ.v nc)))
  decreases (SZ.v nc - SZ.v (!k))
  {
    let vk = !k;
    let vsum = !sum;
    with vfrob1. assert (A.pts_to frob vfrob1);
    let c = A.(cs.(vk));
    ring_weight_from_step vsum vfrob1 vrp vcs (SZ.v vk);
    let t = weight_term c frob rp n;
    sum := eadd vsum t;
    k := SZ.add vk 1sz;
  };
  let vk = !k;
  assert (pure (Seq.length (Seq.slice vcs (SZ.v vk) (SZ.v nc)) == 0));
  !sum
}
#pop-options

module U64 = FStar.UInt64
module S64 = Hacl.Secret.UInt64
module T = LeanVm.Transcript
open LeanVm.Spec.Program

#push-options "--z3rlimit 80"
/// `n` samples into `dst`.
fn sample_into (st: A.array S64.t) (meta: A.array U64.t) (dst: A.array e) (n: SZ.t)
               (#vst: erased (Seq.seq S64.t)) (#vmeta: erased (Seq.seq U64.t))
               (#vs: erased (Seq.seq e)) (#off: erased nat) (#s: erased pstate) (#vdst: erased (Seq.seq e))
requires A.pts_to st vst ** A.pts_to meta vmeta ** A.pts_to dst vdst **
         pure (T.pstate_rep vst vmeta vs off s /\ Seq.length vdst == SZ.v n)
ensures exists* vst' vmeta' vdst'. A.pts_to st vst' ** A.pts_to meta vmeta' ** A.pts_to dst vdst' **
  pure (T.pstate_rep vst' vmeta' vs off (snd (samples s (SZ.v n))) /\ vdst' == fst (samples s (SZ.v n)))
{
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi n)
  invariant exists* (vi: SZ.t) (vst1: Seq.seq S64.t) (vmeta1: Seq.seq U64.t) (vdst1: Seq.seq e).
    R.pts_to i vi ** A.pts_to st vst1 ** A.pts_to meta vmeta1 ** A.pts_to dst vdst1 **
    pure (SZ.v vi <= SZ.v n /\ Seq.length vdst1 == SZ.v n /\
          T.pstate_rep vst1 vmeta1 vs off (snd (samples s (SZ.v vi))) /\
          Seq.length (fst (samples s (SZ.v vi))) == SZ.v vi /\
          (forall (k: nat). k < SZ.v vi ==> Seq.index vdst1 k == Seq.index (fst (samples s (SZ.v vi))) k))
  decreases (SZ.v n - SZ.v (!i))
  {
    let vi = !i;
    samples_length s (SZ.v vi);
    samples_length s (SZ.v vi + 1);
    let c = T.sample st meta #_ #_ #vs #off #(hide (snd (samples s (SZ.v vi))));
    A.(dst.(vi) <- c);
    i := SZ.add vi 1sz;
  };
  with vdst1. assert (A.pts_to dst vdst1);
  assert (pure (Seq.equal vdst1 (fst (samples s (SZ.v n)))));
  ()
}
#pop-options

/// What `ringSwitch` returns, on success.
let switched (point sl: Seq.seq e) (s: pstate) : (e & (Seq.seq e -> e)) =
  match run (ring_switch point sl) s with None -> (zero, (fun _ -> zero)) | Some (r, _) -> r

#push-options "--z3rlimit 100"
/// `ringSwitch point s`: the grind, `f` and `g` sampled, the target into `target` and the 64 coefficients of the
/// weight into `coeffs`, so that the weight at `r'` is `ring_weight_impl point r' 64 coeffs`. `images` (one per slice)
/// and `powers` (8) are scratch.
fn ring_switch_impl (st: A.array S64.t) (meta: A.array U64.t) (stream: A.array e) (slen: SZ.t) (off: R.ref SZ.t)
                    (sl: A.array e) (ns: SZ.t) (f: A.array e) (g: A.array e) (images: A.array e)
                    (powers: A.array e) (coeffs: A.array e) (target: R.ref e) (point: erased (Seq.seq e))
                    (#vst: erased (Seq.seq S64.t)) (#vmeta: erased (Seq.seq U64.t))
                    (#ps: perm) (#vs: erased (Seq.seq e)) (#voff: erased SZ.t) (#s: erased pstate)
                    (#psl: perm) (#vsl: erased (Seq.seq e)) (#vf: erased (Seq.seq e)) (#vg: erased (Seq.seq e))
                    (#vimg: erased (Seq.seq e)) (#vpow: erased (Seq.seq e)) (#vco: erased (Seq.seq e))
                    (#vt: erased e)
requires A.pts_to st vst ** A.pts_to meta vmeta ** A.pts_to stream #ps vs ** R.pts_to off voff **
         A.pts_to sl #psl vsl ** A.pts_to f vf ** A.pts_to g vg ** A.pts_to images vimg **
         A.pts_to powers vpow ** A.pts_to coeffs vco ** R.pts_to target vt **
         pure (T.pstate_rep vst vmeta vs (SZ.v voff) s /\ SZ.v slen == Seq.length vs /\
               Seq.length vsl == SZ.v ns /\ Seq.length vimg == SZ.v ns /\ Seq.length vf == 8 /\
               Seq.length vg == 8 /\ Seq.length vpow == 8 /\ Seq.length vco == 64)
returns ok: bool
ensures exists* vst' vmeta' voff' vf' vg' vimg' vpow' vco' vt'.
  A.pts_to st vst' ** A.pts_to meta vmeta' ** A.pts_to stream #ps vs ** R.pts_to off voff' **
  A.pts_to sl #psl vsl ** A.pts_to f vf' ** A.pts_to g vg' ** A.pts_to images vimg' **
  A.pts_to powers vpow' ** A.pts_to coeffs vco' ** R.pts_to target vt' **
  pure (T.ran (ring_switch point vsl) s ok vst' vmeta' vs (SZ.v voff') /\
        (ok ==> vt' == fst (switched point vsl s) /\
                (forall (rp: Seq.seq e). snd (switched point vsl s) rp == ring_weight point rp vco')))
{
  run_ring_switch point vsl s;
  let ok = T.grind st meta stream slen off 13ul #_ #_ #_ #_ #_ #s;
  if (not ok) {
    false
  } else {
    with vst1 vmeta1 voff1. assert (A.pts_to st vst1 ** A.pts_to meta vmeta1 ** R.pts_to off voff1);
    let s1 : erased pstate = hide (snd (Some?.v (run (grind_pow batch_grinding_bits) s)));
    sample_into st meta f 8sz #_ #_ #vs #(SZ.v voff1) #s1;
    sample_into st meta g 8sz #_ #_ #vs #(SZ.v voff1) #(hide (snd (samples s1 8)));
    samples_split s1 8 8;
    with vf1 vg1. assert (A.pts_to f vf1 ** A.pts_to g vg1);
    samples_length s1 8;
    samples_length (snd (samples s1 8)) 8;
    assert (pure (Seq.equal (take (Seq.append vf1 vg1) 8) vf1));
    assert (pure (Seq.equal (drop (Seq.append vf1 vg1) 8) vg1));
    ring_coefficients_impl f g powers coeffs;
    let t = ring_target_impl sl ns f g 8sz images;
    target := t;
    true
  }
}
#pop-options
