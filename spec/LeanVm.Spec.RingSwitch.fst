module LeanVm.Spec.RingSwitch

/// Ring switching, transcribed from the Lean statement (`formal/Statement/LeanVmVerifier.lean`, "Ring switching";
/// `crates/verifier/src/ring_switch.rs`). The Lean's lists are `Seq.seq` here, and its left folds are recursions
/// that carry the fold's accumulator.

open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck

module Seq = FStar.Seq

/// `e_square`, opaque to SMT as `eadd` and `emul` are.
[@@"opaque_to_smt"]
let esq (a: e) : e = e_square a

/// `gen`: `E::new(2, 0)`.
inline_for_extraction
let gen : e = { c0 = 2uL; c1 = 0uL }

/// `Whir.batchGrindingBits`.
let batch_grinding_bits : nat = 13

/// `ringMapWidth`.
let ring_map_width : nat = 8

/// `n` squarings of `v`.
let rec squarings (v: e) (n: nat) : Tot e (decreases n) = if n = 0 then v else squarings (esq v) (n - 1)

/// `frobenius8 value p`: `8 p` squarings, as the Rust computes it and the Lean's doc comment says. The Lean defines it
/// as the field power `value ^ 2 ^ (8 p)`; that the two agree is the Lean statement's fact, not proved here.
let frobenius8 (value: e) (p: nat) : e = squarings value (ring_map_width * p)

/// `ringPsi`'s fold: `(psi, power)` to `(psi + g_b power, power power)`.
let rec ring_psi_from (psi power: e) (g: Seq.seq e) : Tot e (decreases Seq.length g) =
  if Seq.length g = 0 then psi
  else ring_psi_from (eadd psi (emul (Seq.head g) power)) (emul power power) (Seq.tail g)

/// `ringPsi value g = Σ_b g_b value^(2^b)`.
let ring_psi (value: e) (g: Seq.seq e) : e = ring_psi_from zero value g

/// `List.getD`.
let get_d (xs: Seq.seq e) (i: nat) : e = if i < Seq.length xs then Seq.index xs i else zero

/// `ringTarget`'s fold over `p` from `k - 1` down to `0`, the target and `z` carried.
let rec ring_target_from (images f: Seq.seq e) (k: nat) (target z: e) : Tot e (decreases k) =
  if k = 0 then target
  else
    let z' = frobenius8 z 1 in
    ring_target_from images f (k - 1) (eadd target (emul (get_d f (k - 1)) (frobenius8 (poly_eval images z') (k - 1))))
      z'

let ring_images (s g: Seq.seq e) : Seq.seq e = Seq.init (Seq.length s) (fun i -> ring_psi (Seq.index s i) g)

/// `ringTarget s f g`.
let ring_target (s f g: Seq.seq e) : e = ring_target_from (ring_images s g) f ring_map_width zero gen

/// `powers.map (fp * ·)`.
let scale_row (fp: e) (powers: Seq.seq e) : Seq.seq e =
  Seq.init (Seq.length powers) (fun i -> emul fp (Seq.index powers i))

/// `powers.map (frobenius8 · 1)`.
let frob_row (powers: Seq.seq e) : Seq.seq e = Seq.init (Seq.length powers) (fun i -> frobenius8 (Seq.index powers i) 1)

/// `ringCoefficients`'s fold over `f`: the coefficients so far and `g`'s Frobenius powers.
let rec ring_coefficients_from (acc powers f: Seq.seq e) : Tot (Seq.seq e) (decreases Seq.length f) =
  if Seq.length f = 0 then acc
  else
    let fp = Seq.head f in
    ring_coefficients_from (Seq.append acc (scale_row fp powers)) (frob_row powers) (Seq.tail f)

/// `ringCoefficients f g`.
let ring_coefficients (f g: Seq.seq e) : Seq.seq e = ring_coefficients_from Seq.empty g f

/// The inner fold of `ringWeight` over `List.zip r r'`, which stops at the shorter list.
let rec weight_product (product: e) (r rp: Seq.seq e) : Tot e (decreases Seq.length r) =
  if Seq.length r = 0 || Seq.length rp = 0 then product
  else weight_product (emul product (eadd (eadd one (Seq.head r)) (Seq.head rp))) (Seq.tail r) (Seq.tail rp)

/// `r.map (fun value => value * value)`.
let square_row (r: Seq.seq e) : Seq.seq e = Seq.init (Seq.length r) (fun i -> emul (Seq.index r i) (Seq.index r i))

/// `ringWeight`'s fold over the coefficients: the total and `r`'s Frobenius powers.
let rec ring_weight_from (sum: e) (r rp cs: Seq.seq e) : Tot e (decreases Seq.length cs) =
  if Seq.length cs = 0 then sum
  else
    ring_weight_from (eadd sum (weight_product (Seq.head cs) r rp))
      (square_row r) rp (Seq.tail cs)

/// `ringWeight r r' coefficients`.
let ring_weight (r rp cs: Seq.seq e) : e = ring_weight_from zero r rp cs

/// `List.take` and `List.drop`.
let take (xs: Seq.seq e) (n: nat) : Seq.seq e = if n <= Seq.length xs then Seq.slice xs 0 n else xs
let drop (xs: Seq.seq e) (n: nat) : Seq.seq e =
  if n <= Seq.length xs then Seq.slice xs n (Seq.length xs) else Seq.empty

/// `sampleChallenges n`.
let rec sample_challenges (n: nat) : Tot (prog (Seq.seq e)) (decreases n) =
  if n = 0 then Ret Seq.empty
  else bind sample_challenge (fun x -> bind (sample_challenges (n - 1)) (fun xs -> Ret (Seq.cons x xs)))

/// What `ringSwitch` returns once the challenges are drawn: the target and the weight as a function of the opening
/// point.
let ring_switch_result (point s challenges: Seq.seq e) : (e & (Seq.seq e -> e)) =
  let f = take challenges ring_map_width in
  let g = drop challenges ring_map_width in
  let cs = ring_coefficients f g in
  (ring_target s f g, (fun rp -> ring_weight point rp cs))

let ret_result (point s ch: Seq.seq e) : prog (e & (Seq.seq e -> e)) = Ret (ring_switch_result point s ch)

let ring_switch_after_grind (point s: Seq.seq e) (_: unit) : prog (e & (Seq.seq e -> e)) =
  bind (sample_challenges (2 * ring_map_width)) (ret_result point s)

/// `ringSwitch point s`.
let ring_switch (point s: Seq.seq e) : prog (e & (Seq.seq e -> e)) =
  bind (grind_pow batch_grinding_bits) (ring_switch_after_grind point s)

/// {2 Unfolding, for an implementation that loops}

let esq_spec (a: e) : Lemma (esq a == e_square a) = reveal_opaque (`%esq) esq

/// One more element of `g` folded into `ringPsi`.
let ring_psi_from_step (psi power: e) (g: Seq.seq e) (i: nat { i < Seq.length g })
  : Lemma (ring_psi_from psi power (Seq.slice g i (Seq.length g)) ==
           ring_psi_from (eadd psi (emul (Seq.index g i) power)) (emul power power)
             (Seq.slice g (i + 1) (Seq.length g)))
  = let sl = Seq.slice g i (Seq.length g) in
    assert (Seq.equal (Seq.tail sl) (Seq.slice g (i + 1) (Seq.length g)));
    assert (Seq.head sl == Seq.index g i)

/// One more challenge `f_p` folded into `ringCoefficients`.
let ring_coefficients_from_step (acc powers f: Seq.seq e) (p: nat { p < Seq.length f })
  : Lemma (ring_coefficients_from acc powers (Seq.slice f p (Seq.length f)) ==
           ring_coefficients_from
             (Seq.append acc (scale_row (Seq.index f p) powers)) (frob_row powers)
             (Seq.slice f (p + 1) (Seq.length f)))
  = let sl = Seq.slice f p (Seq.length f) in
    assert (Seq.equal (Seq.tail sl) (Seq.slice f (p + 1) (Seq.length f)));
    assert (Seq.head sl == Seq.index f p)

/// One more factor of `ringWeight`'s product.
let weight_product_step (product: e) (r rp: Seq.seq e) (j: nat { j < Seq.length r /\ Seq.length rp == Seq.length r })
  : Lemma (weight_product product (Seq.slice r j (Seq.length r)) (Seq.slice rp j (Seq.length r)) ==
           weight_product (emul product (eadd (eadd one (Seq.index r j)) (Seq.index rp j)))
             (Seq.slice r (j + 1) (Seq.length r)) (Seq.slice rp (j + 1) (Seq.length r)))
  = let a = Seq.slice r j (Seq.length r) in
    let b = Seq.slice rp j (Seq.length r) in
    assert (Seq.equal (Seq.tail a) (Seq.slice r (j + 1) (Seq.length r)));
    assert (Seq.equal (Seq.tail b) (Seq.slice rp (j + 1) (Seq.length r)));
    assert (Seq.head a == Seq.index r j);
    assert (Seq.head b == Seq.index rp j)

/// One more coefficient folded into `ringWeight`.
let ring_weight_from_step (sum: e) (r rp cs: Seq.seq e) (k: nat { k < Seq.length cs })
  : Lemma (ring_weight_from sum r rp (Seq.slice cs k (Seq.length cs)) ==
           ring_weight_from (eadd sum (weight_product (Seq.index cs k) r rp)) (square_row r) rp
             (Seq.slice cs (k + 1) (Seq.length cs)))
  = let sl = Seq.slice cs k (Seq.length cs) in
    assert (Seq.equal (Seq.tail sl) (Seq.slice cs (k + 1) (Seq.length cs)));
    assert (Seq.head sl == Seq.index cs k)

/// {2 Sampling many challenges, in closed form}

/// The challenges and state after `k` samples, the last one appended.
let rec samples (s: pstate) (k: nat) : Tot (Seq.seq e & pstate) (decreases k) =
  if k = 0 then (Seq.empty, s)
  else
    let (xs, s1) = samples s (k - 1) in
    let (c, sp) = LeanVm.Spec.Sponge.squeeze s1.sponge in
    (Seq.snoc xs c, { s1 with sponge = sp })

/// The first sample, then `k` more.
let rec samples_first (s: pstate) (k: nat)
  : Lemma (ensures samples s (k + 1) ==
                   (let (c, sp) = LeanVm.Spec.Sponge.squeeze s.sponge in
                    let (xs, s2) = samples { s with sponge = sp } k in
                    (Seq.cons c xs, s2)))
          (decreases k)
  = if k = 0 then begin
      let (c, sp) = LeanVm.Spec.Sponge.squeeze s.sponge in
      assert (Seq.equal (Seq.snoc Seq.empty c) (Seq.cons c Seq.empty))
    end else begin
      samples_first s (k - 1);
      let (c, sp) = LeanVm.Spec.Sponge.squeeze s.sponge in
      let (xs, s2) = samples { s with sponge = sp } (k - 1) in
      let (c2, sp2) = LeanVm.Spec.Sponge.squeeze s2.sponge in
      assert (Seq.equal (Seq.snoc (Seq.cons c xs) c2) (Seq.cons c (Seq.snoc xs c2)))
    end

let rec run_sample_challenges (n: nat) (s: pstate)
  : Lemma (ensures run (sample_challenges n) s == Some (samples s n)) (decreases n)
  = if n = 0 then ()
    else begin
      run_bind sample_challenge (fun x -> bind (sample_challenges (n - 1)) (fun xs -> Ret (Seq.cons x xs))) s;
      let (c, sp) = LeanVm.Spec.Sponge.squeeze s.sponge in
      let s1 = { s with sponge = sp } in
      run_bind (sample_challenges (n - 1)) (fun xs -> Ret (Seq.cons c xs)) s1;
      run_sample_challenges (n - 1) s1;
      samples_first s (n - 1)
    end

let rec samples_length (s: pstate) (k: nat)
  : Lemma (ensures Seq.length (fst (samples s k)) == k) (decreases k)
  = if k = 0 then () else samples_length s (k - 1)

/// `ringSwitch` run: the grind, sixteen samples, and the result.
let run_ring_switch (point sl: Seq.seq e) (s: pstate)
  : Lemma (run (ring_switch point sl) s ==
           (match run (grind_pow batch_grinding_bits) s with
            | None -> None
            | Some (_, s1) ->
              let (ch, s2) = samples s1 (2 * ring_map_width) in Some (ring_switch_result point sl ch, s2)))
  = run_bind (grind_pow batch_grinding_bits) (ring_switch_after_grind point sl) s;
    match run (grind_pow batch_grinding_bits) s with
    | None -> ()
    | Some (_, s1) ->
      run_bind (sample_challenges (2 * ring_map_width)) (ret_result point sl) s1;
      run_sample_challenges (2 * ring_map_width) s1

/// `a + b` samples are `a`, then `b` more.
let rec samples_split (s: pstate) (a b: nat)
  : Lemma (ensures samples s (a + b) ==
                   (let (xs, s1) = samples s a in let (ys, s2) = samples s1 b in (Seq.append xs ys, s2)))
          (decreases b)
  = if b = 0 then begin
      let (xs, _) = samples s a in assert (Seq.equal (Seq.append xs Seq.empty) xs)
    end else begin
      samples_split s a (b - 1);
      let (xs, s1) = samples s a in
      let (ys, s2) = samples s1 (b - 1) in
      let (c, _) = LeanVm.Spec.Sponge.squeeze s2.sponge in
      assert (Seq.equal (Seq.snoc (Seq.append xs ys) c) (Seq.append xs (Seq.snoc ys c)))
    end
