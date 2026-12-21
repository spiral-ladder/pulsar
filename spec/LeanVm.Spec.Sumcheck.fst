module LeanVm.Spec.Sumcheck

/// Sumcheck rounds, transcribed from the Lean statement (`formal/Statement/LeanVmVerifier.lean`, "Sumcheck rounds";
/// `crates/verifier/src/transcript.rs`, `sumcheck_round_poly` and `sumcheck`).
///
/// A round polynomial of `count` coefficients is sent with one coefficient left out, which the verifier derives from
/// the running claim: in plain mode `q(0) + q(1) = claim` fixes `c1`; in equality mode (`eq_factor = r`)
/// `(1 + r) q(0) + r q(1) = claim` fixes `c0`. Each round's challenge follows a grind for the degree of the round
/// polynomial, the equality factor included.

open LeanVm.Field
open LeanVm.Spec.Sponge
open LeanVm.Spec.Program

module Seq = FStar.Seq

/// `sumE`: the sum, left to right from zero.
let rec sum_from (acc: e) (xs: Seq.seq e) : Tot e (decreases Seq.length xs) =
  if Seq.length xs = 0 then acc else sum_from (eadd acc (Seq.head xs)) (Seq.tail xs)

let sum_e (xs: Seq.seq e) : e = sum_from zero xs

/// `polyEval`: Horner's rule, constant coefficient first.
let rec poly_eval (cs: Seq.seq e) (x: e) : Tot e (decreases Seq.length cs) =
  if Seq.length cs = 0 then zero else eadd (emul (poly_eval (Seq.tail cs) x) x) (Seq.head cs)

/// `grindingBits`: the bit length of `numerator - 1` (zero for `numerator <= 1`), less `128 - 125`, saturating.
let rec bit_length (n: nat) : Tot nat (decreases n) = if n = 0 then 0 else 1 + bit_length (n / 2)

let grinding_bits (numerator: nat) : nat =
  let l = if numerator <= 1 then 0 else bit_length (numerator - 1) in
  if l <= 3 then 0 else l - 3

/// `sumcheckRoundPoly`: the round polynomial's coefficients, constant first. The continuations are named rather than
/// written as lambdas so that the unfolding lemmas below can name the same terms.
let plain_message (claim constant: e) (tail: Seq.seq e) : Seq.seq e =
  Seq.cons constant (Seq.cons (eadd claim (sum_e tail)) tail)

let eq_message (claim r: e) (tail: Seq.seq e) : Seq.seq e = Seq.cons (eadd claim (emul r (sum_e tail))) tail

let ret_after (#a: Type) (x: a) (_: unit) : prog a = Ret x

let plain_after_tail (count: nat { count >= 2 }) (claim constant: e) (tail: Seq.seq e) : prog (Seq.seq e) =
  bind (grind_pow (grinding_bits (count - 1))) (ret_after (plain_message claim constant tail))

let plain_after_constant (count: nat { count >= 2 }) (claim: e) (constant: e) : prog (Seq.seq e) =
  bind (read_scalars (count - 2)) (plain_after_tail count claim constant)

let eq_after_tail (count: nat { count >= 2 }) (claim r: e) (tail: Seq.seq e) : prog (Seq.seq e) =
  bind (grind_pow (grinding_bits count)) (ret_after (eq_message claim r tail))

let round_poly (count: nat { count >= 2 }) (claim: e) (eq_factor: option e) : prog (Seq.seq e) =
  match eq_factor with
  | None -> bind read_scalar (plain_after_constant count claim)
  | Some r -> bind (read_scalars (count - 1)) (eq_after_tail count claim r)

let prepend_challenge (challenge: e) (pf: Seq.seq e & e) : prog (Seq.seq e & e) =
  Ret (Seq.cons challenge (fst pf), snd pf)

/// `sumcheck`: one round per entry of `equalities`; the challenges in order, and the final claim. The continuations
/// are named, as in `round_poly`.
let rec sumcheck (claim: e) (count: nat { count >= 2 }) (equalities: Seq.seq (option e))
  : Tot (prog (Seq.seq e & e)) (decreases %[Seq.length equalities; 2])
  = if Seq.length equalities = 0 then Ret (Seq.empty, claim)
    else bind (round_poly count claim (Seq.head equalities)) (after_message count equalities)

and after_message (count: nat { count >= 2 }) (equalities: Seq.seq (option e) { Seq.length equalities > 0 })
                  (message: Seq.seq e)
  : Tot (prog (Seq.seq e & e)) (decreases %[Seq.length equalities; 1])
  = bind sample_challenge (after_challenge count equalities message)

and after_challenge (count: nat { count >= 2 }) (equalities: Seq.seq (option e) { Seq.length equalities > 0 })
                    (message: Seq.seq e) (challenge: e)
  : Tot (prog (Seq.seq e & e)) (decreases %[Seq.length equalities; 0])
  = bind (sumcheck (poly_eval message challenge) count (Seq.tail equalities)) (prepend_challenge challenge)

/// {2 Unfolding, for an implementation that loops}

/// `sum_from` over a sequence extended at the end.
let rec sum_from_snoc (acc: e) (xs: Seq.seq e) (x: e)
  : Lemma (ensures sum_from acc (Seq.snoc xs x) == eadd (sum_from acc xs) x) (decreases Seq.length xs)
  = if Seq.length xs = 0 then assert (Seq.equal (Seq.tail (Seq.snoc xs x)) Seq.empty)
    else begin
      assert (Seq.equal (Seq.tail (Seq.snoc xs x)) (Seq.snoc (Seq.tail xs) x));
      assert (Seq.head (Seq.snoc xs x) == Seq.head xs);
      sum_from_snoc (eadd acc (Seq.head xs)) (Seq.tail xs) x;
      assert (sum_from acc (Seq.snoc xs x) == sum_from (eadd acc (Seq.head xs)) (Seq.snoc (Seq.tail xs) x));
      assert (sum_from acc xs == sum_from (eadd acc (Seq.head xs)) (Seq.tail xs))
    end

/// Horner's rule from the top: the value of the coefficients from `i` on.
let poly_eval_suffix (cs: Seq.seq e) (x: e) (i: nat { i < Seq.length cs })
  : Lemma (poly_eval (Seq.slice cs i (Seq.length cs)) x ==
           eadd (emul (poly_eval (Seq.slice cs (i + 1) (Seq.length cs)) x) x) (Seq.index cs i))
  = let sl = Seq.slice cs i (Seq.length cs) in
    assert (Seq.equal (Seq.tail sl) (Seq.slice cs (i + 1) (Seq.length cs)));
    assert (Seq.head sl == Seq.index cs i);
    assert (poly_eval sl x == eadd (emul (poly_eval (Seq.tail sl) x) x) (Seq.head sl))

/// A round's polynomial in terms of the scalars it reads: the plain mode moves the first one to the front and puts the
/// derived coefficient second; the equality mode puts the derived one first.
let message_of (claim: e) (eq_factor: option e) (xs: Seq.seq e) : Seq.seq e =
  match eq_factor with
  | None -> if Seq.length xs = 0 then Seq.empty else plain_message claim (Seq.head xs) (Seq.tail xs)
  | Some r -> eq_message claim r xs

#push-options "--z3rlimit 40"
let round_poly_unfold (count: nat { count >= 2 }) (claim: e) (eq_factor: option e) (s: pstate)
  : Lemma (run (round_poly count claim eq_factor) s ==
           (match run (read_scalars (count - 1)) s with
            | None -> None
            | Some (xs, s1) ->
              match run (grind_pow (grinding_bits (if Some? eq_factor then count else count - 1))) s1 with
              | None -> None
              | Some (_, s2) -> Some (message_of claim eq_factor xs, s2)))
  = match eq_factor with
    | None ->
      run_bind read_scalar (plain_after_constant count claim) s;
      run_bind read_scalar (fun x -> bind (read_scalars (count - 2)) (fun xs -> Ret (Seq.cons x xs))) s;
      (match run read_scalar s with
       | None -> ()
       | Some (c, s1) ->
         run_bind (read_scalars (count - 2)) (plain_after_tail count claim c) s1;
         run_bind (read_scalars (count - 2)) (fun xs -> Ret (Seq.cons c xs)) s1;
         match run (read_scalars (count - 2)) s1 with
         | None -> ()
         | Some (tail, s2) ->
           run_bind (grind_pow (grinding_bits (count - 1))) (ret_after (plain_message claim c tail)) s2;
           assert (Seq.head (Seq.cons c tail) == c);
           assert (Seq.equal (Seq.tail (Seq.cons c tail)) tail))
    | Some r ->
      run_bind (read_scalars (count - 1)) (eq_after_tail count claim r) s;
      match run (read_scalars (count - 1)) s with
      | None -> ()
      | Some (tail, s1) -> run_bind (grind_pow (grinding_bits count)) (ret_after (eq_message claim r tail)) s1
#pop-options

/// One round: its polynomial, its challenge, and the next claim.
let one_round (count: nat { count >= 2 }) (eq_factor: option e) (claim: e) (s: pstate) : option (e & e & pstate) =
  match run (round_poly count claim eq_factor) s with
  | None -> None
  | Some (msg, s1) ->
    let (c, sp) = squeeze s1.sponge in
    Some (c, poly_eval msg c, { s1 with sponge = sp })

/// The first `j` rounds: the challenges so far, the claim, and the state.
let rec rounds (claim: e) (count: nat { count >= 2 }) (eqs: Seq.seq (option e)) (s: pstate)
               (j: nat { j <= Seq.length eqs })
  : Tot (option (Seq.seq e & e & pstate)) (decreases j)
  = if j = 0 then Some (Seq.empty, claim, s)
    else match rounds claim count eqs s (j - 1) with
         | None -> None
         | Some (pt, c, s1) ->
           match one_round count (Seq.index eqs (j - 1)) c s1 with
           | None -> None
           | Some (ch, c', s2) -> Some (Seq.snoc pt ch, c', s2)

let sumcheck_unfold (claim: e) (count: nat { count >= 2 }) (eqs: Seq.seq (option e) { Seq.length eqs > 0 })
                    (s: pstate)
  : Lemma (run (sumcheck claim count eqs) s ==
           (match one_round count (Seq.head eqs) claim s with
            | None -> None
            | Some (c, claim', s1) ->
              match run (sumcheck claim' count (Seq.tail eqs)) s1 with
              | None -> None
              | Some ((pt, f), s2) -> Some ((Seq.cons c pt, f), s2)))
  = assert (sumcheck claim count eqs == bind (round_poly count claim (Seq.head eqs)) (after_message count eqs))
      by (FStar.Tactics.V2.norm [delta_only [`%sumcheck]; zeta; iota; primops]; FStar.Tactics.V2.smt ());
    run_bind (round_poly count claim (Seq.head eqs)) (after_message count eqs) s;
    match run (round_poly count claim (Seq.head eqs)) s with
    | None -> ()
    | Some (msg, s1) ->
      run_bind sample_challenge (after_challenge count eqs msg) s1;
      let (c, sp) = squeeze s1.sponge in
      assert (after_message count eqs msg == bind sample_challenge (after_challenge count eqs msg))
        by (FStar.Tactics.V2.norm [delta_only [`%after_message]; zeta; iota; primops]; FStar.Tactics.V2.smt ());
      assert (after_challenge count eqs msg c ==
              bind (sumcheck (poly_eval msg c) count (Seq.tail eqs)) (prepend_challenge c))
        by (FStar.Tactics.V2.norm [delta_only [`%after_challenge]; zeta; iota; primops]; FStar.Tactics.V2.smt ());
      run_bind (sumcheck (poly_eval msg c) count (Seq.tail eqs)) (prepend_challenge c) { s1 with sponge = sp }

let append_cons_snoc (pt: Seq.seq e) (ch: e) (pt2: Seq.seq e)
  : Lemma (Seq.append pt (Seq.cons ch pt2) == Seq.append (Seq.snoc pt ch) pt2)
  = assert (Seq.equal (Seq.append pt (Seq.cons ch pt2)) (Seq.append (Seq.snoc pt ch) pt2))

/// Running all rounds is running the first `j`, then the rest.
let rec sumcheck_split (claim: e) (count: nat { count >= 2 }) (eqs: Seq.seq (option e)) (s: pstate)
                       (j: nat { j <= Seq.length eqs })
  : Lemma (ensures run (sumcheck claim count eqs) s ==
                   (match rounds claim count eqs s j with
                    | None -> None
                    | Some (pt, c, s1) ->
                      match run (sumcheck c count (Seq.slice eqs j (Seq.length eqs))) s1 with
                      | None -> None
                      | Some ((pt2, f), s2) -> Some ((Seq.append pt pt2, f), s2)))
          (decreases j)
  = if j = 0 then begin
      assert (Seq.equal (Seq.slice eqs 0 (Seq.length eqs)) eqs);
      match run (sumcheck claim count eqs) s with
      | None -> ()
      | Some ((pt2, _), _) -> assert (Seq.equal (Seq.append Seq.empty pt2) pt2)
    end else begin
      sumcheck_split claim count eqs s (j - 1);
      match rounds claim count eqs s (j - 1) with
      | None -> ()
      | Some (pt, c, s1) ->
        let rest = Seq.slice eqs (j - 1) (Seq.length eqs) in
        sumcheck_unfold c count rest s1;
        assert (Seq.head rest == Seq.index eqs (j - 1));
        assert (Seq.equal (Seq.tail rest) (Seq.slice eqs j (Seq.length eqs)));
        match one_round count (Seq.index eqs (j - 1)) c s1 with
        | None -> ()
        | Some (ch, c', s2) ->
          match run (sumcheck c' count (Seq.slice eqs j (Seq.length eqs))) s2 with
          | None -> ()
          | Some ((pt2, _), _) -> append_cons_snoc pt ch pt2
    end

/// After the last round nothing is left to run.
let sumcheck_done (claim: e) (count: nat { count >= 2 }) (eqs: Seq.seq (option e)) (s: pstate)
  : Lemma (run (sumcheck claim count eqs) s ==
           (match rounds claim count eqs s (Seq.length eqs) with
            | None -> None
            | Some (pt, c, s1) -> Some ((pt, c), s1)))
  = sumcheck_split claim count eqs s (Seq.length eqs);
    match rounds claim count eqs s (Seq.length eqs) with
    | None -> ()
    | Some (pt, c, s1) ->
      assert (Seq.equal (Seq.slice eqs (Seq.length eqs) (Seq.length eqs)) Seq.empty);
      assert (Seq.equal (Seq.append pt Seq.empty) pt)
