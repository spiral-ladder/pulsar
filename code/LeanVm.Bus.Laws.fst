module LeanVm.Bus.Laws

/// The algebra the bus code needs: `eadd` laws, the evaluation of a form as a linear function of its terms, powers
/// of the generator, and closed forms of the small sums the bus writes out.

open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.Bus

module Seq = FStar.Seq
module U64 = FStar.UInt64
module UI = FStar.UInt
module FL = LeanVm.Spec.FieldLaws
module ML = LeanVm.Spec.Multilinear

/// {2 Addition}

let eadd_def (a b: e) : Lemma (eadd a b == { c0 = U64.logxor a.c0 b.c0; c1 = U64.logxor a.c1 b.c1 }) =
  eadd_spec a b

let eadd_comm (a b: e) : Lemma (eadd a b == eadd b a) =
  eadd_def a b; eadd_def b a;
  UI.logxor_commutative #64 (U64.v a.c0) (U64.v b.c0);
  UI.logxor_commutative #64 (U64.v a.c1) (U64.v b.c1);
  U64.v_inj (U64.logxor a.c0 b.c0) (U64.logxor b.c0 a.c0);
  U64.v_inj (U64.logxor a.c1 b.c1) (U64.logxor b.c1 a.c1)

let eadd_assoc (a b c: e) : Lemma (eadd (eadd a b) c == eadd a (eadd b c)) =
  eadd_def a b; eadd_def b c; eadd_def (eadd a b) c; eadd_def a (eadd b c);
  UI.logxor_associative #64 (U64.v a.c0) (U64.v b.c0) (U64.v c.c0);
  UI.logxor_associative #64 (U64.v a.c1) (U64.v b.c1) (U64.v c.c1);
  U64.v_inj (U64.logxor (U64.logxor a.c0 b.c0) c.c0) (U64.logxor a.c0 (U64.logxor b.c0 c.c0));
  U64.v_inj (U64.logxor (U64.logxor a.c1 b.c1) c.c1) (U64.logxor a.c1 (U64.logxor b.c1 c.c1))

let eadd_zero (a: e) : Lemma (eadd a zero == a /\ eadd zero a == a) =
  eadd_def a zero; eadd_def zero a;
  UI.logxor_lemma_1 #64 (U64.v a.c0);
  UI.logxor_lemma_1 #64 (U64.v a.c1);
  UI.logxor_commutative #64 (U64.v a.c0) 0;
  UI.logxor_commutative #64 (U64.v a.c1) 0;
  U64.v_inj (U64.logxor a.c0 0uL) a.c0;
  U64.v_inj (U64.logxor a.c1 0uL) a.c1;
  U64.v_inj (U64.logxor 0uL a.c0) a.c0;
  U64.v_inj (U64.logxor 0uL a.c1) a.c1

/// `(a + b) + c = (a + c) + b`.
let eadd_swap (a b c: e) : Lemma (eadd (eadd a b) c == eadd (eadd a c) b) =
  eadd_assoc a b c; eadd_comm b c; eadd_assoc a c b

/// {2 Sums}

/// A sum as a right fold.
let rec rs (s: Seq.seq e) : Tot e (decreases Seq.length s) =
  if Seq.length s = 0 then zero else eadd (Seq.head s) (rs (Seq.tail s))

let rec sum_from_rs (acc: e) (s: Seq.seq e)
  : Lemma (ensures sum_from acc s == eadd acc (rs s)) (decreases Seq.length s)
  = if Seq.length s = 0 then eadd_zero acc
    else begin
      sum_from_rs (eadd acc (Seq.head s)) (Seq.tail s);
      eadd_assoc acc (Seq.head s) (rs (Seq.tail s))
    end

let sum_e_rs (s: Seq.seq e) : Lemma (sum_e s == rs s) = sum_from_rs zero s; eadd_zero (rs s)

/// {2 Forms}

/// A term's value at `col`.
let tv (col: nat -> e) (t: list nat & e) : e = mono_fold col (snd t) (fst t)

/// The value of a list of terms, as a right fold.
let rec rsum (col: nat -> e) (ts: Seq.seq (list nat & e)) : Tot e (decreases Seq.length ts) =
  if Seq.length ts = 0 then zero else eadd (tv col (Seq.head ts)) (rsum col (Seq.tail ts))

let term_values (col: nat -> e) (ts: Seq.seq (list nat & e)) (i: nat { i < Seq.length ts }) : e =
  tv col (Seq.index ts i)

let rec rs_terms (col: nat -> e) (ts: Seq.seq (list nat & e))
  : Lemma (ensures rs (Seq.init (Seq.length ts) (term_values col ts)) == rsum col ts) (decreases Seq.length ts)
  = if Seq.length ts = 0 then ()
    else begin
      let s = Seq.init (Seq.length ts) (term_values col ts) in
      assert (Seq.head s == tv col (Seq.head ts));
      assert (Seq.equal (Seq.tail s) (Seq.init (Seq.length (Seq.tail ts)) (term_values col (Seq.tail ts))));
      rs_terms col (Seq.tail ts)
    end

/// `form_evaluate` is the right fold of its terms' values.
let form_eval_rsum (f: form) (col: nat -> e) : Lemma (form_evaluate f col == rsum col f.terms) =
  let n = Seq.length f.terms in
  assert (Seq.equal (Seq.init n (term_value_at f col)) (Seq.init n (term_values col f.terms)));
  sum_e_rs (Seq.init n (term_values col f.terms));
  rs_terms col f.terms

let rec mf_add (col: nat -> e) (a b: e) (m: list nat)
  : Lemma (ensures mono_fold col (eadd a b) m == eadd (mono_fold col a m) (mono_fold col b m)) (decreases m)
  = match m with
    | [] -> ()
    | i :: rest -> FL.emul_add_left a b (col i); mf_add col (emul a (col i)) (emul b (col i)) rest

let rec mf_scale (col: nat -> e) (w c: e) (m: list nat)
  : Lemma (ensures mono_fold col (emul w c) m == emul w (mono_fold col c m)) (decreases m)
  = match m with
    | [] -> ()
    | i :: rest -> FL.emul_assoc w c (col i); mf_scale col w (emul c (col i)) rest

let rsum_one (col: nat -> e) (x: list nat & e) : Lemma (rsum col (Seq.create 1 x) == tv col x) =
  assert (Seq.equal (Seq.tail (Seq.create 1 x)) Seq.empty);
  eadd_zero (tv col x)

let rsum_cons (col: nat -> e) (x: list nat & e) (s: Seq.seq (list nat & e))
  : Lemma (rsum col (Seq.cons x s) == eadd (tv col x) (rsum col s))
  = assert (Seq.head (Seq.cons x s) == x);
    assert (Seq.equal (Seq.tail (Seq.cons x s)) s)

let rec rsum_snoc (col: nat -> e) (s: Seq.seq (list nat & e)) (x: list nat & e)
  : Lemma (ensures rsum col (Seq.snoc s x) == eadd (rsum col s) (tv col x)) (decreases Seq.length s)
  = if Seq.length s = 0 then begin
      assert (Seq.equal (Seq.snoc s x) (Seq.create 1 x));
      rsum_one col x;
      eadd_zero (tv col x)
    end else begin
      assert (Seq.equal (Seq.snoc s x) (Seq.cons (Seq.head s) (Seq.snoc (Seq.tail s) x)));
      rsum_cons col (Seq.head s) (Seq.snoc (Seq.tail s) x);
      rsum_snoc col (Seq.tail s) x;
      eadd_assoc (tv col (Seq.head s)) (rsum col (Seq.tail s)) (tv col x)
    end

/// Adding a term adds its value.
let rec add_term_eval (col: nat -> e) (ts: Seq.seq (list nat & e)) (m: list nat) (c: e)
  : Lemma (ensures rsum col (add_term ts m c) == eadd (rsum col ts) (mono_fold col c m)) (decreases Seq.length ts)
  = if Seq.length ts = 0 then begin
      rsum_one col (m, eadd zero c);
      eadd_zero c;
      eadd_zero (mono_fold col c m)
    end else begin
      let (m', c') = Seq.head ts in
      if m' = m then begin
        rsum_cons col (m', eadd c' c) (Seq.tail ts);
        mf_add col c' c m;
        eadd_swap (mono_fold col c' m) (mono_fold col c m) (rsum col (Seq.tail ts))
      end else begin
        rsum_cons col (m', c') (add_term (Seq.tail ts) m c);
        add_term_eval col (Seq.tail ts) m c;
        eadd_assoc (tv col (m', c')) (rsum col (Seq.tail ts)) (mono_fold col c m)
      end
    end

let rec add_scaled_eval (col: nat -> e) (acc other: Seq.seq (list nat & e)) (w: e) (k: nat { k <= Seq.length other })
  : Lemma (ensures rsum col (add_scaled_n acc other w k) ==
                   eadd (rsum col acc) (emul w (rsum col (Seq.slice other 0 k))))
          (decreases k)
  = if k = 0 then begin
      assert (Seq.equal (Seq.slice other 0 0) Seq.empty);
      FL.emul_zero w;
      eadd_zero (rsum col acc)
    end else begin
      add_scaled_eval col acc other w (k - 1);
      let (m, c) = Seq.index other (k - 1) in
      add_term_eval col (add_scaled_n acc other w (k - 1)) m (emul w c);
      mf_scale col w c m;
      assert (Seq.equal (Seq.slice other 0 k) (Seq.snoc (Seq.slice other 0 (k - 1)) (Seq.index other (k - 1))));
      rsum_snoc col (Seq.slice other 0 (k - 1)) (Seq.index other (k - 1));
      FL.emul_add_right w (rsum col (Seq.slice other 0 (k - 1))) (tv col (m, c));
      eadd_assoc (rsum col acc) (emul w (rsum col (Seq.slice other 0 (k - 1)))) (emul w (tv col (m, c)))
    end

/// `addScaled` adds `weight` times the other form's value.
let form_add_scaled_eval (f other: form) (w: e) (col: nat -> e)
  : Lemma (form_evaluate (form_add_scaled f other w) col ==
           eadd (form_evaluate f col) (emul w (form_evaluate other col)))
  = form_eval_rsum (form_add_scaled f other w) col;
    form_eval_rsum f col;
    form_eval_rsum other col;
    add_scaled_eval col f.terms other.terms w (Seq.length other.terms);
    assert (Seq.equal (Seq.slice other.terms 0 (Seq.length other.terms)) other.terms)

let form_const_eval (v: e) (col: nat -> e) : Lemma (form_evaluate (form_const v) col == v) =
  form_eval_rsum (form_const v) col; rsum_one col ([], v)

let form_zero_eval (col: nat -> e) : Lemma (form_evaluate form_zero col == zero) =
  form_eval_rsum form_zero col

/// A block's form, evaluated: the constant, then each coordinate's value at its slot weight.
let rec block_eval_n (coordinates: Seq.seq form) (sw: Seq.seq e) (sb: e) (col: nat -> e)
                     (k: nat { k <= Seq.length coordinates })
  : Tot e (decreases k) =
  if k = 0 then sb
  else eadd (block_eval_n coordinates sw sb col (k - 1))
            (emul (get_d sw (k - 1) zero) (form_evaluate (Seq.index coordinates (k - 1)) col))

let rec block_form_eval (coordinates: Seq.seq form) (sw: Seq.seq e) (sb: e) (col: nat -> e)
                        (k: nat { k <= Seq.length coordinates })
  : Lemma (ensures form_evaluate (block_form_n coordinates sw sb k) col == block_eval_n coordinates sw sb col k)
          (decreases k)
  = if k = 0 then form_const_eval sb col
    else begin
      block_form_eval coordinates sw sb col (k - 1);
      form_add_scaled_eval (block_form_n coordinates sw sb (k - 1)) (Seq.index coordinates (k - 1))
        (get_d sw (k - 1) zero) col
    end

/// {2 The generated forms}

/// A term's value in closed form: `c`, `c x_a` or `c x_a x_b`.
let term_val (col: nat -> e) (a b: nat) (c: e) : e =
  if a >= 255 then c else if b >= 255 then emul c (col a) else emul (emul c (col a)) (col b)

let mono_of_eval (col: nat -> e) (a b: nat) (c: e) : Lemma (mono_fold col c (mono_of a b) == term_val col a b c) =
  assert (mono_fold col (emul (emul c (col a)) (col b)) [] == emul (emul c (col a)) (col b));
  assert (mono_fold col (emul c (col a)) [b] == emul (emul c (col a)) (col b));
  assert (mono_fold col c [a; b] == emul (emul c (col a)) (col b));
  assert (mono_fold col (emul c (col a)) [] == emul c (col a));
  assert (mono_fold col c [a] == emul c (col a))

/// The value of the first `j` terms from `base`, left to right.
let rec coord_eval (col: nat -> e) (base: nat) (j: nat) : Tot e (decreases j) =
  if j = 0 then zero
  else eadd (coord_eval col base (j - 1))
            (term_val col (LeanVm.Spec.LayoutData.lu32 LeanVm.Spec.LayoutData.term_a (base + j - 1))
                          (LeanVm.Spec.LayoutData.lu32 LeanVm.Spec.LayoutData.term_b (base + j - 1))
                          (LeanVm.Spec.LayoutData.le LeanVm.Spec.LayoutData.term_c (base + j - 1)))

let rec coord_eval_rsum (col: nat -> e) (base: nat) (j: nat)
  : Lemma (ensures rsum col (Seq.init j (term_from base)) == coord_eval col base j) (decreases j)
  = if j = 0 then ()
    else begin
      assert (Seq.equal (Seq.init j (term_from base)) (Seq.snoc (Seq.init (j - 1) (term_from base)) (term_from base (j - 1))));
      rsum_snoc col (Seq.init (j - 1) (term_from base)) (term_from base (j - 1));
      coord_eval_rsum col base (j - 1);
      let k = base + j - 1 in
      mono_of_eval col (LeanVm.Spec.LayoutData.lu32 LeanVm.Spec.LayoutData.term_a k)
        (LeanVm.Spec.LayoutData.lu32 LeanVm.Spec.LayoutData.term_b k) (LeanVm.Spec.LayoutData.le LeanVm.Spec.LayoutData.term_c k)
    end

/// Form `f` of the table set, evaluated.
let form_of_eval (f: nat) (col: nat -> e)
  : Lemma (form_evaluate (form_of f) col ==
           coord_eval col (LeanVm.Spec.LayoutData.fstart f) (LeanVm.Spec.LayoutData.n_terms_of f))
  = form_eval_rsum (form_of f) col;
    coord_eval_rsum col (LeanVm.Spec.LayoutData.fstart f) (LeanVm.Spec.LayoutData.n_terms_of f)

/// {2 Powers of the generator}

let rec gpow_epow (n: nat) : Lemma (ensures gpow n == FL.epow gen n) (decreases n) =
  if n = 0 then () else begin gpow_epow (n - 1); FL.emul_comm (gpow (n - 1)) gen end

let gpow_succ (n: pos) : Lemma (gpow n == emul (gpow (n - 1)) gen) = ()

let double_minus_one (k: nat) : Lemma (pow2 k >= 1 /\ pow2 (k + 1) - 1 == (pow2 k - 1) + (pow2 k - 1) + 1) =
  FStar.Math.Lemmas.pow2_double_mult k

#push-options "--fuel 0 --ifuel 0"
/// One step of the square-and-multiply chain: `g^(2^k - 1)` squared, times `g`, is `g^(2^(k+1) - 1)`.
let gpow_chain_step (k: nat)
  : Lemma (emul (emul (gpow (pow2 k - 1)) (gpow (pow2 k - 1))) gen == gpow (pow2 (k + 1) - 1))
  = double_minus_one k;
    let m : nat = pow2 k - 1 in
    gpow_epow m;
    FL.epow_add gen m m;
    gpow_epow (m + m);
    gpow_succ (m + m + 1)
#pop-options

/// {2 Grinds}

let rec bit_length_pow2_minus_one (k: nat)
  : Lemma (ensures bit_length (pow2 k - 1) == k) (decreases k)
  = if k = 0 then ()
    else begin
      FStar.Math.Lemmas.pow2_double_mult (k - 1);
      assert ((pow2 k - 1) / 2 == pow2 (k - 1) - 1);
      bit_length_pow2_minus_one (k - 1)
    end

/// The bus grind: `mu - 3` bits past depth 3.
let bus_grinding_bits_closed (mu: nat)
  : Lemma (bus_grinding_bits mu == (if mu <= 3 then 0 else mu - 3))
  = if mu = 0 then () else begin FStar.Math.Lemmas.pow2_le_compat mu 1; bit_length_pow2_minus_one mu end
