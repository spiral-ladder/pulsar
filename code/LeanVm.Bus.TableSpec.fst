module LeanVm.Bus.TableSpec

/// `table_sumcheck`, unfolded for `LeanVm.Bus.Table`: the run after the sumcheck, one table's terms at a time, each
/// table's weight as a fold over the point's coordinates, the constraints' and forms' sums in closed form, and the
/// collected rows as a function of the code's arrays.

open LeanVm.Field
open LeanVm.Spec.Program
open LeanVm.Spec.Sumcheck
open LeanVm.Spec.Bus
open LeanVm.Bus.Laws
open LeanVm.Bus.Forms

module Seq = FStar.Seq
module ML = LeanVm.Spec.Multilinear
module LD = LeanVm.Spec.LayoutData
module LT = FStar.List.Tot

#set-options "--using_facts_from '* -LeanVm.Spec.Layout -LeanVm.Spec.LayoutData.term_a -LeanVm.Spec.LayoutData.term_b -LeanVm.Spec.LayoutData.term_c'"

/// {2 The run}

let table_sumcheck_unfold (tbls: Seq.seq table) (hs: Seq.seq nat) (bf: Seq.seq (Seq.seq form))
                          (cp fp ep: Seq.seq e) (target: e) (s: pstate)
  : Lemma (run (table_sumcheck tbls hs bf cp fp ep target) s ==
           (match run (sumcheck target 4 (Seq.create (max_from 0 hs) None)) s with
            | None -> None
            | Some (cc, s1) ->
              let point = reverse_s (fst cc) in
              let rows = table_rows tbls hs bf (table_weights hs ep point) 0 in
              match run (table_terms cp fp point rows 0 zero) s1 with
              | None -> None
              | Some (fe, s2) -> if fst fe = snd cc then Some (snd fe, s2) else None))
  = run_bind (sumcheck target 4 (Seq.create (max_from 0 hs) None))
      (table_after_sumcheck tbls hs bf cp fp ep) s;
    match run (sumcheck target 4 (Seq.create (max_from 0 hs) None)) s with
    | None -> ()
    | Some (cc, s1) ->
      let point = reverse_s (fst cc) in
      let rows = table_rows tbls hs bf (table_weights hs ep point) 0 in
      run_bind (table_terms cp fp point rows 0 zero) (table_after_terms (snd cc)) s1;
      match run (table_terms cp fp point rows 0 zero) s1 with
      | None -> ()
      | Some (fe, s2) -> run_bind (require (fst fe = snd cc)) (ret_after (snd fe)) s2

/// Collected rows put in front of a run's.
let prepend_rows (pre: list (Seq.seq e & Seq.seq e)) (r: option ((e & list (Seq.seq e & Seq.seq e)) & pstate))
  : option ((e & list (Seq.seq e & Seq.seq e)) & pstate) =
  match r with None -> None | Some ((f, rs), s) -> Some ((f, pre @ rs), s)

/// One table's terms.
let table_terms_step (cp fp point: Seq.seq e) (tbl: table) (h: nat) (forms: Seq.seq form) (w: e)
                     (rest: list (table & nat & Seq.seq form & e)) (cursor: nat) (final: e)
                     (pre: list (Seq.seq e & Seq.seq e)) (s: pstate)
  : Lemma (prepend_rows pre (run (table_terms cp fp point ((tbl, h, forms, w) :: rest) cursor final) s) ==
           (match run (read_scalars tbl.width) s with
            | None -> None
            | Some (ev, s1) ->
              prepend_rows (pre @ [(take_s point h, ev)])
                (run (table_terms cp fp point rest (cursor + n_constraints tbl)
                        (table_final cp fp tbl forms w cursor final ev)) s1)))
  = let rows = (tbl, h, forms, w) :: rest in
    assert (table_terms cp fp point rows cursor final ==
            bind (read_scalars tbl.width) (table_after_read cp fp point tbl h forms w rest cursor final))
      by (FStar.Tactics.V2.norm [delta_only [`%table_terms]; zeta; iota; primops]; FStar.Tactics.V2.smt ());
    run_bind (read_scalars tbl.width) (table_after_read cp fp point tbl h forms w rest cursor final) s;
    match run (read_scalars tbl.width) s with
    | None -> ()
    | Some (ev, s1) ->
      let fin = table_final cp fp tbl forms w cursor final ev in
      assert (table_after_read cp fp point tbl h forms w rest cursor final ev ==
              bind (table_terms cp fp point rest (cursor + n_constraints tbl) fin) (table_prepend point h ev))
        by (FStar.Tactics.V2.norm [delta_only [`%table_after_read]; zeta; iota; primops]; FStar.Tactics.V2.smt ());
      run_bind (table_terms cp fp point rest (cursor + n_constraints tbl) fin) (table_prepend point h ev) s1;
      match run (table_terms cp fp point rest (cursor + n_constraints tbl) fin) s1 with
      | None -> ()
      | Some ((f, rs), s2) -> LT.append_assoc pre [(take_s point h, ev)] rs

let table_terms_nil (cp fp point: Seq.seq e) (cursor: nat) (final: e) (pre: list (Seq.seq e & Seq.seq e)) (s: pstate)
  : Lemma (prepend_rows pre (run (table_terms cp fp point [] cursor final) s) == Some ((final, pre), s))
  = LT.append_l_nil pre

/// The rows from table `t` on, with the generated tables.
let rows_from (hs: Seq.seq nat) (bf: Seq.seq (Seq.seq form)) (ws: Seq.seq e) (t: nat)
  : list (table & nat & Seq.seq form & e) = table_rows tables hs bf ws t

let rows_from_cons (hs: Seq.seq nat) (bf: Seq.seq (Seq.seq form)) (ws: Seq.seq e) (t: nat)
  : Lemma (requires t < 6 /\ Seq.length hs == 6 /\ Seq.length bf == 6 /\ Seq.length ws == 6)
          (ensures rows_from hs bf ws t ==
                   (table_at t, Seq.index hs t, Seq.index bf t, Seq.index ws t) :: rows_from hs bf ws (t + 1))
  = ()

let rows_from_end (hs: Seq.seq nat) (bf: Seq.seq (Seq.seq form)) (ws: Seq.seq e)
  : Lemma (rows_from hs bf ws 6 == []) = ()

/// {2 Tables}

let width_table (t: nat) : Lemma ((table_at t).width == LD.width_of t) = ()

let jump_length (cols: Seq.seq e) : Lemma (Seq.length (jump_constraints cols) == 2) = ()

let n_constraints_at (t: nat) : Lemma (n_constraints (table_at t) == (if t = 4 then 2 else 0)) =
  if t = 4 then jump_length (Seq.create (table_at t).width zero)

/// The constraints' sum of table `t` at its evaluations, constraint powers `cp` of two.
let summand (cp: Seq.seq e) (t: nat) (ev: Seq.seq e) : e =
  if t = 4 then
    let condition = col_of ev 5 in
    let inverse = col_of ev 12 in
    let flag = col_of ev 13 in
    eadd (eadd zero (emul (get_d cp 0 zero) (eadd flag (emul condition inverse))))
         (emul (get_d cp 1 zero) (emul condition (eadd flag one)))
  else zero

/// The cursor before table `t`.
let cursor_at (t: nat) : nat = if t <= 4 then 0 else 2

#push-options "--fuel 3 --ifuel 1 --z3rlimit 40"
let summand_eq (cp: Seq.seq e { Seq.length cp == 2 }) (t: nat) (ev: Seq.seq e)
  : Lemma (ML.dot (take_s (drop_s cp (cursor_at t)) (n_constraints (table_at t))) ((table_at t).constraints ev) ==
           summand cp t ev)
  = n_constraints_at t;
    if t = 4 then begin
      assert (Seq.equal (drop_s cp 0) cp);
      let jc = jump_constraints ev in
      assert (Seq.index jc 0 == eadd (col_of ev 13) (emul (col_of ev 5) (col_of ev 12)));
      assert (Seq.index jc 1 == emul (col_of ev 5) (eadd (col_of ev 13) one));
      assert (ML.dot cp jc == ML.dot_n cp jc 2)
    end else
      assert (Seq.length (take_s (drop_s cp (cursor_at t)) 0) == 0)

let cursor_step (t: nat) : Lemma (requires t < 6) (ensures cursor_at t + n_constraints (table_at t) == cursor_at (t + 1)) =
  n_constraints_at t

/// The forms' sum of a table: `dot fp` of its three forms' values.
let forms_dot (fp: Seq.seq e { Seq.length fp == 3 }) (v0 v1 v2: e) : e =
  eadd (eadd (eadd zero (emul (Seq.index fp 0) v0)) (emul (Seq.index fp 1) v1)) (emul (Seq.index fp 2) v2)

let forms_dot_eq (fp: Seq.seq e { Seq.length fp == 3 }) (forms: Seq.seq form { Seq.length forms == 3 }) (ev: Seq.seq e)
  : Lemma (ML.dot fp (Seq.init (Seq.length forms) (form_value_at forms ev)) ==
           forms_dot fp (form_evaluate (Seq.index forms 0) (col_of ev)) (form_evaluate (Seq.index forms 1) (col_of ev))
             (form_evaluate (Seq.index forms 2) (col_of ev)))
  = let x = Seq.init (Seq.length forms) (form_value_at forms ev) in
    assert (Seq.index x 0 == form_evaluate (Seq.index forms 0) (col_of ev));
    assert (Seq.index x 1 == form_evaluate (Seq.index forms 1) (col_of ev));
    assert (Seq.index x 2 == form_evaluate (Seq.index forms 2) (col_of ev));
    assert (ML.dot_n fp x 1 == eadd zero (emul (Seq.index fp 0) (Seq.index x 0)));
    assert (ML.dot_n fp x 2 == eadd (ML.dot_n fp x 1) (emul (Seq.index fp 1) (Seq.index x 1)));
    assert (ML.dot_n fp x 3 == eadd (ML.dot_n fp x 2) (emul (Seq.index fp 2) (Seq.index x 2)));
    assert (Seq.length x == 3);
    assert (ML.dot fp x == ML.dot_n fp x 3)
#pop-options

/// {2 Weights}

let tw_factor (h: nat) (ep pt: Seq.seq e) (c: nat { c < Seq.length pt }) : e =
  if c < h then eadd (eadd one (get_d ep c zero)) (Seq.index pt c) else Seq.index pt c

/// One table's weight, coordinate `c` on.
let rec tw_from (h: nat) (ep pt: Seq.seq e) (c: nat) (w: e) : Tot e (decreases (Seq.length pt - c)) =
  if c >= Seq.length pt then w else tw_from h ep pt (c + 1) (emul w (tw_factor h ep pt c))

let rec table_weights_index (hs: Seq.seq nat) (ep pt: Seq.seq e) (c: nat) (ws: Seq.seq e) (i: nat)
  : Lemma (requires i < Seq.length ws /\ Seq.length ws == Seq.length hs)
          (ensures Seq.length (table_weights_from hs ep pt c ws) == Seq.length hs /\
                   Seq.index (table_weights_from hs ep pt c ws) i == tw_from (Seq.index hs i) ep pt c (Seq.index ws i))
          (decreases (Seq.length pt - c))
  = if c >= Seq.length pt then ()
    else begin
      let challenge = Seq.index pt c in
      let equality = eadd (eadd one (get_d ep c zero)) challenge in
      let ws' = table_weights_step hs ws c equality challenge in
      assert (Seq.index ws' i == emul (Seq.index ws i) (tw_factor (Seq.index hs i) ep pt c));
      table_weights_index hs ep pt (c + 1) ws' i
    end

let table_weight_at (hs: Seq.seq nat) (ep pt: Seq.seq e) (t: nat)
  : Lemma (requires t < Seq.length hs)
          (ensures Seq.length (table_weights hs ep pt) == Seq.length hs /\
                   Seq.index (table_weights hs ep pt) t == tw_from (Seq.index hs t) ep pt 0 one)
  = table_weights_index hs ep pt 0 (Seq.create (Seq.length hs) one) t

/// {2 The rows the code collects}

/// The first `t` tables' rows: each its point's first `height` coordinates and its evaluations, at `padding_base t`.
let rec out_upto (pt: Seq.seq e) (hs: Seq.seq nat) (vev: Seq.seq e) (t: nat)
  : Tot (list (Seq.seq e & Seq.seq e)) (decreases t) =
  if t = 0 then []
  else
    let b = LD.padding_base (t - 1) in
    let w = LD.width_of (t - 1) in
    out_upto pt hs vev (t - 1) @
      [(take_s pt (get_d hs (t - 1) 0), (if b + w <= Seq.length vev then Seq.slice vev b (b + w) else Seq.empty))]

let rec out_upto_frame (pt: Seq.seq e) (hs: Seq.seq nat) (v v': Seq.seq e) (t: nat)
  : Lemma (requires t <= 6 /\ Seq.length v == 153 /\ Seq.length v' == 153 /\
                    (forall (k: nat). k < 153 /\ k < LD.padding_base t ==> Seq.index v k == Seq.index v' k))
          (ensures out_upto pt hs v t == out_upto pt hs v' t)
          (decreases t)
  = if t = 0 then ()
    else begin
      LD.padding_fits (t - 1);
      out_upto_frame pt hs v v' (t - 1);
      let b = LD.padding_base (t - 1) in
      assert (Seq.equal (Seq.slice v b (b + LD.width_of (t - 1))) (Seq.slice v' b (b + LD.width_of (t - 1))))
    end
