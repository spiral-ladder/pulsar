//! Writes `spec/LeanVm.Spec.LayoutData.fst`: the static part of leanVM's bus at the pinned revision, read from the
//! verifier crate. Unlike `gen/` on the `low` branch, which interpolates each form, this one copies the forms' terms
//! exactly as the Rust holds them (`Form`'s `BTreeMap`, read through its `Debug` output): monomials in the Rust's
//! order, coefficients as stored. Each copied form is checked against `Form::evaluate` at random points.
//!
//! Output, all lists of literals:
//! - `term_a`, `term_b`, `term_c`: term `k` is `term_c[k] * x[term_a[k]] * x[term_b[k]]`, 255 for no factor;
//!   `form_start`: form `f` is terms `form_start[f] .. form_start[f + 1]`.
//! - per side (push, pull, count), per block in the side's order: its owner, its first coordinate's form and its
//!   coordinate count; coordinate `j` is form `first + j`.
//! - `table_width`, and `padding`: every table's padding row, the tables one after the other.
//! - `form_cap`: for each table and side, one plus the coordinates' terms, summed over the side's blocks the table owns:
//!   a bound on the terms of the table's form for that side; `form_base`: their running sums.

use verifier::E;
use verifier::layout::{BusBlock, Form, N_TABLES, build_layout, tables};
use verifier::Bytecode;

const NONE: usize = 255;

/// The facts about the lists that the code's memory needs, written out by the generator after the lists.
const FACTS: &str = r#"
/// {2 Reading the lists}

module LT = FStar.List.Tot

/// Entry `i` of a list of words, `0` past the end.
let lu32 (l: list U32.t) (i: nat) : nat = if i < LT.length l then U32.v (LT.index l i) else 0

/// Entry `i` of a list of field elements, `zero` past the end.
let le (l: list e) (i: nat) : e = if i < LT.length l then LT.index l i else zero

/// Lean's truncated subtraction.
let sub (a b: nat) : nat = if a >= b then a - b else 0

/// Form `f`'s first term, and its number of terms.
let fstart (f: nat) : nat = lu32 form_start f
let n_terms_of (f: nat) : nat = sub (fstart (f + 1)) (fstart f)

/// A side's blocks: owners, first coordinate forms, coordinate counts.
let owners (side: nat) : list U32.t = if side = 0 then push_owner else if side = 1 then pull_owner else count_owner
let firsts (side: nat) : list U32.t = if side = 0 then push_first else if side = 1 then pull_first else count_first
let counts (side: nat) : list U32.t = if side = 0 then push_count else if side = 1 then pull_count else count_count

let n_blocks (side: nat) : nat = LT.length (owners side)

/// Table `t`'s width, and where its padding row starts in `padding`.
let width_of (t: nat) : nat = lu32 table_width t
let rec padding_base (t: nat) : Tot nat (decreases t) = if t = 0 then 0 else padding_base (t - 1) + width_of (t - 1)

/// Every table is at most 92 columns wide.
let rec widths_fit (t: nat) : Tot bool (decreases t) = if t = 0 then true else width_of (t - 1) <= 92 && widths_fit (t - 1)

/// Every entry is at most `bound`.
let rec all_le (l: list U32.t) (bound: nat) : bool =
  match l with
  | [] -> true
  | x :: rest -> U32.v x <= bound && all_le rest bound

let rec all_le_lu32 (l: list U32.t) (bound: nat) (i: nat)
  : Lemma (requires all_le l bound) (ensures lu32 l i <= bound)
  = match l with
    | [] -> ()
    | _ :: rest -> if i = 0 then () else all_le_lu32 rest bound (i - 1)

/// {2 Static facts}
///
/// Every block's form fits `block_capacity` terms, and each table's form on each side fits its slot of `form_cap`
/// terms at `form_base`: bounds on the code's memory, checked by evaluation.

/// The terms of `count` forms from `first`.
let rec coord_terms (first count: nat) : Tot nat (decreases count) =
  if count = 0 then 0 else coord_terms first (count - 1) + n_terms_of (first + count - 1)

/// A bound on the terms of block `b`'s form: the constant, and every coordinate's terms.
let block_cap (side b: nat) : nat = 1 + coord_terms (lu32 (firsts side) b) (lu32 (counts side) b)

/// A bound on the terms of table `t`'s form on `side` after the side's first `i` blocks.
let rec used (side t i: nat) : Tot nat (decreases i) =
  if i = 0 then 0 else used side t (i - 1) + (if lu32 (owners side) (i - 1) = t then block_cap side (i - 1) else 0)

let block_capacity : nat = 17

let cap_at (k: nat) : nat = lu32 form_cap k
let base_at (k: nat) : nat = lu32 form_base k

/// All the memory forms' terms.
let forms_capacity : nat = 916

let rec blocks_fit (side i: nat) : Tot bool (decreases i) =
  if i = 0 then true else block_cap side (i - 1) <= block_capacity && blocks_fit side (i - 1)

let rec tables_fit (side t: nat) : Tot bool (decreases t) =
  if t = 0 then true else used side (t - 1) (n_blocks side) <= cap_at (3 * (t - 1) + side) && tables_fit side (t - 1)

let rec bases_fit (k: nat) : Tot bool (decreases k) =
  if k = 0 then true else base_at k = base_at (k - 1) + cap_at (k - 1) && bases_fit (k - 1)

/// Each group of facts is evaluated by normalization by evaluation: the plain normalizer takes over ten minutes on
/// these lists. The checks above branch with `if`, not `||`: normalization by evaluation evaluates both operands of
/// `||`. Callers use the per-entry lemmas below, which keep the recursive checks out of their queries.
let facts_capacity ()
  : Lemma (n_blocks 0 == 51 /\ n_blocks 1 == 51 /\ n_blocks 2 == 45 /\
           blocks_fit 0 51 /\ blocks_fit 1 51 /\ blocks_fit 2 45 /\
           tables_fit 0 6 /\ tables_fit 1 6 /\ tables_fit 2 6 /\
           bases_fit 18 /\ base_at 0 == 0 /\ base_at 18 == forms_capacity)
  = assert (n_blocks 0 == 51 /\ n_blocks 1 == 51 /\ n_blocks 2 == 45 /\
            blocks_fit 0 51 /\ blocks_fit 1 51 /\ blocks_fit 2 45 /\
            tables_fit 0 6 /\ tables_fit 1 6 /\ tables_fit 2 6 /\
            bases_fit 18 /\ base_at 0 == 0 /\ base_at 18 == forms_capacity)
      by (FStar.Tactics.V2.norm [nbe; delta; zeta; iota; primops]; FStar.Tactics.V2.trivial ())

let facts_bounds ()
  : Lemma (widths_fit 6 /\ padding_base 6 == LT.length padding /\ LT.length padding == 153 /\
           all_le form_start 769 /\ all_le push_first 593 /\ all_le pull_first 593 /\ all_le count_first 593 /\
           all_le push_count 16 /\ all_le pull_count 16 /\ all_le count_count 16 /\
           all_le push_owner 5 /\ all_le pull_owner 5 /\ all_le count_owner 5 /\ all_le table_width 92 /\
           all_le form_cap 258 /\ all_le form_base 916)
  = assert (widths_fit 6 /\ padding_base 6 == LT.length padding /\ LT.length padding == 153 /\
            all_le form_start 769 /\ all_le push_first 593 /\ all_le pull_first 593 /\ all_le count_first 593 /\
            all_le push_count 16 /\ all_le pull_count 16 /\ all_le count_count 16 /\
            all_le push_owner 5 /\ all_le pull_owner 5 /\ all_le count_owner 5 /\ all_le table_width 92 /\
            all_le form_cap 258 /\ all_le form_base 916)
      by (FStar.Tactics.V2.norm [nbe; delta; zeta; iota; primops]; FStar.Tactics.V2.trivial ())

/// {2 The facts per entry}

let n_blocks_values () : Lemma (n_blocks 0 == 51 /\ n_blocks 1 == 51 /\ n_blocks 2 == 45) = facts_capacity ()

let rec blocks_fit_at (side i b: nat)
  : Lemma (requires blocks_fit side i /\ b < i) (ensures block_cap side b <= block_capacity) (decreases i)
  = if b = i - 1 then () else blocks_fit_at side (i - 1) b

/// The facts are recursive checks at constants: without fuel the solver does not unroll them.
#push-options "--fuel 0 --ifuel 0"
/// Block `b`'s form fits the block scratch.
let block_fits (side b: nat)
  : Lemma (requires side < 3 /\ b < n_blocks side) (ensures block_cap side b <= block_capacity)
  = facts_capacity ();
    if side = 0 then blocks_fit_at 0 51 b else if side = 1 then blocks_fit_at 1 51 b
    else (assert (side == 2); blocks_fit_at 2 45 b)

#pop-options

let rec tables_fit_at (side i t: nat)
  : Lemma (requires tables_fit side i /\ t < i) (ensures used side t (n_blocks side) <= cap_at (3 * t + side))
          (decreases i)
  = if t = i - 1 then () else tables_fit_at side (i - 1) t

#push-options "--fuel 0 --ifuel 0"
/// Table `t`'s form on `side` fits its slot.
let table_fits (side t: nat)
  : Lemma (requires side < 3 /\ t < 6) (ensures used side t (n_blocks side) <= cap_at (3 * t + side))
  = facts_capacity ();
    if side = 0 then tables_fit_at 0 6 t else if side = 1 then tables_fit_at 1 6 t
    else (assert (side == 2); tables_fit_at 2 6 t)

#pop-options

let rec bases_fit_at (i k: nat)
  : Lemma (requires bases_fit i /\ k < i)
          (ensures base_at (k + 1) == base_at k + cap_at k /\ base_at (k + 1) <= base_at i)
          (decreases i)
  = if k = i - 1 then () else bases_fit_at (i - 1) k

#push-options "--fuel 0 --ifuel 0"
/// Slot `k` of the memory forms: `cap_at k` entries from `base_at k`, below the next slot.
let slot_fits (k: nat)
  : Lemma (requires k < 18) (ensures base_at (k + 1) == base_at k + cap_at k /\ base_at (k + 1) <= forms_capacity)
  = facts_capacity (); bases_fit_at 18 k

#pop-options

let rec bases_fit_le (i j: nat) : Lemma (requires bases_fit j /\ i <= j) (ensures bases_fit i) (decreases j) =
  if i = j then () else bases_fit_le i (j - 1)

let rec base_mono (i j: nat)
  : Lemma (requires bases_fit j /\ i <= j) (ensures base_at i <= base_at j) (decreases j)
  = if i = j then () else base_mono i (j - 1)

#push-options "--fuel 0 --ifuel 0"
/// Slots do not overlap: slot `k` ends at or before slot `k'` starts.
let slot_order (k k': nat)
  : Lemma (requires k < k' /\ k' <= 18) (ensures base_at k + cap_at k <= base_at k')
  = facts_capacity (); bases_fit_at 18 k; bases_fit_le k' 18; base_mono (k + 1) k'
#pop-options

let rec padding_base_mono (t u: nat)
  : Lemma (requires t <= u) (ensures padding_base t <= padding_base u) (decreases u)
  = if t = u then () else padding_base_mono t (u - 1)

let rec widths_fit_at (i t: nat)
  : Lemma (requires widths_fit i /\ t < i) (ensures width_of t <= 92) (decreases i)
  = if t = i - 1 then () else widths_fit_at (i - 1) t

#push-options "--fuel 1 --ifuel 0"
/// Table `t`'s padding row lies in `padding`, and it is at most 92 columns wide.
let padding_fits (t: nat)
  : Lemma (requires t < 6) (ensures padding_base t + width_of t <= 153 /\ width_of t <= 92)
  = facts_bounds (); padding_base_mono (t + 1) 6; widths_fit_at 6 t

#pop-options

#push-options "--fuel 0 --ifuel 0"
let form_start_le (f: nat) : Lemma (fstart f <= 769) = facts_bounds (); all_le_lu32 form_start 769 f

let side_le (side b: nat)
  : Lemma (lu32 (firsts side) b <= 593 /\ lu32 (counts side) b <= 16 /\ lu32 (owners side) b <= 5)
  = facts_bounds ();
    all_le_lu32 (firsts side) 593 b; all_le_lu32 (counts side) 16 b; all_le_lu32 (owners side) 5 b

let slot_le (k: nat) : Lemma (cap_at k <= 258 /\ base_at k <= 916) =
  facts_bounds (); all_le_lu32 form_cap 258 k; all_le_lu32 form_base 916 k
#pop-options
"#;


struct Term {
    a: usize,
    b: usize,
    c: E,
}

/// The terms of a form, from its `Debug` output `Form { terms: {[]: E { c0: 1, c1: 0 }, [3, 5]: E { .. }} }`.
fn terms_of(form: &Form) -> Vec<Term> {
    let s = format!("{form:?}");
    let body = s
        .strip_prefix("Form { terms: {")
        .and_then(|r| r.strip_suffix("} }"))
        .expect("the Debug shape of Form");
    let mut terms = Vec::new();
    let mut rest = body;
    while let Some(open) = rest.find('[') {
        let close = rest[open..].find(']').unwrap() + open;
        let mono: Vec<usize> = rest[open + 1..close]
            .split(',')
            .map(str::trim)
            .filter(|x| !x.is_empty())
            .map(|x| x.parse().unwrap())
            .collect();
        let after = &rest[close..];
        let c0s = after.find("c0: ").unwrap() + 4;
        let c0e = after[c0s..].find(',').unwrap() + c0s;
        let c1s = after.find("c1: ").unwrap() + 4;
        let c1e = after[c1s..].find(' ').unwrap() + c1s;
        let c0: u64 = after[c0s..c0e].parse().unwrap();
        let c1: u64 = after[c1s..c1e].parse().unwrap();
        assert!(mono.len() <= 2, "a monomial of degree at most two");
        assert!(mono.iter().all(|&i| i < NONE), "column indices below 255");
        if mono.len() == 2 {
            assert!(mono[0] <= mono[1], "sorted monomials");
        }
        let a = mono.first().copied().unwrap_or(NONE);
        let b = mono.get(1).copied().unwrap_or(NONE);
        terms.push(Term { a, b, c: E::new(c0, c1) });
        rest = &after[c1e..];
    }
    terms
}

fn check(form: &Form, terms: &[Term], width: usize) {
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for _ in 0..8 {
        let x: Vec<E> = (0..width).map(|_| E::new(next(), next())).collect();
        let value = terms.iter().fold(E::new(0, 0), |acc, t| {
            let mut v = t.c;
            if t.a != NONE {
                v = v * x[t.a];
            }
            if t.b != NONE {
                v = v * x[t.b];
            }
            acc + v
        });
        assert_eq!(value, form.evaluate(&x), "a copied form evaluates as the Rust's");
    }
}

fn e_lit(e: E) -> String {
    format!("{{ c0 = 0x{:016x}uL; c1 = 0x{:016x}uL }}", e.c0, e.c1)
}

fn list(name: &str, ty: &str, values: &[String]) -> String {
    format!(
        "[@@\"opaque_to_smt\"]\nlet {name} : list {ty} = [\n  {}\n]\n\nlet {name}_length () : Lemma (List.Tot.length {name} == {}) = assert_norm (List.Tot.length {name} == {})\n",
        values.join(";\n  "),
        values.len(),
        values.len()
    )
}

fn main() {
    let mut program = vec![0u64; 16];
    program[3] = 1; // one XOR
    let bytecode = Bytecode::new(&program).expect("a one-instruction program");
    let layout = build_layout(&bytecode, 1, &[1; N_TABLES]).expect("the smallest layout");
    let tables = tables();

    let (mut ta, mut tb, mut tc, mut start) = (Vec::new(), Vec::new(), Vec::new(), vec!["0ul".to_string()]);
    let mut n_terms = 0usize;
    let mut caps = vec![[0usize; 3]; N_TABLES];
    let mut max_block = 0usize;
    let mut sides = Vec::new();
    for (side, blocks) in [&layout.push, &layout.pull, &layout.count].into_iter().enumerate() {
        let blocks: &Vec<BusBlock> = blocks;
        let mut out = Vec::new();
        for block in blocks {
            let width = tables[block.owner].columns.len();
            let first = start.len() - 1;
            let mut cap = 1;
            for coordinate in &block.coordinates {
                let terms = terms_of(coordinate);
                check(coordinate, &terms, width);
                cap += terms.len();
                for t in &terms {
                    ta.push(format!("{}ul", t.a));
                    tb.push(format!("{}ul", t.b));
                    tc.push(e_lit(t.c));
                }
                n_terms += terms.len();
                start.push(format!("{n_terms}ul"));
            }
            caps[block.owner][side] += cap;
            max_block = max_block.max(cap);
            out.push((block.owner, first, block.coordinates.len()));
        }
        sides.push(out);
    }

    let mut out = String::new();
    out.push_str("module LeanVm.Spec.LayoutData\n\n");
    out.push_str(
        "/// Generated by `gen-bus/` from leanVM `crates/verifier/src/layout.rs` at c5ee9d239. Do not edit.\n\
         ///\n\
         /// The bus blocks of `layout.rs` (`build_layout`'s `push`, `pull` and `count`, whose order and forms do not\n\
         /// depend on the sizes) and the tables' widths and padding rows (`tables()`). `LeanVm.Spec.Bus` says what each\n\
         /// list means.\n\
         ///\n\
         /// Every list is opaque to SMT, so that a query mentioning one does not carry its literal; normalization unfolds
/// them.
///
/// Forms: term `k` is `term_c[k] x[term_a[k]] x[term_b[k]]`, 255 standing for no factor; form `f` is terms\n\
         /// `form_start[f]` to `form_start[f + 1]`, in the Rust's order (its `BTreeMap`, by monomial). Blocks: per side,\n\
         /// in the side's order, the owner, the form of the first coordinate, and the coordinate count. `form_cap`: per\n\
         /// table and side (`3 t + side`), one plus the terms of the coordinates of the side's blocks the table owns, and\n\
         /// `form_base` their running sums.\n\n",
    );
    out.push_str("open LeanVm.Field\n\nmodule U32 = FStar.UInt32\n\n");
    out.push_str(&list("term_a", "U32.t", &ta));
    out.push('\n');
    out.push_str(&list("term_b", "U32.t", &tb));
    out.push('\n');
    out.push_str(&list("term_c", "e", &tc));
    out.push('\n');
    out.push_str(&list("form_start", "U32.t", &start));
    for (name, side) in ["push", "pull", "count"].iter().zip(&sides) {
        out.push('\n');
        let owners: Vec<String> = side.iter().map(|b| format!("{}ul", b.0)).collect();
        let firsts: Vec<String> = side.iter().map(|b| format!("{}ul", b.1)).collect();
        let counts: Vec<String> = side.iter().map(|b| format!("{}ul", b.2)).collect();
        out.push_str(&list(&format!("{name}_owner"), "U32.t", &owners));
        out.push('\n');
        out.push_str(&list(&format!("{name}_first"), "U32.t", &firsts));
        out.push('\n');
        out.push_str(&list(&format!("{name}_count"), "U32.t", &counts));
    }
    out.push('\n');
    let widths: Vec<String> = tables.iter().map(|t| format!("{}ul", t.columns.len())).collect();
    out.push_str(&list("table_width", "U32.t", &widths));
    out.push('\n');
    let padding: Vec<String> = tables.iter().flat_map(|t| t.padding.iter().map(|&e| e_lit(e))).collect();
    out.push_str(&list("padding", "e", &padding));
    out.push('\n');
    let cap: Vec<String> = caps.iter().flat_map(|c| c.iter().map(|v| format!("{v}ul"))).collect();
    out.push_str(&list("form_cap", "U32.t", &cap));
    out.push('\n');
    let mut base = vec![0usize];
    for c in caps.iter().flat_map(|c| c.iter()) {
        base.push(base.last().unwrap() + c);
    }
    let base: Vec<String> = base.iter().map(|v| format!("{v}ul")).collect();
    out.push_str(&list("form_base", "U32.t", &base));
    assert_eq!(base.len(), 19);
    assert_eq!(base[18], "916ul", "forms_capacity in FACTS");
    assert!(max_block <= 17, "block_capacity in FACTS");
    out.push_str(FACTS);
    print!("{out}");
    eprintln!("terms {n_terms}, forms {}, caps {caps:?}, largest block {max_block}", start.len() - 1);
}
