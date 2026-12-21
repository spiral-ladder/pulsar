module LeanVm.Whir.Config

/// WHIR's level ladder (`derive_config` and `WHIR_QUERIES`, `whir.rs`) in closed form, proved equal to
/// `LeanVm.Spec.Whir.ladder` on every admissible size by normalization.

open LeanVm.Spec.Whir

module SZ = FStar.SizeT
module L = FStar.List.Tot

/// Row `i` of one `WHIR_QUERIES` entry, zero past its end.
let qrow (a b c d e f i: nat) : nat =
  if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else if i = 4 then e
  else if i = 5 then f else 0

/// `WHIR_QUERIES[r][m][i]`, zero past the end of the entry (`r = rate - 1`, `m = log_n - 16`).
let qc (r m i: nat) : nat =
  if r = 0 then
    if m = 0 then qrow 230 60 42 0 0 0 i
    else if m = 1 then qrow 225 58 38 0 0 0 i
    else if m = 2 then qrow 222 57 35 0 0 0 i
    else if m = 3 then qrow 220 56 34 0 0 0 i
    else if m = 4 then qrow 219 55 33 27 0 0 i
    else if m = 5 then qrow 218 55 32 25 0 0 i
    else if m = 6 then qrow 218 55 32 24 0 0 i
    else if m = 7 then qrow 218 55 32 23 0 0 i
    else if m = 8 then qrow 218 55 32 23 20 0 i
    else if m = 9 then qrow 218 55 32 23 19 0 i
    else if m = 10 then qrow 218 55 32 23 18 0 i
    else if m = 11 then qrow 218 55 32 23 18 0 i
    else if m = 12 then qrow 218 55 32 23 18 16 i
    else if m = 13 then qrow 218 55 32 23 18 15 i
    else qrow 218 55 32 23 18 15 i
  else   if r = 1 then
    if m = 0 then qrow 112 47 35 0 0 0 i
    else if m = 1 then qrow 111 46 32 0 0 0 i
    else if m = 2 then qrow 110 45 31 0 0 0 i
    else if m = 3 then qrow 110 45 29 0 0 0 i
    else if m = 4 then qrow 109 44 29 24 0 0 i
    else if m = 5 then qrow 109 44 28 23 0 0 i
    else if m = 6 then qrow 109 44 28 22 0 0 i
    else if m = 7 then qrow 109 44 28 21 0 0 i
    else if m = 8 then qrow 109 44 28 21 18 0 i
    else if m = 9 then qrow 109 44 28 21 17 0 i
    else if m = 10 then qrow 109 44 28 21 17 0 i
    else if m = 11 then qrow 109 44 28 21 17 0 i
    else if m = 12 then qrow 109 44 28 21 17 15 i
    else if m = 13 then qrow 109 44 28 21 17 15 i
    else qrow 109 44 28 21 17 15 i
  else   if r = 2 then
    if m = 0 then qrow 74 39 30 0 0 0 i
    else if m = 1 then qrow 74 38 28 0 0 0 i
    else if m = 2 then qrow 73 37 27 0 0 0 i
    else if m = 3 then qrow 73 37 26 0 0 0 i
    else if m = 4 then qrow 73 37 25 22 0 0 i
    else if m = 5 then qrow 73 37 25 20 0 0 i
    else if m = 6 then qrow 73 37 25 20 0 0 i
    else if m = 7 then qrow 73 37 25 19 0 0 i
    else if m = 8 then qrow 73 37 25 19 17 0 i
    else if m = 9 then qrow 73 37 25 19 16 0 i
    else if m = 10 then qrow 73 37 25 19 16 0 i
    else if m = 11 then qrow 73 37 25 19 16 0 i
    else if m = 12 then qrow 73 37 25 19 16 15 i
    else if m = 13 then qrow 73 37 25 19 16 14 i
    else qrow 73 37 25 19 16 15 i
  else 
    if m = 0 then qrow 56 33 27 0 0 0 i
    else if m = 1 then qrow 55 32 25 0 0 0 i
    else if m = 2 then qrow 55 32 24 0 0 0 i
    else if m = 3 then qrow 55 32 23 0 0 0 i
    else if m = 4 then qrow 55 32 23 20 0 0 i
    else if m = 5 then qrow 55 32 23 19 0 0 i
    else if m = 6 then qrow 55 32 23 18 0 0 i
    else if m = 7 then qrow 55 32 23 18 0 0 i
    else if m = 8 then qrow 55 32 23 18 16 0 i
    else if m = 9 then qrow 55 32 23 18 15 0 i
    else if m = 10 then qrow 55 32 23 18 15 0 i
    else if m = 11 then qrow 55 32 23 18 15 0 i
    else if m = 12 then qrow 55 32 23 18 15 14 i
    else if m = 13 then qrow 55 32 23 18 16 14 i
    else qrow 55 32 23 18 16 14 i

inline_for_extraction
let qrow_sz (a b c d e f i: SZ.t) : SZ.t =
  if i = 0sz then a else if i = 1sz then b else if i = 2sz then c else if i = 3sz then d else if i = 4sz then e
  else if i = 5sz then f else 0sz

#push-options "--fuel 0 --ifuel 0 --z3rlimit 40"
let qc_impl (r m i: SZ.t) : x: SZ.t { SZ.v x == qc (SZ.v r) (SZ.v m) (SZ.v i) } =
  if r = 0sz then
    if m = 0sz then qrow_sz 230sz 60sz 42sz 0sz 0sz 0sz i
    else if m = 1sz then qrow_sz 225sz 58sz 38sz 0sz 0sz 0sz i
    else if m = 2sz then qrow_sz 222sz 57sz 35sz 0sz 0sz 0sz i
    else if m = 3sz then qrow_sz 220sz 56sz 34sz 0sz 0sz 0sz i
    else if m = 4sz then qrow_sz 219sz 55sz 33sz 27sz 0sz 0sz i
    else if m = 5sz then qrow_sz 218sz 55sz 32sz 25sz 0sz 0sz i
    else if m = 6sz then qrow_sz 218sz 55sz 32sz 24sz 0sz 0sz i
    else if m = 7sz then qrow_sz 218sz 55sz 32sz 23sz 0sz 0sz i
    else if m = 8sz then qrow_sz 218sz 55sz 32sz 23sz 20sz 0sz i
    else if m = 9sz then qrow_sz 218sz 55sz 32sz 23sz 19sz 0sz i
    else if m = 10sz then qrow_sz 218sz 55sz 32sz 23sz 18sz 0sz i
    else if m = 11sz then qrow_sz 218sz 55sz 32sz 23sz 18sz 0sz i
    else if m = 12sz then qrow_sz 218sz 55sz 32sz 23sz 18sz 16sz i
    else if m = 13sz then qrow_sz 218sz 55sz 32sz 23sz 18sz 15sz i
    else qrow_sz 218sz 55sz 32sz 23sz 18sz 15sz i
  else   if r = 1sz then
    if m = 0sz then qrow_sz 112sz 47sz 35sz 0sz 0sz 0sz i
    else if m = 1sz then qrow_sz 111sz 46sz 32sz 0sz 0sz 0sz i
    else if m = 2sz then qrow_sz 110sz 45sz 31sz 0sz 0sz 0sz i
    else if m = 3sz then qrow_sz 110sz 45sz 29sz 0sz 0sz 0sz i
    else if m = 4sz then qrow_sz 109sz 44sz 29sz 24sz 0sz 0sz i
    else if m = 5sz then qrow_sz 109sz 44sz 28sz 23sz 0sz 0sz i
    else if m = 6sz then qrow_sz 109sz 44sz 28sz 22sz 0sz 0sz i
    else if m = 7sz then qrow_sz 109sz 44sz 28sz 21sz 0sz 0sz i
    else if m = 8sz then qrow_sz 109sz 44sz 28sz 21sz 18sz 0sz i
    else if m = 9sz then qrow_sz 109sz 44sz 28sz 21sz 17sz 0sz i
    else if m = 10sz then qrow_sz 109sz 44sz 28sz 21sz 17sz 0sz i
    else if m = 11sz then qrow_sz 109sz 44sz 28sz 21sz 17sz 0sz i
    else if m = 12sz then qrow_sz 109sz 44sz 28sz 21sz 17sz 15sz i
    else if m = 13sz then qrow_sz 109sz 44sz 28sz 21sz 17sz 15sz i
    else qrow_sz 109sz 44sz 28sz 21sz 17sz 15sz i
  else   if r = 2sz then
    if m = 0sz then qrow_sz 74sz 39sz 30sz 0sz 0sz 0sz i
    else if m = 1sz then qrow_sz 74sz 38sz 28sz 0sz 0sz 0sz i
    else if m = 2sz then qrow_sz 73sz 37sz 27sz 0sz 0sz 0sz i
    else if m = 3sz then qrow_sz 73sz 37sz 26sz 0sz 0sz 0sz i
    else if m = 4sz then qrow_sz 73sz 37sz 25sz 22sz 0sz 0sz i
    else if m = 5sz then qrow_sz 73sz 37sz 25sz 20sz 0sz 0sz i
    else if m = 6sz then qrow_sz 73sz 37sz 25sz 20sz 0sz 0sz i
    else if m = 7sz then qrow_sz 73sz 37sz 25sz 19sz 0sz 0sz i
    else if m = 8sz then qrow_sz 73sz 37sz 25sz 19sz 17sz 0sz i
    else if m = 9sz then qrow_sz 73sz 37sz 25sz 19sz 16sz 0sz i
    else if m = 10sz then qrow_sz 73sz 37sz 25sz 19sz 16sz 0sz i
    else if m = 11sz then qrow_sz 73sz 37sz 25sz 19sz 16sz 0sz i
    else if m = 12sz then qrow_sz 73sz 37sz 25sz 19sz 16sz 15sz i
    else if m = 13sz then qrow_sz 73sz 37sz 25sz 19sz 16sz 14sz i
    else qrow_sz 73sz 37sz 25sz 19sz 16sz 15sz i
  else 
    if m = 0sz then qrow_sz 56sz 33sz 27sz 0sz 0sz 0sz i
    else if m = 1sz then qrow_sz 55sz 32sz 25sz 0sz 0sz 0sz i
    else if m = 2sz then qrow_sz 55sz 32sz 24sz 0sz 0sz 0sz i
    else if m = 3sz then qrow_sz 55sz 32sz 23sz 0sz 0sz 0sz i
    else if m = 4sz then qrow_sz 55sz 32sz 23sz 20sz 0sz 0sz i
    else if m = 5sz then qrow_sz 55sz 32sz 23sz 19sz 0sz 0sz i
    else if m = 6sz then qrow_sz 55sz 32sz 23sz 18sz 0sz 0sz i
    else if m = 7sz then qrow_sz 55sz 32sz 23sz 18sz 0sz 0sz i
    else if m = 8sz then qrow_sz 55sz 32sz 23sz 18sz 16sz 0sz i
    else if m = 9sz then qrow_sz 55sz 32sz 23sz 18sz 15sz 0sz i
    else if m = 10sz then qrow_sz 55sz 32sz 23sz 18sz 15sz 0sz i
    else if m = 11sz then qrow_sz 55sz 32sz 23sz 18sz 15sz 0sz i
    else if m = 12sz then qrow_sz 55sz 32sz 23sz 18sz 15sz 14sz i
    else if m = 13sz then qrow_sz 55sz 32sz 23sz 18sz 16sz 14sz i
    else qrow_sz 55sz 32sz 23sz 18sz 16sz 14sz i
#pop-options

/// The levels: level 0 folds 6 at the given rate, every later one folds 4 at a rate 3 higher.
let n_levels (log_n: nat) : nat = 1 + sub log_n 8 / 4
let lfold (i: nat) : nat = if i = 0 then 6 else 4
let lrate (rate i: nat) : nat = rate + 3 * i
let lqueries (log_n rate i: nat) : nat = qc (sub rate 1) (sub log_n 16) i

let level_at (log_n rate i: nat) : level = { fold = lfold i; log_inv_rate = lrate rate i; queries = lqueries log_n rate i }

/// The levels from `i` to `n`.
let rec levels_code (log_n rate i n: nat) : Tot (list level) (decreases (n - i)) =
  if i >= n then [] else level_at log_n rate i :: levels_code log_n rate (i + 1) n

let config_code (log_n rate: nat) : list level = levels_code log_n rate 0 (n_levels log_n)

[@@"opaque_to_smt"]
let check_pair (log_n rate: nat) : bool = ladder log_n rate = Some (config_code log_n rate)

let rec check_from (log_n: nat) : Tot bool (decreases (31 - log_n)) =
  if log_n >= 31 then true
  else check_pair log_n 1 && check_pair log_n 2 && check_pair log_n 3 && check_pair log_n 4 && check_from (log_n + 1)

#push-options "--fuel 1 --ifuel 0"
let rec check_from_elim (m log_n rate: nat)
  : Lemma (requires check_from m /\ m <= log_n /\ log_n <= 30 /\ 1 <= rate /\ rate <= 4)
          (ensures check_pair log_n rate) (decreases (log_n - m))
  = if m = log_n then () else check_from_elim (m + 1) log_n rate
#pop-options

/// The ladder, in closed form.
let ladder_code (log_n rate: nat)
  : Lemma (ladder log_n rate == (if admissible log_n rate then Some (config_code log_n rate) else None))
  = if admissible log_n rate then begin
      assert_norm (check_from 16);
      check_from_elim 16 log_n rate;
      reveal_opaque (`%check_pair) check_pair
    end

let levels_code_cons (log_n rate i n: nat)
  : Lemma (requires i < n) (ensures levels_code log_n rate i n == level_at log_n rate i :: levels_code log_n rate (i + 1) n)
  = ()

let levels_code_nil (log_n rate n: nat) : Lemma (levels_code log_n rate n n == []) = ()

#push-options "--z3rlimit 40"
/// Every query count is at most 230.
let qc_bound (r m i: nat) : Lemma (qc r m i <= 230) = ()
#pop-options

/// The ladder's bounds on an admissible size, for level `i < n_levels log_n`: the fold, the rate, the alphas
/// after the level, the query count.
let level_bounds (log_n rate i: nat)
  : Lemma (requires admissible log_n rate /\ i < n_levels log_n)
          (ensures 3 <= n_levels log_n /\ n_levels log_n <= 6 /\ lfold i <= 6 /\ lrate rate i <= 19 /\
                   4 * i + 6 + 2 <= log_n /\ lqueries log_n rate i <= 230 /\
                   (i == n_levels log_n - 1 ==> log_n - (4 * i + 6) <= 5))
  = qc_bound (sub rate 1) (sub log_n 16) i
