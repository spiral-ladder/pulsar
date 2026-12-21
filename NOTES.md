# Pulse rewrite of the leanVM verifier: notes

A rewrite, not a port, of the Low* port of leanVM `crates/verifier` at `c5ee9d239` (the `low` branch) in F* and
Pulse, extracted to C by Custard. Every function is proved functionally correct against a pure spec, as hacl-pulse
does, not only memory safe as the Low* port is.

## Status

| Module | Proved against the spec | Tested against Low* |
| --- | --- | --- |
| `LeanVm.Spec.Bits`, `.Conv`, `.Field` | n/a (specs and lemmas) | n/a |
| `LeanVm.Clmul` | portable loop proved; instruction axiomatized | instruction = loop = Low* masked multiply |
| `LeanVm.Field` K: `k_mul`, `k_square`, `times_x` | yes | yes |
| `LeanVm.Field` E: `e_add`, `e_mul`, `e_square`, `e_mul_k`, `frobenius` | yes | yes (not `e_mul_k`) |
| `LeanVm.Keccak`: `keccak_f`, `keccak256` | yes, against hacl-pulse's `Spec.SHA3` | yes, plus Keccak-256 vectors |
| `LeanVm.Transcript`: sponge, `init`, reads, `grind`, `sample` | yes, against `run` of the spec program | through sumcheck |
| `LeanVm.Sumcheck`: `sumcheck_impl` | yes: equal to `run (sumcheck ...)`, success, failure and final state | yes |
| `LeanVm.Merkle`: leaf hashing, path climbing, one opening, a phase's abstraction | yes, against `LeanVm.Spec.Merkle` (Lean `climb`, `openOne`, `openAll`) | not yet |
| `LeanVm.Multilinear`: dot, eq_eval, prod, index_mle, eq_kernel, multilinear_eval, powers, padding_weight, selector_point, log2s | yes | yes (see NOTES-multilinear section) |
| `LeanVm.Layout`: eq_above, stack_point, stack_offsets, placements_of | yes (`column_kappas`, table heights, `buildLayout`'s checks not yet) | yes, plus the Rust layout vectors |
| `LeanVm.Bytecode`: Fiat-Shamir IV, encoding check, evaluation | yes (as the plain fold; the Rust's block-sparse order needs field laws) | yes, plus the Rust vectors |
| `LeanVm.Openings`: `commit`, `query` over the flat phase layout | yes, against `run` of `read_commitment` and `query_openings` | yes: 77,090 cases agree (see the Merkle test section) |
| `LeanVm.RingSwitch`: frobenius8 to the full `ring_switch` program | yes | yes, including full runs from a fresh transcript |
| `LeanVm.Wire`: `decode` to the flat phase layout, 256-opening cap | yes, against `Spec.Wire.from_bytes` (the Lean `Proof.fromBytes`) | yes: 12 fixtures and 51,612 mutations agree (see Wire) |
| `LeanVm.Bus` (+ 17 helper modules): bus balance, table sumcheck | yes, against `run` of `verify_bus_balance` and `table_sumcheck`; forms by linearity; the table phase between them is the caller's | yes: 12 fixtures from Low* snapshots, 14,400 mutations agree; 0.35-0.38x Low* time |
| `LeanVm.KeccakGkr` (+ 8 helper modules): `verify_keccak` | yes, against `run (verify_keccak log_steps inst output)` | yes: 12 fixtures from Low* snapshots, 14,400 mutations agree; 0.38x Low* time |
| `LeanVm.Verifier` (+ 8 helper modules), `Spec.Top`: `verify` from bytes | yes: `ok == verify_bytes bytecode public_input wire` (`Proof.fromBytes`, then the Lean `verifyWith`) | yes: 12 fixtures accept on both, 20,400 mutations agree; 0.66-0.92x Low* time |
| `Spec.Whir` | complete, with named continuations and unfolding lemmas | n/a |
| `LeanVm.Whir` (+ 9 helper modules): `verify_whir`, `verify_stacked_opening`, `commit_stack`, `read_ood` | yes, against `run` of the spec programs; the terminal basis value comes from the caller | yes: 12 fixtures from Low* snapshots, 14,400 mutations agree; 0.73-0.84x Low* time |
| `Spec.KeccakGkr.Tables` | the RMFE tables equal the Rust's, by normalization | n/a |
| `Spec.FieldLaws`: K and E ring laws, `e_square a == e_mul a a`, `kpow`/`epow` laws | yes (see Field laws) | n/a |

`LeanVm.Inv.k_inv` (the Low* addition chain) is proved equal to `Spec.Whir.kinv`, `a^(2^64 - 2)`; 0.83x Low* time.
That this power is the inverse is the Lean statement's field fact, not proved here. `e_inv` and `e_pow` are not
written: no step of the Lean statement's verifier uses them; WHIR's `subspaceAt` needs only the K inverse.

From scratch, `make verify` (80 modules) takes 54 min 54 s on an M2 Pro (`CACHE=obj-final`, 2026-12-21).

What the proofs cover: the Pulse code refines the F* specs in `spec/`. The specs are a hand transcription of the Lean statement; no proof connects them to the Lean. Evidence instead: on 129,723 cases (the 12 fixtures and mutations) the Pulse C and the Lean's `leanvm-verify` give the same verdict (see the Lean differential test). Every Pulse function is total: Pulse's `stt` is proved to terminate in this F* nightly, no code is `divergent`, and all 142 loops carry a `decreases` measure. Facts used but not proved in F*: `kinv` (`a^(2^64 - 2)`) is the Lean's `⁻¹`; `frobenius8` by squarings is the Lean's power; the three clmul hardware axioms.

`make test` runs a million random inputs per field test, with zero, one, all ones and single bits mixed in; Keccak-256
on every length from 0 to 1,100 bytes and on the empty string and "abc" (Ethereum's Keccak-256, not SHA3-256);
Keccak-f on 10,000 random states; sumcheck on 4,000 random cases (2 to 17 coefficients, 0 to 19 rounds, both modes,
streams exactly long enough or up to 3 scalars short or long): 1,835 runs agree on the final claim, the challenges,
the next sample and the scalars read, and 2,165 rejections agree.

## Benchmark

`make bench`: the same chains as `bench/` on the `low` branch, Pulse C and Low* C compiled by Zig 0.17.1 with
`-O ReleaseFast` into one binary, median of 11 alternating trials, M2 Pro. Two runs agreed to 0.1 ns.

| Kernel | Pulse ns/op | Low* ns/op | Pulse / Low* |
| --- | ---: | ---: | ---: |
| K mul (latency) | 7.54 | 11.81 | 0.64 |
| E mul (latency) | 9.50 | 22.21 | 0.43 |
| E square (latency) | 8.21 | 16.73 | 0.49 |
| E dot product (per term) | 3.09 | 22.33 | 0.14 |
| keccak_f | 201.2 | 206.1 | 0.97 |
| keccak256 64 B | 229.2 | 218.7 | 1.05 |
| keccak256 1 KiB | 1736.0 | 1705.2 | 1.02 |
| sumcheck, 16 rounds of 4, plain | 4,121 | 5,474 | 0.75 |
| sumcheck, 16 rounds of 3, equality | 4,047 | 5,389 | 0.75 |

A sumcheck run includes the transcript's first permutation and its 16 challenges' permutations, so most of it is
Keccak. The rest of the gain is the duplex: waiting scalars sit in the rate lanes already, so a permutation zeroes the
unused lanes and permutes in place, where the Low* port and the Rust copy the state first.

Keccak is hacl-pulse's, at parity with the Low* port (which matched the Rust within 3%). Its 64-byte digest is 5%
slower; not yet looked at.

The field gain is PMULL, not Pulse: one instruction replaces about forty. The dot product gains most because independent
PMULLs pipeline, while the Low* masked multiplies saturate the integer multipliers.

Without the crypto extension (`-mcpu=apple_m2-aes`), the proved fallback loop runs instead:

| Kernel | Pulse ns/op | Low* ns/op | Pulse / Low* |
| --- | ---: | ---: | ---: |
| K mul (latency) | 44.59 | 11.79 | 3.78 |
| E mul (latency) | 120.49 | 22.06 | 5.46 |
| E square (latency) | 84.20 | 16.65 | 5.06 |
| E dot product (per term) | 120.94 | 22.10 | 5.47 |

That matters for distributed binaries: an x86-64 build without `-mpclmul` (or a `-march` that implies it) compiles
the fallback, though every x86-64 CPU since 2010 has PCLMULQDQ. Two ways out: prove the masked-multiply trick, or
dispatch at run time as hacl-pulse does.

## Toolchain

- F* `nightly-2026-12-18` (the pin hacl-pulse builds against), unpacked at `~/.cache/lodestar-lowstar/fstar-nightly`.
  It ships Pulse, Custard and Z3. F* master no longer supports Low* (the last release that does is `v2026.03.24`,
  which the Low* port uses), so the two toolchains stay side by side.
- `make verify` checks every module in dependency order; `make extract ROOT=... ENTRIES=...` writes the C.

## Architecture

hacl-pulse is a dependency, pinned at `635c0d27` and unpacked at `~/.cache/lodestar-lowstar/hacl-pulse-635c0d27`.
From it come `Spec.CarryLess` (polynomials over GF(2), the convolution), `Spec.SHA3` and the Keccak permutation and
sponge. Its modules are verified in place by its own Makefile and read here from its checked files.

```
spec/   pure specifications, erased from the C
  LeanVm.Spec.Bits      a u64 as a polynomial: bit k is the coefficient of x^k (the Lean statement's BF64 order)
  LeanVm.Spec.Conv      commutativity, products with monomials
  LeanVm.Spec.Field     the modulus, remainders (characterized, proved unique), is_kmul, is_emul, is_frob
  LeanVm.Spec.Sponge    the duplex sponge, transcribed from the Lean statement's `Sponge`
  LeanVm.Spec.Program   the verifier language (`VerifierProgram`): read, sample, grind; `run`, `bind`, unfolding lemmas
  LeanVm.Spec.Sumcheck  `sumcheckRoundPoly` and `sumcheck` as programs, and lemmas for a loop that runs them
code/   implementations, proved against spec/
  LeanVm.Clmul          64x64 carry-less product: PMULL/PCLMULQDQ under an axiom, or a proved portable loop
  LeanVm.Field          reduce, K and E arithmetic
  LeanVm.Keccak         Keccak-f and Keccak-256 on hacl-pulse's permutation and sponge (suffix 0x01, rate 136)
  LeanVm.Transcript     the sponge in two flat arrays, and the stream: each step proved against `run` of its program
  LeanVm.Sumcheck       one round and the round loop, proved equal to `run (sumcheck ...)`
  LeanVm.Lib            the extraction root: reaches every module with a C entry point
c/      trusted C
  leanvm_clmul.h        the instruction wrappers the two clmul axioms describe
test/   differential tests against the Low* C and of the instruction against the portable loop
```

### Decisions that differ from the Low* port

- The verifier's specification is a program in the Lean statement's verifier language, not a description of the
  Rust: `LeanVm.Spec.Program` has the same steps and the same interpreter, and sumcheck is the Lean's definition
  line for line. A Pulse function is proved to end where `run` of its program ends, or to fail where it fails. The
  remaining modules follow the same pattern; the commitment and opening steps join the language with Merkle.

- Field specs are relational: `r` is the product when `a b - r` is a multiple of the modulus and `r` has 64
  coefficients. `rem_unique` makes that a function. This is the textbook definition of multiplication in
  GF(2)[x]/(m), and it is what the Lean statement's `BF64` means.
- The carry-less product uses the hardware instruction where the compiler targets it, chosen at compile time
  (`#if`), with a proved bit loop as the fallback. The Low* port and the Rust verifier use integer multiplies on
  masked operands, about forty instructions; that trick has no proof here, and the fallback only runs on machines
  without PMULL or PCLMULQDQ.
- Squaring is the product with equal operands. With the instruction that is as fast as the Low* bit spreading and
  needs no separate proof.
- `bit` is opaque to SMT and every fact about it is a lemma with a pattern, as hacl-pulse's `lebit` is.

## What did not work, and what fixed it

### Makefile did not re-verify edited modules
1. A pattern rule `obj/%.checked:` with no prerequisites: an edited module kept its stale `.checked`.

Fix: one generated rule per module, depending on its source and every earlier module's `.checked`.

### `eliminate exists ... returns` no longer parses
F* master dropped the `returns` clause and the hypothesis name.

Fix: `eliminate exists (t: poly). P with e`, and the proof body moved into a lemma that takes the witnesses as
arguments (`rem_unique_by`).

### The solver could not connect `conv` to a hand-written sum
`xsum_one` on a lambda proved a fact about that lambda, not about the one inside `conv`.

Fix: `conv_def` first, which hacl-pulse provides for exactly this.

### `peq` hypotheses were not instantiated
`cong_add` timed out: `peq` is a quantifier, and the solver did not instantiate it at the coefficient in question.

Fix: per-coefficient `assert`s of the instances, and explicit `padd_get` calls.

### The portable loop's bound check failed after `U32.eq i 64ul`
1. Inline in the loop: the solver did not derive `U32.v i < 64` from the `else` branch and timed out.
2. A separate `spill` helper for the high word: the shift no longer needed the bound, but the loop still timed out.

Fix: the step as its own function (`loop_step`) and the loop with `--fuel 0 --ifuel 0`.

### `reduce` timed out
1. One lemma with the whole word expression in its precondition: every bit lemma pattern fired at once.
2. Bit facts as quantified preconditions, case analysis per coefficient: the high-coefficient case still timed out.
   One assertion was also wrong: the quotient term at coefficient `64 + j` is `f_j`, not `f_(j-64)`.
3. Higher rlimit: the remaining failures were all out-of-range bits, where the solver unfolded `bit` into
   `FStar.UInt.nth`.

Fix: `bit` opaque with a `bit_out` range lemma, and the word facts proved in three small functions
(`spill_of`, `xor_of`, `fold_of`) with explicit lemma calls per bit.

### `--split_queries` is gone
F* master rejects the option. Plain `--z3rlimit` instead.

### `e_mul` ran Z3 for ten minutes at 2.2 GB
The rlimit did not stop it. `wpoly_get` carried an SMT pattern, so every coefficient of the nested XORs of wide words
expanded into bit equations, which fired the bit lemmas again.

Fix: no pattern on `wpoly_get`; `wpoly_xor_at` per coefficient; the high coefficient of the product as its own
lemma (`e_mul_hi_at`) over `peq` facts only.

### The Pulse and Low* C cannot link into one binary
Both define `LeanVm_Field_k_mul` and friends.

Fix: `--custard_static_header`: the Pulse library becomes one header of static functions, and the test and benchmark
wrappers export only their own names.

### hacl-pulse's sponge does not verify on macOS with the default Z3 seed
At the pinned commit, with the F* nightly it names, `Hacl.Hash.SHA3.Sponge` fails one assertion in
`squeeze_block_lanes` (line 581, rlimit 300) on an M2 Pro. Its own CI verified the module from scratch on Linux
x86-64 at that commit and passed.

1. `--z3rlimit_factor 2`: the same assertion fails, after ten minutes.
2. Seeds 1, 2 and 3 in parallel (`--z3seed`): seed 1 proves it, seed 2 fails.

Fix: build hacl-pulse with `OTHERFLAGS="... --z3seed 1"`. A seed changes only the order in which Z3 searches, so
the result is a proof like any other. The function is only used by hacl-pulse's ML-KEM and ML-DSA samplers, not
by the SHA-3 the verifier calls, but it is in the same module, so the module has to verify. Worth reporting upstream:
the proof depends on the seed.

### Custard's static header cannot hold hacl-pulse's globals
`--custard_static_header` refused `Hacl.Secret.UInt64.zero` and the round-constant table: a static definition in a
header would be a separate object in every translation unit.

Fix: ordinary C output (`dist/LeanVm.c`, `dist/LeanVm.h`). The tests and the benchmark link the Low* C beside it
through a copy with its `LeanVm_` prefix renamed to `Lowstar_` (`make` writes it to `dist/lowstar/`), and each wrapper
includes its library's `.c` so calls inline.

### Extraction needs hacl-pulse's implementations checked, not only its interfaces
Verification reads `.fsti` files; Custard reads the `.fst` of every module the entry points reach
(`Hacl.Secret.Cast`, `Hacl.Mem`, `Hacl.Zeroable`).

Fix: build each `.fst.checked` the extraction names, with the same `--z3seed 1`.

### A scratch array took the refinement of its initializer
`let mut b = [| S64.zero; 25sz |]` typed `b` as an array of `r: S64.t { v r == 0 }`, which `permute_impl` rejects.

Fix: bind the initializer with its plain type first, `let z : S64.t = S64.zero`.

### The solver could not unfold a spec program's lambdas
`round_poly_unfold` and `sumcheck_unfold` restated `run_bind` with the same continuations the definitions use,
written as lambdas. The solver treats two textually equal lambdas at different places as different functions.

Fix: named continuations (`plain_after_constant`, `after_message`, ...), mutually recursive for `sumcheck` with a
lexicographic measure, and the one-step unfolding of a recursive definition stated by `norm [delta_only ...]`.

### Field refinements swamped the sumcheck spec
Horner's rule over `e_mul` timed out: every product brought `is_emul` and its existential remainders into the query.

Fix: `eadd` and `emul`, the same functions opaque to SMT, for code and specs that only compute with field elements.

### Pulse
- A ghost argument that appears only in a pure fact is not inferred: pass it (`#_ #_ #sp`).
- `{ ok = true; value = v }` inside a Pulse block parses as a block, not a record: use the constructor.
- An `if` whose branches write different array cells loses the array's length at the join: compute the value in the
  `if`, write once after it.
- Custard wants globals initialized at run time unless they are inlined: `zero` and `one` are
  `inline_for_extraction`.

## Modules written by parallel agents (2026-12-20)

Each agent worked in its own files and its own F* cache. Their notes follow as they wrote them.

## Bytecode: notes

`spec/LeanVm.Spec.Bytecode.fst` transcribes the Lean statement (`LeanVmVerifier.lean`: `versionTag`,
`fiatShamirIvWith`, `computedBytecodeValue`, `foldPairs`, `multilinearEval`) and the Rust check
`is_valid_encoding_of_a_leanisa_program` (`crates/verifier/src/bytecode.rs`). Lists are `Seq.seq`.
`code/LeanVm.Bytecode.fst` implements two of them in Pulse.

### What is proved

- `fiat_shamir_iv_impl out buf bytecode n`: `out == fiat_shamir_iv vbc`, Keccak-256 of `"leanvm-v1"` followed by
  the words little-endian. `buf` is caller scratch of at least `9 + 8 n` bytes.
- `valid_encoding_impl bytecode len`: returns `valid_encoding vbc`: `n = len / 16` a power of two at most `2^30`,
  `len = 16 n`, and every instruction's sixteen slots (`slot s = bytecode[s n + pc]`) well formed.

Not written: the code for `computed_bytecode_value` (the multilinear evaluation). Only its spec exists, with
`bc_fold_pairs` and `bc_multilinear_eval` as local copies of the Lean's `foldPairs` and `multilinearEval`, named to
be swapped for the multilinear module's. The Rust's sparse block evaluation is not specified.

### Design

- The Rust's `zero_from(first)` is only called with 7 and 9, so the spec writes both out (`zero_from_7`,
  `zero_from_9`), and its `find` over one-hot opcodes is a chain of comparisons with `1, 2, 4, 8, 16, 32`
  (the values are distinct, so the first match is the only one).
- An instruction is checked by reading its sixteen slots into locals and evaluating a closed boolean (`check16`)
  proved equal to the spec on `sl16` of the locals; `same_slots` carries it to `slots_at` of the array.
- `is_pow2` is a recursive halving definition, and the code halves the same way while counting the exponent `k`,
  with the invariant `n = m 2^k`; `n <= 2^30` is then `k <= 30`. A `SizeT` has no known upper bound, so a literal
  `2^30` cannot be built.
- Validity loops over every instruction without an early exit, so the invariant is just
  `ok == instructions_ok vbc n pc`.
- The words-to-bytes and hash helpers (`store_word`, `store_words`, `hash_prefix`) are copies of
  `LeanVm.Merkle`'s under a `bc_` prefix.

### Problems

#### `LeanVm.Merkle` was mid-edit
1. Calling `LeanVm.Merkle.store_words` and `hash_prefix`: this module verified but its checked file was not written,
   because `LeanVm.Merkle`'s cached checked file was stale.

Fix: copy the four helpers into this module.

#### `pow2_ge` failed on `0 < k`
1. Started with `FStar.Math.Lemmas.pow2_lt_compat k 0`, which needs `0 < k`.

Fix: induction on `k` with `pow2_double_mult`.

#### The Rust vectors are outside the Zig module path
1. `@import("../../leanvm_verifier/bytecode_vectors.zig")`: Zig 0.17 refuses imports outside the module's directory.
2. The vectors as a second module with `-I` before `-Mroot`: the C include paths did not reach the C files.

Fix: `--dep vectors -Mroot=test/bytecode_test.zig -cflags -I... -- <c files> -Mvectors=<path>`.

### Testing

```
H=$HOME/.cache/lodestar-lowstar/hacl-pulse-635c0d27; KRML=$HOME/.cache/lodestar-lowstar/karamel; P=$PWD
nix develop $HOME/.config/nix-darwin#zig --command zig test -O ReleaseFast -lc --dep vectors \
  -Mroot=test/bytecode_test.zig -cflags -I$P/dist-bytecode -I$P/dist -I$P/c -I$H/c -I$KRML/include \
  -I$KRML/krmllib/dist/minimal -- test/bytecode_pulse.c test/bytecode_lowstar.c \
  -Mvectors=lowstar/bytecode_vectors.zig
```

Needs `dist/lowstar/LeanVm.c` (the Makefile's renamed Low* copy). Results: the four Rust vectors' IVs match and their
programs are accepted, the four refused Rust bytecodes are refused; the IV agrees with the Low* port on 3,000 random
word strings (lengths 0 to 4,095); validity agrees with the Low* port on 20,000 random bytecodes (11,359 accepted,
8,641 refused), with non-power-of-two counts, trailing words, and single-slot faults.

## Layout module: notes

### What is proved

`spec/LeanVm.Spec.Layout.fst` transcribes from the Lean statement (`formal/Statement/LeanVmVerifier.lean`)
`Placement`, `Placement.stackPoint`, `Placement.eqAbove`, `stackOffsets`, and the helpers they need
(`selectorPoint`, `eqEval`, `bitLength`, `log2Ceil`). Lists are `Seq.seq` (the sort order is an F* `list`).
Natural subtraction is Lean's truncated one (`sub`).

`code/LeanVm.Layout.fst`, in Pulse:

- `eq_above point n variables index` returns exactly `S.eq_above {variable_count = variables; index} point`,
  for `n <= 64`, `variables <= n`, `point` of length `n`.
- `stack_point point variables index stack_log out` leaves `out` equal to
  `S.stack_point {variable_count = variables; index} point stack_log`, for `point` of length `variables`,
  `variables <= stack_log <= 64`, `out` of length `stack_log`.

Both verify from scratch in `obj-layout` (about 10 s). The C extracts to `dist-layout/LeanVm.c` with
`--custard_entry LeanVm.Layout.eq_above --custard_entry LeanVm.Layout.stack_point`.

`test/layout_test.zig` runs each function on 200,000 random cases (point length 0 to 64, any window, full 64-bit
indices with 0, 1 and all ones mixed in) against the Low* C; all agree.

```
H=$HOME/.cache/lodestar-lowstar/hacl-pulse-635c0d27; K=$HOME/.cache/lodestar-lowstar/karamel
nix develop $HOME/.config/nix-darwin#zig --command zig test test/layout_test.zig test/layout_pulse.c \
  test/layout_lowstar.c -I c -I $H/c -I $K/include -I $K/krmllib/dist/minimal -lc -O ReleaseFast
```

### Insertion sort and `mergeSort`

The spec's `sort_order` is insertion sort where the Lean uses `mergeSort`. `sort_order_unique` proves that
`sort_order` equals every list that is sorted by `before` and has the same element counts as the input. Lean's
`mergeSort` returns such a list (`List.sorted_mergeSort` and `List.mergeSort_perm`, for a total transitive
comparator, which `before` is), so the two orders agree. The Lean-side facts are Lean library theorems and are
not restated here.

### Not done

- `stack_offsets` has a spec but no implementation. The plan: the Low* enumeration (sizes from the largest down,
  columns in index order) as a spec list, proved sorted and a permutation of `range n`, so `sort_order_unique`
  makes it `sort_order`; then nested Pulse loops proved equal to `fold_left place` over that list, with a bound
  on the running total for the U64 arithmetic, and `log2_ceil` in code.
- `placementsOf` and `buildLayout` need the generated tables (`keccakSlot`, `keccakOutputColumns`,
  `columnKappas`, `tables`, `globalColumnBases`), which live in `LeanVm.LayoutData.fst` on the `low` branch. Not
  started.
- `selector_point`, `eq_prefix` and `eq_eval` are local stand-ins for the multilinear spec module; swap them for
  its definitions when it lands.

### Design choices

- The spec's `eqEval` factor is `(1 + x) + y` in that association, as the Lean writes it; the code computes the
  same expression, so the loop invariant needs no field laws. The Low* port computes `1 + (x + y)`; the tests show
  the two agree, as XOR is associative.
- A selector bit is `(sel >> k) % 2`, compared with 1, so its value follows from `shift_right_value_lemma` without
  bit-mask lemmas. `index >> variables` is 0 when `variables = 64` (`div_pow2_big`).
- `eq_above` is proved through a loop-shaped spec `eq_above_upto` and one induction (`eq_above_upto_prefix`)
  relating it to `eq_eval` of the selector point and the slice.

### Problems, attempts, fixes

#### `stack_point`'s loop invariant failed after the write
1. Value computed in an `if` (array read or `bit`), written once, invariant
   `forall i < j. out[i] == stack_point[...][i]` with `stack_point_index` called on `j`: the solver did not connect
   `bit`'s refinement in the `else` branch to the spec index.

Fix: assert `v == Seq.index (S.stack_point ...) j` before the write, and the index-arithmetic options from
NOTES.md.

#### Spec did not parse
1. `let (offsets, total) = acc`: `total` is an F* keyword.

Fix: renamed to `run`.

#### A normalizer check of `stack_offsets` failed
1. `assert_norm (stack_offsets [1; 3; 1; 2] == ([12; 0; 14; 8], 4))`: `Seq` is abstract behind its interface, so
   the normalizer cannot decide equality of sequences.

Fix: removed the check; not replaced.

#### Lean's truncated subtraction
1. `stack_log - p.variable_count` as `nat`: does not type check.

Fix: `sub`, Lean's saturating subtraction.

### Multilinear helpers

`spec/LeanVm.Spec.Multilinear.fst` transcribes the Lean statement's verifier arithmetic (`LeanVmVerifier.lean`
lines 479-560) over `Seq.seq`: `prod_e`, `powers_from`/`powers`, `eq_eval`, `dot`, `index_mle_from`, `eq_kernel`,
`fold_pairs`, `multilinear_eval`, `bit_length`, `log2_ceil`, `log2_strict`, `padding_weight`, `selector_point`.
`sumE` and `polyEval` are `sum_e` and `poly_eval` in `LeanVm.Spec.Sumcheck`. A Lean `foldl` is written as recursion
on the prefix (`f (fold (n - 1)) x[n-1]`), the same value and the shape a loop proves against; `zipWith` stops at the
shorter list. `log2Strict`'s `v &&& (v - 1) = 0` is `is_pow2`. Lean's `generatorPower ^ 2` is `emul g g`.

`code/LeanVm.Multilinear.fst`, each proved equal to its spec:

| Function | Proved to return |
| --- | --- |
| `dot_impl l r n` | `dot_n l r n` |
| `eq_eval_impl l r n` | `eq_eval_n l r n` |
| `prod_impl xs n` | `prod_n xs n` |
| `index_mle_impl point n g` | `index_mle_from g point one` (the caller passes `GEN = 2`) |
| `eq_kernel_impl point n out` | `out == eq_kernel point`, `out` of `2^n` entries |
| `multilinear_eval_impl cur len point n` | `multilinear_eval cur point`, folding `cur` in place |
| `selector_point_impl sel len out` | `out == selector_point sel len`, `len < 64` |
| `padding_weight_impl point len n` | `padding_weight point n`, `len < 64` |
| `powers_impl base count out` | `out == powers base count` |
| `log2_ceil_impl v` | `log2_ceil v` |
| `log2_strict_impl v` | `ok = false` for `None`, else `ok` and `log = k` for `Some k` |

A bit of a word, `U64.rem (U64.shift_right n k) 2uL`, is `nbit n k` through `nbit_div` (`nbit n k = (n / 2^k) % 2`,
by induction with `division_multiplication_lemma`). `padding_weight` and `selector_point` take fewer than 64
coordinates so the shift is defined; the verifier's points are shorter. `log2_strict_impl` halves while even and
tests for 1 (the spec's `is_pow2`), then takes the bit length; it does not use `v & (v - 1)`, which would need a
lemma about `logand`. `powers_impl` keeps `powers = prefix written ++ powers_from acc`.

From scratch in a private cache: spec 0.5 s, code 15.8 s.

#### Design

- The kernel and the fold compute `v (1 + r)` and `a (1 + r) + b r` as the Lean statement does: two products per
  entry. The Rust and the Low* port use one (`v + v r`, `a + r (a + b)`), which equals the spec only by
  distributivity, and the field laws are not proved yet. No `Scaled` tables either: not tried; the Pulse
  version is already faster than the Low* one with tables (below).
- Both work in place: the kernel writes `out[h + t]` before `out[t]`; the fold reads `2i, 2i + 1` and writes `i`,
  which never clobbers a pair still to be read. The caller copies the table into `cur` (the Low* function copies
  it itself).

#### Tests and benchmark

`test/multilinear_test.zig` with `test/multilinear_pulse.c` (the Pulse C in `dist-multilinear/`) and
`test/multilinear_lowstar.c` (`dist/lowstar/LeanVm.c`). Inputs mix zero, one, all ones, single bits and random
elements:

- 200,000 random cases of length 0 to 40: `dot`, `eq_eval`, `index_mle` equal Low*; `prod` equals a chain of Low*
  products.
- `eq_kernel`: 3,000 random points of 0 to 12 coordinates, every entry equal.
- `multilinear_eval`: 3,000 random tables of `2^0` to `2^12` entries equal.
- 100,000 random cases, 0 to 63 coordinates, words from small, powers of two, powers of two less one and random:
  `padding_weight` (word at most `2^len`, Low*'s precondition), `powers`, `log2_ceil`, `log2_strict` equal Low*;
  `selector_point` equals the bits directly (Low* has no such entry). Edge cases: `log2_strict 0`, `2^63`;
  `log2_ceil` of 0, 1, `2^64 - 1`.

Run:
```
nix develop ~/.config/nix-darwin#zig --command zig test test/multilinear_test.zig test/multilinear_pulse.c \
  test/multilinear_lowstar.c -I c -I $H/c -I $KRML/include -I $KRML/krmllib/dist/minimal -lc -O ReleaseFast
```

At `2^16` entries, best of 50, M2 Pro, ns per entry, two runs: `eq_kernel` Pulse 5.11 / 4.43, Low* 5.78 / 5.14;
`multilinear_eval` Pulse 4.73 / 4.04, Low* 5.78 / 5.08 (the Low* figure includes its copy of the table). Pulse is faster with twice the products: PMULL.

#### What did not work, and what fixed it

##### A loop's lemma conclusion did not reach the postcondition
`kernel_step_impl` ended with a lemma call whose conclusion is the postcondition; the postcondition still failed.

1. The invariant used a local `r1 = eadd one r` and the lemma got the erased `prev`: failed.
2. The invariant on `eadd one r` and the lemma on `Seq.slice vout 0 h` directly: failed the same way.

Fix: bind the loop's exit counter (`with vt. assert (R.pts_to t vt)`), assert `vt == h`, call the lemma, and assert
its conclusion after it. The same three lines fixed `fold_impl` at once.

##### A slice in an `ensures` needs its bound restated
`Seq.slice vout' 0 (2 * h)` in `kernel_step_impl`'s postcondition was ill-typed: the `requires` bound is not in
scope there. Fix: restate `2 * h <= Seq.length vout` in the `ensures`.

##### Doubling a power of two
The outer kernel loop could not show `h <= length` or `2 h <= length`. Fix: `h <= Seq.length vo` in the invariant,
and `pow2_le_compat n (k + 1)` and `pow2_double_mult k` in the body.

##### `A.length` is ghost
`let mut h = SZ.uint_to_t (A.length cur)` failed: a ghost term in code. Fix: the caller passes `len`.

The second batch (bits, padding, selector, powers, logarithms) verified on the first attempt.

## Ring switching: notes

`spec/LeanVm.Spec.RingSwitch.fst` transcribes `ringMapWidth`, `frobenius8`, `ringPsi`, `ringTarget`,
`ringCoefficients`, `ringWeight` and `ringSwitch` from the Lean statement (`LeanVmVerifier.lean`, "Ring switching").
`code/LeanVm.RingSwitch.fst` implements the field kernels in Pulse, each proved equal to its spec function, and
`ring_switch_impl`, proved equal to `run (ring_switch point s)` as `LeanVm.Sumcheck.sumcheck_impl` is to its program.

### What is proved

| Function | Proved to return |
| --- | --- |
| `squarings_impl v n` | `squarings v n` (`n` squarings) |
| `frobenius8_impl v p`, `p <= 8` | `frobenius8 v p` |
| `ring_psi_impl value g n` | `ring_psi value vg` |
| `ring_images_impl s ns g ng images` | writes `ring_images vs vg` (`ringPsi` of each slice) |
| `ring_target_impl s ns f g ng images`, `f` of 8 | `ring_target vs vf vg` |
| `coefficient_row fp powers out base` | one row of `ringCoefficients` and the next Frobenius powers |
| `ring_coefficients_impl f g powers out`, 8 and 8 | writes `ring_coefficients vf vg` (64) |
| `weight_term c frob rp n` | `weight_product c vfrob vrp`, and `frob` squared |
| `ring_weight_impl r rp n cs nc frob` | `ring_weight vr vrp vcs` |
| `sample_into st meta dst n` | `samples s n`: the `n` challenges and the state after them |
| `ring_switch_impl ... point` | `ran (ring_switch point vsl) s ok ...`: succeeds exactly when the run does, ends in its state; on success the target is the run's, and the run's weight at every `r'` is `ring_weight point r' coeffs` |

Spec lemmas: `run_sample_challenges` (`run (sample_challenges n) s == Some (samples s n)`), `samples_split`,
`run_ring_switch` (the grind, sixteen samples, the result).

The weight is a function of the opening point in the Lean; the code returns its 64 coefficients, and
`ring_weight_impl point r' 64 coeffs` evaluates it. `ring_switch_impl` takes the point as a ghost argument only to state
that. `sample_challenges` is defined here (`sampleChallenges`); it can move to `LeanVm.Spec.Program`.

### Design choices

- Lists are `Seq.seq`. Each Lean left fold is a recursion that carries the fold's accumulator (`ring_psi_from`,
  `ring_target_from`, `ring_coefficients_from`, `weight_product`, `ring_weight_from`), so a loop invariant states
  "the spec equals the fold of what is left from the current accumulator", as `LeanVm.Sumcheck.horner` does.
- `frobenius8` is `8 p` squarings through `esq`, an opaque alias of `e_square`, as the Rust computes it and the Lean's
  doc comment says. The Lean defines it as the field power `value ^ 2 ^ (8 p)`; that the two agree is the Lean
  statement's fact and is not proved here.
- `ringPsi` and `ringWeight` square with `value * value` in the Lean, so the spec and the code use `emul x x` there,
  not `e_square`. The Low* port uses `e_square`; the differential tests agree.
- `List.getD`, `List.take`, `List.drop` and `List.zip` (which stops at the shorter list) are transcribed as
  `get_d`, `take`, `drop` and `weight_product`'s stop condition.
- `gen` (`eOfNat 2 = E::new(2, 0)`) and `batch_grinding_bits` (13) are defined in the spec module.
  No multilinear helpers were needed; `poly_eval` is `LeanVm.Spec.Sumcheck`'s and its loop is `LeanVm.Sumcheck.horner`.
- Scratch arrays (`images`, `powers`, `frob`) are the caller's, as in the Low* port.

### Tests

`test/ringswitch_test.zig` with `test/ringswitch_pulse.c` (the extracted Pulse C, `dist-ringswitch/LeanVm.c`) and
`test/ringswitch_lowstar.c` (the Low* C in `dist/lowstar`), random inputs with zero, one, all ones and single bits mixed
in: `frobenius8` 100,000 (p from 0 to 8), `ring_psi` 100,000, `ring_target` 10,000 (64 slices), `ring_coefficients`
10,000, `ring_weight` 10,000 (0 to 32 point coordinates, 64 coefficients), and `ring_switch` from a fresh
transcript on 200 random cases (empty, nonce-only and 4-scalar streams; in half the cases the nonce is searched until
the 13-bit grind passes): 80 accept and agree on the target, the 64 coefficients, the next sample and the scalars read;
120 reject on both. All agree. The Pulse unit extracts with `LeanVm.Transcript.init` and `sample` as extra entries for
the test.

Run with the include paths of the Makefile's `test` target, `-I dist-ringswitch` first.

A negative check: changing `squarings_impl`'s postcondition to `n + 1` squarings fails verification (Error 19).

### Problems, attempts and fixes

#### `total` is a keyword
1. A parameter named `total` in `ring_weight_from`: a syntax error at the parameter.

Fix: `sum`.

#### The squaring loop's measure timed out
1. `x := e_square vx` with `esq_spec vx` in the body: the decreases check timed out, the refinement of `e_square`
   (`is_emul` and its remainders) in context, as NOTES.md describes for `e_mul`.

Fix: call `esq`, the opaque alias, in the code.

#### `gen` extracted as an uninitialized global
1. `let gen : e = { ... }`: Custard warned that the global would be read uninitialized and the C did not compile.

Fix: `inline_for_extraction`, as `zero` and `one` are.

#### The coefficient step lemma did not prove
1. `Seq.init` with lambdas written in both the definition and the lemma: the solver treats the two lambdas as
   different functions (NOTES.md, "The solver could not unfold a spec program's lambdas"). The code's postcondition
   with a lambda over an erased sequence also failed to typecheck (`GTot` in a `Tot` lambda).

Fix: named `scale_row`, `frob_row` and `square_row`, used in the definitions, the lemmas and the code.

#### `grind`'s ghost state was not inferred
1. `T.grind st meta stream slen off 13ul`: unresolved uvars.

Fix: pass the state, `#_ #_ #_ #_ #_ #s` (NOTES.md, Pulse).

#### `coefficient_row`'s postcondition was ill-typed
1. `Seq.slice vout' base (base + 8)` with only `length vout' == length vout` in scope.

Fix: restate `base + 8 <= length vout` before it in the postcondition, and `A.pts_to_len out` in the loop for
`SZ.fits (base + b)`.

## Leftovers: stack offsets, placements, the bytecode's value

Finishes `LeanVm.Layout` and `LeanVm.Bytecode`. Verified in a private cache (`obj-leftovers`), extracted to
`dist-layout/` and `dist-bytecode/`.

### What is proved

| Function | Proved to compute |
| --- | --- |
| `Layout.stack_offsets_impl sizes n top offsets` | `S.stack_offsets (nats32 sizes) == (nats64 offsets', log)`, for sizes at most `top < 64` and `n 2^(top + 1) <= 2^64` |
| `Layout.placements_of_impl kappas n sizes offsets committed variables index` | for every column `c < n`, the three arrays hold `fst (S.placements_of kappas)[c]` (zeros for `None`), and the result is `snd (S.placements_of kappas)`; kappas at most 36, `n <= 2^16`; `sizes`, `offsets` scratch |
| `Bytecode.bytecode_value_impl words len point n cur` | `M.multilinear_eval (words_e words) point`, for `len = 2^n`; `cur` scratch of `len / 2` |
| `Bytecode.computed_bytecode_value_impl ... value` | `computed_bytecode_value words point value` |

`eq_above` and `stack_point` are as before.

Spec changes:

- `LeanVm.Spec.Layout` now uses `LeanVm.Spec.Multilinear`'s `selector_point`, `eq_eval`, `nbit`, `e_of_bit` and
  `log2_ceil`. The local `eq_prefix`, `bit_length` and `log2_ceil` are gone; `bit_of sel k` is
  `e_of_bit (nbit sel k)`, and the code's `bit` is `LeanVm.Multilinear.bit_e`.
- `LeanVm.Spec.Layout` gains `placements_of` and `column_kappas` (Lean `placementsOf`, `columnKappas`) with the
  constants they use: `keccakSlotOf`, `keccakSlot`, `keccakOutputColumns`, `globalColumnBases`, `keccakCommitted`.
  The Lean finds `KECCAK`'s columns by name; `keccak_in = 15`, `keccak_out = 40`, `keccak_cnt = 65` and
  `keccak_width = 92` are those names' indices, written as numbers. `keccak_slot_closed` evaluates the definitions
  to a closed form (`assert_norm` on the constants, induction for the rest).
- `LeanVm.Spec.Bytecode` uses `LeanVm.Spec.Multilinear.multilinear_eval`; `bc_fold_pairs`, `bc_fold_all` and
  `bc_multilinear_eval` are gone. `words_e` names the `words.map ofK` that was a lambda.

### Design

#### Stack offsets

The code does not sort. It places blocks size by size from `top` down, each size's blocks in index order, as the
Low* port does. In the spec that order is `enum_below sizes n (top + 1)`, a concatenation of `blocks_of` lists.
`enum_is_order` proves it equals `sort_order`: it is sorted by `before` (`sorted_enum`), and each index occurs in
it once (`count_enum` against `count_range`), so `sort_order_unique` applies. The loops are proved against
`fold_left place` over what is left to place (`rest`), so each step is one unfolding of the fold.

The 64-bit total: `weight` is the sum of `2^size` over a list, `fold_place` shows the fold's total is the start plus
the weight, and `weight_enum` bounds the whole enumeration by `n 2^(top + 1) - n`. The loop invariant carries
`run + weight (rest) + n <= n 2^(top + 1)`, which leaves room for every addition. The bound is loose by a factor of
two (the true total is at most `n 2^top`), which costs one bit of the precondition and keeps the induction simple.

`log2_ceil` is `LeanVm.Multilinear.log2_ceil_impl`.

#### Placements

`placements_of_impl` gathers the block columns' sizes into `sizes` (`gather_sizes`), stacks a prefix of `sizes`
and `offsets` lent through hacl-pulse's `Hacl.Impl.Sub`
(https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/lib/Hacl.Impl.Sub.fst#L63-L140),
then writes each column. A block column's offset is `offsets[j]`, `j` the number of block columns below it
(`idx_block`: Lean's `blockCols.idxOf c` is that count). A slot column's index is `offsets[4] + slot 2^kappa`;
column 4 (`q_keccak`) is the fifth block column, since every column below 66 is one (`blocks_low`). Every offset is
at most the total (`fold_place_le`), so with kappas at most 36 and `n <= 2^16` an index stays below `2^53 + 63 2^36`.

The column classification is the closed form: block below 66, at 80 (`free`) and from 131 (the read counts); slot
`c - 81` for 81 to 105 (input lanes); slot `50 + c - 66` for 66 to 79 (the spare slots); output lane 106 to 130.

`column_kappas` has a spec only. The tests build the kappas with the Low* `kappa`.

#### The bytecode's value

The code folds as the Lean does. The first coordinate folds the words straight into `cur` (`first_fold`), and a pair
of zero words gives `zero` without products; `LeanVm.Multilinear.multilinear_eval_impl` folds the rest
(`multilinear_eval_tail`: folding the first coordinate and then the tail is the whole fold). The zero shortcut
needs `emul zero x == zero` (`emul_zero`: both unreduced coefficients of the product have no terms, so by
`rem_unique` both remainders are the zero word) and `eadd zero zero == zero`.

The Rust (`Bytecode::evaluate`) and the Low* port sum the words against an eq table in blocks of `2^14`. That
equals the fold only through distributivity and associativity of the field product, which are not proved yet
(`NOTES.md`, Status). Proving those laws is the way to the block-sparse algorithm.

The fold is still faster than the Low* block-sparse code, from PMULL and the zero shortcut. Best of 11, M2 Pro,
programs from the test vectors' generator:

| Words | Pulse fold | Low* sparse |
| ---: | ---: | ---: |
| 2^14 | 50 us | 180 us |
| 2^17 | 401 us | 811 us |
| 2^20 | 3344 us | 5933 us |

#### Merkle helpers

`bc_byte_of`, `bc_store_word`, `bc_store_words_step`, `bc_store_words` and `bc_hash_prefix` are gone;
`fiat_shamir_iv_impl` calls `LeanVm.Merkle.store_words` and `hash_prefix`, which have the same signatures.

### Tests

Layout (`test/layout_test.zig`, `test/layout_pulse.c`, `test/layout_lowstar.c`):

- `eq_above`, `stack_point`: 200,000 random cases each against Low*, as before.
- `stack_offsets` against a copy of the Rust's sort (`order.sort_by_key((Reverse(size), index))`): 100,000 cases,
  0 to 300 blocks, `top` 0 to 40, sizes drawn from a narrow range so ties are common. Offsets and log agree.
- `stack_offsets` against the Low* stacking (`place_sizes` over its kind-0 columns): 20,000 random shapes (memory
  log 1 to 30, bytecode log 0 to 30, table heights 0 to 30, `KECCAK` at least 9). Offsets and `log2_ceil` of the
  total agree.
- `placements_of` against Low* `build_placements`: the same 20,000 shapes, every column's committed flag, window
  and index, and the floored log.
- `placements_of` against the four Rust `build_layout` vectors (`lowstar/layout_vectors.zig`), heights
  from the Low* `table_heights`.

Bytecode (`test/bytecode_test.zig`), added to the IV and validity tests:

- The four Rust vectors' values (`lowstar/bytecode_vectors.zig`, point drawn after the program as
  `gen/` does); `computed_bytecode_value_impl` accepts each value and refuses it with one bit flipped.
- 2,000 random tables against Low* `evaluate`: dense, sparse and all-zero words; `2^0` to `2^12` entries, and every
  hundredth case `2^13` to `2^18` (across the Low* block boundary at `2^14`); point coordinates zero, one or random.

Run (`dist/lowstar/LeanVm.c` from `make` is needed):

```
H=$HOME/.cache/lodestar-lowstar/hacl-pulse-635c0d27; K=$HOME/.cache/lodestar-lowstar/karamel; P=$PWD
nix develop $HOME/.config/nix-darwin#zig --command zig test -O ReleaseFast -lc --dep vectors \
  -Mroot=test/layout_test.zig -cflags -I$P/c -I$H/c -I$K/include -I$K/krmllib/dist/minimal -- \
  test/layout_pulse.c test/layout_lowstar.c -Mvectors=lowstar/layout_vectors.zig
nix develop $HOME/.config/nix-darwin#zig --command zig test -O ReleaseFast -lc --dep vectors \
  -Mroot=test/bytecode_test.zig -cflags -I$P/dist-bytecode -I$P/dist -I$P/c -I$H/c -I$K/include \
  -I$K/krmllib/dist/minimal -- test/bytecode_pulse.c test/bytecode_lowstar.c \
  -Mvectors=lowstar/bytecode_vectors.zig
```

Extraction:

```
fstar ... --codegen C --custard_unit LeanVm --custard_monomorphize_types true --custard_norm_budget 100000000 \
  --custard_entry LeanVm.Layout.eq_above --custard_entry LeanVm.Layout.stack_point \
  --custard_entry LeanVm.Layout.stack_offsets_impl --custard_entry LeanVm.Layout.placements_of_impl \
  -o dist-layout/LeanVm.c code/LeanVm.Layout.fst
fstar ... (same flags) --custard_entry LeanVm.Bytecode.fiat_shamir_iv_impl \
  --custard_entry LeanVm.Bytecode.valid_encoding_impl --custard_entry LeanVm.Bytecode.bytecode_value_impl \
  --custard_entry LeanVm.Bytecode.computed_bytecode_value_impl -o dist-bytecode/LeanVm.c code/LeanVm.Bytecode.fst
```

Negative checks: `stack_offsets_impl`'s postcondition with `log + 1`, and `placements_of_impl` flooring at 15
instead of 16, both fail verification (Error 19).

### Not done

- The block-sparse evaluation, which needs the field laws (above).
- `column_kappas` in code, the table heights (`log2Ceil rows` floored), and `buildLayout`'s checks.
- The Lean's doc comment on `placementsOf` says the committed columns are "`101` of `165`". Its own definitions
  give 158 columns (5 framework, then tables of 13, 13, 7, 14, 14 and 92), of which 133 are committed: 94 block
  columns and 39 slot columns (25 input lanes, 14 spare), with 25 output lanes uncommitted. The Low* tables agree
  with the definitions. The comment, not the definitions, looks stale.

### Problems, attempts, fixes

#### `sorted_enum`: the cross-list order was not found
1. `forall_intro` of `count_blocks` and `count_enum`, then `sorted_append`: its precondition, `before x y` for every
   `x` in the first list and `y` in the second, failed.

Fix: a two-argument `aux` lemma calling both count lemmas at `x` and `y`, introduced with `forall_intro_2`.

#### `table_kappas` termination
1. Recursion on the third argument with the default measure: F* compared the first argument.

Fix: `decreases widths`.

#### `keccak_slot_closed`: `c - 66` is not a `nat`
Fix: call `idx_of_opt_range` only when `c >= 66`.

#### `fold_place_le` did not prove
1. The ensures destructured the fold's pair (`let (o', r') = ...`) inside a quantifier: "Failed to prove `i >= 0`" and
   the bound itself failed.

Fix: `fst`/`snd` and a named `all_le` predicate; one step as `place_le`, which calls `lemma_index_upd2` only for
`i <> h`.

#### `offsets_small`
1. The ensures indexed the offsets without their length in scope: ill-typed.
2. `assert_norm (pow2 37 * 65536 == pow2 53)` timed out.

Fix: state the length first in the ensures; `assert_norm` each power of two as a numeral.

#### `write_placements`: one loop body for every kind of column
1. All three cases in the loop body: timed out, reported as "`SizeT.fits 106`".
2. The slot and its index in `slot_of` and `slot_index` (pure, `inline_for_extraction`): the same timeout.
3. One column per function call (`write_column`), with `exists* b v i` and the arrays as `Seq.upd` of them in the
   ensures: "Cannot check relation with uvars".
4. Writing values computed in the branches once after them: the same uvar error.

Fix: the index in its own function (`column_index`, three returns); `write_column` writes once and its ensures name
the new arrays and say `bc' == Seq.upd bc c (Seq.index bc' c)`, discharged with `Seq.equal` after the writes. The
loop's invariant is a predicate, `placed`, advanced by `placed_step`.

#### `column_index` needed `cnt <= 2^16`
Fix: `blocks_le`: there are at most as many block columns as columns.

#### `emul_zero`: the zero coefficients timed out
1. `pmul_zero` on both products: the sums of products still failed.

Fix: `padd_get` at each sum, and `conv_def` with a named function (`zf`) so the solver sees one function in both
lemmas (NOTES.md, "The solver could not connect `conv` to a hand-written sum").

#### `first_fold`: index bounds and the zero test
1. Reading `words[2i + 1]`: "`SizeT.fits (2 i)`" timed out.

Fix: `A.pts_to_len words` and `SZ.fits_lte`; the zero test and the products in a pure function (`fold_words`) whose
refinement is the pair's value, so the Pulse body carries no field lemmas.

#### `bytecode_value_impl`
1. Calling `multilinear_eval_impl` on `cur`: its length precondition failed.

Fix: `fold_pairs_index` for the folded table's length.

#### Downstream modules in a private cache
1. `fstar code/LeanVm.Lib.fst`: Error 247, `Lib`'s checked file not written, as `LeanVm.Spec.Program` had changed
   under another agent and F* does not write stale dependencies' checked files.

Fix: verify every module in the Makefile's order, one call each.

## WHIR spec: notes

`spec/LeanVm.Spec.Whir.fst` now transcribes `whirLevels`, `verifyWhir`, `commitStack` and `verifyStackedOpening`
(`LeanVmVerifier.lean` 1610-1711), with unfolding lemmas for every program in the module. Verified in a private cache
`obj-whirspec`, about 10 s.

### Design

- `read_commitment` and `query_openings` are `LeanVm.Spec.Program`'s: they appeared there (with
  `run_read_commitment`) while this work was in progress, so the module does not define its own.
- Every continuation is a named function (`fold_after_u0` ... `fold_after_beta`, `rounds_after_round`,
  `queries_after_sample`, `challenges_after_sample`, `ood_after_*`, `final_after_*`, `nonfinal_after_*`,
  `level_after_folds`, `whir_after_config`, `commit_after_config`, `stacked_after_*`). Recursive programs are
  mutually recursive with their continuation under a lexicographic measure, as `sumcheck` is.
- `whir_levels` passes its own recursive call, partially applied (`whir_levels ... (index + 1) rest`), to the level
  as `next`. A non-final level ends with `next (glue_level ...)`, the Lean's tail call, so the program has the Lean's
  shape and no reassociated binds.
- A level after its fold rounds is split into `final_level` and `nonfinal_level`, each with its own unfolding lemma.
- `queryWeights` is computed after the openings, not before: a pure `let`, the same value.
- Shared stand-ins: `nmin` is now `LeanVm.Spec.Multilinear.min`; `eq_eval`, `dot`, `powers`, `multilinear_eval` are
  the multilinear module's. The `eq(z, ·)` weights are the partial application `ML.eq_eval z`, not a lambda.
  `sample_challenges`, `get_d`, `take`, `drop`, `sub`, `lift_option`, `of_k` stay local: no shared module has them.

### Lemmas

`fold_round_unfold`, `fold_rounds_unfold`, `fold_rounds_zero`, `fold_upto` with `fold_rounds_split` and
`fold_rounds_done` (as `rounds`, `sumcheck_split`, `sumcheck_done`), `sample_challenges_unfold`/`_zero`,
`sample_queries_unfold`/`_stop`, `read_ood_unfold`, `final_level_unfold`, `nonfinal_level_unfold`,
`whir_levels_unfold`/`_nil`, `verify_whir_unfold`, `commit_stack_unfold`, `verify_stacked_opening_unfold`.
Each states the run as the runs of the program's steps in turn, nested `match`es, as `round_poly_unfold` does.

### Problems

#### The private cache had a stale `LeanVm.Spec.Program`
`Program.fst` changed after `obj` was written. F* rechecked it in memory on every run of the module, but refused to
write the module's own checked file (Error 247).

Fix: check `Program`, `Sumcheck` and `Multilinear` into `obj-whirspec` explicitly first.

#### `final_queries_ok` stopped proving termination
After `nmin` became `ML.min` (no change to `final_queries_ok` itself), `length (tail queries) << length queries`
timed out. The `fold_row ... = novel_eval ...` hypothesis from the `&&` brings recursive definitions in, which the
solver unrolled.

1. `#restart-solver` before it: proved, but only hides the cause.
2. The check bound with `let ok = ... in ok && ...`: same timeout.

Fix: `--fuel 0 --ifuel 0` around the definition.

#### An rlimit that was not needed
`final_level_unfold` and `nonfinal_level_unfold` were first written under `--z3rlimit 40`, copied from
`round_poly_unfold`. Both prove at the default; removed.

### The query step ran Z3 for 16 minutes
1. One Pulse function for the whole query, rlimit 300: Z3 at 98% for 16 minutes, stopped by hand.

Fix: three pieces. `run_query`, a pure lemma for what `run` does on a query over the flat layout; `open_flat_phase`, a
Pulse function for one flat phase against a root view; and a thin `query`. Then four small problems in turn: the
phase loop's postcondition had not stated that the node buffer keeps its length; the loop checks against the
phase's declared shape while the spec uses the commitment's (equal unless the phase is empty, `all_open_shape`);
`SZ.sizet_to_uint64` only gives its value modulo `2^64`, so the height needed a bound; and `unsub_id` must name the
sub-array's bounds with the same terms `sub` produced, or Pulse cannot find the receipt.

### `phase_ok` inside quantifiers swamped the solver
`openings_step` timed out, even on lengths, because every phase's bounds came along. Fix: `phase_ok` and
`phase_at` opaque to SMT, revealed in `phase_bounds`.

## Merkle and openings: differential tests

`test/merkle_test.zig` runs the Pulse `LeanVm.Merkle` and `LeanVm.Openings` C against the Low* C.

| Pulse | Low* |
| --- | --- |
| `open_one_impl` | `path_root`, then `bytes_equal` with the root |
| `all_open_impl` | `roots_match` (positions from `indices`) |
| `Transcript.init`, `commit`, `query`, `sample` | `init` (checked), `next_scalars` 2 + `Whir.store_root`, `merkle`, `sample` |

### Extraction

The C is `dist-merkletest/LeanVm.c`, checked in `obj-merkletest` (a copy of `obj`; every module was already cached,
so extraction took about a second):

```
F=$HOME/.cache/lodestar-lowstar/fstar-nightly/fstar/bin/fstar.exe; H=$HOME/.cache/lodestar-lowstar/hacl-pulse-635c0d27
$F --cache_checked_modules --cache_dir obj-merkletest --odir obj-merkletest --include spec --include code \
  --include $H/lib --include $H/spec --include $H/code/hash --include $H/obj/cache \
  --already_cached 'Prims,FStar,Pulse,PulseCore,Hacl,Spec' --ext optimize_let_vc --warn_error -321 --warn_error @247 \
  --codegen C --custard_unit LeanVmMerkleTest --custard_monomorphize_types true --custard_norm_budget 100000000 \
  --custard_entry LeanVm.Merkle.open_one_impl --custard_entry LeanVm.Merkle.all_open_impl \
  --custard_entry LeanVm.Openings.commit --custard_entry LeanVm.Openings.query \
  --custard_entry LeanVm.Transcript.init --custard_entry LeanVm.Transcript.sample \
  -o dist-merkletest/LeanVm.c code/LeanVm.Openings.fst
```

### Running

```
H=$HOME/.cache/lodestar-lowstar/hacl-pulse-635c0d27; K=$HOME/.cache/lodestar-lowstar/karamel
nix develop $HOME/.config/nix-darwin#zig --command zig test test/merkle_test.zig test/merkle_pulse.c \
  test/merkle_lowstar.c -I c -I $H/c -I $K/include -I $K/krmllib/dist/minimal -lc -O ReleaseFast
```

About 9 s. Needs `dist/lowstar/LeanVm.c`.

### Trees

Trees are sparse. Leaves are Keccak-256 of their words little-endian, and parents are Keccak-256 of left || right.
The nodes on the queried paths are real hashes, and every other subtree is a random digest. A verifier cannot tell
the difference, and heights run to 32 (most 0 to 8, some to 20). Widths run from 0 to 64.

### Results

No accept/reject disagreement in 77,090 cases.

| Test | Cases | Both accept | Both reject |
| --- | ---: | ---: | ---: |
| `open_one`: honest, leaf word, sibling byte, position low bit, position high bits, height ±1, width ±1, root byte | 37,015 | 8,050 | 28,965 |
| `all_open`: 0 to 16 openings; honest, leaf word, sibling byte, position, root byte, a path of another tree | 10,919 | 2,200 | 8,719 |
| `commit` then `query`, 1 to 3 roots, up to 8 phases, 21 mutation kinds | 29,156 | 6,010 | 23,146 |

On a full run the two sides also agree on the scalars read, the next sample and every phase's leaf offset.

The `commit`/`query` mutations: a leaf word, a sibling byte, a phase index, a query position, a position changed in
both the index and the query (low bits, high bits), another tree's path, a query against another committed root,
the phase height or width ±1, the committed height or width, the phase count ±1, the query count ±1, an empty phase
(count 0, any height and width, no positions), an empty phase against a non-empty query, a phase offset, a bit of a
root scalar, a stream cut short, and fewer phases than queries.

The mutations that are still accepted are accepted by both sides and are expected:

- Position bits above the height. Neither side reads them, and the spec's `climb` does not either (`open_one`
  4,000 and `commit`/`query` 1,450 accepts).
- Empty phases accept any height and width (`count = 0 || ...` on both sides).
- Width 0 makes every leaf the same hash, so swapped siblings and other trees' paths can still climb to the root.
- A changed committed shape or a flipped root scalar is accepted when no non-empty query uses that root.

#### Differences found

1. **Phases of more than 256 openings.** The Low* `merkle` rejects them (`max_queries`, `MerkleOpeningShape`).
   `query` and the spec have no cap. With an honest phase of 257 openings at height 9, Pulse accepts and Low*
   rejects; at 256, both accept. The test asserts this.
2. **A stream cut short in the middle of a root.** Both reject at the same step, but the Low* `next_scalars` has
   already consumed the one scalar it found (offset 1). The Pulse `read_many` checks the length first (offset 0).
   A rejected proof's transcript is never used, so the test compares the transcript only after a full run.

#### Not covered

- Layouts outside the arrays, height above 32 or width above 64. They break the `flat_ok` precondition of `query`,
  so the Pulse side cannot be called; the Low* side checks them at run time (`fits`). The test skips 750 mutated
  cases for this reason.
- A query of a root index that was not committed. `query` rejects it (`i >= nr`); the Low* `merkle` takes the root
  bytes directly and has no index.
- More than 8 phases (the Low* `proof_live` bound).

## Field laws: notes

`spec/LeanVm.Spec.FieldLaws.fst` proves the field laws for the implemented operations. Every law about words or E
records is an equality, obtained through `rem_unique`: both sides are remainders of the same polynomial. No admit,
assume or lax. Verified with the command in the task, cache `obj-fieldlaws`.

### What is proved

Polynomials (`Spec.CarryLess` products):

- `conv_assoc`: `conv (pmul a b) c k == conv a (pmul b c) k`, and `pmul_assoc` as `peq`.
- `pmul_comm` (from `conv_comm`), `pmul_add_left`, `pmul_add_right` as `peq`; `conv_add_l` (the range bound of
  `conv_add_left` discharged); `conv_x_left`, `conv_x_right`: a factor of `x` moves to the index.
- Congruence and multiplication: `cong_mul_right_by` (`cong_by p q t ==> cong_by (pmul p r) (pmul q r) (pmul t r)`),
  `cong_mul_left_by`, and the `cong` versions `cong_mul_right`, `cong_mul_left`; also `cong_sym`, `cong_add2`,
  `rem_cong`, `rem_padd`.

K, as equalities of words:

- `k_mul_comm`, `k_mul_assoc`, `k_mul_xor_right`, `k_mul_xor_left` (distributivity over `U64.logxor`),
  `k_mul_one` and `k_mul_one_right` (with `1uL`), `k_mul_zero` and `k_mul_zero_right` (with `0uL`),
  `k_square_mul`.

E, as equalities of records:

- `e_mul_comm`, `e_mul_assoc`, `e_mul_add_right`, `e_mul_add_left`, `e_mul_one`, `e_mul_one_right`, `e_mul_zero`,
  `e_mul_zero_right`, `e_square_mul` (`e_square a == e_mul a a`).
- The opaque aliases: `emul_comm`, `emul_assoc`, `emul_add_right`, `emul_add_left`, `emul_one`, `emul_zero`,
  `e_square_emul` (`e_square a == emul a a`).
- Underneath, on unreduced pairs: `et` (the schoolbook product before reduction, `is_emul p q r` is
  `ered (et p q) r`), with `et_comm`, `et_assoc`, `et_add_right`, `et_cong_left`, `et_cong_right`.

Powers, for an addition-chain inverse:

- `kpow a n` by repeated `k_mul`: `kpow_add` (`kpow a (m + n) == k_mul (kpow a m) (kpow a n)`) and `kpow_mul`
  (`kpow (kpow a m) n == kpow a (m * n)`).
- `epow a n` by repeated `emul`: `epow_add` and `epow_mul`, the same two laws.

Not proved: `e_add` and `eadd` commutativity (not asked; removed, see below), and inverses themselves.

### Design

Associativity is a double sum swapped: coefficient `k` of `(a b) c` is the sum over `j` and `i` of
`a_i b_(j-i) c_(k-j)`; swapping the sums and shifting the inner one by `i` gives `(a (b c))_k`. The reduction only
enters through congruence, so `k_mul_assoc` is `conv_assoc` plus `cong_mul_right`/`cong_mul_left` and
`rem_unique`. hacl-pulse's `Spec.GF128.Algebra` works on a computed reduction instead and moves shifts between
operands; its plan (distributivity, commutativity, then associativity) is followed, its proofs are not.

The sum lemmas used (`xsum_and_l`, `xsum_xor_f`, `xsum_shift_f`, `xsum_swap_rows`) restate hacl-pulse's over
partial applications of named top-level functions instead of lambdas, so that a lemma's conclusion and the term in
the goal are the same term. This was chosen up front because of the earlier "two textually equal lambdas" problem
in `NOTES.md`; it worked on the first run.

The E identity for associativity is checked coefficient by coefficient: both sides expand to the same eight terms
`(a_i b_j) c_l` at `k`, `k - 1` or `k - 2` (`conv_et0_left`, `conv_et1_left`, `conv_et0_right`, `conv_et1_right`).

### Problems, attempts and fixes

#### `e_mul_add_right` timed out

1. The E laws proved directly, with `e_mul a b` terms in the lemma. The first full run took 12 min 49 s and failed:
   three goals of `e_mul_add_right` were canceled at rlimit 40 after 137, 160 and 176 s. Every other goal,
   including `conv_assoc`, `et_assoc` and all the K laws, took under 4 s. Each `e_mul` term brings its refinement,
   `is_emul`, whose existential remainders and `peq` quantifiers the solver searched. (While that run sat in
   `e_mul_comm` I read a Z3 process at 9 minutes of CPU as one stuck goal; Z3 is one process for all queries, and
   `e_mul_comm`'s goals in fact took under 0.1 s.)

Fix: each E law is first proved for arbitrary records that satisfy the `ered` relations (`e_comm_core`,
`e_assoc_core`, `e_add_core`, `e_one_core`, `e_zero_core`), with no `e_mul` in the query; the `e_mul` lemma only
calls `e_mul_ered` and the core. `e_add_core` also calls `epeq_sym` where `ered_peq` takes the `epeq` in the
other direction. After the change every E goal takes under 0.1 s.

#### `e_add_comm` looked stuck

1. `e_add_comm` through `kpoly_inj`: progress stopped after its fifth goal for several minutes, and I removed it
   and `eadd_comm` (the task does not ask for addition laws). The log of that run, read afterwards, shows all five
   goals succeeded in under 0.4 s and no error for it: the wait was F* outside the solver (see Cost), not a hang.
   It was not restored.

#### `kpow_add` timed out with fuel 1

1. `kpow_add` by induction with fuel 1: one goal was canceled at rlimit 40 after 44 s and the `m - 1 : nat` check
   failed. Each unfolding of `kpow` adds a `k_mul` term and its refinement.

Fix: `kpow_zero` and `kpow_succ` (and the E versions) state the unfolding; the inductions run with `--fuel 0`.

#### `m * (n - 1)` is not known to be a `nat`

1. `kpow_add a m (m * (n - 1))` inline: the nonlinear subtyping check failed.
2. `nat_times_nat_is_nat` and `distributivity_add_right` inline, with `--ifuel 0`: still failed; with `--ifuel 1`
   `kpow_mul` passed with one 16 s goal, and `epow_mul` (then over `e_mul`) still failed, including `n - 1 : nat`.

Fix: the arithmetic in its own lemma `mul_succ`, outside any field facts, and `epow` defined over `emul` rather than
`e_mul`, so no refinement enters the induction. All goals then take under 4 s.

### Cost

The full module takes about 7 min of wall time on an M2 Pro, of which about 25 s is SMT queries. The rest is F*
outside the solver: a partial `--timing` profile shows `k_mul_comm` at 1 s, `k_mul_assoc` at 7.7 s and
`k_mul_xor_right` at 3 s in `process_one_decl`, while their SMT goals each took under 0.2 s. Not investigated
further.

### K inverse: notes

`code/LeanVm.Inv.fst` implements `k_inv` with the Low* port's addition chain and proves it equal to
`LeanVm.Spec.Whir.kinv`. No admit, assume or lax. Verified in the private cache `obj-inv` (a copy of
`obj-fieldlaws`), extracted to `dist-inv/`.

#### What is proved

| Function or lemma | Statement |
| --- | --- |
| `k_inv a` | `r == kinv a` (`kinv_loop 63 (kmul a a) 1uL`) |
| `k_square_n x n` | `r == sqn x (U32.v n)`, `n` squarings |
| `k_chain x n y` | `r == ch x (U32.v n) y`, `x^(2^n) y` |
| `sqn_kpow x n` | `sqn x n == kpow x (pow2 n)` |
| `chain_step a m n` | `ch (t a m) n (t a n) == t a (m + n)`, with `t a n = kpow a (pow2 n - 1)` |
| `kinv_chain_kpow a` | the chain is `kpow a (pow2 64 - 2)` |
| `kinv_loop_kpow a i j m` | `kinv_loop i (kpow a (pow2 j)) (kpow a m) == kpow a (m + pow2 (j+i) - pow2 j)` |
| `kinv_kpow a` | `kinv a == kpow a (pow2 64 - 2)` |

Both sides meet at `kpow a (pow2 64 - 2)`. Everything goes through `LeanVm.Spec.FieldLaws`: `kpow_add`, `kpow_mul`,
`kpow_zero`, `kpow_succ`, `k_square_mul`, `k_mul_one_right`.

#### Design

- The chain is the Low* port's (`LeanVm.Field.fst` on the `low` branch, lines 110-120): `t2, t3, t6, t12, t24, t48,
  t60, t63`, then one squaring; 63 squarings and 8 multiplications. `kinv_chain` is the same chain over `ch` and
  `sqn`; `k_inv`'s lets have the refinements `== ch ...`, so its postcondition is `kinv_chain_kpow` and `kinv_kpow`.
- Plain F*, no Pulse. `k_square_n` is recursive on a `U32.t`, as in the Low* port, and Custard extracts it as the
  same tail-recursive C function; clang compiles it to a loop. `k_chain` is `inline_for_extraction`, so the C of
  `k_inv` is line for line the Low* port's.
- `ch` is opaque to SMT and `t` is a name for `kpow a (pow2 n - 1)`, so each chain step is one equality between named
  terms and no `k_mul` refinement enters the chain's proof.
- The inductions (`sqn_kpow`, `kinv_loop_kpow`) and the chain run with `--fuel 0 --ifuel 0` over the unfolding
  lemmas `sqn_zero`, `sqn_succ`, `kinv_loop_zero`, `kinv_loop_succ`. Exponent arithmetic is in its own lemmas
  (`chain_exp`, `last_exp`, `double_exp`, `half_exp`, `loop_exp_succ`, `loop_exp_full`). `kmul` (opaque in
  `Spec.Whir`) is revealed only in `kmul_def`.

#### Problems, attempts and fixes

##### F* ran out of memory outside the solver

1. `assert_norm (loop_exp 0 1 63 == pow2 64 - 2)` in `kinv_kpow` and `assert_norm ((pow2 63 - 1) * pow2 1 ==
   pow2 64 - 2)` in the chain: after 10 minutes F* had used 10 min of CPU, Z3 4 s, and the process's footprint was
   65 GB. I stopped it. Which of the two blew up was not isolated. (The run first rechecked `LeanVm.Spec.Whir`,
   stale in the copied cache; checked alone that takes 9 s, so it was not the cause.)

Fix: no normalization of `loop_exp` or products; only `assert_norm (pow2 1 == 2)`, with `pow2_double_mult` for
`2 pow2 63 = pow2 64` in `last_exp`, and `loop_exp_full` left to SMT.

##### The chain's proof timed out on `pow2 63 - 1 >= 0`

1. `kinv_chain_kpow` with the chain written as `let t2 = k_mul (sqn t1 1) t1 in ...` and a step lemma over
   arbitrary `tm`, `tn`: each `t` carried `k_mul`'s refinement (`is_kmul` on its polynomials), and two goals timed
   out, one of them the trivial `pow2 63 - 1 >= 0`.

Fix: `ch` opaque, the terms named `t a n`, and `chain_step` stated on them; the chain lemma is nine lemma calls and
takes 33 ms.

##### `(pow2 m - 1) * pow2 n` is not known to be a `nat`

1. `kpow_add a ((pow2 m - 1) * pow2 n) (pow2 n - 1)` in `chain_step`: the subtyping check timed out (as in the field
   laws' `mul_succ`).

Fix: `chain_exp` also states the product is `>= 0` (`nat_times_nat_is_nat`) and is called first.

#### Negative check

`k_inv`'s postcondition changed to `r == kinv_loop 62 (kmul a a) 1uL`: Error 19 at the returned `r`, 10.7 s. Restored.

#### Tests and benchmark

`test/inv_test.zig` with `test/inv_pulse.c` (`dist-inv/LeanVm.c`) and `test/inv_lowstar.c` (`dist/lowstar/LeanVm.c`,
`Lowstar_Field_k_inv`): `k_inv` agrees with Low* on 0, 1, all ones, the 64 single bits and 1,000,000 random words,
and `k_mul a (k_inv a) == 1` for each nonzero `a` (`0` for `0`). All pass.

Latency of a dependent chain `a = k_inv(a)`, 2,000,000 inverses, median of 11 alternating trials, `-O ReleaseFast`,
M2 Pro: Pulse 541.0 ns/op, Low* 646.3 to 649.0 ns/op (two runs), ratio 0.83 to 0.84. 71 dependent PMULL products
at the 7.5 ns K multiply latency account for the Pulse number.

```
H=$HOME/.cache/lodestar-lowstar/hacl-pulse-635c0d27; K=$HOME/.cache/lodestar-lowstar/karamel
nix develop $HOME/.config/nix-darwin#zig --command zig test test/inv_test.zig test/inv_pulse.c test/inv_lowstar.c \
  -I dist-inv -I c -I $H/c -I $K/include -I $K/krmllib/dist/minimal -lc -O ReleaseFast
```

Extraction, with the Makefile's `FSTAR` and `--cache_dir obj-inv --odir obj-inv`:

```
$(FSTAR) --codegen C --custard_unit LeanVm --custard_monomorphize_types true --custard_norm_budget 100000000 \
  --custard_entry LeanVm.Inv.k_inv -o dist-inv/LeanVm.c code/LeanVm.Inv.fst
```

#### Cost

`LeanVm.Inv` verifies in 5.5 s (M2 Pro); the slowest declarations are `kinv_loop_kpow` (2.6 s) and `k_square_n`
(0.9 s).

## Wire decoder: notes

`code/LeanVm.Wire.fst` decodes a proof's wire bytes into the scalar stream and the flat phase layout that
`LeanVm.Openings` reads, proved against `LeanVm.Spec.Wire.from_bytes` (the Lean `Proof.fromBytes`,
`lean_vm/LeanVM/Wire/Encoding.lean`). No admit, assume, `--lax` or `admit_smt_queries`. Verified in the private cache
`obj-wire`, extracted to `dist-wire/`.

### What is proved

`decode len b cap stream pm idx lv sb slen nph <scratch>` returns `ok` with (`decode_post`):

- `ok == (Some? (from_bytes b) && length stream <= cap)`. With `cap >= len / 16` no proof is refused for its
  stream, so `ok` is exactly `Some? (from_bytes b)`.
- On success: `stream[0, slen)` is the spec's stream; `nph <= 8`; `flat_ok pm idx lv sb nph`; and
  `openings_from pm idx lv sb nph 0` is the spec's `openings`. That is the precondition `LeanVm.Openings.query`
  takes (`s.openings == openings_from ... cur`), so the verifier's queries run on exactly the decoded openings.

Preconditions: `len` is the byte array's length and below `2^64`; `stream` has `cap` elements; `pm` at least 48
words, `idx` 2048, `lv` 131072, `sb` 2097152 bytes; the scratch arrays have the sizes in `scratch_lens`.

`max_queries` is enforced as the spec's `read_phase` enforces it: a phase whose count is above 256 is refused before
its queries are read. The test checks 256 accepted and 257 refused on every fixture.

#### The spec

Checked line by line against `Encoding.lean`: `readU32`, `readWords`, `readDigest` (as its 32 bytes),
`readCarriedSiblings`, `readPhase` (guards, `paddedLeaf`, the leading-zero guard), `readPhases`, `readProof`,
`climbLevel` (`siblingOf`, first children, `hash_pair` order), `climbLevels`, `unprunePhase`. No difference found, so
the transcription is unchanged. Added at its end, for the code: `phase_c` (a phase from an offset, as a function of
the whole input) with `read_phase_c` (`read_phase (rest_at b off)` is `phase_c`), `lift_rest`, `prepend`,
`prepend_empty`, `read_phases_step`, and `read_proof_c` (`readProof` from its parts).

### Design

#### Layout

Low* `decode(len, bytes, cap, stream, meta[48], words[133120], sib[2097152], su, sb)` and this one write the same
outputs: phase `p` is six `u32` words at `pm[6 p]` (count, height, leaf width, query offset, leaf offset, sibling
offset), the queries at `idx[io]`, query `j`'s leaf at `lv[lo + j w]` and its siblings at `sb[so + 32 j h]`, phases
back to back. Low* puts the queries and the leaves in one `words` buffer (`words[0, 2048)`, then leaves from
`words[2048]`, offsets relative to that). Openings takes them as two arrays, so `decode` does too: the C caller
passes `words` and `words + 2048`. The test checks every output word against Low* this way.

Scratch is thirteen arrays instead of Low*'s two (`su`, `sb`): splitting one array into thirteen disjoint views
would cost proof for nothing. Sizes: positions, two key lists and two node key lists 256 words each, leaves
`64 * 256`, node digests, parent digests and node siblings 8192 bytes each, per-position siblings `32 * 8192`, and
64, 32 and 512 bytes for hashing.

#### One phase

`read_phase_core` follows `phase_c`:

1. `phase_head`: count (at most 256), the queries into `idx[io]`, height, leaf and row width, the distinct positions
   into `pos` (insertion sort, then in-place run collapse, proved equal to `sort` and `dedup_by_key`), and the
   header's guards (`last_fits_impl`).
2. `phase_rows_impl`: the rows into `leaves[64 d]` padded (`read_leaves`), the leading-zero guard
   (`leading_zero`), and whether the carried siblings fit (`carried_fits`, which counts the remaining bytes down so
   every number stays below `len`).
3. `phase_out`: hash the leaves (`hash_leaves`), climb (`climb_all`), write every query's opening
   (`write_queries`).

All bytes are checked before any hashing, as the Lean reads first and hashes after (`readProof`, then
`unprunePhase`); a refused phase's partial work is never observed.

The climb stores, per level, each node's sibling (`climb_level_impl`, from the stopped agent) and then looks up
each distinct position's node at that level by a scan, exactly the spec's `path_at`: the lookup or the default digest.
Siblings go to a level-major table, slot `(l, d)` at `8192 l + 32 d`, so a level writes only above every earlier
level and the loop's frame is "everything below `8192 l` is unchanged". Each query then finds its distinct
position (`find`, proved to exist via `mem_distinct`) and copies its leaf and its `h` slots; a repeated query gets a
copy of the same opening.

Where Low* differs: it finds a node's sibling from the neighbouring nodes (sorted, distinct) and leaves a sibling it
does not find unwritten; the spec scans and defaults to zeros. On every reachable input the two agree (the test).

#### Phases and the proof

`read_phases_impl` loops over the phases with a ghost reference holding the spec phases read so far (`acc`). The
invariant `phases_inv` says the flat arrays hold `map unprune_phase acc` (`flat_prefix`, `openings_from`) and
`read_phases n (rest start) == prepend acc (read_phases (n - p) (rest off))`. `commit_phase` stores phase `p`'s six
words and advances the invariant (`phases_step`: `flat_frame` keeps the earlier phases, `flat_snoc` adds this one).

The stream is checked by division (`(len - 4) / 16 < L`), as a `size_t` is only known to hold 16 bits.

### What did not work, and what fixed it

#### Postconditions without their bounds
1. `climb_all`, `read_leaves`, `phase_rows_impl`, `read_stream`, `phase_head`: ensures that index a slice or call a
   refined spec function failed to typecheck (Error 19, "Subtyping check failed"), as the bound was only in the
   `requires`. The frame quantifiers `forall i < io. vi'[i] == vi[i]` failed the same way (`i < length vi'`).

Fix: restate the bounds in the ensures, and bound each frame quantifier by the length (NOTES.md "A slice in an
`ensures` needs its bound restated").

#### A refined index type
1. `slot vp l d` with `8192 l + 32 d + 32 <= length vp` in its argument type: every use under a quantifier needed the
   bound proved first.

Fix: `slot` is total, an empty sequence out of range.

#### Branches with different calls
1. `record_level` called `copy32` in one branch and `zero32` in the other and lost the array's facts at the join.

Fix: `put_sibling`, with the `if` in tail position under its own postcondition (NOTES.md, Pulse idioms).

#### Pulse syntax
1. `Seq.length !siblings` in an invariant: `!` parsed as a dereference (Error 189). Fix: `reveal siblings`.
2. `pp.queries` on an `erased pruned_phase` in a signature: field not resolved (Error 72). Fix: `(reveal pp).W.queries`.
3. `let zero = (if (...) { rows_zero ... } else { false })`: syntax error. Fix: the `if` in its own `fn`.

#### Fuel
1. `paths_step` timed out on `l' + 1 <= l`; `phase_head` timed out on `ho + 12 <= len`; `phase_of_frame` took 104 s
   and `flat_frame` 37 s. The spec's recursive functions (`lookup`, `sort`, `insert`, `dedup_by_key`,
   `climb_levels`, `level_total`) unfolded under the default fuel in every query that mentioned them.

Fix: `--fuel 0 --ifuel 1` for the lemma block and for the phase and proof code; every unfolding the proofs need is a
spec lemma already (`level_total_step`, `read_phases_step`, ...), and the two that need fuel 1 (`carried_fits` for
`level_total _ 0 0`, `phases_done` for `read_phases 0`) say so. The phase code went from timing out after five
minutes to 37 s for the whole of it, `phase_of_frame` to 9 s.

#### `write_queries` ran Z3 for more than eight minutes
1. One loop body for find, copy leaf, write path and both frame lemmas: stopped after eight minutes.

Fix: `write_query` for one query, and the reasoning in lemmas with small contexts (`leaf_found`, `paths_row`,
`query_ok_new`, `queries_keep`); then two equalities asserted where the solver had to match `SZ.v sbo` against
`so + j (32 h)` and `U64.v q` against the query.

#### The merged module
The new code was written in scratch modules (outside the tree) that opened `LeanVm.Wire`, then merged in.

1. Merged after the existing code: `flat_frame` timed out (66 s) though it proved alone in 9 s. The existing code's
   `SMTPat` lemmas (`prefix_index`, `nodes_of_index`, `carried_of_index`) were in scope. Fix: the pure lemma block
   goes before the existing code.
2. `decode` with the phase loop inline: Z3 ran for more than 25 minutes and reported a timeout on
   `nlo == vlo + count * width`, an equation the `SZ` operations state. The process was left to finish (no `kill`).
3. The loop in its own function, `read_phases_impl`: the same failure on `nso`, then (other seed of the same run)
   on `nlo` again.
4. `add_mul`/`add_mul32` returning the sum with the equation in their result type: the module verified (261 s),
   then the first negative check (an edit to `decode_post` only) failed on `nlo` again, before reaching `decode`. The
   phase loop's body carries the whole `phase_post` of the phase just read.

Fix: `commit_phase`, a function with only the facts the step needs, and `#restart-solver` before the loop.

5. Then, run after run, a different definition timed out on a fact it had proved before: `paths_step` on `l' < l`,
   `write_query` on `sbo == so + j (32 h)`, `flat_frame` on a frame, and finally the stopped agent's `read_queries`
   on `< pow2 32`, which had verified unchanged in every earlier run. Each change elsewhere in the module moved the
   failure.

Fix, in turn: `paths_ok` opaque, with `paths_ok_intro`, `paths_ok_elim` and `paths_ok_zero`; `add_mul32` in
`write_query` too; `flat_frame_one`, one phase's frame as its own lemma with `frame_le` narrowing each frame to the
phase's range; and every `--z3rlimit` in the module doubled (capped at 400). With all four the module verifies.

#### Carried siblings' bytes in `U64`
1. The stopped agent's `carried_total` summed the bytes in a `U64`; comparing that with `len - co` needs `len`
   as a `U64`, and `SZ.sizet_to_uint64` is only exact below `2^64`, which a `size_t` is not known to be.

Fix: `carried_fits` subtracts each level's bytes from the bytes left, in `size_t`. `carried_total` is removed.

### Tests

`test/wire_test.zig` with `test/wire_pulse.c` (`dist-wire/LeanVm.c`) and `test/wire_lowstar.c`
(`dist/lowstar/LeanVm.c`, `Lowstar_Wire_decode`). Each case runs through both decoders after both output buffers
are filled with different patterns over everything any earlier case wrote, so a region one side leaves unwritten
shows. On accept the test compares the stream, the phase words, and every phase's queries, leaves and siblings.

All 12 fixtures decode on both sides and the Pulse stream equals `stream.bin`. Then 4,300 mutations a fixture, 22
kinds in turn:

| Kind | Mutation | Cases | Both accept | Both reject |
| ---: | --- | ---: | ---: | ---: |
| 0 | a bit flipped anywhere | 2,352 | 2,340 | 12 |
| 1 | a bit of the stream | 2,352 | 2,352 | 0 |
| 2 | a bit of a phase's query count | 2,352 | 0 | 2,352 |
| 3 | a bit of the height, leaf width or row width | 2,352 | 82 | 2,270 |
| 4 | a bit of a query | 2,352 | 402 | 1,950 |
| 5 | a bit of a row | 2,352 | 2,352 | 0 |
| 6 | a bit of a carried sibling | 2,352 | 2,352 | 0 |
| 7 | cut at a random length | 2,352 | 0 | 2,352 |
| 8 | the last 1 to 40 bytes cut | 2,352 | 0 | 2,352 |
| 9 | 1 to 64 random bytes appended | 2,352 | 0 | 2,352 |
| 10 | stream length ±1, ±2, ±1000 | 2,340 | 0 | 2,340 |
| 11 | phase count 0 to 9 | 2,340 | 195 | 2,145 |
| 12 | a query count ±1, 0, 256, 257, random | 2,340 | 0 | 2,340 |
| 13 | height ±1, 0, 32, 33, random below 40 | 2,340 | 9 | 2,331 |
| 14 | leaf width ±1, the row width, 64, 65, random | 2,340 | 1,337 | 1,003 |
| 15 | row width ±1, 0, the leaf width, +1, random | 2,340 | 249 | 2,091 |
| 16 | 1 to 4 duplicate queries inserted, count raised | 2,340 | 2,340 | 0 |
| 17 | a phase grown with duplicates to 256 / 257 openings | 2,340 | 1,176 | 1,164 |
| 18 | every leaf's first row word zeroed | 2,340 | 0 | 2,340 |
| 19 | the last phase dropped | 2,340 | 2,340 | 0 |
| 20 | a query moved below or past `2^height` | 2,340 | 200 | 2,140 |
| 21 | two rows swapped | 2,340 | 2,340 | 0 |

Total with the 12 fixtures: 51,612 cases, 20,078 accepted by both, 31,534 refused by both. The 256-opening phases
are all accepted and the 257-opening ones all refused, by both sides (the test asserts it), and dropping the last
phase always gives an accepted proof (asserted too). Flips in the stream, the rows and the siblings are accepted:
decoding checks the shape, not the values. A leaf width raised above the row width is accepted (more leading
zeros); one lowered below it is refused. The whole run takes about 60 s.

No accept/reject disagreement and no output difference.

```
F=$HOME/.cache/lodestar-lowstar/fstar-nightly/fstar/bin/fstar.exe; H=$HOME/.cache/lodestar-lowstar/hacl-pulse-635c0d27
FSTAR="$F --cache_checked_modules --cache_dir obj-wire --odir obj-wire --include spec --include code \
  --include $H/lib --include $H/spec --include $H/code/hash --include $H/obj/cache \
  --already_cached Prims,FStar,Pulse,PulseCore,Hacl,Spec --ext optimize_let_vc --warn_error -321 --warn_error @247"
$FSTAR spec/LeanVm.Spec.Wire.fst
$FSTAR code/LeanVm.Wire.fst
$FSTAR --codegen C --custard_unit LeanVm --custard_monomorphize_types true --custard_norm_budget 100000000 \
  --custard_entry LeanVm.Wire.decode -o dist-wire/LeanVm.c code/LeanVm.Wire.fst
K=$HOME/.cache/lodestar-lowstar/karamel
nix develop $HOME/.config/nix-darwin#zig --command zig test test/wire_test.zig test/wire_pulse.c \
  test/wire_lowstar.c -I c -I $H/c -I $K/include -I $K/krmllib/dist/minimal -lc -O ReleaseFast
```

The dependencies (`Spec.Bits` to `Openings`, the Makefile's order) were checked into `obj-wire` first, one call
each. The test reads the fixtures from the path in `fixtures` at the top of the file. Needs `dist/lowstar/LeanVm.c`.

#### Negative check

`decode_post` with `ok == Some? (from_bytes b)` in place of `ok == (Some? (from_bytes b) && length stream <= cap)`
(dropping the cap): Error 19 in `decode`, at the `false` returned when the stream is longer than `cap`. 615 s.
Restored; the source is byte-identical to the verified one (`cmp`), and its checked file loads.

### Verification time

From scratch in `obj-wire` (dependencies already checked), M2 Pro:

- `spec/LeanVm.Spec.Wire.fst`: 13 s.
- `code/LeanVm.Wire.fst`: 621 s. The slowest definitions: `write_queries` 146 s, `record_level` 141 s,
  `read_queries` 78 s, `write_query` 56 s, `flat_snoc` 40 s, `climb_level_impl` 27 s, `hash_leaves` 25 s; everything
  else under 15 s. The module as merged first, before the rlimits were doubled (below), verified in 261 s once;
  the doubling bought stability, not speed.
- Extraction: 1 s from the checked files.

The proofs are close to their limits in places: the same file failed in different definitions between runs whose
only change was in an unrelated definition. A second seed (`--z3seed`) has not been tried.

## WHIR verifier in Pulse: notes

`code/LeanVm.Whir.fst` and nine helper modules (`code/LeanVm.Whir.*.fst`) implement the WHIR opening, proved against
`run` of `spec/LeanVm.Spec.Whir.fst`'s programs: `verify_whir`, `commit_stack`, `read_ood` and
`verify_stacked_opening` (the four that `Spec.Verifier` calls through `phases`). No admit, assume, `--lax` or
`admit_smt_queries`. `spec/LeanVm.Spec.Whir.fst` and every other existing module are unchanged. Verified in the
private cache `obj-whir2` (a copy of `obj-inv`; every dependency was already current there), extracted to
`dist-whir/`.

### What is proved

| Function | Proved |
| --- | --- |
| `commit_stack_impl w log_n rate` | `stepped (commit_stack log_n rate) s ok o'`: `ok` is whether the run succeeds, and on success the world is the run's final state |
| `read_ood_impl w n z` | `stepped (read_ood n) s ok o'`, and on success the run's value is `(eq_eval z[0, n), value)` |
| `verify_whir_impl w b log_n rate target` (ghost `eb`) | `whir_pending (run (verify_whir log_n rate target eb) s) ok mv cl eb p g o'`: on failure the run fails; on success the run is `Some ((), s')` with `s'` the world's state exactly when `glued_weight (eb (rot p)) g p * mv = cl`, where `p = pt[0, log_n)`, `g` the glued claims in `lam`, `oz`, `gq`, and `bpt[0, log_n) = rot p` |
| `whir_finish b log_n rate bv r` | `ok == (glued_weight bv g p * r.wmv = r.wclaim)` |
| `verify_whir_complete` (lemma) | with `bv = eb (rot p)`: `whir_finish`'s answer is `Some? (run (verify_whir ...) s)`, and on success the run ends in `s'` |
| `verify_stacked_opening_impl w b stack_log rate nc vals scales` (ghost `claims`) | `whir_pending` for `run (verify_stacked_opening stack_log rate claims) s`, with `eb = stacked_basis scales claims` and `scales` the batching challenge's powers |
| `stacked_basis_impl scales weights nc` | `stacked_basis scales claims p` when `weights[i] = fst claims[i] p` |

So `verify_stacked_opening_impl`, then the caller's claim weights at `rot p`, `stacked_basis_impl` and `whir_finish`
succeed exactly when the spec program's run does, end in its state, and agree with its values. The steps underneath
are proved the same way, each against `run` of its program or continuation:

| Module | Functions | Against |
| --- | --- | --- |
| `Whir.Config` | `qc_impl`, `ladder_code` | `ladder log_n rate == Some (config_code log_n rate)` on all 60 admissible sizes, by normalization; `None` outside |
| `Whir.Kernels` | `subspace_impl`, `subspace_at_impl`, `novel_eval_impl`, `load_lanes`, `fold_all_impl` | `subspace_roots`, `kinv` (via `LeanVm.Inv.k_inv`), `subspace_at`, `novel_eval`, `lanes_of`, `fold_row` |
| `Whir.Chunk` | `chunk`, `chunk_at` | bits `[s, s + d)` of `e_to_nat c`: one entry of `query_chunk` |
| `Whir.World` | `w_read`, `w_read1`, `w_grind`, `w_sample`, `w_commit`, `w_query`, `w_sumcheck`, `w_load_row` | `read_scalars`, `read_scalar`, `grind_pow`, `sample_challenge`, `read_commitment`, `query_openings`, `sumcheck c 3 [None; ...]`; a row of the opened phase |
| `Whir.Rounds` | `samples_impl`, `fold_round_impl`, `fold_rounds_impl`, `sample_queries_impl` | `sample_challenges`, `fold_round_prog`, `fold_rounds`, `sample_queries` |
| `Whir.Glue` | `eq_eval_at`, `induced_product_impl`, `induced_slot` | `eq_eval`, `induced_product`, `induced_weight` |
| `Whir.Sums` | `glued_weight_impl`, `batched_impl`, `final_check_impl` | `glued_weight`, `batched`, `final_queries_ok` |
| `Whir.Levels` | `nf_head`, `nf_tail` | a non-final level: `nonfinal_level` continues as `nonfinal_after_ood_value`, which continues as `next (glue_level ...)` |
| `Whir.Final` | `final_head`, `final_tail` | the final level: `final_level` continues as `final_after_check`, whose run is the terminal check |
| `Whir` | `nonfinal_step`, `final_step`, the level loop | `whir_levels` level by level (`whir_levels_unfold`) |

### Design

#### Why the opening stops before its terminal check

`verify_whir` takes `evaluate_basis: Seq.seq e -> e`, a function of the terminal point. For the stacked opening it is
`stacked_basis scales claims`, a dot product of every claim's weight function (the ring switch's weight times
`eq_above`, each column claim's equality weight on the stack, the out-of-domain claim's). Those functions belong to the
verifier's frame, not to WHIR, and Pulse code cannot evaluate a ghost function. So `verify_whir_impl` takes `eb` as a
ghost argument and runs everything up to the final `require`; its postcondition (`whir_pending`) says the run's result
is that check, with the run's final state already in memory. The caller computes `eb` at the rotated point it is
handed (`bpt`), and `whir_finish` makes the check. The Low* port splits at the same place (`whir_result`, checked in
`Verifier.stacked_opening`). For the stacked opening the caller needs each claim's weight at `rot p`;
`stacked_basis_impl` takes them and returns the basis.

#### The world

`Whir.World.world w pd o` is one predicate for the interpreter's whole state: the sponge and the stream
(`Transcript.pstate_rep`), the roots (`Openings.roots_rep`), the flat openings (`openings_from ... cur`) and the Merkle
scratch. `o = Some s` says the memory represents `s`; `o = None` only that the arrays are there, which is what a
failed step leaves (a failed grind has already permuted). `w` is a record of the arrays (`warr`, a C struct), `pd` the
proof's contents, which nothing changes. Every step is a wrapper proved as `stepped p s ok o'`, plus how many roots the
state holds (`nroots`), so commits can be shown to fit (`verify_whir_impl` requires room for five more roots). The
WHIR code never opens the predicate.

#### Continuations

Each level is split where the spec's named continuations allow: `nf_head` proves `continues (nonfinal_level ...) s ok
(nonfinal_after_ood_value ... high ood value) o'`, and `nf_tail` continues that into `next (glue_level ...)`. Each
function calls `run_bind` once per step with the continuation the spec names, so no proof unfolds the nine-step
`nonfinal_level_unfold` at once. `nonfinal_step` composes fold rounds, head and tail into "level `i` continues as level
`i + 1`", which is the level loop's invariant:

    run (verify_whir log_n rate target eb) s0 == run (whir_levels log_n 6 eb i (levels_code ... i n) (wstate ... i)) s_i

#### State between levels

`wstate log_n rate claim vpt vlam voz vgq i` is the `whir_state` before level `i`: the claim, the alphas `pt[0, 4i+2)`,
and `glued_of ... i`, the glued claims rebuilt from `lam[l]`, `oz[30 l, 30 l + mu_l)` and `gq[256 l, 256 l + nq_l)`.
A glued level's fold start, variable count and query count follow from `l` and the ladder, so nothing else is stored.
`glued_frame` and `same_slots_intro` carry `glued_of` across writes to later slots. The query weights are recomputed
as powers of `λ`; the induced weight is only evaluated in `whir_finish`.

#### The ladder

`Whir.Config` gives the ladder in closed form: level 0 folds 6 at rate `r`, level `i > 0` folds 4 at rate `r + 3i`,
`1 + (log_n - 8) / 4` levels, query counts from a generated table (`qc`, `qc_impl`). `ladder_code` proves it equals
`ladder` for every admissible size: one `assert_norm` over all 60 pairs, 2 s.

#### Buffers

All from the caller, as in the Low* port: `pt` 30, `bpt` 30, `lam` 5, `oz` 150, `gq` 1536 (`u64`), `ra`, `rb`, `hi`
6, `fo` 64, `mle` 32, `vals` 5, `flags` 5 (`bool`), and the kernels' scratch (`roots`, `invs`, `what` 31, `basis` 128,
`layer` 30 `u64`, `lanes` 64, `row` 64 `u64`). The subspace roots and inverses are recomputed per level for that level's
`mu` (the Low* port computes them once for `log_n`); the cost is not visible in the benchmark.

### What did not work, and what fixed it

1. A lemma call as the last statement of a Pulse function: its postcondition was not in the context of the final
   check (`subspace_roots_impl`, `first_layer_impl`). Fix: end with `()`, as `LeanVm.Transcript` does.
2. After a `while`, the loop variable's final value was not derived (`first_layer_impl`, every loop). Fix:
   `with vi. assert (R.pts_to i vi); assert (pure (SZ.v vi == SZ.v n))` after each loop.
3. Ensures that slice or index failed to typecheck (`inverses_impl`, `load_lanes`, `fold_round_impl`, `write_chunks`,
   `nf_head`, `nf_tail`, `final_head`, `final_tail`): the bounds were only in the `requires`. Fix: restate them in the
   ensures (NOTES.md, "Postconditions without their bounds").
4. `check_from_elim` (Config) timed out at three goals: the solver unrolled `check_pair`, which is `ladder` and the
   whole query table. Fix: `check_pair` opaque to SMT, `--fuel 1 --ifuel 0`; `reveal_opaque` once in `ladder_code`.
5. `fold_lanes_index` timed out on `rest[2 (i - 1)] == v[2 i]`. Fix: assert `2 (i - 1) + 2 == 2 i` first.
6. `load_done1` timed out on a `Seq.equal`. Fix: per-index `aux` with the row's slice indices spelled out.
7. `chunk` (the 128-bit position extraction) failed on `b % 2^(64-s) == 0` after 90 s. Fix: `shifted_low`, a lemma
   with only that fact (`pow2_modulo_modulo_lemma_1`, `pow2_multiplication_modulo_lemma_1`); 2 s.
8. `world` was both the record and the predicate (Error 47). Fix: the record is `warr`. Then `s.stream` resolved to
   the record's `stream` field, not `pstate`'s (Error 189). Fix: the field is `strm`.
9. The wrappers first took `world w pd (Some s)`; every call after a step needed the existential rewritten to
   `Some _`. Fix: they take `#o` with `Some? o` and speak of `Some?.v o`.
10. `write_chunks` ran Z3 for more than four minutes on one query, stopped. The loop invariant quantified over
    `chunk_val c (t * d) d`, products under a quantifier. Fix: `qpos c d t`, opaque, revealed only in `chunk_at` and
    `chunk_append`. After an unrelated edit (the root counts) the loop failed again, on the chunk's value; fix: the call
    moved into a pure helper `chunk_sz` whose ensures is just `qpos`.
11. `chunk_append` timed out (rlimit 5). Fix: per-index `aux`, rlimit 40.
12. `batched_sum` relates `batched` (a `Seq.init` over a lambda) to a named `Seq.init`. In turn:
    1. `Seq.equal` of my own lambda's `Seq.init` with the named one, then `batched == sum_e (...)`: failed, the
       solver does not identify the two lambdas (NOTES.md, "The solver could not unfold a spec program's lambdas").
    2. `assert ... by (norm [delta_only [`%batched]; zeta]; trefl ())`: F* itself, not Z3, ran four minutes at 3.7 GB;
       stopped.
    3. A local lemma with `SMTPat`s: not in scope at the assertion; failed.
    Fix: `forall_intro_2` of `sum_e_ext` (`Seq.equal s1 s2 ==> sum_e s1 == sum_e s2`) and the same fact asserted with
    the pattern `{sum_e s1; sum_e s2}`. The solver then instantiates it with `batched`'s own lambda. The stacked
    opening's target and basis (`ML.dot` over a lambda) use the same device (`dot_ext`).
13. `batched_impl` and `final_check_impl` calls left `#rounds` unresolved (it only appears in pure facts). Fix: pass
    it.
14. `next` is `erased (whir_state -> prog unit)`; `next x` is ill-typed (Error 71). Fix: `reveal next x`.
15. `verify_whir_impl`'s ensures used `Seq.slice vpt' 0 log_n`, ill-typed when `log_n > 30` (the run fails there, but
    the postcondition still names the point). Fix: the total slice `gsl`.
16. The test first disagreed on transcript mutations: the Low* replay restored the snapshot's transcript instead of
    the mutated one. A test bug; `l_stacked` takes the transcript.

### Tests

`test/whir_test.zig` with `test/whir_pulse.c` (`dist-whir/LeanVm.c`) and `test/whir_lowstar.c`
(`dist-whir/lowstar_snap/LeanVm.c`: `dist/lowstar/LeanVm.c` with one line added at the top of
`Lowstar_Verifier_stacked_opening`, a call to a hook that copies the context and the stacked opening's arguments).

For each of the 12 fixtures the Low* verifier runs the whole proof (it accepts) and the hook takes the snapshot. Both
sides then run the stacked opening from it: Low* `stacked_opening` on a copy of the context; Pulse
`verify_stacked_opening_impl` from the same transcript (converted: waiting scalars into the rate lanes they will
occupy), the same proof arrays and the stack's root, then the Low* `evaluate_basis` at the Pulse rotated point, then
`whir_finish`. On every case they must agree on accept or reject; on accept, the Pulse transcript must equal the Low*
one (lanes, waiting scalars, ground challenge, stream offset, opening offset) and the rotated points must be equal.

1,200 cases a fixture, 12 kinds in turn, 14,400 in all; no disagreement:

| Kind | Mutation | Both accept | Both reject |
| ---: | --- | ---: | ---: |
| 0 | none | 1,200 | 0 |
| 1 | a bit of a stream scalar after the snapshot's offset | 0 | 1,200 |
| 2 | a bit of a leaf word of a WHIR phase | 0 | 1,200 |
| 3 | a bit of a sibling of a WHIR phase | 0 | 1,200 |
| 4 | a bit (below the height) of a stored position of a WHIR phase | 0 | 1,200 |
| 5 | a bit of the stack's root | 0 | 1,200 |
| 6 | the stream cut after the snapshot's offset | 0 | 1,200 |
| 7 | a bit of a claim's value | 0 | 1,200 |
| 8 | a bit of the transcript (lanes, waiting scalars) | 768 | 432 |
| 9 | a WHIR phase's height or width ±1 | 109 | 1,091 |
| 10 | the last phase dropped | 0 | 1,200 |
| 11 | two rows of a phase swapped | 26 | 1,174 |

The accepted mutations are expected and accepted by both: transcript bits in the rate lanes (0 to 15) are overwritten
at the next permutation; a height or width change on a phase whose count is 0 is not observed; swapped rows with equal
contents change nothing. All 12 fixtures have 137 claims; `stack_log` is 16, 19 or 20, rates 1 to 4.

Not covered: random transcripts from a fresh sponge (honest proofs come only from the snapshot), `commit_stack_impl`
and `read_ood_impl` (extracted, not run: the snapshot is taken after them), and layouts that break `flat_ok`.

```
H=$HOME/.cache/lodestar-lowstar/hacl-pulse-635c0d27; K=$HOME/.cache/lodestar-lowstar/karamel
nix develop $HOME/.config/nix-darwin#zig --command zig test test/whir_test.zig test/whir_pulse.c test/whir_lowstar.c \
  -I dist-whir -I c -I $H/c -I $K/include -I $K/krmllib/dist/minimal -lc -O ReleaseFast
```

About 26 s with the benchmark. Needs `dist/lowstar/LeanVm.c` and the snapshot copy:

```
mkdir -p dist-whir/lowstar_snap && cp dist/lowstar/LeanVm.h dist-whir/lowstar_snap/
## dist-whir/lowstar_snap/LeanVm.c: dist/lowstar/LeanVm.c with, before Lowstar_Verifier_stacked_opening,
##   void whir_snap(Lowstar_Transcript_proof p, Lowstar_Verifier_ctx c, uint32_t stack_log, uint32_t rate, uint32_t n);
## and as its first statement
##   whir_snap(p, c, stack_log, log_inv_rate, n);
```

#### Negative check

`whir_finish`'s postcondition with `r.wclaim = r.wmv` in place of `r.wmv = r.wclaim`: Error 19 at the returned
comparison, 133 s. Restored; the source is byte-identical to the verified one (`cmp`) and its checked file loads.

### Benchmark

The stacked opening from the snapshot, median of 11 trials per fixture, `-O ReleaseFast`, M2 Pro. Low*:
`stacked_opening` (sample, powers, target, `verify_whir`, `evaluate_basis`, the terminal check). Pulse: the same
work, `verify_stacked_opening_impl`, the Low* `evaluate_basis` at the Pulse point, `whir_finish`.

| Fixture | `stack_log` | Low* µs | Pulse µs | Pulse / Low* |
| --- | ---: | ---: | ---: | ---: |
| chain1000-rate3 | 20 | 1110 | 927 | 0.84 |
| chain300-rate2 | 19 | 1273 | 999 | 0.78 |
| chain4-rate1 | 16 | 1838 | 1354 | 0.74 |
| conditionals-rate2 | 16 | 1114 | 862 | 0.77 |
| fibonacci-rate4 | 16 | 743 | 606 | 0.82 |
| hash-heap-chain-rate3 | 16 | 865 | 692 | 0.80 |
| hash-slices-rate1 | 16 | 1840 | 1351 | 0.73 |
| heapbuf-dyn-rate2 | 16 | 1112 | 862 | 0.78 |
| hint-rate4 | 16 | 741 | 607 | 0.82 |
| match-arms-rate3 | 16 | 866 | 689 | 0.80 |
| unroll-rate4 | 16 | 744 | 606 | 0.81 |
| wots-walk-rate1 | 16 | 1837 | 1353 | 0.74 |

Three runs agreed within 0.01 on every ratio. Not profiled: where the gain comes from is not measured here. The
kernels underneath (PMULL field products, the in-place duplex) are the ones NOTES.md's benchmark shows faster.

### Verification and extraction

Each module checked into `obj-whir2` in dependency order, one `fstar.exe` call each, with the Makefile's flags:

```
F=$HOME/.cache/lodestar-lowstar/fstar-nightly/fstar/bin/fstar.exe; H=$HOME/.cache/lodestar-lowstar/hacl-pulse-635c0d27
FSTAR="$F --cache_checked_modules --cache_dir obj-whir2 --odir obj-whir2 --include spec --include code \
  --include $H/lib --include $H/spec --include $H/code/hash --include $H/obj/cache \
  --already_cached Prims,FStar,Pulse,PulseCore,Hacl,Spec --ext optimize_let_vc --warn_error -321 --warn_error @247"
for m in Config Kernels Chunk World Rounds Glue Sums Levels Final; do $FSTAR code/LeanVm.Whir.$m.fst; done
$FSTAR code/LeanVm.Whir.fst
$FSTAR --codegen C --custard_unit LeanVm --custard_monomorphize_types true --custard_norm_budget 100000000 \
  --custard_entry LeanVm.Whir.verify_whir_impl --custard_entry LeanVm.Whir.whir_finish \
  --custard_entry LeanVm.Whir.verify_stacked_opening_impl --custard_entry LeanVm.Whir.stacked_basis_impl \
  --custard_entry LeanVm.Whir.commit_stack_impl --custard_entry LeanVm.Whir.read_ood_impl \
  -o dist-whir/LeanVm.c code/LeanVm.Whir.fst
```

From scratch (dependencies cached), M2 Pro:

| Module | Lines | Seconds |
| --- | ---: | ---: |
| `Whir.Config` | 211 | 2 |
| `Whir.Kernels` | 673 | 36 |
| `Whir.Chunk` | 106 | 3 |
| `Whir.World` | 421 | 15 |
| `Whir.Rounds` | 439 | 148 |
| `Whir.Glue` | 324 | 37 |
| `Whir.Sums` | 285 | 122 |
| `Whir.Levels` | 254 | 179 |
| `Whir.Final` | 279 | 50 |
| `Whir` | 432 | 49 |
| total | 3,424 | 641 |

Extraction takes 1 s from the checked files. No query ran past five minutes in the final code. `Whir.Rounds` went from
38 s to 148 s when the root counts were added to its postconditions; not looked into.

### Not done

- The claim weights at the rotated point (ring switch weight with `eq_above`, the column claims' equality weights on
  the stack, the out-of-domain claim's) are the verifier frame's; `stacked_basis_impl` takes them as an array.
- Not merged into one file: `code/LeanVm.Whir.fst` is the top module and nine `LeanVm.Whir.*` modules hold the rest,
  split so that no function verifies for minutes and an edit re-verifies one module. The Makefile is untouched, so
  `make verify` does not check them.
- `commit_stack_impl` and `read_ood_impl` are proved and extracted but not run by the test.

## Bus balance and table sumcheck in Pulse: notes

`code/LeanVm.Bus.fst` and seventeen helper modules (`code/LeanVm.Bus.*.fst`) implement the bus phase and the table
sumcheck of the leanVM verifier, proved against `run` of the programs in `spec/LeanVm.Spec.Bus.fst` over the
generated table set (`LeanVm.Spec.LayoutData`). No admit, assume, `--lax` or `admit_smt_queries`.
`spec/LeanVm.Spec.Bus.fst` and every other existing module are unchanged. Verified in the private cache `obj-bus2` (a
copy of `obj-whir2`), extracted to `dist-bus/`.

### What is proved

The verifier (`Spec.Verifier.verify_execution`) calls two bus programs: `verify_bus_balance bytecode_value layout`,
with `bytecode_value` a `require` of a check on the bytecode, the point and the value, and `table_sumcheck heights
forms constraint_powers form_powers bus_point target`. Each Pulse function below is proved with `ran_to p s ok v o'`
(`LeanVm.Bus.Steps`): `ok` is whether `run p s` succeeds, and on success the run returns `v` and ends in the state the
world holds. Each also keeps the number of roots (`nroots`), so WHIR's room for roots is preserved.

| Function | Proved against |
| --- | --- |
| `Bus.verify_bus_balance_impl` | `verify_bus_balance 6 padding_of (require_of Spec.Bytecode.computed_bytecode_value) lay`, `lay = layout_of lm lb words heights rows`: on success the run's result is `bus_tail 6 padding_of lay r`, `r` read off the arrays (`reads_of`); the totals array is the result's totals, and the selector array represents the result's forms (`forms_rep`) |
| `Reads.bus_reads_impl` | `bus_reads lay`: the weights, `beta`, the count root, the GKR point and values, the memory image, the final counts, the share, the slot point and the bytecode's value; the depth returned is the push layout's |
| `Totals.bus_tail_impl` | `bus_tail 6 padding_of lay r`: its totals exactly, its forms as `forms_rep` |
| `TableRun.table_sumcheck_impl` | `table_sumcheck tables heights bf cp fp (bpt[0, depth)) target`, for any `bf` with `forms_rep bf weights beta sel`; the rows returned are `out_upto`: each table's point prefix and its evaluations in `ev` |

Underneath, each proved the same way:

| Module | Functions | Against |
| --- | --- | --- |
| `Bus.Steps` | `w_samples`, `w_sumcheck_eq`, `w_sumcheck_plain` | `RS.sample_challenges` (WHIR's world only has `Spec.Whir`'s), `sumcheck` in equality and plain mode |
| `Bus.Gkr` | `gkr_step_impl` (`gkr_children` after the sumcheck), `gkr_impl` | `gkr_step` (through `run_gkr_step`), `verify_gkr_grand_products` (through `gkr_walk`) |
| `Bus.Side` | `side_sizes`, `side_layout_impl` | a side's `layout_sizes` and `LY.stack_offsets` of them |
| `Bus.Share` | `share_impl` (`share_tail` after the slot sumcheck) | `bytecode_share` |
| `Bus.Reads` | `bus_back`, `bus_reads_impl` | `reads_after_gkr`, `bus_reads` |
| `Bus.Eval` | `form_value`, `block_value_impl` | `form_evaluate (form_of f)` and `block_value` at a row of column values |
| `Bus.Tail` | `side_sels`, `fingerprints_impl`, `pc_final` | every entry's `LY.eq_above` at the point (`side_sels_ok`), `fp_of`, `gpow (2^lb - 1)` |
| `Bus.Totals` | `load_padding`, `pad_impl`, `side_total_impl`, `all_sels` | `padding_of`, `pad_val`, `total_formula` |
| `Bus.Table` | `max_height`, `table_weight`, `forms_value`, `table_forms`, `summand_impl`, `table_one` | `max_from`, one entry of `table_weights`, `fv`, `dot fp` of a table's forms, the constraints' sum, `table_final` |
| `Bus.TableRun` | `terms_step`, `tables_loop` | `table_terms`, one table at a time |

Pure modules: `Bus.Laws` (field and form algebra), `Bus.Forms`, `Bus.TailSpec`, `Bus.TableSpec`, `Bus.Unfold`,
`Bus.Depth`. `Bus.Data` holds the generated lists as static arrays.

### Design

#### Forms

`bus_tail` builds each table's form per side as a list of monomials, merging terms (`add_term`). The table sumcheck
reads a form only through `form_evaluate` at a table's evaluations. So the code never builds a form. `Bus.Laws` proves
evaluation linear:

    form_evaluate (form_add_scaled f other w) col == eadd (form_evaluate f col) (emul w (form_evaluate other col))

through a right fold over the terms (`rsum`), `add_term_eval` (a merged term adds its value; needs `eadd`
associativity, commutativity and zero, proved here from `U64.logxor`, and `FieldLaws.emul_add_left`) and
`add_scaled_eval` (`emul_assoc`, `emul_add_right`). Then `Bus.Forms.acc_eval` follows `accumulate_blocks` one block at a
time: a table's form on a side evaluates to `fv`, the sum over the side's blocks the table owns of the block's
selector times the block's form's value. `forms_rep bf weights beta sel` says exactly that for all six tables, three
sides and every column function; `TailSpec.bus_forms_rep` proves it of `bus_tail`'s forms, and the table sumcheck
assumes it of its argument. This is where the bus result is split from the table sumcheck: the caller passes the slot
weights, `beta` and the 153 selectors in place of the forms.

A block's form, evaluated, is `block_eval_n`: its constant (`beta`, or zero on the count side), then each coordinate's
form value times its slot weight. A coordinate's form is the generated form `first + j`, summed term by term
(`coord_eval`: `c`, `c x_a` or `c x_a x_b`, 255 for no factor, `lu32` and `le` zero past the end). The code computes
the same folds in the same order, so no field law is needed in the loops.

The Low* port evaluates forms the same way (`form_value`, `slots_value`); its forms list differs from the spec's data
(749 terms against 769), which only the tests compare.

#### Selectors

Every side's entries (framework, then table blocks) get their placement from the side's stack offsets
(`LeanVm.Layout.stack_offsets_impl`) and their selector from `LeanVm.Layout.eq_above`. An entry wider than the point
gets `one`, the spec's value (`eq_eval` of two empty lists); the Low* port gives `zero` there. The case cannot happen,
as the depth is at least every entry's size, and the tests agree. The 153 selectors sit at 0, 54 and 108.

#### The bytecode check

`verify_bus_balance_impl` uses `Spec.Bytecode.computed_bytecode_value` (`LeanVm.Bytecode.computed_bytecode_value_impl`,
the plain fold) as the check, at `pt[0, lb) ++ slot`. `Bus.Depth.push_depth_ge` proves the push depth is at least
`log_bytecode` (the stack's total is at least each block), so the point has `lb + 4` coordinates, the bytecode's
log-length when `words` has `2^(lb + 4)` words. That `Spec.Bytecode`'s check is the verifier frame's
`ph.multilinear_eval (seq_map of_k words) point = value` is the caller's instantiation of `phases`. An aggregate's
verifier (`claimed_bytecode_value`) calls `bus_reads_impl`, its own check and `bus_tail_impl`;
`Spec.Bus.run_verify_bus_balance` composes the three.

#### What the caller computes

- The table phase between the two (`Spec.Verifier.table_phase`: a grind of `grinding_bits 4 = 0` bits, `xi`, its five
  powers, `target = dot form_powers totals`) is not a bus program. The test does it in C with `Transcript.sample` and
  `Multilinear.powers_impl`.
- The claims (`bus_claims`) are a pure function of the reads; the arrays hold everything they take.

#### GKR

The walk keeps the trees' values in `vals` (3) and the point in `pt[0, depth - layer)`. A step reads the three
children into `ch` (12), folds each in place to its value at `y` (`Multilinear.multilinear_eval_impl` on a sub-array),
and writes `y ++ x` into `pt`. The loop invariant is `gkr_walk depth layer st0 s2 == Some (state in memory, state of
the world)`, advanced by `gkr_walk_step` and closed by `gkr_walk_split`, the spec's lemmas.

#### Powers

`pc_final` computes `gpow (2^lb - 1)` by `lb` squarings and multiplications by `gen`, proved through
`FieldLaws.epow_add` (`gpow_chain_step`), where the spec's `gpow` multiplies `2^lb - 1` times.

#### Static data

`Bus.Data` makes the generated lists `Pulse.Lib.GlobalArray` static arrays and reads them as hacl-pulse's
`Hacl.Impl.Table` does. Custard emits `static const` arrays, records (`term_c`, `padding`) included.

#### Buffers

All from the caller, records extracted as C structs: `Gkr.gbuf` (values 3, point 63, challenges 63, flags 63 set,
children 12, `y` 2, products 3), `Share.rbuf` (sizes and offsets 54, the GKR's, weights 16, memory 2, slot 4, flags 4
clear, factors 4, kernel 16), `Totals.tbuf` (sizes and offsets 54, fingerprints 3, a padding row 92), `TableRun.sbuf`
(challenges, point, flags clear, factors 30 each, evaluations 153), and `cur` (`2^(lb + 4) / 2`), `sp` 34, `sel` 153,
`tot` 3.

### What did not work, and what fixed it

1. `Laws.mono_of_eval` by `assert_norm`: F* ran four minutes at full CPU with Z3 at 0.2 s; the normalizer unfolds
   `emul` into `e_mul`. Stopped. Fix: the three unfoldings asserted for SMT.
2. `Steps.w_samples`: rewriting the world to `samples s (SZ.v vj + 1)` failed against `SZ.v (SZ.add vj 1sz)`. Fix:
   bind `vj1` once and use it in both places. The world before the loop also needed `rewrite` to `samples s 0`.
3. `Gkr.prod_at`: `Sub.unsub_id` with `SZ.v lo + SZ.v n` where `Sub.sub` had `SZ.add lo n` (NOTES.md, WHIR): name the
   bound once. `mle_at`: `multilinear_eval_impl` does not return the folded array's length; `A.pts_to_len` after it.
4. `let s2 : erased pstate = hide (Some?.v (reveal o2))` failed "`Some? _`" even after `assert (pure (Some? o2))`, here
   and in `TableRun.tables_loop`'s signature. Fix: `st_of o d`, a total accessor.
5. `Side.side_sizes`: the loop's per-block fact timed out (130 s). Fix: the fact as a named predicate
   (`blocks_written`) advanced by a one-line lemma.
6. `Reads.bus_reads_impl` as one function: Z3 past four minutes, stopped; again past five minutes with the layout
   facts excluded, stopped. The unfolding lemmas moved to `Bus.Unfold` took 0.4 s, so they were not the cause. Split
   into `bus_back` and `share_impl`: `share_impl` alone took 155 s. Split again into `share_tail`: 91 s. Fix: `share_tail`
   at `--fuel 0`, with `kernel_dot` stating the kernel's dot product (the solver was unrolling `eq_kernel`): 5 s for
   the module.
7. A record field `rok` collided with `Whir.World.rv`'s (Error 72). Fix: fields `bok`, `bdepth`, ...; constructors
   (`Mkrres`) in Pulse.
8. `Tail.side_sels`: the selector loop timed out, then the trivial `SZ.v vi == n_entries side` after it timed out (the
   layout's definitions in context), then the call's precondition failed on the erased `lay` against `lay_of ...`.
   Fix: the loop in its own function `sels_loop` over a placements sequence (`pl_ok`), the layout facts excluded with
   `--using_facts_from`, `lay_of ...` written out instead of an erased binding, and `sels_done` taking the loop's
   bounds and the equalities to `sbase`, `n_entries` as arguments.
9. `TableSpec`: `forms_dot_eq`'s `dot_n` unfolding needed each entry and step asserted; `out_upto_frame`'s quantifier
   needed `k < 153` before the index.
10. `colf vc wd == col_of (Seq.slice vc 0 wd)` (an `if` inside a partial application) was not proved by SMT. Fix:
    `norm [delta_only [`%colf]]` then SMT (`Table.row_colf_exact`, `Totals.colf_padding`).
11. A parameter named `total` (keyword) and ghost lets bound without `erased` (Error 228) cost a run each.
12. `Table.table_one` as one function: Z3 past four minutes, stopped. Fix: `summand_impl`, `table_forms`,
    `table_final_eq` and `forms_rep_at` (the `forms_rep` quantifier over column functions instantiated by hand): 3 s.
13. `TableRun.table_sumcheck_impl` with the table loop inline: 270 s, failing on a `SZ.fits`. Fix: `terms_step` (one
    table, with `step_lemmas` and `out_upto_step`) and `tables_loop`; `SZ.fits_lte` against the literal `153sz`.
14. `Totals.side_total_impl`'s final equation timed out. Fix: `known_impl` and the `total_eq` lemma. `bus_tail_impl`
    then ran Z3 past three minutes on the three `side_sels` calls, stopped. Fix: `all_sels` with the layout facts
    excluded, and `lay_fields`, `sizes_ok_elim` for the facts the exclusion hid.
15. `Laws.gpow_chain_step` took 40 s. Fix: `--fuel 0` with `gpow_succ` and the exponent arithmetic in its own lemma:
    under 1 s.
16. Custard refused two globals that needed run-time initialization (`fail_res`, `gen_v`, Error 401). Fix:
    `inline_for_extraction`.

### Tests

`test/bus_test.zig` with `test/bus_pulse.c` (`dist-bus/LeanVm.c`) and `test/bus_lowstar.c`
(`dist-bus/lowstar_snap/LeanVm.c`: `dist/lowstar/LeanVm.c` with a hook at the top of `Lowstar_Verifier_run_bus`
that copies the context and the shape).

For each of the 12 fixtures the Low* verifier runs the whole proof (it accepts) and the hook takes the snapshot. Both
sides then run the bus and the table sumcheck from it: Low* `run_bus` then `run_tables`; Pulse
`verify_bus_balance_impl`, `xi` and its powers, `table_sumcheck_impl`. On every case they must agree on accept or
reject. On accept the transcripts must be equal (lanes, waiting scalars, ground challenge, stream offset, opening
offset), and the GKR point, the trees' values, the totals, the table point and the 153 evaluations equal the Low*
arena's. The honest run also gives where the reads end and where the tables end; mutations use them.

1,200 cases a fixture, 12 kinds in turn, 14,400 in all; no disagreement:

| Kind | Mutation | Both accept | Both reject |
| ---: | --- | ---: | ---: |
| 0 | none | 1,200 | 0 |
| 1 | a bit of a scalar the bus or the tables read | 0 | 1,200 |
| 2 | a bit of a claimed value: memory image, final counts, share, slot polynomial, bytecode value, or an evaluation | 0 | 1,200 |
| 3 | a scalar the bus reads set to zero | 36 | 1,164 |
| 4 | the stream cut inside the bus or the tables | 0 | 1,200 |
| 5 | a bit of the transcript (lanes, waiting scalars) | 688 | 512 |
| 6 | a table's height moved (kept in `0..30`) | 5 | 1,195 |
| 7 | a table's row count moved (at most `2^height`) | 109 | 1,091 |
| 8 | `log_memory` moved | 7 | 1,193 |
| 9 | two heights swapped | 317 | 883 |
| 10 | an evaluation bit and a height together | 0 | 1,200 |
| 11 | a bit of a scalar after the tables | 1,200 | 0 |

Accepted mutations, all on both sides: transcript bits in the rate lanes are overwritten at the next permutation;
swapped heights are often equal; a zeroed scalar was often already zero. The height, row and `log_memory` accepts
were not looked at one by one.

Not covered: `log_bytecode` (the Pulse function requires `2^(lb + 4)` bytecode words), sizes above 30 (outside
`buildLayout` and the Pulse precondition), and `verify_bus_balance_impl`'s halves called separately.

```
H=$HOME/.cache/lodestar-lowstar/hacl-pulse-635c0d27; K=$HOME/.cache/lodestar-lowstar/karamel
nix develop $HOME/.config/nix-darwin#zig --command zig test test/bus_test.zig test/bus_pulse.c test/bus_lowstar.c \
  -I dist-bus -I c -I $H/c -I $K/include -I $K/krmllib/dist/minimal -lc -O ReleaseFast
```

About 4 s with the benchmark. Needs `dist/lowstar/LeanVm.c` and the snapshot copy:

```
mkdir -p dist-bus/lowstar_snap && cp dist/lowstar/LeanVm.h dist-bus/lowstar_snap/
### dist-bus/lowstar_snap/LeanVm.c: dist/lowstar/LeanVm.c with, before Lowstar_Verifier_run_bus,
###   void bus_snap(Lowstar_Transcript_proof p, Lowstar_Verifier_ctx c, Lowstar_Verifier_program prog,
###                 Lowstar_Verifier_shape sh);
### and as its first statement
###   bus_snap(p, c, prog, sh);
```

#### Negative check

`Table.max_height`'s postcondition with `max_from 1` in place of `max_from 0`: Error 19 at the returned value, 6 s.
Restored; the source is byte-identical to the verified one (`cmp`) and its checked file loads.

### Benchmark

The bus and the table sumcheck from the snapshot, median of 11 trials per fixture, `-O ReleaseFast`, M2 Pro. Low*:
`run_bus` and `run_tables`, the context restored before the clock starts. Pulse: `verify_bus_balance_impl`, `xi`, the
powers and the target, `table_sumcheck_impl`.

| Fixture | `log_bytecode` | Low* µs | Pulse µs | Pulse / Low* |
| --- | ---: | ---: | ---: | ---: |
| chain1000-rate3 | 7 | 272 | 102 | 0.38 |
| chain300-rate2 | 7 | 253 | 91 | 0.36 |
| chain4-rate1 | 7 | 223 | 78 | 0.35 |
| conditionals-rate2 | 7 | 222 | 79 | 0.36 |
| fibonacci-rate4 | 6 | 214 | 76 | 0.36 |
| hash-heap-chain-rate3 | 6 | 212 | 76 | 0.36 |
| hash-slices-rate1 | 5 | 206 | 77 | 0.37 |
| heapbuf-dyn-rate2 | 5 | 203 | 76 | 0.37 |
| hint-rate4 | 5 | 203 | 77 | 0.38 |
| match-arms-rate3 | 8 | 236 | 85 | 0.36 |
| unroll-rate4 | 6 | 208 | 77 | 0.37 |
| wots-walk-rate1 | 7 | 221 | 80 | 0.36 |

Two runs agreed within 0.01 on every ratio. Not profiled. The Low* time is nearly flat across fixtures (203 to 272 µs)
while the bytecode is 2^9 to 2^12 words; a fixed cost there, such as the block-sparse evaluation's tables
(NOTES.md, Leftovers), would explain it, but that is not measured.

### Verification and extraction

Each module checked into `obj-bus2` in dependency order, one `fstar.exe` call each, with the Makefile's flags
(the dependencies, `Spec.Bits` to `Whir.World`, checked into `obj-bus2` first the same way):

```
F=$HOME/.cache/lodestar-lowstar/fstar-nightly/fstar/bin/fstar.exe; H=$HOME/.cache/lodestar-lowstar/hacl-pulse-635c0d27
FSTAR="$F --cache_checked_modules --cache_dir obj-bus2 --odir obj-bus2 --include spec --include code \
  --include $H/lib --include $H/spec --include $H/code/hash --include $H/obj/cache \
  --already_cached Prims,FStar,Pulse,PulseCore,Hacl,Spec --ext optimize_let_vc --warn_error -321 --warn_error @247"
for m in Laws Data Steps Gkr Forms Side Depth Unfold Share Reads TailSpec Eval Tail Totals TableSpec Table TableRun; do
  $FSTAR code/LeanVm.Bus.$m.fst
done
$FSTAR code/LeanVm.Bus.fst
$FSTAR --codegen C --custard_unit LeanVm --custard_monomorphize_types true --custard_norm_budget 100000000 \
  --custard_entry LeanVm.Bus.verify_bus_balance_impl --custard_entry LeanVm.Bus.TableRun.table_sumcheck_impl \
  --custard_entry LeanVm.Transcript.sample --custard_entry LeanVm.Multilinear.powers_impl \
  --custard_entry LeanVm.Field.e_add --custard_entry LeanVm.Field.e_mul -o dist-bus/LeanVm.c code/LeanVm.Bus.fst
```

From scratch (dependencies cached), M2 Pro:

| Module | Lines | Seconds |
| --- | ---: | ---: |
| `Bus.Laws` | 280 | 1 |
| `Bus.Data` | 182 | 1 |
| `Bus.Steps` | 153 | 4 |
| `Bus.Gkr` | 399 | 52 |
| `Bus.Forms` | 169 | 1 |
| `Bus.Side` | 163 | 39 |
| `Bus.Depth` | 52 | 0 |
| `Bus.Unfold` | 85 | 1 |
| `Bus.Share` | 169 | 5 |
| `Bus.Reads` | 163 | 16 |
| `Bus.TailSpec` | 227 | 7 |
| `Bus.Eval` | 144 | 4 |
| `Bus.Tail` | 296 | 7 |
| `Bus.Totals` | 398 | 21 |
| `Bus.TableSpec` | 206 | 1 |
| `Bus.Table` | 316 | 8 |
| `Bus.TableRun` | 266 | 29 |
| `Bus` | 160 | 7 |
| total | 3,828 | 204 |

The slowest definitions: `Gkr.gkr_children` 41 s, `Side.side_sizes` 37 s, `TableRun.tables_loop` 28 s,
`Reads.bus_reads_impl` 16 s. Extraction takes 1 s from the checked files.

#### Module order for the Makefile

`spec/LeanVm.Spec.LayoutData.fst` must come before `spec/LeanVm.Spec.Bus.fst`, which imports it; the Makefile's
`MODULES` does not list it. Then, after `code/LeanVm.Whir.World.fst` (which `Bus.Steps` opens):

```
  code/LeanVm.Bus.Laws.fst code/LeanVm.Bus.Data.fst code/LeanVm.Bus.Steps.fst code/LeanVm.Bus.Gkr.fst
  code/LeanVm.Bus.Forms.fst code/LeanVm.Bus.Side.fst code/LeanVm.Bus.Depth.fst code/LeanVm.Bus.Unfold.fst
  code/LeanVm.Bus.Share.fst code/LeanVm.Bus.Reads.fst code/LeanVm.Bus.TailSpec.fst code/LeanVm.Bus.Eval.fst
  code/LeanVm.Bus.Tail.fst code/LeanVm.Bus.Totals.fst code/LeanVm.Bus.TableSpec.fst code/LeanVm.Bus.Table.fst
  code/LeanVm.Bus.TableRun.fst code/LeanVm.Bus.fst
```

### Spec

`spec/LeanVm.Spec.Bus.fst` was checked against the Lean (`gkrStep`, `gkrLayers`, `verifyGkrGrandProducts`,
`bytecodeShare`, `addTerm`, `Form.addScaled`, `Form.evaluate`, `fingerprints`, `blockForm`, `accumulateSide`,
`verifyBusBalance`, `tableWeights`, `tableTerms`, `tableSumcheck`, `jumpConstraints`) and no difference was found. The
stopped agent's lemmas at its end (`add_term_found`, `add_term_new`, `add_scaled_n_length`, `block_form_n_length`)
verify and are kept; the code does not use them. The module verifies in 7 s. No lemma was added to it.

### Not done

- The table phase between the bus and the table sumcheck (`Spec.Verifier.table_phase`) is in the test's C, not proved.
- `Spec.Bytecode.computed_bytecode_value` as the frame's `computed_bytecode_value ph` is the caller's instantiation.
- Not merged into one file and not in the Makefile (above). `make verify` does not check these modules.

## Keccak GKR in Pulse: notes

`code/LeanVm.KeccakGkr.fst` and eight helper modules (`code/LeanVm.KeccakGkr.*.fst`) implement the Keccak GKR step
of the leanVM verifier, proved against `run` of `verify_keccak` in `spec/LeanVm.Spec.KeccakGkr.fst`. No admit,
assume, `--lax` or `admit_smt_queries`. Every existing module is unchanged; no lemma was added to the KeccakGkr spec
modules. Verified in the private cache `obj-kgkr2` (a copy of `obj-bus2`), extracted to `dist-keccakgkr/`.

### What is proved

`Spec.Verifier.keccak_phase` calls one KeccakGkr program, `verify_keccak log_steps inst output`, with the `KECCAK`
table's log height, its point and its 25 output lanes. `verify_keccak_impl` is proved with `ran_to` from
`LeanVm.Bus.Steps`: `ok` is whether `run (verify_keccak ls inst output) s` succeeds, and on success the run returns
`result_of outp inp sl word` and ends in the state the world holds. `result_of` is the run's triple: the one column
claim on `q_keccak` at point `outp` with value `word`, the input point `inp` and the 64 slices `sl`. The number of
roots is kept, as in WHIR and the bus.

Preconditions: `4 <= log_steps <= 30`, `inst` of `log_steps` entries, `output` of 25, `outp` and `inp` of
`log_steps + 6`, `sl` of 64. The Low* port refuses `log_steps` outside `[4, 30]` at run time; here that is the
caller's. The verifier frame's table heights start at 9.

Underneath, each proved the same way:

| Module | Functions | Against |
| --- | --- | --- |
| `KeccakGkr.Data` | `rc_at`, `rho_at`, `embed_at`, `project_at`, `test_bit_u64` | `nat_get keccak_rc`, `keccak_rho` (and `< 64`), `rmfe_embed`, `rmfe_project`; `test_bit` |
| `KeccakGkr.Kernels` | `proj_weight`, `projected_impl`, `rc_weight`, `iota_impl`, `sum16`, `embed_one`, `instance_weights_impl`, `local_dot`, `next_weights_impl`, `transpose_g_impl`, `columns_impl`, `transpose_out_impl`, `transpose_impl`, `first_weights_impl` | `projection_weight`, `projected`, iota's `sum_select`, `sum_range 2 (iota_term ...)`, `sum_e`, `embed_weight`, `keccak_instance_weights`, `dot (take eq 1600) w`, `next_weight`, `transpose_g`, the column sums, `transpose_out`, `keccak_linear_transpose`, `first_weight` |
| `KeccakGkr.Table` | `slot_row`, `slot_table_impl`, `fold_level`, `fold_all` | `keccak_slot_weights` laid out flat (`flat_rep`), one `fold_rows`, `fold_rows_n` over the six slot challenges |
| `KeccakGkr.Unfold` | lemmas | each program's run as the runs of its steps through the spec's named continuations |
| `KeccakGkr.Layer` | `layer_front`, `layer_back`, `layer_impl` | `verify_keccak_layer` up to the pack sumcheck (continues as `layer_after_point`), the rest, the whole layer |
| `KeccakGkr.Open` | `open_impl` | `keccak_open` |
| `KeccakGkr.First` | `first_impl` | `verify_keccak` up to `after_committed`, with `keccak_first_claim` in memory |
| `KeccakGkr.Steps` | `layers_impl`, `output_impl`, `input_impl` | `keccak_layers ls (range_upto 0 12)`, `output_opening`, `input_opening` |
| `KeccakGkr` | `verify_keccak_impl` | `verify_keccak` |

### Design

#### The claim in memory

A claim is its value and three arrays: `mu` (16), the point `pt` (`log_steps - 3`) and the weights `cw` (1600).
`claim_of value mu pt w` is the spec record. A layer is proved as
`ran_to (verify_keccak_layer ls step (claim_of value vmu vpt vw)) s ok (claim_of value' vmu' vpt' vw') o'`, and the
layer loop's invariant (`layers_inv`) says the twelve layers from the start run as the layers from `i` on the claim in
memory, advanced by `Unfold.run_layers_step` and closed by `run_layers_done`.

The old `mu` is read only by the product check, so the next instance weights overwrite it. The pack sumcheck writes
its point into `npt`, which is copied back into `pt` at the end of the layer. The first claim's weights are kept in
`fw` for the output opening; of its point, the opening needs only the segment coordinate, which `first_impl` returns.

#### Following the spec's arithmetic

Every loop computes the spec's fold in the spec's order, so no field law is needed:

- The local check builds the whole `eq_kernel` of the 11 local coordinates (2048 entries, `Multilinear.eq_kernel_impl`)
  and takes `dot` over the first 1600. The Low* port splits it into a 64-entry and a 32-entry table, which equals the
  spec only by distributivity.
- The next weights are `eq[j] + beta (eq[along j 4] + beta eq[along j 3])` per position, as the spec writes them. The
  Low* port computes a lane factor once per lane and multiplies by the 64-entry table (distributivity again).
- The transpose's columns add `g` at `i, i + 320, ..., i + 1280` from `zero`, the spec's `sum_range 5`. Each output is
  `(g + a) + b`; the Low* port adds `g + (a + b)`.
- `keccakOpen` folds the 64 x 64 table of slot weights by the six challenges, as the Lean does, where the Rust and
  the Low* port weigh each row by `eq(slot, .)`. The fold is in place, row `i` from rows `2i` and `2i + 1`; a
  position is written after both of its reads and before any later read that needs it, as in
  `Multilinear.fold_impl`.
- A segment weight is `eq_kernel [r]`, which the code computes as the spec's terms `emul one (eadd one r)` and
  `emul one r` (`Layer.segs_of`, `First.eq_kernel_one`).

#### Where the values come from

- `log_steps`, `inst` and `output` are the caller's: the `KECCAK` table's height, point and output-lane evaluations
  after the table sumcheck (`Spec.Verifier.keccak_phase`). That phase's `Seq.init 25 (get_d values (keccak_out + lane))`
  and the table's point are not computed here.
- `Spec.Verifier.phases.verify_keccak` returns `Seq.seq column_claim & (Seq.seq e & Seq.seq e)` with
  `Spec.Verifier`'s `column_claim`; `Spec.KeccakGkr` returns a flat triple with its own `column_claim` (its doc comment
  says it is to be replaced by the verifier's). Mapping one to the other is the caller's instantiation of `phases`.
- The tables (`keccakRC`, `keccakRho`, `RMFE_EMBED`, `RMFE_PROJECT`) are static arrays in `KeccakGkr.Data`, each
  proved equal to the spec's list by `assert_norm (L.map vnat l == spec_list)`; `rmfe_values` gives the RMFE lists.

#### Buffers

All from the caller, records extracted as C structs: `Layer.lbuf` (product 47, pack flags `log_steps - 3` all set,
local point, flags and factors 11 each, eq table 2048, `t` 3, powers 24, next weights 1600, `g` 1600, columns 320),
`Open.obuf` (table 4096, slot 6, flags and factors 6), `First.fbuf` (segment 1, lane point 5, lane table 32, `inst`'s
first four coordinates 4), `Steps.ibuf` (`mu` copy 16, low point 4, flags and factors 4), and the claim arrays `mu`,
`pt`, `cw`, `npt`, `fw`, all in `KeccakGkr.kbuf`. The world is `Whir.World.warr`.

### What did not work, and what fixed it

1. `Data`: `L.map U64.v rc_list == keccak_rc` did not typecheck, `list (uint_t 64)` against `list nat`. Fix:
   `vnat (x: U64.t) : nat = U64.v x` and `L.map vnat`.
2. `Kernels.instance_weights_impl`: a local `let aux ... in` inside a Pulse `fn` is a syntax error (Error 168). Fix: the
   lemma at top level (`instance_weights_all`, `transpose_g_all`).
3. `instance_weights_all`: the index into `keccak_instance_weights s` in `aux`'s statement failed its bound. Fix: call
   `instance_weights_index s 0` before `aux` is stated, so the length is in context.
4. `instance_weights_impl`: the powers' length after `powers_impl` was not known, then the array's length was not tied
   to it. Fix: `A.pts_to_len pw` before and after the call.
5. `instance_weights_impl` and `transpose_g_impl`: the postcondition failed after the loop. Fix: name the loop's exit
   counter, assert it is the bound, call the lemma, end with `()` (NOTES.md: Multilinear and WHIR).
6. `transpose_g_impl`: `SZ.uint64_to_sizet` on the `rho` entry needs `fits`. Fix: `rho_at` also returns `< 64`
   (`rho_small`, from `L.for_all` by `assert_norm`).
7. `transpose_g_impl`: `SZ.v vp == 1600` after the loop timed out. The invariant held `transpose_source vw (q / 64)
   (q % 64)` under a quantifier. Fix: `gsrc`, opaque to SMT, with `gsrc_def` called once per iteration.
8. `transpose_impl`: `columns_impl`'s length precondition on `transpose_g vw` failed. Fix: `transpose_g_index vw 0`
   before it.
9. `Table.slot_row`: the ensures indexed `64 r + z` with the bound only in `requires`. Fix: restate the bounds
   (NOTES.md, "Postconditions without their bounds").
10. `Table.fold_level_rep`: the per-entry fact timed out. Fix: `(2 h) / 2 == h` asserted, then in `aux` the index
    arithmetic and both `flat_rep` instances (`2 i` and `2 i + 1`) asserted one by one.
11. `Unfold.run_layer_back` took 90 s, almost none of it in Z3 (`--timing`: 90,593 ms in `process_one_decl`; every
    query under 0.01 s). Each half of the proof checked alone in under 0.3 s. The cause was the closing step:
    `let (beta, s7) = Some?.v (run sample_challenge s6) in assert (... next_claim ... beta ...)`. The pattern match
    made F* normalize `run sample_challenge s6`, which unfolds `squeeze` into the sponge and the permutation. Fix: the
    lemma ends in `run (layer_finish ...) s7`, and `run_layer_finish` states `Some (next_claim ..., s)` separately.
    The module then takes 1.5 s.
12. `Unfold.run_layers_step`: the solver did not unfold `keccak_layers` on `i :: rest`. Fix: the one-step equation by
    `norm [delta_only [`%keccak_layers]; zeta; iota; primops]`, as `sumcheck_unfold` does.
13. `Unfold.run_keccak_open` failed, with the slot weights' fold in the goal. Fix: `open_result`, opaque to SMT, with
    `open_result_def`.
14. `Layer.layer_front`: `vmu' == keccak_instance_weights r.fs` must not be claimed on failure, and on success its
    length came from nowhere. Fix: the fact under `r.fok ==>`, and `instance_weights_index sv 0`. An existential over
    `s` in the first version became a returned field (`fres.fs`).
15. `Layer.layer_back`: the eq table's length after `eq_kernel_impl`. Fix: `A.pts_to_len` before and after.
16. `Open.open_impl`: `fold_all`'s ghost `rows` was not inferred (Error 228). Fix: pass it.
17. `First.first_impl`: the segment and lane point were existentials in the postcondition, and Pulse could not
    instantiate them ("Cannot check relation with uvars"). Fix: they are functions of the start state, `seg_of s` and
    `lp_of s` (`RS.samples`).
18. `Steps.input_impl`: the input point after three copies. Fix: `in_point_eq`, which takes the three intermediate
    arrays and the copies' frames.
19. `KeccakGkr.verify_keccak_impl`: `kscratch k (SZ.v log_steps - 3)` is ill-typed (`int`), and with `Ly.sub` the
    layer scratch `lscratch k.lb (Ly.sub ...)` did not match `lscratch k.lb (SZ.v np)`. Fix: `Ly.sub` in the
    signature and a `rewrite` after unfolding and before each fold.
20. The test segfaulted on the `log_steps` mutation: a reversed Zig range when the new height was smaller. A test
    bug.

### Tests

`test/keccakgkr_test.zig` with `test/keccakgkr_pulse.c` (`dist-keccakgkr/LeanVm.c`) and `test/keccakgkr_lowstar.c`
(`dist-keccakgkr/lowstar_snap/LeanVm.c`: `dist/lowstar/LeanVm.c` with the definition of
`Lowstar_KeccakGkr_verify_keccak` renamed to `Lowstar_KeccakGkr_verify_keccak_inner`; the wrapper in
`keccakgkr_lowstar.c` takes the original name, so the whole verifier calls it, and it records the transcript, the
instance point and the output lanes on entry and the status and results on exit). The earlier scaffolding's
`dist-keccakgkr/lowstar_hooked.c` is replaced by `lowstar_snap/`.

For each of the 12 fixtures the Low* verifier runs the whole proof (it accepts) and the hook takes the snapshot. Both
sides then run the step from it: Low* `verify_keccak_inner` on a copy of the transcript, Pulse `verify_keccak_impl`
from the same transcript (converted: waiting scalars into the rate lanes they will occupy). On every case they must
agree on accept or reject. On accept they must agree on the word, both points, the 64 slices, the transcript after
the step (lanes, waiting scalars, ground challenge, stream offset, opening offset) and the next sample. The honest
runs also equal what the step returned inside the whole Low* verifier. All 12 fixtures have `log_steps` 9 and read
1,250 scalars in the step.

1,200 cases a fixture, 12 kinds in turn, 14,400 in all; no disagreement:

| Kind | Mutation | Both accept | Both reject |
| ---: | --- | ---: | ---: |
| 0 | none | 1,200 | 0 |
| 1 | a bit of a scalar the step reads | 0 | 1,200 |
| 2 | a scalar the step reads replaced by a random element | 0 | 1,200 |
| 3 | a scalar the step reads set to zero | 212 | 988 |
| 4 | the stream cut inside the step | 0 | 1,200 |
| 5 | a bit of the transcript (lanes, waiting scalars) | 786 | 414 |
| 6 | a coordinate of the instance point replaced | 500 | 700 |
| 7 | an output lane replaced | 0 | 1,200 |
| 8 | `log_steps` moved within `[4, 30]` | 0 | 1,200 |
| 9 | two scalars the step reads swapped | 103 | 1,097 |
| 10 | a bit of a scalar after the step | 1,200 | 0 |
| 11 | a scalar bit and an output lane together | 0 | 1,200 |

Accepted mutations, all on both sides: transcript bits in the rate lanes are overwritten at the next permutation; a
zeroed scalar was often already zero; swapped scalars are often equal. Changed instance coordinates are accepted in
about 40% of cases, spread evenly over all nine coordinates (a separate run counted 49 to 65 accepts per coordinate);
why the fixtures' proofs survive them was not looked into.

Also: `transpose_impl` against Low* `linear_transpose` on 2,000 random weight vectors, `instance_weights_impl` against
Low* `instance_weights` on 100,000 random points, all equal.

Not covered: `log_steps` other than 9 on an honest proof (the fixtures all have 9), and transcripts from a fresh
sponge.

```
H=$HOME/.cache/lodestar-lowstar/hacl-pulse-635c0d27; K=$HOME/.cache/lodestar-lowstar/karamel
nix develop $HOME/.config/nix-darwin#zig --command zig test test/keccakgkr_test.zig test/keccakgkr_pulse.c \
  test/keccakgkr_lowstar.c -I dist-keccakgkr -I c -I $H/c -I $K/include -I $K/krmllib/dist/minimal -lc -O ReleaseFast
```

About 21 s with the benchmark. The fixtures' path is `fixtures` at the top of the test file. Needs
`dist/lowstar/LeanVm.c` and the snapshot copy:

```
mkdir -p dist-keccakgkr/lowstar_snap && cp dist/lowstar/LeanVm.h dist-keccakgkr/lowstar_snap/
sed '7636s/^Lowstar_KeccakGkr_verify_keccak($/Lowstar_KeccakGkr_verify_keccak_inner(/' dist/lowstar/LeanVm.c \
  > dist-keccakgkr/lowstar_snap/LeanVm.c
```

(Line 7636 is the definition in the current `dist/lowstar/LeanVm.c`; `diff` shows that one line changed.)

#### Negative check

`verify_keccak_impl`'s postcondition with `result_of vip' vop' vsl'` in place of `result_of vop' vip' vsl'` (the two
points swapped): Error 19 at the returned result, 12.8 s. Restored; `cmp` against the saved copy found no difference,
and the module was then re-verified from scratch with every other KeccakGkr module (below).

### Benchmark

The step from the snapshot, median of 11 alternating trials per fixture, `-O ReleaseFast`, M2 Pro, setup (transcript
copy, arena clear) outside the clock. Low*: `verify_keccak_inner`. Pulse: `verify_keccak_impl`.

| Fixture | `log_steps` | Low* µs | Pulse µs | Pulse / Low* |
| --- | ---: | ---: | ---: | ---: |
| chain1000-rate3 | 9 | 1341 | 516 | 0.38 |
| chain300-rate2 | 9 | 1342 | 515 | 0.38 |
| chain4-rate1 | 9 | 1339 | 516 | 0.39 |
| conditionals-rate2 | 9 | 1343 | 516 | 0.38 |
| fibonacci-rate4 | 9 | 1350 | 516 | 0.38 |
| hash-heap-chain-rate3 | 9 | 1341 | 516 | 0.38 |
| hash-slices-rate1 | 9 | 1341 | 516 | 0.38 |
| heapbuf-dyn-rate2 | 9 | 1342 | 516 | 0.38 |
| hint-rate4 | 9 | 1340 | 515 | 0.38 |
| match-arms-rate3 | 9 | 1339 | 514 | 0.38 |
| unroll-rate4 | 9 | 1341 | 516 | 0.38 |
| wots-walk-rate1 | 9 | 1342 | 517 | 0.39 |

One run. Not profiled. The Pulse code does more field products than the Low* port (the full local eq table, the next
weights per position, the folded slot table), so the gain is not from doing less arithmetic; NOTES.md's benchmark
puts the E product at 0.43x Low* time with PMULL.

### Verification and extraction

Each module checked into `obj-kgkr2` in dependency order, one `fstar.exe` call each, with the Makefile's flags (every
dependency through `Bus` was current in the copied cache; `Spec.KeccakGkr` and `.Tables` were stale and rechecked):

```
F=$HOME/.cache/lodestar-lowstar/fstar-nightly/fstar/bin/fstar.exe; H=$HOME/.cache/lodestar-lowstar/hacl-pulse-635c0d27
FSTAR="$F --cache_checked_modules --cache_dir obj-kgkr2 --odir obj-kgkr2 --include spec --include code \
  --include $H/lib --include $H/spec --include $H/code/hash --include $H/obj/cache \
  --already_cached Prims,FStar,Pulse,PulseCore,Hacl,Spec --ext optimize_let_vc --warn_error -321 --warn_error @247"
$FSTAR spec/LeanVm.Spec.KeccakGkr.fst
$FSTAR spec/LeanVm.Spec.KeccakGkr.Tables.fst
for m in Data Kernels Table Unfold Layer Open First Steps; do $FSTAR code/LeanVm.KeccakGkr.$m.fst; done
$FSTAR code/LeanVm.KeccakGkr.fst
$FSTAR --codegen C --custard_unit LeanVm --custard_monomorphize_types true --custard_norm_budget 100000000 \
  --custard_entry LeanVm.KeccakGkr.verify_keccak_impl --custard_entry LeanVm.KeccakGkr.Kernels.transpose_impl \
  --custard_entry LeanVm.KeccakGkr.Kernels.instance_weights_impl --custard_entry LeanVm.Transcript.sample \
  -o dist-keccakgkr/LeanVm.c code/LeanVm.KeccakGkr.fst
```

From scratch (dependencies cached), M2 Pro:

| Module | Lines | Seconds |
| --- | ---: | ---: |
| `Spec.KeccakGkr` | 734 | 19 |
| `Spec.KeccakGkr.Tables` | 23 | 10 |
| `KeccakGkr.Data` | 157 | 9 |
| `KeccakGkr.Kernels` | 489 | 18 |
| `KeccakGkr.Table` | 245 | 15 |
| `KeccakGkr.Unfold` | 236 | 2 |
| `KeccakGkr.Layer` | 291 | 6 |
| `KeccakGkr.Open` | 82 | 1 |
| `KeccakGkr.First` | 173 | 4 |
| `KeccakGkr.Steps` | 326 | 11 |
| `KeccakGkr` | 124 | 4 |
| code total | 2,123 | 70 |

The slowest definitions: `Kernels.transpose_out_impl` 9.2 s, `Table.fold_all` 6.2 s, `Steps.input_impl` 4.7 s,
`Table.slot_row` 3.5 s; everything else under 3 s. No query ran past a minute. Extraction takes 1 s from the checked
files.

#### Module order for the Makefile

The two spec modules are already in `MODULES` after `code/LeanVm.Bus.fst`. After `spec/LeanVm.Spec.KeccakGkr.Tables.fst`:

```
  code/LeanVm.KeccakGkr.Data.fst code/LeanVm.KeccakGkr.Kernels.fst code/LeanVm.KeccakGkr.Table.fst
  code/LeanVm.KeccakGkr.Unfold.fst code/LeanVm.KeccakGkr.Layer.fst code/LeanVm.KeccakGkr.Open.fst
  code/LeanVm.KeccakGkr.First.fst code/LeanVm.KeccakGkr.Steps.fst code/LeanVm.KeccakGkr.fst
```

They use `Whir.World`, `Bus.Steps`, `Wire.copy_into`, `Multilinear` and `Sumcheck`, all earlier.

### Spec

`spec/LeanVm.Spec.KeccakGkr.fst` was checked against the Lean (`verifyKeccakLayer`, `keccakLayers`,
`keccakSlotWeights`, `keccakOpen`, `keccakFirstClaim`, `verifyKeccak`, `keccakLinearTranspose`,
`keccakInstanceWeights`, `keccakAlong`) and no difference was found. The stopped agent's lemmas at its end verify and
are kept; the code uses `keccak_constants`, `rmfe_values`, the fold steps, `div_mod_64`, `transpose_g_index`,
`nat_get_index`, `instance_weights_index`, `slot_weights_upto` and `fold_rows_index`. Unused: `rmfe_entries`,
`slot_weights_index`, `run_bind_some`, `run_bind_none`, `run_require`. `Spec.KeccakGkr.Tables` verifies unchanged.

### Not done

- The `KECCAK` table's point and output lanes (`keccak_phase`) and the mapping to `Spec.Verifier`'s result type are
  the caller's (above).
- Not in the Makefile; `make verify` does not check these modules.

## The whole verifier in Pulse: notes

`code/LeanVm.Verifier.fst` and eight helper modules (`code/LeanVm.Verifier.*.fst`) put the module verifiers together
into one `verify`, from the proof's wire bytes to the answer, proved to accept exactly when the Lean statement's
`verifyWith` accepts the proof `Proof.fromBytes` decodes. `spec/LeanVm.Spec.Top.fst` instantiates
`LeanVm.Spec.Verifier`'s phases with the module spec programs and states the top level. No admit, assume, `--lax` or
`admit_smt_queries`; the only assumptions are still the three clmul axioms in `code/LeanVm.Clmul.fst`. No existing
module changed, spec or code; no existing definition changed.

### What is proved

```
fn verify (vb: vbufs) (bc: A.array U64.t) (len: SZ.t) (pub: A.array U64.t) (wire: A.array U8.t) (wlen: SZ.t) ...
requires vscr vb (SZ.v len) ** A.pts_to bc #pb vbc ** A.pts_to pub #pp vpub ** A.pts_to wire #pw vwire **
         pure (SZ.v len == Seq.length vbc /\ Seq.length vbc < pow2 64 /\ SZ.fits (9 + 8 * SZ.v len) /\
               Seq.length vpub == 4 /\ SZ.v wlen == Seq.length vwire /\ SZ.v wlen < pow2 64 /\
               SZ.v wlen / 16 <= SZ.v vb.cap)
returns ok: bool
ensures vscr vb (SZ.v len) ** A.pts_to bc #pb vbc ** A.pts_to pub #pp vpub ** A.pts_to wire #pw vwire **
        pure (Seq.length vpub == 4 /\ ok == verify_bytes vbc vpub vwire)
```

with, in `LeanVm.Spec.Top`:

```
let verify_bytes bytecode public_input b =
  match W.from_bytes b with Some pf -> verify_with bytecode public_input pf | None -> false
let verify_with bytecode public_input pf =
  run_proof (lean_vm_verifier_program ph bytecode public_input) (seed bytecode public_input) pf
let run_proof p sp pf =
  match run p { sponge = sp; stream = pf.stream; openings = pf.openings; roots = Seq.empty } with
  | Some (true, s) -> Seq.length s.stream = 0 && Seq.length s.openings = 0
  | _ -> false
let seed bytecode public_input = SP.initial (digest_words (BC.fiat_shamir_iv bytecode)) public_input
```

`lean_vm_verifier_program` is `LeanVm.Spec.Verifier`'s, unchanged, at `ph`. `run_proof`, `seed` and `verify_with`
transcribe `runProof`, `spongeSeedWith` and `verifyWith` (`LeanVmVerifier.lean` lines 432-439 and 2210-2219) over
Keccak-f[1600]. `vscr` only states the sizes of the caller's buffers (and the flags some scratch predicates require);
`vb.cap`, the decoded stream's room, at least a sixteenth of the wire's length, makes decoding refuse nothing that
`fromBytes` accepts (`stream_bound`).

`public_input` is the Lean's `Digest`, four 64-bit words. `digest_words` reads a 32-byte digest as its four
little-endian words; `LeanVm.Spec.Merkle` defines a digest as the little-endian bytes of the Lean's words, so the
IV's words are the Lean's IV.

#### The instantiation

`ph : phases vlayout forms_t` (`LeanVm.Spec.Top`):

| Field | Is |
| --- | --- |
| `n_tables`, `n_trees`, `n_constraints` | 6, `SB.n_trees`, the sum of `SB.n_constraints` over the generated tables (2, `ncons`) |
| `global_column_bases`, `op_keccak`, `keccak_out`, `memory0`, `memory1`, `qkeccak`, `min_log_stack`, `max_log_stack` | `LY.global_column_bases`, 5, 40, 0, 1, 4, 16, 30 |
| `build_layout` | `buildLayout`: `log2Strict` of the bytecode's length, the window checks, `max (log2Ceil rows) floor` per table, `LY.placements_of (LY.column_kappas ...)`; the bus's view is `SB.layout_of` |
| `stack_log`, `table_log_heights`, `variable_count`, `eq_above`, `on_stack` | `Layout.stackLog`, `.tableLogHeights`, `Layout.placement` (default `{0, 0}`), `Placement.eqAbove`, `ColumnClaim.onStack` |
| `multilinear_eval`, `digest_halves` | `ML.multilinear_eval`, the digest's words as two halves |
| `commit_stack`, `read_ood`, `verify_stacked_opening` | `Spec.Whir`'s |
| `verify_bus_balance` | `SB.verify_bus_balance 6 SB.padding_of`, its result mapped to the frame's `bus_result` (`bus_conv`) |
| `table_sumcheck` | `SB.table_sumcheck SB.tables`, its list as a sequence (`rows_seq`) |
| `verify_keccak` | `SK.verify_keccak`, its flat triple and its own `column_claim` mapped to the frame's (`keccak_conv`) |
| `ring_switch` | `RS.ring_switch` |

Every mapping is a `Ret` of a pure conversion through a named continuation.

### Design

#### The frame with named continuations

The frame's steps are lambdas (`fun (layout, rate) -> ...`), which `run_bind` cannot name. `Spec.Top` restates the
frame with one named continuation per step (`ras` to `ras5` for `readAnnouncedSizes`, `tp`, `tp1`, `tp2` for
`tablePhase`, `pip`, `pip1`, `kp`, `rs_weight`, and `ve`, `ve1` to `ve8` for `verifyExecution`) and proves each
equal to the frame's definition by `norm [delta_only [...]]; trefl ()` (`ras_eq`, `tp_eq`, `pip_eq`, `kp_eq`,
`rsc_eq`, `ve_eq`, `program_eq`). The named versions keep the original's `let`s, so the two terms are the same after
unfolding; a negative test (an `ood` dropped from `ve8`) fails.

#### One function per continuation, each ending in the next

Each step's function takes the world at the state the run has reached and returns whether the rest of the run is
accepted: `r == fin (run (ve_k args) s)`, `fin` being `run_proof`'s final test. A function does its step, relates the
step's run to its module's postcondition, and calls the next step's function last. So each proof composes one
`run_bind`, and the whole chain is `verify`'s:

| Module | Function | Proves `r == fin (run ... s)` of |
| --- | --- | --- |
| `Verifier` | `verify` | `verify_bytes` (through `top_eq`) |
| `Verifier.Sizes` | `sizes_impl` | `ran_to (ras ph bc)`: step 1, the layout in memory (`lay_rep`) |
| `Verifier.Front` | `front_impl` | `ve1`: `commit_stack_impl`, `read_ood_impl`, then `bus_impl` |
| `Verifier.Tables` | `bus_impl` | `ve3`: `verify_bus_balance_impl`, then `tables_impl` |
| `Verifier.Tables` | `tables_impl` | `ve4`: `tphase_impl` (the table phase), `tclaims_impl`, then `public_impl` |
| `Verifier.Keccak` | `public_impl` | `ve5`: the public input's challenge and claims, then `keccak_impl` |
| `Verifier.Keccak` | `keccak_impl` | `bind (keccakPhase ...) (ve7 ...)`: `verify_keccak_impl` at the table's height, then `ring_impl` |
| `Verifier.Ring` | `ring_impl` | `bind (ringSwitch ...) (ve8 ...)`: `w_ring_switch`, then `open_impl` |
| `Verifier.Opening` | `open_impl` | `ve8`: `open_whir` (the stacked opening to WHIR's terminal check), `open_finish` |

#### The claims

The frame collects column claims and keeps those with a placement, `seq_filter_map (on_stack layout) claims`. The
code keeps each kept claim in a slot of `Verifier.Claims.store`: its point (64 entries), its placement and its value.
`add_claim` appends a column claim when its column is committed, and its postcondition is the filter's next prefix
(`add_spec`, `sfm_append`). `store_rep` (opaque to SMT, with `store_facts`, `store_slot`, `store_step`) says slot `i`
holds claim `i - 1`: its weight is the partial application `ML.eq_eval (LY.stack_point p point sl)`, the same term
`on_stack` builds, so no lambda is compared. Slot 0 is the ring-switched claim, written last, and slot `n` the
out-of-domain claim: the whole list is `stacked_claims ph lay rt rw claims ood`.

#### The layout's placements in memory

`LeanVm.Layout.placements_of_impl` writes each column's placement as a committed flag, a variable count and an index,
zeros for none. The default placement is `{0, 0}`, so `placement_of lay c` is the arrays' pair in both cases
(`placement_at`), and `on_stack` reads the flag.

### What the modules left to the caller, and how it is closed

| Left by | What | Closed by |
| --- | --- | --- |
| Wire | `cap >= len / 16` for `decode` to refuse nothing more than `fromBytes` | `stream_bound` (`|stream| <= len / 16`, from `read_proof_c`) and `verify`'s precondition on `vb.cap` |
| Wire, World | the world: the stream as an array of exactly `slen`, the refs, the flat openings as `pdata`, `state_ok` at the start | `verify`: a `Sub` view of the stream, `let mut` refs, `world_start` (the start state's `pstate_rep` and empty roots) |
| Bytecode | the IV is a byte digest; the transcript wants words | `digest_words_impl` and `load_word`, proved to compute `le_val` of each 8-byte group |
| Transcript | the seed | `T.init` on the IV's words and the public input: `sponge_rep ... (seed bc pub)` |
| Layout (Leftovers notes) | `column_kappas` in code, the table heights, `buildLayout`'s checks | `Verifier.Sizes`: `heights_impl` (`max (log2Ceil rows) floor`), `kappas_impl` with `kappas_eq` (`nats32 vk == seq_of_list (column_kappas ...)`), `log2_strict_impl` and the window checks, `placements_of_impl`, the stack's range; `ras_ok`, `build_none`, `ras_fail_*` prove `ras_res` (step 1's checks as a function) |
| Bus | the bytecode check: the frame passes `computed_bytecode_value ph`, the bus code proves `require_of BC.computed_bytecode_value` | `cbv_eq` (`seq_map of_k words == words_e words`), `bus_bv_eq` (the two bus runs equal), `run_inst_bus` |
| Bus | its result in the frame's type | `bus_of`; `bus_tail_facts` gives the point (`gsl pt depth`), the totals, the forms as `forms_rep`, and the four claims at `pt[0, min (lm, depth))` and `pt[0, min (lb, depth))` (`bus_claims4`) |
| Bus | the table phase (`tablePhase`): the grind, `xi`, its five powers, `take`/`drop`, the target | `tphase_impl`: `grinding_bits 4 = 0` so no grind (`grind4`), `w_sample`, `powers_impl`, both halves lent as half-permission `Sub` views, `dot_impl` for the target, then `table_sumcheck_impl`; `run_tp` and `run_tables` relate it to `tp2` and `rows_seq` |
| Bus | the table sumcheck's rows as the frame's evaluations and claims | `evals_of` (the list as a sequence), `evals_index`; `tcc_eq` proves `table_column_claims ph evals == Seq.init 153 tclaim` (column `5 + k`, its table's point, `ev[k]`), by `zc_from` over the six tables; `table_claims_impl` adds them |
| KeccakGkr | the `KECCAK` table's point and output lanes | `kp_value`: `keccakPhase`'s `(point, values)` is `(tpt[0, h5), ev[61, 153))`, the lanes `ev[101, 126)`; `evals5` |
| KeccakGkr | `4 <= log_steps <= 30` | `lay_rep`: the `KECCAK` height is at least its floor 9 and at most 30 |
| KeccakGkr | scratch of `log_steps - 3` entries | `keccak_full`: the point arrays and the pack flags lent as `Sub` views of 27-entry arrays, the `kbuf` rebuilt around them |
| KeccakGkr | its flat result in the frame's types | `keccak_conv`, `ve7_step`; the output claim (`kclaim`) into the store |
| RingSwitch | `ring_switch_impl` speaks of the transcript, not the world | `w_ring_switch`, with `ring_keep` (the run keeps the roots and the openings) |
| RingSwitch | the weight is a function of the opening point; the code has its 64 coefficients | `rs_weight_eq`; `ring_claim_weight` evaluates `eqAbove(q_keccak) * ringWeight point (take x vc) coeffs` (`eq_above_or_one` for a window past the point, `rwf_trunc` to evaluate on equal-length prefixes) |
| WHIR | the terminal basis value: every stacked claim's weight at the rotated point | `weights_impl`: slot 0 by `ring_claim_weight`, the column claims by `stack_weight` (`eq_eval` of the claim's stack point, which it builds entry by entry, `sp_entry`), the out-of-domain claim by `eq_eval_impl`; `stacked_basis_impl`; `whir_finish`; `verify_whir_complete` |
| WHIR | room for five more roots | `w.mr = 8`, and every step keeps `nroots` (one root after `commit_stack`) |
| WHIR | claims' values as an array of exactly `nc` | `values_ok`; `Sub` views of `nc` entries |
| (frame) | `publicInputPhase` in code | `public_impl`: `w_sample`, `limb_impl` (`multilinear_eval_impl` on the two-entry line), `pub_point_impl` (`run_pip1` is the phase's value) |
| (frame) | `Transcript::finish` | `w_finished`: the stream offset is `slen` and the phase cursor `nph` |

### What did not work, and what fixed it

#### `sizes_impl` ran Z3 for more than seven minutes
1. One function for the reads, the checks, the heights, the log-sizes and the placements: Z3 at 99% after seven
   minutes on one query; stopped.

Fix: `rows_impl`, `build_impl`, and every relation to the spec in pure lemmas (`ras_ok`, `ras_fail_head`,
`build_none`, `ras_fail_build`, `ras_done`). Then `ras_ok` took 119 s and failed; intermediate equalities asserted
(`k_to_nat (get_d ann 0 zero).c0 == lm`, `build_layout ... == Some lay`, the stack log): 1 s.

#### `kappas_eq` timed out on the five fixed columns
1. One lemma for all 158 columns: the index into the literal list `[lm; lm; lm; lb; q]` timed out.
2. `front_index` (the literal list's index by `assert_norm` per case): the same, as the list's length needs five
   unfoldings.

Fix: `col_split` (the list is the literal then the tables', with `assert_norm` on the literal's length), `col_low`,
`col_high`, `col_kappa`, each with a small context.

#### Lengths after a call whose postcondition does not state them
`placements_of_impl` (its scratch), `verify_bus_balance_impl` (`cur`, `tot`), `ring_switch_impl` (every output),
`multilinear_eval_impl` (the table): the length was needed after the call and the solver timed out (in
`w_ring_switch`, five goals after seven minutes). Fix: `A.pts_to_len` before the call, so the array's length is
known, and after it.

#### `store_rep`'s quantifier swamped `add_claim`
1. `store_rep` transparent: each query in `add_claim` took two minutes, and `slot_ok` at the new slot and its bound
   timed out.
2. A local lemma for the frame inside the Pulse function: Error 168 (NOTES.md, KeccakGkr 2).

Fix: `store_rep` opaque to SMT, `store_facts`, `store_slot`, `store_step` (top level), `slot_new` for the new slot,
and the written values asserted one by one. `add_claim` then takes 12 s.

#### Ghost arguments only in pure facts
`add_claim`'s list so far, `weights_impl`'s committed flags, `open_impl`'s: Error 228, unresolved uvars. Fix: pass them
(`#(hide (SV.seq_filter_map (on_stack lay) ...))`).

#### Names
1. A binder `(#ph: perm)` shadowed `Spec.Top.ph`: Error 189 at the next `ph`. Renamed `#phg`.
2. A binder `(#evals: ...)`: Error 168, a syntax error at the binder, with the type as a tuple or as an
   abbreviation (`evals_t`). Renamed `#tev`.

#### Two views of one array
1. `Sub.sub xp 0 2` then `Sub.sub xp 2 5`: the first `sub` leaves only `rest`, so the second has no `pts_to`.

Fix: `A.share xp`, each half-permission lent for one window, `A.gather` after (the table sumcheck takes its powers at
any permission).

#### `n_levels - 1 : nat` in a large context
`whir_finish`'s postcondition names `n_levels log_n - 1`; in `open_impl` the subtyping check timed out. Fix: `nl_pos`
before the call, `nl1` for the term.

#### `open_impl` took four minutes, `tables_impl` seven
1. `open_impl` as one function: 245 s.
2. Split into `open_whir` and `open_finish`, the call's precondition stating the basis at `Seq.slice vsc 0 nc` and the
   claims as `stacked_claims ...`, `open_whir`'s postcondition at `SZ.v nc` and `f`: the precondition failed (the two
   terms differ until `SZ.add` and `f` are unfolded).

Fix: both state `Seq.slice vsc 0 (SZ.v n + 1)` and the ghost `f`, and `open_finish` requires `f == stacked_claims ...`.
`open_impl` 86 s, `open_finish` 16 s, `open_whir` 3 s. `tables_impl` (439 s) split into `tphase_impl` and
`tclaims_impl`: 23 s.

#### `stream_bound`
1. The bound from `read_proof_c` and the `Some` case of `read_proof`: the solver did not find the path through the
   nested matches.
2. The case split written out: `16 l <= len` still timed out (`8 * (2 * l)`).

Fix: `sixteenth`, the arithmetic alone.

#### Facts the next step needed in a large context
`U32.v (cast rate) == U64.v rate` (`cast_small`, a refined cast), `log2_strict len == Some log` (asserted where
computed), `run (read_scalars 8) s0 == Some (ann, s1)` (asserted, then `ras_done`), the rate at most 4 for
`SZ.uint32_to_sizet` in `verify` (`rate_le` from step 1's run), the `KECCAK` row of the evaluations (`evals5`).

### Verification time

From scratch, `make verify CACHE=obj-final DIST=dist-final`, M2 Pro: 3,294 s (54 min 54 s), every module in
`MODULES`, the new ones included, no error. Then `make test CACHE=obj-final DIST=dist-final` extracts the C (with
`LeanVm.Verifier.verify` among the entries) and passes all 8 tests; no existing test broke. `cmp` finds no difference between the extracted C
and the development cache's.

The new modules, each checked alone with its dependencies cached:

| Module | Lines | Seconds | Slowest definitions |
| --- | ---: | ---: | --- |
| `Spec.Top` | 360 | 1 | |
| `Verifier.Claims` | 319 | 21 | `add_claim` 12 s |
| `Verifier.Sizes` | 620 | 71 | `kappas_impl` 20 s |
| `Verifier.Opening` | 461 | 120 | `open_impl` 86 s, `open_finish` 16 s |
| `Verifier.Ring` | 148 | 14 | `ring_impl` 12 s |
| `Verifier.Keccak` | 413 | 87 | `keccak_impl` 72 s |
| `Verifier.TableClaims` | 303 | 66 | |
| `Verifier.Tables` | 405 | 139 | `bus_impl` 88 s, `tables_impl` 23 s |
| `Verifier.Front` | 92 | 4 | |
| `Verifier` | 357 | 46 | `verify` 37 s |

No query ran past five minutes in the final code. `bus_impl`, `open_impl` and `keccak_impl` still take more than a
minute each, and I did not split them further: most of their time is the call to the next step, whose pre- and
postcondition name every array the rest of the verifier uses.

#### Negative check

`verify`'s postcondition with `ok == not (verify_bytes vbc vpub vwire)`: Error 19 at the `false` returned when
decoding refuses, 10 s. Restored; `cmp` against the saved copy found no difference, and the from-scratch run above checked the restored
module.

### End to end and fuzzing

`test/e2e_test.zig` (`make e2e`) links the extracted C through `test/verify_pulse.c` (allocates `vbufs` once, sets the
flags the scratch predicates require, `p_verify`) and the Low* C through `test/verify_lowstar.c` (`l_verify`: the IV,
`Lowstar_Wire_decode`, `Lowstar_Verifier_verify`, as `e2e.zig` on the `low` branch does).

All 12 fixtures are accepted by both. Then 1,700 mutations a fixture, ten kinds in turn, 20,400 in all, each run
through both verifiers from the bytes:

| Kind | Mutation | Both accept | Both reject | Disagree |
| ---: | --- | ---: | ---: | ---: |
| 0 | a bit of the proof's bytes | 0 | 2,040 | 0 |
| 1 | a bit of a stream scalar | 0 | 2,040 | 0 |
| 2 | a stream scalar replaced | 0 | 2,040 | 0 |
| 3 | an announced size changed (one of the first eight scalars: below 40, +1, -1 or random) | 11 | 2,029 | 0 |
| 4 | the bytes cut short | 0 | 2,040 | 0 |
| 5 | 1 to 64 bytes appended | 0 | 2,040 | 0 |
| 6 | a bit of a Merkle opening's bytes | 0 | 2,040 | 0 |
| 7 | a bit of the public input | 0 | 2,040 | 0 |
| 8 | a bit of a bytecode word | 0 | 2,040 | 0 |
| 9 | the bytecode halved or doubled (zeros) | 0 | 2,040 | 0 |

No disagreement. The eleven accepted size changes all drew the size's own value (the harness prints each): no change.
The run takes 45 s.

### The Keccak step's instance point

The KeccakGkr notes saw a changed coordinate of the instance point accepted about 40% of the time by the step alone.
`test/inst_test.zig` runs the whole Pulse verifier from `dist-inst/LeanVm.c`, the extracted C with two calls added
around the step in `LeanVm_Verifier_Keccak_keccak_impl`: `inst_hook` replaces coordinate `j` of `inst` (the
`KECCAK` table's point) by a random element before `verify_keccak`, `inst_after` records whether the step accepted.
40 random elements per coordinate, 9 coordinates, 12 fixtures:

| Run | Step accepts | Whole proof accepted |
| --- | ---: | ---: |
| the step's output claim at the changed point (the verifier as written) | 1,800 of 4,320 | 0 |
| the output claim's point put back to the honest one after the step | 1,800 of 4,320 | 1,800 |

The step's acceptance depends on the fixture, not on the coordinate or the value: it accepts every change on the five
fixtures whose programs never call Keccak (fibonacci, conditionals, heapbuf-dyn, hint, match-arms) and none on the
seven that do. In the first five the `KECCAK` table holds only padding rows, all the same permutation, so every
quantity the step checks is the same at every instance: `eqKernel (inst.take 4)` sums to one over identical values,
and `inst.drop 4` indexes identical packs.

End to end the change is never accepted. What binds the instance point is the step's output claim on `q_keccak`,
`⟨qkeccak, rLow ++ inst.drop 4 ++ slot, word⟩` (`LeanVmVerifier.lean` line 1980, `rLow = inst.take 4` at line 1966):
`verifyExecution` appends it to the claims (line 2146) and puts it on the stack (`ColumnClaim.onStack`, line 1088,
via line 2150), and WHIR's opening of the committed stack checks it. The first claim's `mu` and point (line 1954) and
the ring switch's point (line 1987) do not bind it: with the output claim's point restored after the step, every
change the step accepts is accepted by the whole verifier. The instance point itself is the table sumcheck's point
(line 2115), drawn from the transcript, so a prover cannot choose it; the output claim is what ties the reduction's
claim to the committed column at that point.

### Benchmark

`bench/verify_bench.zig` (`make bench-verify`): each fixture from the bytes (IV, decoding, the walk) through
`p_verify` and `l_verify`, Zig 0.17.1 `-O ReleaseFast`, both in one binary, median of 11 alternating trials of 20
runs each, M2 Pro.

| Fixture | Words | Proof bytes | Low* µs | Pulse µs | Pulse / Low* |
| --- | ---: | ---: | ---: | ---: | ---: |
| chain1000-rate3 | 2048 | 136556 | 3358 | 2675 | 0.80 |
| chain300-rate2 | 2048 | 127160 | 3513 | 2977 | 0.85 |
| chain4-rate1 | 2048 | 170328 | 4135 | 3744 | 0.91 |
| conditionals-rate2 | 2048 | 119856 | 3228 | 2436 | 0.75 |
| fibonacci-rate4 | 1024 | 93656 | 2713 | 1788 | 0.66 |
| hash-heap-chain-rate3 | 1024 | 101956 | 2875 | 2015 | 0.70 |
| hash-slices-rate1 | 512 | 167848 | 4138 | 3793 | 0.92 |
| heapbuf-dyn-rate2 | 512 | 119952 | 3182 | 2437 | 0.77 |
| hint-rate4 | 512 | 92032 | 2697 | 1808 | 0.67 |
| match-arms-rate3 | 4096 | 101860 | 2953 | 2045 | 0.69 |
| unroll-rate4 | 1024 | 91928 | 2683 | 1774 | 0.66 |
| wots-walk-rate1 | 2048 | 163896 | 4151 | 3719 | 0.90 |

Two runs agreed within 0.01 on every ratio.

Not profiled. Per module the Pulse code was faster before (bus 0.36x, Keccak GKR 0.38x, WHIR 0.73-0.84x), while the
decoder and the Merkle openings are at parity with Low*; the ratio tracks how much of a fixture's time is the opening
(the rate 1 fixtures, the largest proofs, are at 0.90).

### Commands

```
make verify CACHE=obj-final DIST=dist-final
make test CACHE=obj-final DIST=dist-final
make e2e CACHE=obj-final DIST=dist-final
make bench-verify CACHE=obj-final DIST=dist-final
```

The instance-point experiment (`dist-inst/LeanVm.c` is `dist-final/LeanVm.c` with `inst_hook(inst, ls);` before
and `inst_after(r.kok, outp, ls);` after the `keccak_full` call in `LeanVm_Verifier_Keccak_keccak_impl`, and their
two declarations after `#include "LeanVm.h"`):

```
H=$HOME/.cache/lodestar-lowstar/hacl-pulse-635c0d27; K=$HOME/.cache/lodestar-lowstar/karamel
nix develop $HOME/.config/nix-darwin#zig --command zig build-exe test/inst_test.zig test/verify_pulse.c \
  test/inst_hook.c -I dist-inst -I dist -I c -I $H/c -I $K/include -I $K/krmllib/dist/minimal -lc -O ReleaseFast \
  -femit-bin=dist-inst/inst
dist-inst/inst            # the verifier as written
dist-inst/inst restore    # the output claim's point put back
```

During development each module was checked into `obj-top` (a copy of `obj-kgkr2`) with the Makefile's flags, one
`fstar.exe` call each, in the Makefile's order.

## Differential test of the Pulse verifier against the Lean statement's verifier: notes

The extracted Pulse verifier (`dist-final/LeanVm.c`, `LeanVm_Verifier_verify`) and the Lean statement's own
executable verifier (`lake exe leanvm-verify`, `formal/lean_vm/cli/LeanvmVerify.lean`) were run on the same bytecode,
public input and wire bytes: the 12 fixtures, in both proof forms, and 129,699 mutations of them. They returned the same verdict on every
case. The point of the test is the step no proof covers: the F* specs in `spec/` are a hand transcription of the
Lean, and `verify` is proved against those specs, not against the Lean.

### Setup

#### The Lean exe

The Lean tree is a copy of another session's checkout at `/private/tmp/claude-501/s/842920386437/scratchpad/lean-formal`.
`leanvm-verify` imports `Statement.LeanVmVerifier` and `Statement.Fast.FieldWords`, which import Mathlib and
CompPoly, so the build needs `lean_vm/lake-manifest.json`'s git packages. Lake fetched 16 packages in all: mathlib, CompPoly,
VCVio, PolyFun, Clean and ArkLib, and their own dependencies (batteries, aesop, Qq, plausible, proofwidgets,
importGraph, LeanSearchClient, cslib, Cli, QuantumFoundations). Mathlib's 9,117 oleans came from its cache, so no
Mathlib module was elaborated here; the build compiled the C of the exe's import closure and linked it.

```
cd lean-formal/lean_vm
lake exe cache get
lake build leanvm-verify        # 6,387 jobs, 88 s after the cache
```

Toolchain `leanprover/lean4:v4.36.0`. `ulimit -v`, which fuzz-verifier.py's usage puts around the build, is
refused on macOS and was skipped.

#### The Pulse side

`test/lean_diff_pulse.c` reads lines `<bytecode> TAB <public input> TAB <proof wire>` and prints `accept` or `reject`
from `p_verify` (`test/verify_pulse.c`, unchanged). It answers `input ...` instead when the files cannot be passed to
`p_verify`: a bytecode whose length is not a multiple of 8, or a public input that is not 32 bytes. The Lean's
`decodeWords` and `decodeDigest` (`LeanVM/Protocol/Verifier.lean` lines 78-82) refuse both, so the driver counts
such a case as agreeing only if the Lean rejects.

```
H=$HOME/.cache/lodestar-lowstar/hacl-pulse-635c0d27; K=$HOME/.cache/lodestar-lowstar/karamel
nix develop $HOME/.config/nix-darwin#zig --command zig build-exe test/lean_diff_pulse.c test/verify_pulse.c \
  -I dist-final -I c -I $H/c -I $K/include -I $K/krmllib/dist/minimal -lc -O ReleaseFast -femit-bin=<out>/lean_diff_pulse
```

#### The driver

`test/lean_diff.py` imports `formal/lean_vm/scripts/fuzz-verifier.py` unchanged and uses its `instrument`
(`leanvm-verify --events`, the honest proof's phase, root and nonce offsets), `structured_cases`, `random_case`
and `apply`. It adds `make e2e`'s ten kinds (`test/e2e_test.zig`) as `e2e-0` to `e2e-9`, applied to `proof.wire`.

Every comparison is on wire bytes: the Lean exe in its wire form (`verifyWire`, `cli/LeanvmVerify.lean` line 56:
`Proof.fromBytes` over Keccak-f[1600], then `verify`) against `p_verify`. A fuzz case that edits `stream.bin` or
`merkle_phases.bin` is re-encoded to wire by `to_bytes`, a transcription of the Lean's `Proof.toBytes`
(`LeanVM/Wire/Encoding.lean` lines 275-305: `u32Bytes`, `phaseToBytes`). Before any case runs, the driver checks
that `to_bytes` of each fixture's structured proof is that fixture's `proof.wire`, byte for byte; all 12 are. For those
cases the Lean exe also runs on the structured files (`verifyStructured`, line 48); that verdict, `lean_s`, says
whether the re-encoding kept the mutation and is not compared with Pulse. A structured case that the Lean's readers
refuse (a stream that is not whole scalars, a phases file `readPhases` does not read whole) has no wire form; only
`lean_s` runs, and it must reject.

Case order is shuffled across fixtures and kinds. Each case is one JSON line in `cases.jsonl`; a rerun skips the
logged ones. macOS refuses `RLIMIT_AS`, so each Lean run is watched instead and would be stopped past 2.5 GB
resident or 900 s. No run came near either.

```
python3 -I test/lean_diff.py --lean-exe lean-formal/lean_vm/.lake/build/bin/leanvm-verify \
  --pulse-exe <out>/lean_diff_pulse --fixtures /private/tmp/claude-501/s/898838095928/scratchpad/fixtures \
  --out <out>/run1 --random 2500 --e2e 8000 --jobs 11
python3 -I test/lean_diff_report.py <out>/run1/cases.jsonl
```

Per fixture: all of fuzz-verifier's fixed cases (3,723 over the 12), 2,500 of its random cases, and 8,000
`make e2e` cases, 800 of each kind. The run took 12,942 s (3 h 36 min) at 11 Lean processes on an M2 Pro (12 cores,
32 GB). The log is `/private/tmp/claude-501/s/842920386437/scratchpad/run1/cases.jsonl` (49 MB), with the report
in `report.txt` beside it.

### Lean exe timings

Serial, nothing else running, median of 5 runs, both forms accept:

| Fixture | Wire form, s | Structured form, s |
| --- | ---: | ---: |
| chain1000-rate3 | 1.18 | 0.37 |
| chain300-rate2 | 1.13 | 0.39 |
| chain4-rate1 | 1.12 | 0.43 |
| conditionals-rate2 | 0.99 | 0.37 |
| fibonacci-rate4 | 0.93 | 0.33 |
| hash-heap-chain-rate3 | 0.94 | 0.34 |
| hash-slices-rate1 | 1.11 | 0.42 |
| heapbuf-dyn-rate2 | 0.98 | 0.35 |
| hint-rate4 | 0.92 | 0.33 |
| match-arms-rate3 | 0.95 | 0.34 |
| unroll-rate4 | 0.93 | 0.33 |
| wots-walk-rate1 | 1.12 | 0.43 |

The exe starts in 0.03 s (its usage error) and peaks at about 50 MB resident. About 0.6 s of each wire run is
`Proof.fromBytes`, which hashes every leaf and the pruned nodes in Lean, so a rejected wire proof costs about as
much as an accepted one. In the run, at 11 at once: wire median 0.99 s, p99 1.62 s, max 7.7 s; structured median
0.38 s. Pulse, file reads included, has a median of 3 ms.

### Results

"Both accept" counts cases where both verifiers accept. Every one of them has wire bytes, bytecode and public input
equal to the honest fixture's: either the mutation was a no-op, or the re-encoding dropped it (next section). "Not
passable" cases are those the Pulse API cannot take (see the Pulse side); the Lean rejected all 36. "No wire form"
cases ran only on the Lean's structured form, and it rejected all 390.

| Kind | Mutation | Cases | Both accept | Both reject | Disagree | Not passable | No wire form | `lean_s` rejects, wire accepted |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| honest | the fixture, structured and wire | 24 | 24 | 0 | 0 | 0 | 0 | 0 |
| phase | a bit of a phase's first, middle or last scalar | 696 | 0 | 696 | 0 | 0 | 0 | 0 |
| root | a bit of a commitment root half | 148 | 0 | 148 | 0 | 0 | 0 | 0 |
| nonce | a bit of a proof-of-work nonce | 1,242 | 0 | 1,242 | 0 | 0 | 0 | 0 |
| opening | a bit of a leaf word or sibling | 120 | 33 | 87 | 0 | 0 | 0 | 33 |
| position | a path's position changed, swapped or out of range | 120 | 0 | 120 | 0 | 0 | 0 | 0 |
| shape | leaf, path, phase lengths and counts | 240 | 48 | 132 | 0 | 0 | 60 | 48 |
| rows | a table's announced row count | 329 | 0 | 329 | 0 | 0 | 0 | 0 |
| public | a bit of the public input | 48 | 0 | 48 | 0 | 0 | 0 | 0 |
| bytecode | a bit of a bytecode byte | 48 | 0 | 48 | 0 | 0 | 0 | 0 |
| length | truncations and appends of every file | 216 | 0 | 132 | 0 | 36 | 84 | 0 |
| wire | fuzz-verifier's wire cases (counts, heights, widths, positions, siblings) | 492 | 0 | 492 | 0 | 0 | 0 | 0 |
| random-flip | a random bit of a structured file | 7,609 | 1,687 | 5,875 | 0 | 0 | 47 | 1,687 |
| random-bytes | 2-8 random bytes of one file | 3,682 | 29 | 3,574 | 0 | 0 | 79 | 29 |
| random-run | a random run of 2-64 bytes | 2,515 | 296 | 2,099 | 0 | 0 | 120 | 296 |
| random-scalar | a scalar replaced by a random element or zero | 5,696 | 0 | 5,696 | 0 | 0 | 0 | 0 |
| random-swap | two scalars of a phase swapped | 2,280 | 0 | 2,280 | 0 | 0 | 0 | 0 |
| random-leaf | a leaf word replaced | 2,414 | 33 | 2,381 | 0 | 0 | 0 | 33 |
| random-sibling | a sibling replaced | 1,843 | 1,031 | 812 | 0 | 0 | 0 | 1,031 |
| random-position | a bit of a path's position below the height | 1,813 | 0 | 1,813 | 0 | 0 | 0 | 0 |
| random-wire | a random bit of the wire | 2,148 | 0 | 2,148 | 0 | 0 | 0 | 0 |
| e2e-0 | a bit of the proof's bytes | 9,600 | 0 | 9,600 | 0 | 0 | 0 | 0 |
| e2e-1 | a bit of a stream scalar | 9,600 | 0 | 9,600 | 0 | 0 | 0 | 0 |
| e2e-2 | a stream scalar replaced | 9,600 | 0 | 9,600 | 0 | 0 | 0 | 0 |
| e2e-3 | an announced size changed (below 40, +1, -1, random) | 9,600 | 42 | 9,558 | 0 | 0 | 0 | 0 |
| e2e-4 | the bytes cut short | 9,600 | 0 | 9,600 | 0 | 0 | 0 | 0 |
| e2e-5 | 1 to 64 bytes appended | 9,600 | 0 | 9,600 | 0 | 0 | 0 | 0 |
| e2e-6 | a bit of a Merkle opening's bytes | 9,600 | 0 | 9,600 | 0 | 0 | 0 | 0 |
| e2e-7 | a bit of the public input | 9,600 | 0 | 9,600 | 0 | 0 | 0 | 0 |
| e2e-8 | a bit of a bytecode word | 9,600 | 0 | 9,600 | 0 | 0 | 0 | 0 |
| e2e-9 | the bytecode halved or doubled (zeros) | 9,600 | 0 | 9,600 | 0 | 0 | 0 | 0 |
| all | | 129,723 | 3,223 | 126,110 | 0 | 36 | 390 | 3,157 |

Each fixture had 10,805 to 10,832 cases. Neither side crashed, and no Lean run timed out or was stopped for memory.

So 126,110 comparisons had inputs different from an honest fixture's, and both verifiers rejected all of them.
Accepts were compared on the 12 honest proofs, in both forms.

The 42 accepted `e2e-3` cases all drew the size's own value (`announced size 2: 4 -> 4` and the like); none
changed the proof.

#### Structured mutations the wire does not carry

In 3,157 structured cases the Lean rejected the mutated structured proof and accepted its re-encoding; Pulse
accepted the re-encoding too. These are not disagreements between the verifiers: the re-encoded wire bytes equal
the honest `proof.wire` in every one of them, so both verified the honest proof. The wire keeps one leaf per
distinct position and, at each level, only the siblings whose node is not climbed by another path
(`phaseToBytes`, `Encoding.lean` lines 284-298). `Proof.fromBytes` recomputes the rest by hashing (`climbLevel`,
line 214). So a changed sibling that another path's node supplies, any change to a path whose position repeats an earlier path's (its leaf, its siblings, its length), and a sibling added above the height (the first path gives the height) leave no trace in the wire; the logged labels are of these sorts (`phase 2 last path one sibling longer`, `phase 0 last path, top sibling`, flips and runs in `merkle_phases.bin`). The Rust `Proof::to_bytes`
behaves the same way. That the verifier on the structured form rejects these is the Lean's business; the Pulse
verifier takes only the wire, so they test nothing on its side.

### Disagreements

None.

### What the test cannot show

1. It compares verdicts only. A spec error that changes an intermediate value but not the verdict on these
   inputs is not seen.
2. Accepts are compared on 12 proofs, all from the Rust prover. Every mutation breaks the transcript, so almost
   every case is decided by the first check after the mutated byte, with later challenges drawn from a different
   sponge state. Each check's reject branch is exercised at many points of the proof. A spec that accepts too much
   in a check that only a proof passing every earlier check reaches would be missed, unless one of the 12 honest
   proofs reaches it with values that expose the difference. Proofs from the Lean's own prover (`leanvm-prove`),
   or crafted proofs that pass a prefix of the checks, would cover more.
3. The bytecodes are the 12 fixtures' and their bit flips, halvings and doublings. Other programs, table shapes,
   and layouts at the edges of `buildLayout`'s windows are not covered.
4. Structured cases are compared through `to_bytes`, a Python transcription of `Proof.toBytes`. It reproduces the 12
   honest wires byte for byte; mutated structured inputs rely on the transcription being right in the cases those
   12 do not exercise.
5. The 36 "not passable" cases are decided by the C wrapper's length checks, not by the extracted code.
6. The Lean exe is the statement's verifier compiled with its `@[csimp]` fast definitions (`Statement/Fast`),
   which are proved equal to the plain ones in Lean. This test takes that proof as given.
7. The Pulse side is `dist-final/LeanVm.c` as found on 2026-12-21, with `p_verify`'s buffers (`P_CAP = 2^20`
   stream entries, so wires up to 16 MB). The largest wire in the run was under 200 KB.

### Files

| File | What |
| --- | --- |
| `test/lean_diff_pulse.c` | the Pulse verifier on files, one line a case |
| `test/lean_diff.py` | the driver: fuzz-verifier's cases, `make e2e`'s, `to_bytes`, both verifiers, the log |
| `test/lean_diff_report.py` | the tables from `cases.jsonl` |
