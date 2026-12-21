# Pulsar

> In space there are no days or nights, no school bells, just endless darkness. So how do scientists tell time out there?
> Surprisingly, they turn to collapsed stars that spin with incredible precision. These remarkable objects, called pulsars, act like clocks built into the universe itself.

A verifier for [leanVM](https://github.com/leanEthereum/leanVM) proofs (`crates/verifier` at
`c5ee9d239e42d0bc8113eb4aee3e2cae5faf1764`), written in Pulse and extracted to C.

F* proves that `verify` accepts a proof exactly when an F* transcription of the Lean statement's verifier (`Proof.fromBytes`, then `verifyWith`)
does, and that it terminates on every input.

This repo does not link the F* transcription to the Lean itself, but a differential test
against the Lean verifier (129,723 cases, no disagreement) passes. `NOTES.md` has the details.

There is an earlier Low* port, memory safe but without a functional spec, on the `low` branch.

## What is F*?

[F*](https://fstar-lang.org) is a functional programming language from Microsoft Research and Inria whose types can
state what a function does, not only the shape of its inputs and outputs.

A type can say, for example, that a function returns the product of its arguments in GF(2^64), or that it never reads past the end of a buffer.

The F* type checker proves each such claim with the Z3 SMT solver. If a claim does not hold, the code does
not compile.

[Custard](https://github.com/FStarLang/FStar/blob/04672e99010e6102c09e1851c16c2aba95e8dbce/doc/ref/custard.md),
the compiler built into F*, compiles the verified F* code to C, which any C compiler (in our case, zig cc) can build.
Caveat: Custard nor the C compiler are verified.

Example, [`code/LeanVm.Inv.fst` lines 85-95](code/LeanVm.Inv.fst#L85-L95): a lemma that squaring `x` `n` times
gives `x^(2^n)`, proved by induction on `n`. The type states the claim; the body is the proof, and F* checks it.

```fstar
/// `n` squarings raise to `2^n`.
let rec sqn_kpow (x: k) (n: nat) : Lemma (ensures sqn x n == kpow x (pow2 n)) (decreases n) =
  if n = 0 then begin sqn_zero x; kpow_one x end
  else begin
    sqn_succ x n;
    sqn_kpow (k_square x) (n - 1);
    k_square_mul x;
    kpow_two x;
    kpow_mul x 2 (pow2 (n - 1));
    half_exp n
  end
```

## Real-world use case

- HACL*, a verified cryptography library whose C ships in Firefox and CPython.

## What is Pulse?

Pulse is a DSL inside F* for imperative code: mutable buffers, loops, and in-place updates.

- It is based on separation logic. Each function's type says:
  - which memory the function owns on entry;
  - what that memory holds on exit;
  - how its result relates to the spec.
- Pulse checks that a function touches only the memory it owns. This rules out out-of-bounds access, use after free
  and aliasing bugs.
- In the F* version used here, Pulse also proves that every function terminates. Each loop needs a measure that
  decreases on every iteration.
- Custard compiles Pulse to plain C with no runtime.

Example, [`code/LeanVm.Multilinear.fst` lines 16-39](code/LeanVm.Multilinear.fst#L16-L39): the dot product of two
arrays. `requires` says the function may read `l` and `r` and that `n` fits in both. `ensures` says it gives them
back unchanged and returns `dot_n vl vr n`, the spec in `spec/LeanVm.Spec.Multilinear.fst`. The loop `invariant`
and `decreases` clauses are what let F* prove that and prove that the loop ends.

```pulse
/// `dot` of the first `n` entries of `l` and `r`.
fn dot_impl (l r: A.array e) (n: SZ.t) (#pl #pr: perm) (#vl #vr: erased (Seq.seq e))
requires A.pts_to l #pl vl ** A.pts_to r #pr vr ** pure (SZ.v n <= Seq.length vl /\ SZ.v n <= Seq.length vr)
returns acc: e
ensures A.pts_to l #pl vl ** A.pts_to r #pr vr **
        pure (SZ.v n <= Seq.length vl /\ SZ.v n <= Seq.length vr /\ acc == dot_n vl vr (SZ.v n))
{
  let mut acc = zero;
  let mut i = 0sz;
  while (let vi = !i; SZ.lt vi n)
  invariant exists* (vi: SZ.t) (vacc: e).
    R.pts_to i vi ** R.pts_to acc vacc ** A.pts_to l #pl vl ** A.pts_to r #pr vr **
    pure (SZ.v vi <= SZ.v n /\ SZ.v n <= Seq.length vl /\ SZ.v n <= Seq.length vr /\ vacc == dot_n vl vr (SZ.v vi))
  decreases (SZ.v n - SZ.v (!i))
  {
    let vi = !i;
    let x = A.(l.(vi));
    let z = A.(r.(vi));
    let vacc = !acc;
    acc := eadd vacc (emul x z);
    i := SZ.add vi 1sz;
  };
  !acc
}
```

Pulse replaces Low*, the older C-like subset of F* that the `low` branch uses. Current F* no longer supports Low*.
The verified Keccak here comes from hacl-pulse, the Pulse rewrite of HACL*.

## Why Pulse and not hand-written Zig?

A verifier is where soundness lives: one wrong check can make it accept a proof of something false. Tests on honest
proofs do not find that kind of bug, because an honest proof passes every check, the faulty one included.

Advantages of Pulse:

- **Same answer as the spec on every input**. F* proves that for any bytes, `verify` accepts exactly what the F*
  spec accepts. For example, a given function with a u32 input is proven correct to hold for all u32 rather than some
  u32, as unit testing in Zig does.
- **No out-of-bounds access, use after free or integer overflow, proved at compile time**. Zig's
  `ReleaseFast` build drops its bounds and overflow checks; the proofs hold in every build.
- **Proved to terminate**: no input makes the verifier loop forever.
- **Reviewers read the spec, not the code.** The spec in `spec/` follows the Lean statement step by step; the proofs
  tie the fast code to it. Of course this means we have to trust that Custard compiles Pulse correctly to C, and that
  zig cc correctly compiles the C to Zig.
- **The output is plain C with no runtime, so Zig calls it directly.**

Disadvantages:

- **Size.** The F* code is about 7 times as long as the Rust verifier, most of it proof.
- **Build time.** Checking the proofs from scratch takes about **55 minutes**, and single functions such as `bus_impl` take
  over a minute each.
- **Slow to change**. Any change to the verifier means changing the spec and the proof too, and a leanVM update means
  transcribing the new Lean by hand.
- **A niche toolchain**: an F* nightly, Z3 and a pinned hacl-pulse. Z3 can be sensitive to its random seed: one
  hacl-pulse module only checks on macOS with a fixed seed. Few people can review or fix the proofs.
- The guarantee stops at the F* spec. The spec was transcribed from the Lean by hand, and only the differential test
  supports the claim that the two agree. The C compilers and the carry-less multiply axioms are trusted as well.

## Layout

- `spec/`: the pure F* specs, transcribed from the Lean statement.
- `code/`: the Pulse code, each function proved equal to its spec.
- `c/`: the carry-less multiply header (PMULL or PCLMULQDQ, with a portable fallback).
- `test/`, `bench/`: differential tests and benchmarks against the Low* C, and the Lean differential harness.
- `lowstar/`: the Low* port's extracted C and its Rust test vectors, the reference the tests compare with.
- `gen-bus/`: the Rust program that writes the bus forms from the leanVM crate.

## Setup

You need GNU make, a C compiler, Zig 0.17.1 and four things from outside this repository. The Makefile finds them
through `FSTAR_EXE`, `HACL`, `KRML` and `fixtures/`; set the variables in the environment or on the `make` command
line.

1. F* `nightly-2026-12-18`, which ships Pulse, Custard and Z3 (use `fstar-Linux-x86_64.tar.gz` on Linux):

   ```bash
   curl -L https://github.com/FStarLang/FStar-nightly/releases/download/nightly-2026-12-18/fstar-Darwin-arm64.tar.gz | tar xz
   ```

   ```bash
   export FSTAR_EXE=$PWD/fstar/bin/fstar.exe
   ```

2. hacl-pulse at `635c0d27`, verified with its own Makefile. The `--z3seed 1` is needed on macOS, where one of its
   modules does not verify with Z3's default seed (see `NOTES.md`):

   ```bash
   git clone https://github.com/FStarLang/hacl-pulse && cd hacl-pulse && git checkout 635c0d27561e05ef0c242db692faef1c09a4c9ab
   ```

   ```bash
   make verify OTHERFLAGS="--ext optimize_let_vc --ext fly_deps --warn_error -321 --warn_error @247 --z3seed 1"
   ```

   ```bash
   export HACL=$PWD
   ```

3. KaRaMeL, for its C headers only; nothing needs building. The C here was built against `b661e7f4`:

   ```bash
   git clone https://github.com/FStarLang/karamel && export KRML=$PWD/karamel
   ```

4. The 12 fixture proofs, from leanVM's own exporter in a leanVM checkout at `c5ee9d239`. It needs Rust 1.99.1:

   ```bash
   RUSTUP_TOOLCHAIN=1.99.1 bash formal/lean_vm/scripts/export-verifier-fixtures-rust.sh <dir>
   ```

   Then link `<dir>` as `fixtures` in this repository.

If `zig` on `PATH` is not 0.17.1, set `ZIG` to a command that runs it.

## Run

| Command | What it does |
| --- | --- |
| `make verify` | Checks every proof. About 55 minutes from scratch on an M2 Pro; later runs re-check only what changed. |
| `make test` | Extracts the C, then compares each part with the Low* C on random inputs. |
| `make e2e` | Verifies the 12 fixtures, then compares mutated proofs with the Low* verifier. |
| `make bench-verify` | Times the Pulse and Low* verifiers on the fixtures (the Benchmark section below). |

## Benchmark

For benchmarks below, we take Rust timings as the baseline, i.e. it is 1.0x time.

Pulse: median 0.71x Rust time.
Low*: median 0.93x Rust time.

Time to verify one leanVM proof, over the 12 fixtures, on an Apple M2 Pro:

| Verifier | Fastest | Median | Slowest |
| --- | ---: | ---: | ---: |
| Pulse | 1.78 ms | 2.44 ms | 3.80 ms |
| Low* | 2.69 ms | 3.21 ms | 4.16 ms |
| Rust | 2.87 ms | 3.43 ms | 4.46 ms |

The whole verifier on each fixture, measured back to back on one Apple M2 Pro on 2026-12-21. `make bench-verify`
times the Pulse and the Low* C in one binary (Zig 0.17.1 `-O ReleaseFast`, with the C at clang `-O3`, median of 11
alternating trials). The Rust column is `bench/rust-e2e` from the `low` branch (leanVM's release profile, opt-level 3,
`-C target-cpu=native`, median of 21 runs). The Pulse and Low* times include hashing the bytecode into the Fiat-Shamir IV; the Rust times do not,
because `Bytecode::new` runs before the timer.

| Fixture | Pulse (ms) | Low* (ms) | Rust (ms) | Pulse / Rust | Low* / Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| chain1000-rate3 | 2.737 | 3.449 | 3.705 | 0.74 | 0.93 |
| chain300-rate2 | 2.989 | 3.527 | 3.805 | 0.79 | 0.93 |
| chain4-rate1 | 3.748 | 4.155 | 4.462 | 0.84 | 0.93 |
| conditionals-rate2 | 2.430 | 3.214 | 3.430 | 0.71 | 0.94 |
| fibonacci-rate4 | 1.815 | 2.717 | 2.865 | 0.63 | 0.95 |
| hash-heap-chain-rate3 | 1.998 | 2.875 | 3.050 | 0.66 | 0.94 |
| hash-slices-rate1 | 3.798 | 4.126 | 4.418 | 0.86 | 0.93 |
| heapbuf-dyn-rate2 | 2.445 | 3.200 | 3.424 | 0.71 | 0.93 |
| hint-rate4 | 1.809 | 2.693 | 2.886 | 0.63 | 0.93 |
| match-arms-rate3 | 2.048 | 2.957 | 3.080 | 0.66 | 0.96 |
| unroll-rate4 | 1.783 | 2.688 | 2.886 | 0.62 | 0.93 |
| wots-walk-rate1 | 3.709 | 4.143 | 4.420 | 0.84 | 0.94 |

The median ratio to Rust is 0.71 for Pulse and 0.93 for Low*. The Pulse field arithmetic uses the hardware
carry-less multiply (PMULL here). On x86 it needs `-mpclmul`, or it falls back to a portable loop that is 4 to 5
times slower per multiply. Nothing has been measured on x86.

## Assumptions

The only assumptions are three axioms on the hardware carry-less multiply (`code/LeanVm.Clmul.fst`).
