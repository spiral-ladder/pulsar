# untitled_leanvm

A port of the [leanVM](https://github.com/leanEthereum/leanVM) verifier (`crates/verifier` at
`c5ee9d239e42d0bc8113eb4aee3e2cae5faf1764`) to Low*, the C-like subset of F*. F* checks memory safety and bounds;
KaRaMeL extracts the verified code to C, and the tests and benchmarks call that C from Zig. The proofs do not yet
show that the code computes what the Rust or the Lean verifier computes. `NOTES.md` has the architecture, the
design choices, and every attempt that failed along the way.

## Layout

- `LeanVm.*.fst`: the verifier, one module per part (field, Keccak, transcript, WHIR, bus, Keccak GKR, wire format,
  entry point). `LeanVm.LayoutData.fst` is generated.
- `dist/LeanVm.c`, `dist/LeanVm.h`: the extracted C, committed so a C or Zig user needs neither F* nor KaRaMeL.
- `test.zig`, `layout_vectors.zig`, `bytecode_vectors.zig`: unit tests against vectors from the Rust crate.
- `e2e.zig`: verifies leanVM's fixture proofs, then each proof with one byte flipped.
- `bench/`: the kernel benchmark (`bench.zig`, `bench.c`, `rust/`) and the whole-verifier benchmark
  (`bench_verify.zig`, `bench_stages.zig`, `rust-e2e/`).
- `gen/`: the Rust program that writes `LeanVm.LayoutData.fst` and the test vectors from the leanVM crate.

## Requirements

- Zig 0.17.1. Every `zig` command below runs as `nix develop ~/.config/nix-darwin#zig --command zig ...` on this
  machine.
- KaRaMeL at `b661e7f4`, for its headers. Building the C needs only the headers; extracting it needs the `krml`
  binary too.
- F* `2026.03.24~dev` (`019f4e3e`), to verify the proofs and extract the C.
- Rust, for the generator and the Rust benchmarks. leanVM's fixture exporter needs 1.99.1.

Here F* and KaRaMeL live under `~/.cache/lodestar-lowstar`:

```bash
export K=$HOME/.cache/lodestar-lowstar/karamel
export FSTAR_EXE=$HOME/.cache/lodestar-lowstar/fstar/bin/fstar.exe
```

To build KaRaMeL on macOS, run `make` inside `nix develop github:FStarLang/karamel/b661e7f4` with a `gtime` symlink
to GNU time on `PATH`. The flake's own `nix build` fails because krmllib's Makefile looks for `gtime`.

## Verify and extract

```bash
make verify FSTAR_EXE=$FSTAR_EXE KRML_HOME=$K
```

```bash
make extract FSTAR_EXE=$FSTAR_EXE KRML_HOME=$K
```

`extract` verifies first, then rewrites `dist/LeanVm.c` and `dist/LeanVm.h`. A run from scratch takes about 13
minutes on an Apple M2 Pro. F* caches checked modules in `dist/obj/`, so later runs re-check only what changed.
Delete a module's `.checked` file after running F* with `--admit_except` or `--lax`, or the next run treats the
module as verified.

## Test

```bash
zig test test.zig dist/LeanVm.c -I dist -I $K/include -I $K/krmllib/dist/minimal -lc
```

The six tests compare the field arithmetic, Keccak-256, the multilinear helpers, the layout and the bytecode
commitment against the Rust crate.

To regenerate `LeanVm.LayoutData.fst` and the two vector files after a leanVM bump:

```bash
cd gen && cargo run --release -- ../layout_vectors.zig ../bytecode_vectors.zig > ../LeanVm.LayoutData.fst
```

## End to end on real proofs

The fixtures come from leanVM's own exporter, run from a copy of the leanVM checkout at the pinned revision:

```bash
RUSTUP_TOOLCHAIN=1.99.1 bash formal/lean_vm/scripts/export-verifier-fixtures-rust.sh <fixtures>
```

It writes 12 directories, each holding `bytecode.bin`, `public_input.bin`, `stream.bin`, `merkle_phases.bin` and
`proof.wire`, and each proof already accepted by the Rust verifier. Then:

```bash
zig build-exe e2e.zig -O ReleaseFast -cflags -O3 -fno-slp-vectorize -- dist/LeanVm.c -I dist -I $K/include -I $K/krmllib/dist/minimal -lc -femit-bin=leanvm-e2e
```

```bash
./leanvm-e2e <fixtures>
```

Every proof should give status 0, and every proof with a flipped byte a nonzero status.

## Benchmarks

All numbers below are from one Apple M2 Pro. Nothing has been measured on x86.

The C is built with `-O3 -fno-slp-vectorize`. Without that flag clang moves the bit spreads in E squaring into
NEON registers inside a dependent chain, and squaring runs 1.55 times slower than the Rust. The Rust uses
leanVM's release profile (thin LTO, one codegen unit) with `-C target-cpu=native`.

### Whole verifier

`bench_verify.zig` and `bench/rust-e2e` time the same span on each fixture: decoding the wire proof, then
verifying it. Each reports the median of 21 runs.

```bash
zig build-exe bench/bench_verify.zig -O ReleaseFast -cflags -O3 -fno-slp-vectorize -- dist/LeanVm.c -I dist -I $K/include -I $K/krmllib/dist/minimal -lc -femit-bin=leanvm-bench-verify
```

```bash
./leanvm-bench-verify <fixtures>
```

```bash
RUSTFLAGS="-C target-cpu=native" cargo run --release --manifest-path bench/rust-e2e/Cargo.toml -- <fixtures>
```

| Fixture | Low* C (ms) | Rust (ms) | C / Rust |
|---|---:|---:|---:|
| chain1000-rate3 | 3.312 | 3.580 | 0.93 |
| chain300-rate2 | 3.477 | 3.691 | 0.94 |
| chain4-rate1 | 4.065 | 4.303 | 0.94 |
| conditionals-rate2 | 3.158 | 3.359 | 0.94 |
| fibonacci-rate4 | 2.663 | 2.795 | 0.95 |
| hash-heap-chain-rate3 | 2.801 | 2.975 | 0.94 |
| hash-slices-rate1 | 4.053 | 4.298 | 0.94 |
| heapbuf-dyn-rate2 | 3.139 | 3.325 | 0.94 |
| hint-rate4 | 2.661 | 2.789 | 0.95 |
| match-arms-rate3 | 2.847 | 3.015 | 0.94 |
| unroll-rate4 | 2.664 | 2.839 | 0.94 |
| wots-walk-rate1 | 4.072 | 4.304 | 0.95 |

The median ratio is 0.94. Per proof over the 12 fixtures, the time splits by step as follows, in microseconds:

| Step | Low* C | Rust |
|---|---:|---:|
| Decode | 436 | 573 |
| Bus | 161 | 258 |
| Table sumcheck | 67 | 32 |
| Keccak GKR | 1,359 | 1,255 |
| Ring switch | 54 | 40 |
| Stacked opening (WHIR and basis) | 1,163 | 1,205 |
| Total | 3,252 | 3,363 |

`bench_stages.zig` produced the C column. It needs a copy of `dist/LeanVm.c` with timers around the step calls,
which this repository does not include. The Rust column came from timers added to a copy of the verifier crate's
`walk`.

### Kernels

`bench.zig` runs the same loops in C (`bench.c`, compiled in one translation unit with the extracted code) and in
Rust (`bench/rust`, a static library on the verifier crate):

```bash
RUSTFLAGS="-C target-cpu=native" cargo build --release --manifest-path bench/rust/Cargo.toml
```

```bash
zig build-exe bench/bench.zig -O ReleaseFast -cflags -O3 -fno-slp-vectorize -- bench/bench.c -I dist -I $K/include -I $K/krmllib/dist/minimal bench/rust/target/release/libleanvm_bench_rust.a -lc -femit-bin=leanvm-bench
```

```bash
./leanvm-bench
```

Median of 11 runs, in nanoseconds per operation:

| Kernel | Low* C | Rust | C / Rust |
|---|---:|---:|---:|
| K multiplication (latency) | 11.87 | 11.84 | 1.00 |
| E multiplication (latency) | 22.38 | 22.83 | 0.98 |
| E squaring (latency) | 10.76 | 10.92 | 0.99 |
| E inversion (latency) | 684.65 | 661.72 | 1.03 |
| E dot product (per term) | 22.35 | 22.25 | 1.00 |
| `keccak_f` | 207.74 | 216.41 | 0.96 |
| Keccak-256, 64 bytes | 217.92 | 228.96 | 0.95 |
| Keccak-256, 1 KiB | 1,716.38 | 1,777.06 | 0.97 |
