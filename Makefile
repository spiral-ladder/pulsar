# Verify every module, then extract the C with Custard. `extract` depends on every .checked file, so the C is
# always extracted from verified modules.

FSTAR_EXE ?= $(HOME)/.cache/lodestar-lowstar/fstar-nightly/fstar/bin/fstar.exe
CACHE := obj
DIST := dist

# hacl-pulse at the commit this tree was written against, verified in place (its own `make` with
# OTHERFLAGS="... --z3seed 1"; see NOTES.md). Its modules are read from its checked files, not re-verified.
HACL ?= $(HOME)/.cache/lodestar-lowstar/hacl-pulse-635c0d27
HACL_DIRS := $(HACL)/lib $(HACL)/spec $(HACL)/code/hash $(HACL)/obj/cache

INCLUDES := spec code $(HACL_DIRS)

FSTAR := $(FSTAR_EXE) --cache_checked_modules --cache_dir $(CACHE) --odir $(CACHE) \
  $(addprefix --include ,$(INCLUDES)) --already_cached 'Prims,FStar,Pulse,PulseCore,Hacl,Spec' \
  --ext optimize_let_vc --warn_error -321 --warn_error @247 $(OTHERFLAGS)

# In dependency order.
MODULES := \
  spec/LeanVm.Spec.Bits.fst \
  spec/LeanVm.Spec.Conv.fst \
  spec/LeanVm.Spec.Field.fst \
  code/LeanVm.Clmul.fst \
  code/LeanVm.Field.fst \
  spec/LeanVm.Spec.FieldLaws.fst \
  code/LeanVm.Keccak.fst \
  spec/LeanVm.Spec.Merkle.fst \
  spec/LeanVm.Spec.Sponge.fst \
  spec/LeanVm.Spec.Program.fst \
  spec/LeanVm.Spec.Sumcheck.fst \
  code/LeanVm.Transcript.fst \
  code/LeanVm.Sumcheck.fst \
  code/LeanVm.Merkle.fst \
  code/LeanVm.Openings.fst \
  spec/LeanVm.Spec.Wire.fst \
  code/LeanVm.Wire.fst \
  spec/LeanVm.Spec.Multilinear.fst \
  code/LeanVm.Multilinear.fst \
  spec/LeanVm.Spec.Layout.fst \
  code/LeanVm.Layout.fst \
  spec/LeanVm.Spec.Bytecode.fst \
  code/LeanVm.Bytecode.fst \
  spec/LeanVm.Spec.RingSwitch.fst \
  code/LeanVm.RingSwitch.fst \
  spec/LeanVm.Spec.LayoutData.fst \
  spec/LeanVm.Spec.Bus.fst \
  spec/LeanVm.Spec.Whir.fst \
  code/LeanVm.Inv.fst \
  code/LeanVm.Whir.Config.fst \
  code/LeanVm.Whir.Kernels.fst \
  code/LeanVm.Whir.World.fst \
  code/LeanVm.Whir.Chunk.fst \
  code/LeanVm.Whir.Glue.fst \
  code/LeanVm.Whir.Rounds.fst \
  code/LeanVm.Whir.Sums.fst \
  code/LeanVm.Whir.Levels.fst \
  code/LeanVm.Whir.Final.fst \
  code/LeanVm.Whir.fst \
  code/LeanVm.Bus.Laws.fst \
  code/LeanVm.Bus.Data.fst \
  code/LeanVm.Bus.Steps.fst \
  code/LeanVm.Bus.Gkr.fst \
  code/LeanVm.Bus.Forms.fst \
  code/LeanVm.Bus.Side.fst \
  code/LeanVm.Bus.Depth.fst \
  code/LeanVm.Bus.Unfold.fst \
  code/LeanVm.Bus.Share.fst \
  code/LeanVm.Bus.Reads.fst \
  code/LeanVm.Bus.TailSpec.fst \
  code/LeanVm.Bus.Eval.fst \
  code/LeanVm.Bus.Tail.fst \
  code/LeanVm.Bus.Totals.fst \
  code/LeanVm.Bus.TableSpec.fst \
  code/LeanVm.Bus.Table.fst \
  code/LeanVm.Bus.TableRun.fst \
  code/LeanVm.Bus.fst \
  spec/LeanVm.Spec.KeccakGkr.fst \
  spec/LeanVm.Spec.KeccakGkr.Tables.fst \
  code/LeanVm.KeccakGkr.Data.fst \
  code/LeanVm.KeccakGkr.Kernels.fst \
  code/LeanVm.KeccakGkr.Table.fst \
  code/LeanVm.KeccakGkr.Unfold.fst \
  code/LeanVm.KeccakGkr.Layer.fst \
  code/LeanVm.KeccakGkr.Open.fst \
  code/LeanVm.KeccakGkr.First.fst \
  code/LeanVm.KeccakGkr.Steps.fst \
  code/LeanVm.KeccakGkr.fst \
  spec/LeanVm.Spec.Verifier.fst \
  spec/LeanVm.Spec.Top.fst \
  code/LeanVm.Verifier.Claims.fst \
  code/LeanVm.Verifier.Sizes.fst \
  code/LeanVm.Verifier.Opening.fst \
  code/LeanVm.Verifier.Ring.fst \
  code/LeanVm.Verifier.Keccak.fst \
  code/LeanVm.Verifier.TableClaims.fst \
  code/LeanVm.Verifier.Tables.fst \
  code/LeanVm.Verifier.Front.fst \
  code/LeanVm.Verifier.fst \
  code/LeanVm.Lib.fst

CHECKED := $(patsubst %,$(CACHE)/%.checked,$(notdir $(MODULES)))

# The C entry points, and the module that reaches them all.
ROOT := code/LeanVm.Lib.fst
ENTRIES := \
  LeanVm.Clmul.clmul_portable \
  LeanVm.Field.k_mul LeanVm.Field.k_square LeanVm.Field.times_x \
  LeanVm.Field.e_add LeanVm.Field.e_mul LeanVm.Field.e_square LeanVm.Field.e_mul_k LeanVm.Field.frobenius LeanVm.Inv.k_inv LeanVm.Wire.decode \
  LeanVm.Keccak.keccak256 LeanVm.Keccak.keccak_f \
  LeanVm.Transcript.init LeanVm.Transcript.sample LeanVm.Sumcheck.sumcheck_impl \
  LeanVm.Verifier.verify

.PHONY: verify extract clean
verify: $(CHECKED)

# Each module depends on its source and on every module before it, so an edit re-verifies everything downstream.
define module_rule
$(CACHE)/$(notdir $(1)).checked: $(1) $(2)
	@mkdir -p $(CACHE)
	$$(FSTAR) $(1)
endef
$(foreach i,$(shell seq 1 $(words $(MODULES))),$(eval $(call module_rule,$(word $(i),$(MODULES)),$(wordlist 1,$(shell expr $(i) - 1),$(CHECKED)))))

# Custard straight to C, no KaRaMeL, as hacl-pulse extracts:
# https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/mk/extract.mk#L26-L42
# --custard_monomorphize_types and the normalizer budget are hacl-pulse's: its Pulse signatures carry large spec
# terms. Writes dist/LeanVm.c and dist/LeanVm.h.
extract: verify
	@mkdir -p $(DIST)
	$(FSTAR) --codegen C --custard_unit LeanVm \
	  --custard_monomorphize_types true --custard_norm_budget 100000000 \
	  $(foreach e,$(ENTRIES),--custard_entry $(e)) -o $(DIST)/LeanVm.c $(ROOT)

# The Low* C to compare with. Its symbols carry the same `LeanVm_` prefix as ours, so the tests and the benchmark
# link a copy renamed to `Lowstar_`. `lowstar/` holds the Low* port's extracted C, from the `low` branch.
LOWSTAR := lowstar
KRML := $(HOME)/.cache/lodestar-lowstar/karamel
ZIG ?= nix develop $(HOME)/.config/nix-darwin\#zig --command zig
CINCLUDES := -I $(DIST) -I c -I $(HACL)/c -I $(KRML)/include -I $(KRML)/krmllib/dist/minimal

$(DIST)/lowstar/LeanVm.c $(DIST)/lowstar/LeanVm.h: $(LOWSTAR)/LeanVm.c $(LOWSTAR)/LeanVm.h
	@mkdir -p $(DIST)/lowstar
	sed 's/LeanVm_/Lowstar_/g' $(LOWSTAR)/LeanVm.c > $(DIST)/lowstar/LeanVm.c
	sed 's/LeanVm_/Lowstar_/g' $(LOWSTAR)/LeanVm.h > $(DIST)/lowstar/LeanVm.h

LOWSTAR_COPY := $(DIST)/lowstar/LeanVm.c $(DIST)/lowstar/LeanVm.h

.PHONY: test bench e2e bench-verify
test: extract $(LOWSTAR_COPY)
	$(ZIG) test test/test.zig test/pulse_wrap.c test/lowstar_wrap.c $(CINCLUDES) -lc -O ReleaseFast

# The whole verifier on the fixtures, then mutations compared with the Low* verifier (test/e2e_test.zig).
e2e: extract $(LOWSTAR_COPY)
	$(ZIG) build-exe test/e2e_test.zig test/verify_pulse.c test/verify_lowstar.c $(CINCLUDES) -lc -O ReleaseFast \
	  -femit-bin=$(DIST)/e2e
	$(DIST)/e2e

bench-verify: extract $(LOWSTAR_COPY)
	$(ZIG) build-exe bench/verify_bench.zig -cflags -O3 -- test/verify_pulse.c test/verify_lowstar.c $(CINCLUDES) -lc -O ReleaseFast \
	  -femit-bin=$(DIST)/verify_bench
	$(DIST)/verify_bench

bench: extract $(LOWSTAR_COPY)
	$(ZIG) build-exe bench/bench.zig test/pulse_wrap.c test/lowstar_wrap.c $(CINCLUDES) -lc -O ReleaseFast \
	  -femit-bin=$(DIST)/bench
	$(DIST)/bench

clean:
	rm -r obj dist
