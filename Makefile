FSTAR_EXE ?= fstar.exe
KRML_HOME ?= $(dir $(shell which krml))
KRML_EXE ?= $(KRML_HOME)/krml
OUT ?= dist
CACHE ?= $(OUT)/obj

SOURCES = LeanVm.Field.fst LeanVm.Keccak.fst LeanVm.Multilinear.fst LeanVm.Transcript.fst LeanVm.RingSwitch.fst LeanVm.Whir.fst LeanVm.LayoutData.fst LeanVm.Layout.fst LeanVm.Bytecode.fst LeanVm.Bus.fst LeanVm.KeccakGkr.fst LeanVm.Wire.fst LeanVm.Verifier.fst

FSTAR = $(FSTAR_EXE) --cache_checked_modules --cache_dir $(CACHE) --odir $(CACHE) \
  --include $(KRML_HOME)/krmllib --include $(KRML_HOME)/krmllib/obj

.PHONY: verify extract

verify:
	$(FSTAR) $(SOURCES)

extract: verify
	$(FSTAR) --codegen krml $(SOURCES)
	$(KRML_EXE) -tmpdir $(OUT) -skip-compilation -skip-makefiles -minimal \
	  -bundle 'LeanVm.Field+LeanVm.Keccak+LeanVm.Multilinear+LeanVm.Transcript+LeanVm.RingSwitch+LeanVm.Whir+LeanVm.Layout+LeanVm.Bytecode+LeanVm.Bus+LeanVm.KeccakGkr+LeanVm.Wire+LeanVm.Verifier=LeanVm.*[rename=LeanVm]' \
	  -bundle 'Prims,C,C.*,Spec.*,FStar.*,LowStar.*[rename=LeanVm_Krmllib]' \
	  -add-include '"krml/internal/target.h"' -add-include '"krml/lowstar_endianness.h"' \
	  -fparentheses -fcurly-braces -fno-shadow \
	  $(CACHE)/*.krml
