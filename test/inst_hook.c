/* The instance-point experiment: `dist-inst/LeanVm.c` is `dist-top/LeanVm.c` with two calls around the Keccak
 * step in `LeanVm_Verifier_Keccak_keccak_impl`: `inst_hook` before it may replace one coordinate of the `KECCAK`
 * table's point (the step's `inst`), `inst_after` records whether the step itself accepted and may put the honest
 * coordinates back into the output claim's point. */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "LeanVm.h"

static int hook_on = 0;
static size_t hook_j = 0;
static LeanVm_Field_e hook_v;
static int step_ok = -1;
static size_t seen_ls = 0;
static int restore = 0;
static LeanVm_Field_e saved[64];

void inst_hook(LeanVm_Field_e *inst, size_t ls) {
  seen_ls = ls;
  for (size_t i = 0; i < ls; i++) saved[i] = inst[i];
  if (hook_on && hook_j < ls) inst[hook_j] = hook_v;
}

/* With `restore` set, the output claim's point gets the honest instance coordinates back, so only the reduction
 * itself saw the changed point. */
void inst_after(bool ok, LeanVm_Field_e *outp, size_t ls) {
  step_ok = ok ? 1 : 0;
  if (restore) for (size_t i = 0; i < ls; i++) outp[i] = saved[i];
}

void inst_set(int on, size_t j, uint64_t c0, uint64_t c1) {
  hook_on = on; hook_j = j; hook_v.c0 = c0; hook_v.c1 = c1; step_ok = -1;
}

void inst_restore(int on) { restore = on; }

int inst_step_ok(void) { return step_ok; }
size_t inst_ls(void) { return seen_ls; }
