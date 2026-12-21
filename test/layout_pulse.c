/* The Pulse layout C under pl_ names, as pulse_wrap.c does for the main library. */

#include <stddef.h>

#include "../dist-layout/LeanVm.c"

LeanVm_Field_e pl_eq_above(LeanVm_Field_e *point, uint32_t n, uint32_t variables, uint64_t index) {
  return LeanVm_Layout_eq_above(point, n, variables, index);
}

void pl_stack_point(LeanVm_Field_e *point, uint32_t variables, uint64_t index, uint32_t stack_log, LeanVm_Field_e *out) {
  LeanVm_Layout_stack_point(point, variables, index, stack_log, out);
}

uint32_t pl_stack_offsets(uint32_t *sizes, size_t n, uint32_t top, uint64_t *offsets) {
  return LeanVm_Layout_stack_offsets_impl(sizes, n, top, offsets);
}

uint32_t pl_placements_of(uint32_t *kappas, size_t n, uint32_t *sizes, uint64_t *offsets, bool *committed,
                          uint32_t *variables, uint64_t *index) {
  return LeanVm_Layout_placements_of_impl(kappas, n, sizes, offsets, committed, variables, index);
}
