/* The Low* layout C under ll_ names, as lowstar_wrap.c does for the main library. */

#include <stddef.h>

#include "../dist/lowstar/LeanVm.c"

Lowstar_Field_e ll_eq_above(Lowstar_Field_e *point, uint32_t n, uint32_t variables, uint64_t index) {
  return Lowstar_Layout_eq_above(n, point, variables, index);
}

void ll_stack_point(Lowstar_Field_e *point, uint32_t variables, uint64_t index, uint32_t stack_log, Lowstar_Field_e *out) {
  Lowstar_Layout_stack_point(variables, point, index, stack_log, out);
}

uint8_t ll_table_heights(uint32_t log_bytecode, uint64_t log_memory, uint64_t *rows, uint32_t *heights) {
  return Lowstar_Layout_table_heights(log_bytecode, log_memory, rows, heights);
}

uint32_t ll_kappa(uint32_t column, uint32_t log_memory, uint32_t log_bytecode, uint32_t *heights) {
  return Lowstar_Layout_kappa(column, log_memory, log_bytecode, heights);
}

uint8_t ll_column_kind(uint32_t column) { return column_kind[column]; }

uint64_t ll_place_sizes(uint32_t log_memory, uint32_t log_bytecode, uint32_t *heights, uint64_t *offsets) {
  return Lowstar_Layout_place_sizes(log_memory, log_bytecode, heights, offsets, 36U, 0U);
}

uint32_t ll_build_placements(uint32_t log_memory, uint32_t log_bytecode, uint32_t *heights, uint64_t *offsets,
                             uint8_t *committed, uint32_t *variables, uint64_t *index) {
  Lowstar_Layout_placements pl = { .committed = committed, .variables = variables, .index = index };
  return Lowstar_Layout_build_placements(log_memory, log_bytecode, heights, offsets, pl);
}

uint32_t ll_log2_ceil(uint64_t v) { return Lowstar_Multilinear_log2_ceil(v); }
