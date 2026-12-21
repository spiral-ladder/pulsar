/* The Low* bytecode C (dist/lowstar/LeanVm.c, the Low* C with its prefix renamed to Lowstar_) under lb_ names. */

#include <stddef.h>

#include "lowstar/LeanVm.c"

void lb_fiat_shamir_iv(uint32_t len, uint64_t *words, uint64_t *state, uint8_t *block, uint8_t *out) {
  Lowstar_Bytecode_fiat_shamir_iv(len, words, state, block, out);
}

bool lb_is_valid_encoding(uint32_t len, uint64_t *words) { return Lowstar_Bytecode_is_valid_encoding(len, words); }

uint8_t lb_evaluate(uint32_t len, uint64_t *words, uint32_t n, Lowstar_Field_e *point, Lowstar_Field_e *low_w,
                    Lowstar_Field_e *high_w, Lowstar_Field_e *tables, Lowstar_Field_e *out) {
  Lowstar_Transcript_result_e r = Lowstar_Bytecode_evaluate(len, words, n, point, low_w, high_w, tables);
  *out = r.value;
  return r.status;
}
