/* The Pulse bytecode C (dist-bytecode/LeanVm.c) under pb_ names. */

#include <stddef.h>

#include "LeanVm.c"

void pb_fiat_shamir_iv(uint8_t *out, uint8_t *buf, uint64_t *words, size_t n) {
  LeanVm_Bytecode_fiat_shamir_iv_impl(out, buf, words, n);
}

bool pb_valid_encoding(uint64_t *words, size_t len) { return LeanVm_Bytecode_valid_encoding_impl(words, len); }

void pb_bytecode_value(uint64_t *words, size_t len, LeanVm_Field_e *point, size_t n, LeanVm_Field_e *cur,
                       LeanVm_Field_e *out) {
  *out = LeanVm_Bytecode_bytecode_value_impl(words, len, point, n, cur);
}

bool pb_computed_bytecode_value(uint64_t *words, size_t len, LeanVm_Field_e *point, size_t n, LeanVm_Field_e *cur,
                                LeanVm_Field_e *value) {
  return LeanVm_Bytecode_computed_bytecode_value_impl(words, len, point, n, cur, *value);
}
