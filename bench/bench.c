// The C side of the benchmark: the same loops as bench/rust, in one translation unit with the extracted code so
// the compiler can inline it, as rustc inlines the Rust field and Keccak into its loops.

#include <stddef.h>

#include "LeanVm.c"

uint64_t c_k_mul_chain(uint64_t a, uint64_t b, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) a = LeanVm_Field_k_mul(a, b);
  return a;
}

LeanVm_Field_e c_e_mul_chain(LeanVm_Field_e a, LeanVm_Field_e b, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) a = LeanVm_Field_e_mul(a, b);
  return a;
}

LeanVm_Field_e c_e_square_chain(LeanVm_Field_e a, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) a = LeanVm_Field_e_square(a);
  return a;
}

LeanVm_Field_e c_e_inv_chain(LeanVm_Field_e a, LeanVm_Field_e b, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) a = LeanVm_Field_e_inv(LeanVm_Field_e_add(a, b));
  return a;
}

LeanVm_Field_e c_e_dot(const LeanVm_Field_e *xs, const LeanVm_Field_e *ys, size_t n) {
  LeanVm_Field_e acc = {.c0 = 0, .c1 = 0};
  for (size_t i = 0; i < n; i++) acc = LeanVm_Field_e_add(acc, LeanVm_Field_e_mul(xs[i], ys[i]));
  return acc;
}

void c_keccak_f_chain(uint64_t *state, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) LeanVm_Keccak_keccak_f(state);
}

void c_keccak256(const uint8_t *data, size_t len, uint8_t *out) {
  LeanVm_Keccak_keccak256((uint32_t)len, (uint8_t *)data, out);
}
