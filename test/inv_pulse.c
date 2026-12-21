/* The Pulse K inverse (dist-inv/LeanVm.c) under pi_ names, as pulse_wrap.c does for the main library. */

#include <stddef.h>

#include "../dist-inv/LeanVm.c"

uint64_t pi_k_inv(uint64_t a) { return LeanVm_Inv_k_inv(a); }
uint64_t pi_k_mul(uint64_t a, uint64_t b) { return LeanVm_Field_k_mul(a, b); }

uint64_t pi_k_inv_chain(uint64_t a, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) a = LeanVm_Inv_k_inv(a);
  return a;
}
