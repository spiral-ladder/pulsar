/* The Low* K inverse under li_ names, as lowstar_wrap.c does for the main library. */

#include <stddef.h>

#include "../dist/lowstar/LeanVm.c"

uint64_t li_k_inv(uint64_t a) { return Lowstar_Field_k_inv(a); }

uint64_t li_k_inv_chain(uint64_t a, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) a = Lowstar_Field_k_inv(a);
  return a;
}
