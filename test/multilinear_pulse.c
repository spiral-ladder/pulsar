/* The Pulse multilinear C (dist-multilinear/LeanVm.c) under pm_ names, in one translation unit with it. */

#include <stddef.h>

#include "../dist-multilinear/LeanVm.c"

typedef struct { uint64_t c0; uint64_t c1; } pm_e;

static pm_e pm_of(LeanVm_Field_e a) { return (pm_e){ .c0 = a.c0, .c1 = a.c1 }; }

pm_e pm_dot(pm_e *l, pm_e *r, size_t n) {
  return pm_of(LeanVm_Multilinear_dot_impl((LeanVm_Field_e *)l, (LeanVm_Field_e *)r, n));
}
pm_e pm_eq_eval(pm_e *l, pm_e *r, size_t n) {
  return pm_of(LeanVm_Multilinear_eq_eval_impl((LeanVm_Field_e *)l, (LeanVm_Field_e *)r, n));
}
pm_e pm_prod(pm_e *xs, size_t n) { return pm_of(LeanVm_Multilinear_prod_impl((LeanVm_Field_e *)xs, n)); }
pm_e pm_index_mle(pm_e *point, size_t n) {
  return pm_of(LeanVm_Multilinear_index_mle_impl((LeanVm_Field_e *)point, n, (LeanVm_Field_e){ .c0 = 2, .c1 = 0 }));
}
pm_e pm_e_mul(pm_e a, pm_e b) {
  return pm_of(LeanVm_Field_e_mul((LeanVm_Field_e){ .c0 = a.c0, .c1 = a.c1 }, (LeanVm_Field_e){ .c0 = b.c0, .c1 = b.c1 }));
}
void pm_eq_kernel(pm_e *point, size_t n, pm_e *out) {
  LeanVm_Multilinear_eq_kernel_impl((LeanVm_Field_e *)point, n, (LeanVm_Field_e *)out);
}
pm_e pm_multilinear_eval(pm_e *cur, size_t len, pm_e *point, size_t n) {
  return pm_of(LeanVm_Multilinear_multilinear_eval_impl((LeanVm_Field_e *)cur, len, (LeanVm_Field_e *)point, n));
}
void pm_selector_point(uint64_t selector, size_t len, pm_e *out) {
  LeanVm_Multilinear_selector_point_impl(selector, len, (LeanVm_Field_e *)out);
}
pm_e pm_padding_weight(pm_e *point, size_t len, uint64_t n) {
  return pm_of(LeanVm_Multilinear_padding_weight_impl((LeanVm_Field_e *)point, len, n));
}
void pm_powers(pm_e base, size_t count, pm_e *out) {
  LeanVm_Multilinear_powers_impl((LeanVm_Field_e){ .c0 = base.c0, .c1 = base.c1 }, count, (LeanVm_Field_e *)out);
}
uint32_t pm_log2_ceil(uint64_t v) { return LeanVm_Multilinear_log2_ceil_impl(v); }
/* The exponent, or -1 when `v` is not a power of two. */
int64_t pm_log2_strict(uint64_t v) {
  LeanVm_Multilinear_log2_result r = LeanVm_Multilinear_log2_strict_impl(v);
  return r.ok ? (int64_t)r.log : -1;
}
