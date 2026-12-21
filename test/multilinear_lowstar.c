/* The Low* multilinear functions (dist/lowstar/LeanVm.c, prefix renamed to Lowstar_) under lm_ names. */

#include <stddef.h>

#include "../dist/lowstar/LeanVm.c"

typedef struct { uint64_t c0; uint64_t c1; } lm_e;

static lm_e lm_of(Lowstar_Field_e a) { return (lm_e){ .c0 = a.c0, .c1 = a.c1 }; }

lm_e lm_dot(lm_e *l, lm_e *r, size_t n) {
  return lm_of(Lowstar_Multilinear_dot((uint32_t)n, (Lowstar_Field_e *)l, (Lowstar_Field_e *)r));
}
lm_e lm_eq_eval(lm_e *l, lm_e *r, size_t n) {
  return lm_of(Lowstar_Multilinear_eq_eval((uint32_t)n, (Lowstar_Field_e *)l, (Lowstar_Field_e *)r));
}
lm_e lm_index_mle(lm_e *point, size_t n) {
  return lm_of(Lowstar_Multilinear_index_mle((uint32_t)n, (Lowstar_Field_e *)point));
}
lm_e lm_e_mul(lm_e a, lm_e b) {
  return lm_of(Lowstar_Field_e_mul((Lowstar_Field_e){ .c0 = a.c0, .c1 = a.c1 },
                                   (Lowstar_Field_e){ .c0 = b.c0, .c1 = b.c1 }));
}
static Lowstar_Field_e lm_tables[1408];
void lm_eq_kernel(lm_e *point, size_t n, lm_e *out) {
  Lowstar_Multilinear_eq_kernel((uint32_t)n, (Lowstar_Field_e *)point, (Lowstar_Field_e *)out, lm_tables);
}
lm_e lm_multilinear_eval(lm_e *mle, lm_e *point, size_t n, lm_e *cur) {
  return lm_of(Lowstar_Multilinear_multilinear_eval((uint32_t)n, (Lowstar_Field_e *)mle, (Lowstar_Field_e *)point,
                                                    (Lowstar_Field_e *)cur, lm_tables));
}
lm_e lm_padding_weight(lm_e *point, size_t len, uint64_t n) {
  return lm_of(Lowstar_Multilinear_padding_weight((uint32_t)len, (Lowstar_Field_e *)point, n));
}
void lm_powers(lm_e base, size_t count, lm_e *out) {
  Lowstar_Multilinear_powers((Lowstar_Field_e){ .c0 = base.c0, .c1 = base.c1 }, (uint32_t)count, (Lowstar_Field_e *)out);
}
uint32_t lm_log2_ceil(uint64_t v) { return Lowstar_Multilinear_log2_ceil(v); }
/* The exponent, or -1 when `v` is not a power of two. */
int64_t lm_log2_strict(uint64_t v) {
  Lowstar_Transcript_result_u32 r = Lowstar_Transcript_log2_strict(v);
  return Lowstar_Transcript_uu___is_Success(r.ustatus) ? (int64_t)r.uvalue : -1;
}
