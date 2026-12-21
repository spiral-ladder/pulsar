/* The Pulse C under p_ names, in one translation unit with it so the field functions inline, as
 * lowstar_wrap.c does for the Low* C. */

#include <stddef.h>

#include "LeanVm.c"

typedef struct { uint64_t c0; uint64_t c1; } p_e;
typedef struct { uint64_t lo; uint64_t hi; } p_wide;

static LeanVm_Field_e to_e(p_e a) { return (LeanVm_Field_e){ .c0 = a.c0, .c1 = a.c1 }; }
static p_e of_e(LeanVm_Field_e a) { return (p_e){ .c0 = a.c0, .c1 = a.c1 }; }

uint64_t p_k_mul(uint64_t a, uint64_t b) { return LeanVm_Field_k_mul(a, b); }
uint64_t p_k_square(uint64_t a) { return LeanVm_Field_k_square(a); }
uint64_t p_times_x(uint64_t a) { return LeanVm_Field_times_x(a); }
p_e p_e_mul(p_e a, p_e b) { return of_e(LeanVm_Field_e_mul(to_e(a), to_e(b))); }
p_e p_e_square(p_e a) { return of_e(LeanVm_Field_e_square(to_e(a))); }
p_e p_frobenius(p_e a) { return of_e(LeanVm_Field_frobenius(to_e(a))); }

p_wide p_clmul_portable(uint64_t a, uint64_t b) {
  LeanVm_Clmul_wide w = LeanVm_Clmul_clmul_portable(a, b);
  return (p_wide){ .lo = w.lo, .hi = w.hi };
}

int p_has_hw(void) {
#if defined(LEANVM_CLMUL_HW)
  return 1;
#else
  return 0;
#endif
}

p_wide p_clmul_hw(uint64_t a, uint64_t b) {
#if defined(LEANVM_CLMUL_HW)
  return (p_wide){ .lo = LeanVm_clmul_hw_lo(a, b), .hi = LeanVm_clmul_hw_hi(a, b) };
#else
  (void)a; (void)b;
  return (p_wide){ 0, 0 };
#endif
}

/* Chains for the benchmark: each step depends on the last, so the loop measures latency, as bench/bench.c does for
 * the Low* C. */
uint64_t p_k_mul_chain(uint64_t a, uint64_t b, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) a = LeanVm_Field_k_mul(a, b);
  return a;
}

p_e p_e_mul_chain(p_e a, p_e b, uint64_t n) {
  LeanVm_Field_e x = to_e(a), y = to_e(b);
  for (uint64_t i = 0; i < n; i++) x = LeanVm_Field_e_mul(x, y);
  return of_e(x);
}

p_e p_e_square_chain(p_e a, uint64_t n) {
  LeanVm_Field_e x = to_e(a);
  for (uint64_t i = 0; i < n; i++) x = LeanVm_Field_e_square(x);
  return of_e(x);
}

/* Throughput: independent products summed, the shape of an inner product. */
p_e p_e_dot(const p_e *xs, const p_e *ys, size_t n) {
  LeanVm_Field_e acc = { .c0 = 0, .c1 = 0 };
  for (size_t i = 0; i < n; i++) {
    LeanVm_Field_e m = LeanVm_Field_e_mul(to_e(xs[i]), to_e(ys[i]));
    acc.c0 ^= m.c0;
    acc.c1 ^= m.c1;
  }
  return of_e(acc);
}

void p_keccak_f(uint64_t *state) { LeanVm_Keccak_keccak_f(state); }

void p_keccak256(const uint8_t *data, size_t len, uint8_t *out) {
  LeanVm_Keccak_keccak256(out, (uint8_t *)data, len);
}

void p_keccak_f_chain(uint64_t *state, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) LeanVm_Keccak_keccak_f(state);
}

static uint64_t load64_le(const uint8_t *b) {
  uint64_t x = 0;
  for (int i = 7; i >= 0; i--) x = (x << 8) | b[i];
  return x;
}

/* As l_sumcheck in lowstar_wrap.c. */
int p_sumcheck(const uint8_t *iv, const uint8_t *pub, const p_e *stream, uint32_t slen, p_e claim, uint32_t count,
               uint32_t rounds, bool has_eq, const p_e *eqs, p_e *point, p_e *final, p_e *after, uint64_t *consumed) {
  uint64_t st[25], meta[4], ivw[4], pubw[4];
  for (int i = 0; i < 4; i++) { ivw[i] = load64_le(iv + 8 * i); pubw[i] = load64_le(pub + 8 * i); }
  LeanVm_Transcript_init(st, meta, ivw, pubw);
  bool flags[64];
  for (uint32_t i = 0; i < rounds; i++) flags[i] = has_eq;
  size_t off = 0;
  LeanVm_Sumcheck_result r = LeanVm_Sumcheck_sumcheck_impl(st, meta, (LeanVm_Field_e *)stream, slen, &off, to_e(claim),
                                                            count, flags, (LeanVm_Field_e *)eqs, rounds,
                                                            (LeanVm_Field_e *)point);
  if (!r.ok) return 0;
  *final = of_e(r.value);
  *after = of_e(LeanVm_Transcript_sample(st, meta));
  *consumed = off;
  return 1;
}
