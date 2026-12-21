/* The Low* C (lowstar/LeanVm.c, copied to dist/lowstar with its prefix renamed to Lowstar_) under
 * l_ names, in one translation unit with it so the field functions inline, as bench/bench.c does there. */

#include <stddef.h>

#include "lowstar/LeanVm.c"

typedef struct { uint64_t c0; uint64_t c1; } l_e;
typedef struct { uint64_t lo; uint64_t hi; } l_wide;

static Lowstar_Field_e to_e(l_e a) { return (Lowstar_Field_e){ .c0 = a.c0, .c1 = a.c1 }; }
static l_e of_e(Lowstar_Field_e a) { return (l_e){ .c0 = a.c0, .c1 = a.c1 }; }

uint64_t l_k_mul(uint64_t a, uint64_t b) { return Lowstar_Field_k_mul(a, b); }
uint64_t l_k_square(uint64_t a) { return Lowstar_Field_k_square(a); }
uint64_t l_times_x(uint64_t a) { return Lowstar_Field_times_x(a); }
l_e l_e_mul(l_e a, l_e b) { return of_e(Lowstar_Field_e_mul(to_e(a), to_e(b))); }
l_e l_e_square(l_e a) { return of_e(Lowstar_Field_e_square(to_e(a))); }
l_e l_frobenius(l_e a) { return of_e(Lowstar_Field_frobenius(to_e(a))); }

l_wide l_clmul(uint64_t a, uint64_t b) {
  Lowstar_Field_wide w = Lowstar_Field_clmul(a, b);
  return (l_wide){ .lo = w.lo, .hi = w.hi };
}

uint64_t l_k_mul_chain(uint64_t a, uint64_t b, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) a = Lowstar_Field_k_mul(a, b);
  return a;
}

l_e l_e_mul_chain(l_e a, l_e b, uint64_t n) {
  Lowstar_Field_e x = to_e(a), y = to_e(b);
  for (uint64_t i = 0; i < n; i++) x = Lowstar_Field_e_mul(x, y);
  return of_e(x);
}

l_e l_e_square_chain(l_e a, uint64_t n) {
  Lowstar_Field_e x = to_e(a);
  for (uint64_t i = 0; i < n; i++) x = Lowstar_Field_e_square(x);
  return of_e(x);
}

l_e l_e_dot(const l_e *xs, const l_e *ys, size_t n) {
  Lowstar_Field_e acc = { .c0 = 0, .c1 = 0 };
  for (size_t i = 0; i < n; i++) acc = Lowstar_Field_e_add(acc, Lowstar_Field_e_mul(to_e(xs[i]), to_e(ys[i])));
  return of_e(acc);
}

void l_keccak_f(uint64_t *state) { Lowstar_Keccak_keccak_f(state); }

void l_keccak256(const uint8_t *data, size_t len, uint8_t *out) {
  Lowstar_Keccak_keccak256((uint32_t)len, (uint8_t *)data, out);
}

void l_keccak_f_chain(uint64_t *state, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) Lowstar_Keccak_keccak_f(state);
}

/* One sumcheck from a fresh transcript: whether it ran, the final claim, the challenges in `point`, the challenge a
 * sample right after draws, and how many stream scalars it read. */
int l_sumcheck(const uint8_t *iv, const uint8_t *pub, const l_e *stream, uint32_t slen, l_e claim, uint32_t count,
               uint32_t rounds, bool has_eq, const l_e *eqs, l_e *point, l_e *final, l_e *after, uint64_t *consumed) {
  uint64_t ts[44];
  Lowstar_Transcript_init(ts, (uint8_t *)iv, (uint8_t *)pub, true);
  Lowstar_Transcript_proof p = { 0 };
  p.stream_len = slen;
  p.stream = (Lowstar_Field_e *)stream;
  Lowstar_Field_e poly[64];
  Lowstar_Transcript_result_e r = Lowstar_Transcript_sumcheck(ts, p, to_e(claim), count, rounds, has_eq,
                                                              (Lowstar_Field_e *)eqs, (Lowstar_Field_e *)point, poly);
  if (r.status != 0) return 0;
  *final = of_e(r.value);
  *after = of_e(Lowstar_Transcript_sample(ts));
  *consumed = ts[41];
  return 1;
}
