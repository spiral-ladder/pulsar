/* The Pulse ring-switching C under p_ names, in one translation unit with it, as pulse_wrap.c does. */

#include <stddef.h>

#include "LeanVm.c"

typedef struct { uint64_t c0; uint64_t c1; } p_e;

static LeanVm_Field_e to_e(p_e a) { return (LeanVm_Field_e){ .c0 = a.c0, .c1 = a.c1 }; }
static p_e of_e(LeanVm_Field_e a) { return (p_e){ .c0 = a.c0, .c1 = a.c1 }; }

p_e p_frobenius8(p_e v, uint32_t p) { return of_e(LeanVm_RingSwitch_frobenius8_impl(to_e(v), p)); }

p_e p_ring_psi(p_e v, const p_e *g) {
  LeanVm_Field_e gs[8];
  for (int i = 0; i < 8; i++) gs[i] = to_e(g[i]);
  return of_e(LeanVm_RingSwitch_ring_psi_impl(to_e(v), gs, 8));
}

/* 64 slices, as the verifier calls it. */
p_e p_ring_target(const p_e *s, const p_e *f, const p_e *g) {
  LeanVm_Field_e ss[64], fs[8], gs[8], images[64];
  for (int i = 0; i < 64; i++) ss[i] = to_e(s[i]);
  for (int i = 0; i < 8; i++) { fs[i] = to_e(f[i]); gs[i] = to_e(g[i]); }
  return of_e(LeanVm_RingSwitch_ring_target_impl(ss, 64, fs, gs, 8, images));
}

void p_ring_coefficients(const p_e *f, const p_e *g, p_e *out) {
  LeanVm_Field_e fs[8], gs[8], powers[8], cs[64];
  for (int i = 0; i < 8; i++) { fs[i] = to_e(f[i]); gs[i] = to_e(g[i]); }
  LeanVm_RingSwitch_ring_coefficients_impl(fs, gs, powers, cs);
  for (int i = 0; i < 64; i++) out[i] = of_e(cs[i]);
}

/* n <= 32 challenges, 64 coefficients. */
p_e p_ring_weight(uint32_t n, const p_e *r, const p_e *rp, const p_e *cs) {
  LeanVm_Field_e rs[32], rps[32], css[64], frob[32];
  for (uint32_t i = 0; i < n; i++) { rs[i] = to_e(r[i]); rps[i] = to_e(rp[i]); }
  for (int i = 0; i < 64; i++) css[i] = to_e(cs[i]);
  return of_e(LeanVm_RingSwitch_ring_weight_impl(rs, rps, n, css, 64, frob));
}

static uint64_t load64_le(const uint8_t *b) {
  uint64_t x = 0;
  for (int i = 7; i >= 0; i--) x = (x << 8) | b[i];
  return x;
}

/* From a fresh transcript: ring_switch over 64 slices; the target, the coefficients, the next sample, the scalars
 * read. */
int p_ring_switch(const uint8_t *iv, const uint8_t *pub, const p_e *stream, uint32_t slen, const p_e *s,
                  p_e *target, p_e *coeffs, p_e *after, uint64_t *consumed) {
  uint64_t st[25], meta[4], ivw[4], pubw[4];
  for (int i = 0; i < 4; i++) { ivw[i] = load64_le(iv + 8 * i); pubw[i] = load64_le(pub + 8 * i); }
  LeanVm_Transcript_init(st, meta, ivw, pubw);
  LeanVm_Field_e ss[64], f[8], g[8], images[64], powers[8], cs[64], t;
  for (int i = 0; i < 64; i++) ss[i] = to_e(s[i]);
  size_t off = 0;
  if (!LeanVm_RingSwitch_ring_switch_impl(st, meta, (LeanVm_Field_e *)stream, slen, &off, ss, 64, f, g, images,
                                          powers, cs, &t))
    return 0;
  *target = of_e(t);
  for (int i = 0; i < 64; i++) coeffs[i] = of_e(cs[i]);
  *after = of_e(LeanVm_Transcript_sample(st, meta));
  *consumed = off;
  return 1;
}
