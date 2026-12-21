/* The Low* ring-switching C (dist/lowstar, prefix Lowstar_) under l_ names, as lowstar_wrap.c does. */

#include <stddef.h>

#include "lowstar/LeanVm.c"

typedef struct { uint64_t c0; uint64_t c1; } l_e;

static Lowstar_Field_e to_e(l_e a) { return (Lowstar_Field_e){ .c0 = a.c0, .c1 = a.c1 }; }
static l_e of_e(Lowstar_Field_e a) { return (l_e){ .c0 = a.c0, .c1 = a.c1 }; }

l_e l_frobenius8(l_e v, uint32_t p) { return of_e(Lowstar_RingSwitch_frobenius_8(to_e(v), p)); }

l_e l_ring_psi(l_e v, const l_e *g) {
  Lowstar_Field_e gs[8];
  for (int i = 0; i < 8; i++) gs[i] = to_e(g[i]);
  return of_e(Lowstar_RingSwitch_ring_psi(to_e(v), gs));
}

l_e l_ring_target(const l_e *s, const l_e *f, const l_e *g) {
  Lowstar_Field_e ss[64], fs[8], gs[8], images[64];
  for (int i = 0; i < 64; i++) ss[i] = to_e(s[i]);
  for (int i = 0; i < 8; i++) { fs[i] = to_e(f[i]); gs[i] = to_e(g[i]); }
  return of_e(Lowstar_RingSwitch_ring_target(ss, fs, gs, images));
}

void l_ring_coefficients(const l_e *f, const l_e *g, l_e *out) {
  Lowstar_Field_e fs[8], gs[8], cs[64];
  for (int i = 0; i < 8; i++) { fs[i] = to_e(f[i]); gs[i] = to_e(g[i]); }
  Lowstar_RingSwitch_ring_coefficients(fs, gs, cs);
  for (int i = 0; i < 64; i++) out[i] = of_e(cs[i]);
}

l_e l_ring_weight(uint32_t n, const l_e *r, const l_e *rp, const l_e *cs) {
  Lowstar_Field_e rs[32], rps[32], css[64], frob[32];
  for (uint32_t i = 0; i < n; i++) { rs[i] = to_e(r[i]); rps[i] = to_e(rp[i]); }
  for (int i = 0; i < 64; i++) css[i] = to_e(cs[i]);
  return of_e(Lowstar_RingSwitch_ring_weight(n, rs, rps, css, frob));
}

int l_ring_switch(const uint8_t *iv, const uint8_t *pub, const l_e *stream, uint32_t slen, const l_e *s,
                  l_e *target, l_e *coeffs, l_e *after, uint64_t *consumed) {
  uint64_t ts[44];
  Lowstar_Transcript_init(ts, (uint8_t *)iv, (uint8_t *)pub, true);
  Lowstar_Transcript_proof p = { 0 };
  p.stream_len = slen;
  p.stream = (Lowstar_Field_e *)stream;
  Lowstar_Field_e ss[64], cs[64], challenges[16], scratch[64];
  for (int i = 0; i < 64; i++) ss[i] = to_e(s[i]);
  Lowstar_Transcript_result_e r = Lowstar_RingSwitch_ring_switch(ts, p, ss, cs, challenges, scratch);
  if (r.status != 0) return 0;
  *target = of_e(r.value);
  for (int i = 0; i < 64; i++) coeffs[i] = of_e(cs[i]);
  *after = of_e(Lowstar_Transcript_sample(ts));
  *consumed = ts[41];
  return 1;
}
