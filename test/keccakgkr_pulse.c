/* The Pulse Keccak GKR C (dist-keccakgkr/LeanVm.c) under p_ names, in one translation unit with it, as pulse_wrap.c
 * does.
 *
 * p_keccak starts from a snapshot of the Low* transcript at the step (44 words: the Keccak state, the waiting
 * scalars, their count, the ground challenge, the stream offset, the opening offset), converts it to the Pulse
 * representation (waiting scalars in the rate lanes they will occupy) and runs LeanVm_KeccakGkr_verify_keccak_impl. */

#include <stddef.h>
#include <time.h>

#include "LeanVm.c"

typedef struct { uint64_t c0; uint64_t c1; } p_e;

static LeanVm_Field_e to_e(p_e a) { return (LeanVm_Field_e){ .c0 = a.c0, .c1 = a.c1 }; }
static p_e of_e(LeanVm_Field_e a) { return (p_e){ .c0 = a.c0, .c1 = a.c1 }; }

/* {2 Components} */

static LeanVm_Field_e tw[1600], tg[1600], tc[320], to[1600], tpw[24], tmu[16];

void p_transpose(const p_e *w, p_e *out) {
  for (int i = 0; i < 1600; i++) tw[i] = to_e(w[i]);
  LeanVm_KeccakGkr_Kernels_transpose_impl(tw, tg, tc, to);
  for (int i = 0; i < 1600; i++) out[i] = of_e(to[i]);
}

void p_instance_weights(p_e s, p_e *mu) {
  LeanVm_KeccakGkr_Kernels_instance_weights_impl(to_e(s), tpw, tmu);
  for (int i = 0; i < 16; i++) mu[i] = of_e(tmu[i]);
}

/* {2 The world} */

static uint64_t st[25], meta[4], rh[8], rw[8], words4[4];
static uint8_t rb[256], dbuf[32], node[32], mbuf[512];
static LeanVm_Field_e pair[2];
static size_t off, nr, cur;
static uint32_t pm[6];
static uint64_t idx[1], lv[1];
static uint8_t sb[1];

/* The Low* transcript in the Pulse representation. */
static void load_ts(const uint64_t *ts) {
  uint64_t n = ts[37];
  for (int i = 0; i < 25; i++) st[i] = ts[i];
  for (uint64_t k = 0; k < n; k++) {
    st[4 * k] = ts[25 + 3 * k];
    st[4 * k + 1] = ts[26 + 3 * k];
    st[4 * k + 2] = 0;
    st[4 * k + 3] = ts[27 + 3 * k];
  }
  meta[0] = n;
  meta[1] = ts[38];
  meta[2] = ts[39];
  meta[3] = ts[40];
  off = ts[41];
  cur = ts[42];
}

/* Whether the Pulse transcript is the Low* one: the lanes, the waiting count, the ground challenge, the offsets. */
int p_same_ts(const uint64_t *ts) {
  uint64_t n = ts[37];
  if (meta[0] != n || meta[1] != ts[38] || off != ts[41] || cur != ts[42]) return 0;
  if (ts[38] == 1 && (meta[2] != ts[39] || meta[3] != ts[40])) return 0;
  for (uint64_t i = 4 * n; i < 25; i++)
    if (st[i] != ts[i]) return 0;
  for (uint64_t k = 0; k < n; k++)
    if (st[4 * k] != ts[25 + 3 * k] || st[4 * k + 1] != ts[26 + 3 * k] || st[4 * k + 2] != 0 ||
        st[4 * k + 3] != ts[27 + 3 * k])
      return 0;
  return 1;
}

static LeanVm_Whir_World_warr world(const p_e *stream, uint32_t slen) {
  return (LeanVm_Whir_World_warr){ .st = st, .meta = meta, .strm = (LeanVm_Field_e *)stream, .slen = slen,
                                   .off = &off, .rb = rb, .rh = rh, .rw = rw, .nr = &nr, .mr = 8, .pm = pm,
                                   .idx = idx, .lv = lv, .sb = sb, .nph = 0, .cur = &cur, .pair = pair,
                                   .words = words4, .dbuf = dbuf, .node = node, .buf = mbuf };
}

/* {2 The step's arrays} */

static LeanVm_Field_e prod[47], loc[11], lvl[11], eqt[2048], tt[3], pw[24], nw[1600], gg[1600], cols[320];
static bool pfl[27], lfl[11];
static LeanVm_Field_e tab[4096], slot[6], ovl[6];
static bool ofl[6];
static LeanVm_Field_e sg[1], lp[5], lanes[32], p4[4];
static LeanVm_Field_e m16[16], low[4], ivl[4];
static bool ifl[4];
static LeanVm_Field_e mu[16], pt[27], cw[1600], npt[27], fw[1600];
static LeanVm_Field_e is[64], os[25], op[70], ip[70], sl[64];

static LeanVm_KeccakGkr_kbuf kbuf(void) {
  for (int i = 0; i < 27; i++) pfl[i] = true;
  for (int i = 0; i < 11; i++) lfl[i] = false;
  for (int i = 0; i < 6; i++) ofl[i] = false;
  for (int i = 0; i < 4; i++) ifl[i] = false;
  LeanVm_KeccakGkr_Layer_lbuf lb = { .prod = prod, .pfl = pfl, .loc = loc, .lfl = lfl, .lvl = lvl, .eq = eqt,
                                     .t = tt, .pw = pw, .nw = nw, .g = gg, .cols = cols };
  LeanVm_KeccakGkr_Open_obuf ob = { .tab = tab, .slot = slot, .ofl = ofl, .ovl = ovl };
  LeanVm_KeccakGkr_First_fbuf fb = { .sg = sg, .lp = lp, .lanes = lanes, .p4 = p4 };
  LeanVm_KeccakGkr_Steps_ibuf ib = { .m16 = m16, .low = low, .ifl = ifl, .ivl = ivl };
  return (LeanVm_KeccakGkr_kbuf){ .lb = lb, .ob = ob, .fb = fb, .ib = ib, .mu = mu, .pt = pt, .cw = cw, .npt = npt,
                                  .fw = fw };
}

static void p_prepare(const uint64_t *ts, const p_e *inst, uint32_t log_steps, const p_e *output) {
  load_ts(ts);
  nr = 0;
  for (uint32_t i = 0; i < log_steps; i++) is[i] = to_e(inst[i]);
  for (int i = 0; i < 25; i++) os[i] = to_e(output[i]);
}

/* verify_keccak_impl from a Low* transcript: 1 accepted, 0 refused; on acceptance the word, the two points, the
 * slices. The transcript after it stays in st, meta, off for p_same_ts and p_sample. */
int p_keccak(const uint64_t *ts, const p_e *stream, uint32_t slen, const p_e *inst, uint32_t log_steps,
             const p_e *output, p_e *word, p_e *out_point, p_e *in_point, p_e *slices) {
  p_prepare(ts, inst, log_steps, output);
  LeanVm_KeccakGkr_kres r =
      LeanVm_KeccakGkr_verify_keccak_impl(world(stream, slen), kbuf(), is, os, op, ip, sl, log_steps);
  if (!r.kok) return 0;
  *word = of_e(r.kword);
  for (uint32_t i = 0; i < log_steps + 6; i++) {
    out_point[i] = of_e(op[i]);
    in_point[i] = of_e(ip[i]);
  }
  for (int i = 0; i < 64; i++) slices[i] = of_e(sl[i]);
  return 1;
}

/* The next challenge from the Pulse transcript, which it changes. */
p_e p_sample(void) { return of_e(LeanVm_Transcript_sample(st, meta)); }

/* The step alone, timed: nanoseconds, the setup outside the clock; 0 if it refused. */
uint64_t p_time(const uint64_t *ts, const p_e *stream, uint32_t slen, const p_e *inst, uint32_t log_steps,
                const p_e *output) {
  p_prepare(ts, inst, log_steps, output);
  LeanVm_Whir_World_warr w = world(stream, slen);
  LeanVm_KeccakGkr_kbuf k = kbuf();
  struct timespec a, b;
  clock_gettime(CLOCK_MONOTONIC, &a);
  LeanVm_KeccakGkr_kres r = LeanVm_KeccakGkr_verify_keccak_impl(w, k, is, os, op, ip, sl, log_steps);
  clock_gettime(CLOCK_MONOTONIC, &b);
  if (!r.kok) return 0;
  return (uint64_t)(b.tv_sec - a.tv_sec) * 1000000000ULL + (uint64_t)(b.tv_nsec - a.tv_nsec);
}
