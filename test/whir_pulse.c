/* The Pulse WHIR C (dist-whir/LeanVm.c) under p_ names, in one translation unit with it, as pulse_wrap.c does.
 *
 * p_stacked starts from a snapshot of the Low* transcript at the stacked opening (44 words: the Keccak state, the
 * waiting scalars, their count, the ground challenge, the stream offset, the opening offset) and the stack's root,
 * converts it to the Pulse representation (waiting scalars in the rate lanes they will occupy), and runs
 * LeanVm_Whir_verify_stacked_opening_impl up to the terminal check. p_finish makes the check from the basis value. */

#include <stddef.h>

#include "LeanVm.c"

typedef struct { uint64_t c0; uint64_t c1; } p_e;

static uint64_t st[25], meta[4], rh[8], rw[8], words4[4];
static uint8_t rb[256], dbuf[32], node[32], mbuf[512];
static LeanVm_Field_e pair[2];
static size_t off, nr, cur;

static LeanVm_Field_e pt[30], bpt[30], lam[5], oz[150], ra[6], rbr[6], hi[6], fo[64], mle[32], vals5[5];
static uint64_t gq[1536];
static bool flags[5];
static uint64_t roots[31], invs[31], what[31], basis[128], layer[30], row[64];
static LeanVm_Field_e lanes[64];
static LeanVm_Field_e values[512], scales[512];

static LeanVm_Whir_Final_wres res;
static size_t s_log, s_rate;

static LeanVm_Whir_wbuf wbuf(void) {
  LeanVm_Whir_Glue_kscr ks = { .roots = roots, .invs = invs, .what = what, .basis = basis, .layer = layer,
                               .lanes = lanes, .row = row };
  return (LeanVm_Whir_wbuf){ .pt = pt, .bpt = bpt, .lam = lam, .oz = oz, .gq = gq, .ra = ra, .rb = rbr, .hi = hi,
                             .fo = fo, .mle = mle, .vals = vals5, .flags = flags, .ks = ks };
}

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
bool p_same_ts(const uint64_t *ts) {
  uint64_t n = ts[37];
  if (meta[0] != n || meta[1] != ts[38] || off != ts[41] || cur != ts[42]) return false;
  if (ts[38] == 1 && (meta[2] != ts[39] || meta[3] != ts[40])) return false;
  for (uint64_t i = 4 * n; i < 25; i++)
    if (st[i] != ts[i]) return false;
  for (uint64_t k = 0; k < n; k++)
    if (st[4 * k] != ts[25 + 3 * k] || st[4 * k + 1] != ts[26 + 3 * k] || st[4 * k + 2] != 0 ||
        st[4 * k + 3] != ts[27 + 3 * k])
      return false;
  return true;
}

/* The stacked opening up to the terminal check, from the Low* snapshot; the rotated point into bpt_out. */
bool p_stacked(const uint64_t *ts, const uint8_t *root, uint32_t stack_log, uint32_t rate, uint32_t n,
               const p_e *vs, const p_e *stream, uint32_t slen, const uint32_t *pm, uint32_t nph,
               const uint64_t *idx, const uint64_t *lv, const uint8_t *sb, p_e *bpt_out) {
  load_ts(ts);
  for (int i = 0; i < 32; i++) rb[i] = root[i];
  rh[0] = stack_log - 6 + rate;
  rw[0] = 64;
  nr = 1;
  for (uint32_t i = 0; i < n; i++) values[i] = (LeanVm_Field_e){ vs[i].c0, vs[i].c1 };
  LeanVm_Whir_World_warr w = { .st = st, .meta = meta, .strm = (LeanVm_Field_e *)stream, .slen = slen, .off = &off,
                               .rb = rb, .rh = rh, .rw = rw, .nr = &nr, .mr = 8, .pm = (uint32_t *)pm,
                               .idx = (uint64_t *)idx, .lv = (uint64_t *)lv, .sb = (uint8_t *)sb, .nph = nph,
                               .cur = &cur, .pair = pair, .words = words4, .dbuf = dbuf, .node = node, .buf = mbuf };
  s_log = stack_log;
  s_rate = rate;
  res = LeanVm_Whir_verify_stacked_opening_impl(w, wbuf(), stack_log, rate, n, values, scales);
  for (int i = 0; i < 30; i++) bpt_out[i] = (p_e){ bpt[i].c0, bpt[i].c1 };
  return res.wok;
}

/* The terminal check with the basis value. */
bool p_finish(p_e b) {
  return LeanVm_Whir_whir_finish(wbuf(), s_log, s_rate, (LeanVm_Field_e){ b.c0, b.c1 }, res);
}
