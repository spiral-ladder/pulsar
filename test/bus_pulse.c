/* The Pulse bus C (dist-bus/LeanVm.c) under p_ names, in one translation unit with it, as pulse_wrap.c does.
 *
 * p_bus starts from a snapshot of the Low* transcript at the bus (44 words: the Keccak state, the waiting scalars,
 * their count, the ground challenge, the stream offset, the opening offset), converts it to the Pulse
 * representation (waiting scalars in the rate lanes they will occupy), runs LeanVm_Bus_verify_bus_balance_impl, the
 * table phase's challenge (xi, its five powers, the target `dot form_powers totals`) and
 * LeanVm_Bus_TableRun_table_sumcheck_impl. */

#include <stddef.h>
#include <stdlib.h>

#include "LeanVm.c"

typedef struct { uint64_t c0; uint64_t c1; } p_e;

static uint64_t st[25], meta[4], rh[8], rw[8], words4[4];
static uint8_t rb[256], dbuf[32], node[32], mbuf[512];
static LeanVm_Field_e pair[2];
static size_t off, nr, cur;
static uint32_t pm[6];
static uint64_t idx[1], lv[1];
static uint8_t sb[1];

/* The reads' arrays. */
static uint32_t sizes[54], tsizes[54];
static uint64_t offs[54], toffs[54];
static LeanVm_Field_e vals[3], pt[63], gx[63], ch[12], gy[2], prods[3];
static bool gflags[63];
static LeanVm_Field_e wts[16], mem[2], slot[4], svl[4], kern[16];
static bool sfl[4];
/* The tail's. */
static LeanVm_Field_e fp[3], prow[92], sp[34], sel[153], tot[3];
/* The table sumcheck's. */
static LeanVm_Field_e tch[30], tpt[30], tvl[30], ev[153];
static bool tfl[30];
static LeanVm_Field_e xi_pow[5];

static LeanVm_Field_e *cur_scratch = NULL;
static size_t cur_len = 0;

static size_t off_reads, off_end;
static LeanVm_Bus_Share_rres res;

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

static LeanVm_Whir_World_warr world(const p_e *stream, uint32_t slen) {
  return (LeanVm_Whir_World_warr){ .st = st, .meta = meta, .strm = (LeanVm_Field_e *)stream, .slen = slen,
                                   .off = &off, .rb = rb, .rh = rh, .rw = rw, .nr = &nr, .mr = 8, .pm = pm,
                                   .idx = idx, .lv = lv, .sb = sb, .nph = 0, .cur = &cur, .pair = pair,
                                   .words = words4, .dbuf = dbuf, .node = node, .buf = mbuf };
}

/* The bus and the table sumcheck from the Low* snapshot. 0: accepted; 1: the bus rejected; 2: the table sumcheck
 * rejected. */
int p_bus(const uint64_t *ts, const p_e *stream, uint32_t slen, uint32_t lm, uint32_t lb, const uint32_t *heights,
          const uint64_t *rows, const uint64_t *words, uint32_t wlen) {
  load_ts(ts);
  nr = 0;
  if (cur_len < wlen / 2) {
    free(cur_scratch);
    cur_scratch = malloc(sizeof(LeanVm_Field_e) * (wlen / 2 + 1));
    cur_len = wlen / 2;
  }
  for (int i = 0; i < 63; i++) gflags[i] = true;
  for (int i = 0; i < 4; i++) sfl[i] = false;
  for (int i = 0; i < 30; i++) tfl[i] = false;
  LeanVm_Whir_World_warr w = world(stream, slen);
  LeanVm_Bus_Gkr_gbuf g = { .vals = vals, .pt = pt, .x = gx, .flags = gflags, .ch = ch, .y = gy, .prods = prods };
  LeanVm_Bus_Share_rbuf rbuf = { .sizes = sizes, .offs = offs, .g = g, .wts = wts, .mem = mem, .slot = slot,
                                 .sfl = sfl, .svl = svl, .kern = kern };
  LeanVm_Bus_Totals_tbuf tbuf = { .tsizes = tsizes, .toffs = toffs, .fp = fp, .prow = prow };
  res = LeanVm_Bus_verify_bus_balance_impl(w, rbuf, tbuf, lm, lb, (uint32_t *)heights, (uint64_t *)rows,
                                           (uint64_t *)words, wlen, cur_scratch, sp, sel, tot);
  off_reads = off;
  if (!res.bok) return 1;
  /* The table phase: a grind of grinding_bits(4) = 0 bits, xi, its powers; the constraints take the first two,
   * the forms the last three. */
  LeanVm_Field_e xi = LeanVm_Transcript_sample(st, meta);
  LeanVm_Multilinear_powers_impl(xi, 5, xi_pow);
  LeanVm_Field_e target = LeanVm_Field_e_add(
      LeanVm_Field_e_add(LeanVm_Field_e_add((LeanVm_Field_e){ 0, 0 }, LeanVm_Field_e_mul(xi_pow[2], tot[0])),
                         LeanVm_Field_e_mul(xi_pow[3], tot[1])),
      LeanVm_Field_e_mul(xi_pow[4], tot[2]));
  LeanVm_Bus_TableRun_sbuf tb = { .ch = tch, .tpt = tpt, .tfl = tfl, .tvl = tvl, .ev = ev };
  bool ok = LeanVm_Bus_TableRun_table_sumcheck_impl(w, tb, (uint32_t *)heights, xi_pow, xi_pow + 2, pt, wts, sel,
                                                    res.bdepth, res.bbeta, target);
  off_end = off;
  return ok ? 0 : 2;
}

/* The Pulse values after p_bus: the GKR point, the trees' values, the totals, the table point, the evaluations. */
void p_values(p_e *zeta, p_e *values, p_e *totals, p_e *tpoint, p_e *evals, uint32_t *depth) {
  for (int i = 0; i < 63; i++) zeta[i] = (p_e){ pt[i].c0, pt[i].c1 };
  for (int i = 0; i < 3; i++) values[i] = (p_e){ vals[i].c0, vals[i].c1 };
  for (int i = 0; i < 3; i++) totals[i] = (p_e){ tot[i].c0, tot[i].c1 };
  for (int i = 0; i < 30; i++) tpoint[i] = (p_e){ tpt[i].c0, tpt[i].c1 };
  for (int i = 0; i < 153; i++) evals[i] = (p_e){ ev[i].c0, ev[i].c1 };
  *depth = res.bdepth;
}

/* The stream offsets after the bus's reads and after the table sumcheck. */
void p_offsets(uint32_t *reads, uint32_t *end) {
  *reads = (uint32_t)off_reads;
  *end = (uint32_t)off_end;
}
