/* The Low* verifier (dist/lowstar, prefix Lowstar_) with a snapshot hook at the bus, as l_ names.
 *
 * dist-bus/lowstar_snap/LeanVm.c is dist/lowstar/LeanVm.c with one line added at the top of Lowstar_Verifier_run_bus:
 * a call to bus_snap, which copies the context (transcript, arenas) and the shape when snap_on is set. The test then
 * replays the bus and the table sumcheck from that copy, on the Low* side and on the Pulse side, with the stream,
 * the transcript and the sizes as taken or mutated. */

#include <stddef.h>
#include <string.h>

#include "lowstar_snap/LeanVm.c"

typedef struct { uint64_t c0; uint64_t c1; } l_e;

#define EA 64768
#define UA 2992
#define IA 712
#define BA 288
#define BE 3100

static Lowstar_Field_e ea[EA], s_ea[EA];
static uint64_t ua[UA], s_ua[UA];
static uint32_t ia[IA], s_ia[IA];
static uint8_t ba[BA], s_ba[BA];
static Lowstar_Verifier_shape s_sh;
static int snap_on = 0, snap_taken = 0;

void bus_snap(Lowstar_Transcript_proof p, Lowstar_Verifier_ctx c, Lowstar_Verifier_program prog,
              Lowstar_Verifier_shape sh) {
  (void)p;
  (void)prog;
  if (!snap_on) return;
  memcpy(s_ea, c.ea, sizeof s_ea);
  memcpy(s_ua, c.ua, sizeof s_ua);
  memcpy(s_ia, c.ia, sizeof s_ia);
  memcpy(s_ba, c.ba, sizeof s_ba);
  s_sh = sh;
  snap_taken = 1;
}

static uint64_t su[17408];
static uint8_t sbuf[287296];

bool l_decode(uint32_t len, const uint8_t *bytes, uint32_t cap, Lowstar_Field_e *stream, uint32_t *meta,
              uint64_t *words, uint8_t *sib, uint32_t *slen, uint32_t *nph) {
  Lowstar_Wire_decoded d = Lowstar_Wire_decode(len, (uint8_t *)bytes, cap, stream, meta, words, sib, su, sbuf);
  *slen = d.dstream;
  *nph = d.dphases;
  return d.dok;
}

void l_iv(uint32_t len, const uint64_t *words, uint8_t *iv) {
  uint64_t state[25];
  uint8_t block[136];
  Lowstar_Bytecode_fiat_shamir_iv(len, (uint64_t *)words, state, block, iv);
}

static Lowstar_Transcript_proof proof_of(Lowstar_Field_e *stream, uint32_t slen, uint32_t *meta, uint32_t nph,
                                         uint64_t *words, uint8_t *sib) {
  return (Lowstar_Transcript_proof){ .stream_len = slen, .stream = stream, .n_phases = nph, .phase_meta = meta,
                                     .n_paths = 2048, .indices = words, .n_leaf_words = 131072,
                                     .leaves = words + 2048, .n_sibling_bytes = 2097152, .siblings = sib };
}

/* The whole Low* verifier, taking the snapshot; its status (0 accepts) and whether the snapshot was taken. */
uint8_t l_verify_snap(Lowstar_Field_e *stream, uint32_t slen, uint32_t *meta, uint32_t nph, uint64_t *words,
                      uint8_t *sib, uint32_t plen, const uint64_t *prog, const uint8_t *iv, const uint8_t *pub,
                      int *taken) {
  Lowstar_Verifier_ctx c = { .ea = ea, .ua = ua, .ia = ia, .ba = ba };
  Lowstar_Verifier_program pr = { .len = plen, .words = (uint64_t *)prog };
  snap_on = 1;
  snap_taken = 0;
  uint8_t st = Lowstar_Verifier_verify(proof_of(stream, slen, meta, nph, words, sib), c, pr, (uint8_t *)iv,
                                       (uint8_t *)pub, true);
  snap_on = 0;
  *taken = snap_taken;
  return st;
}

/* The snapshot: the transcript (44 words), the sizes (log memory, log bytecode, the six heights and row counts). */
void l_snap(uint64_t *ts, uint32_t *lm, uint32_t *lb, uint32_t *heights, uint64_t *rows) {
  memcpy(ts, s_ua, 44 * sizeof(uint64_t));
  *lm = s_sh.log_memory;
  *lb = s_sh.log_bytecode;
  memcpy(heights, s_ia + 32, 6 * sizeof(uint32_t));
  memcpy(rows, s_ua + 2471, 6 * sizeof(uint64_t));
}

/* The context from the snapshot, with the transcript and the sizes given (as taken or mutated). */
static Lowstar_Verifier_shape r_sh;
void l_restore(const uint64_t *ts, uint32_t lm, uint32_t lb, const uint32_t *heights, const uint64_t *rows) {
  memcpy(ea, s_ea, sizeof ea);
  memcpy(ua, s_ua, sizeof ua);
  memcpy(ia, s_ia, sizeof ia);
  memcpy(ba, s_ba, sizeof ba);
  memcpy(ua, ts, 44 * sizeof(uint64_t));
  memcpy(ia + 32, heights, 6 * sizeof(uint32_t));
  memcpy(ua + 2471, rows, 6 * sizeof(uint64_t));
  r_sh = s_sh;
  r_sh.log_memory = lm;
  r_sh.log_bytecode = lb;
}

/* The bus and the table sumcheck on the restored context; the status (0 accepts) and the transcript after them. */
uint8_t l_run(Lowstar_Field_e *stream, uint32_t slen, uint32_t *meta, uint32_t nph, uint64_t *words, uint8_t *sib,
              uint32_t plen, const uint64_t *prog, uint64_t *ts_out) {
  Lowstar_Verifier_ctx c = { .ea = ea, .ua = ua, .ia = ia, .ba = ba };
  Lowstar_Verifier_program pr = { .len = plen, .words = (uint64_t *)prog };
  Lowstar_Transcript_proof p = proof_of(stream, slen, meta, nph, words, sib);
  uint8_t st;
  Lowstar_Transcript_result_u32 bus = Lowstar_Verifier_run_bus(p, c, pr, r_sh);
  if (bus.ustatus != Lowstar_Transcript_Success) st = bus.ustatus;
  else st = Lowstar_Verifier_run_tables(p, c, bus.uvalue);
  memcpy(ts_out, ua, 44 * sizeof(uint64_t));
  return st;
}

uint8_t l_bus(Lowstar_Field_e *stream, uint32_t slen, uint32_t *meta, uint32_t nph, uint64_t *words, uint8_t *sib,
              uint32_t plen, const uint64_t *prog, const uint64_t *ts, uint32_t lm, uint32_t lb,
              const uint32_t *heights, const uint64_t *rows, uint64_t *ts_out) {
  l_restore(ts, lm, lb, heights, rows);
  return l_run(stream, slen, meta, nph, words, sib, plen, prog, ts_out);
}

/* The bus arena's values after l_bus: the GKR point (depth), the trees' values (3), the totals (3), the table point
 * (n), the evaluations (153). */
void l_values(l_e *zeta, l_e *values, l_e *totals, l_e *tpoint, l_e *evals) {
  for (int i = 0; i < 63; i++) zeta[i] = (l_e){ ea[BE + 17 + i].c0, ea[BE + 17 + i].c1 };
  for (int i = 0; i < 3; i++) values[i] = (l_e){ ea[BE + 81 + i].c0, ea[BE + 81 + i].c1 };
  for (int i = 0; i < 3; i++) totals[i] = (l_e){ ea[BE + 391 + i].c0, ea[BE + 391 + i].c1 };
  for (int i = 0; i < 30; i++) tpoint[i] = (l_e){ ea[BE + 400 + i].c0, ea[BE + 400 + i].c1 };
  for (int i = 0; i < 153; i++) evals[i] = (l_e){ ea[BE + 432 + i].c0, ea[BE + 432 + i].c1 };
}
