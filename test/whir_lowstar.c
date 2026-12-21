/* The Low* verifier (dist/lowstar, prefix Lowstar_) with a snapshot hook at the stacked opening, as l_ names.
 *
 * dist-whir/lowstar_snap/LeanVm.c is dist/lowstar/LeanVm.c with one line added at the top of
 * Lowstar_Verifier_stacked_opening: a call to whir_snap, which copies the context (transcript, arenas) and the
 * stacked opening's arguments when snap_on is set. The test then replays the stacked opening from that copy, on the
 * Low* side and on the Pulse side, with the proof as decoded or mutated. */

#include <stddef.h>
#include <string.h>

#include "lowstar_snap/LeanVm.c"

typedef struct { uint64_t c0; uint64_t c1; } l_e;

#define EA 64768
#define UA 2992
#define IA 712
#define BA 288

static Lowstar_Field_e ea[EA], s_ea[EA];
static uint64_t ua[UA], s_ua[UA];
static uint32_t ia[IA], s_ia[IA];
static uint8_t ba[BA], s_ba[BA];
static uint32_t s_stack_log, s_rate, s_n;
static int snap_on = 0, snap_taken = 0;

void whir_snap(Lowstar_Transcript_proof p, Lowstar_Verifier_ctx c, uint32_t stack_log, uint32_t rate, uint32_t n) {
  (void)p;
  if (!snap_on) return;
  memcpy(s_ea, c.ea, sizeof s_ea);
  memcpy(s_ua, c.ua, sizeof s_ua);
  memcpy(s_ia, c.ia, sizeof s_ia);
  memcpy(s_ba, c.ba, sizeof s_ba);
  s_stack_log = stack_log;
  s_rate = rate;
  s_n = n;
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

/* The snapshot: the stacked opening's arguments, the transcript (44 words), the stack's root, the claims' values. */
void l_snap(uint32_t *stack_log, uint32_t *rate, uint32_t *n, uint64_t *ts, uint8_t *root, l_e *values) {
  *stack_log = s_stack_log;
  *rate = s_rate;
  *n = s_n;
  memcpy(ts, s_ua, 44 * sizeof(uint64_t));
  memcpy(root, s_ba + 254, 32);
  for (uint32_t i = 0; i < s_n; i++) values[i] = (l_e){ s_ea[63568 + i].c0, s_ea[63568 + i].c1 };
}

/* The stacked opening from the snapshot, with the transcript, the root and the values given (as taken or mutated);
 * its status and the transcript after it. */
uint8_t l_stacked(Lowstar_Field_e *stream, uint32_t slen, uint32_t *meta, uint32_t nph, uint64_t *words,
                  uint8_t *sib, const uint64_t *ts, const uint8_t *root, const l_e *values, uint64_t *ts_out) {
  memcpy(ea, s_ea, sizeof ea);
  memcpy(ua, s_ua, sizeof ua);
  memcpy(ia, s_ia, sizeof ia);
  memcpy(ba, s_ba, sizeof ba);
  memcpy(ua, ts, 44 * sizeof(uint64_t));
  memcpy(ba + 254, root, 32);
  for (uint32_t i = 0; i < s_n; i++) ea[63568 + i] = (Lowstar_Field_e){ values[i].c0, values[i].c1 };
  Lowstar_Verifier_ctx c = { .ea = ea, .ua = ua, .ia = ia, .ba = ba };
  uint8_t st = Lowstar_Verifier_stacked_opening(proof_of(stream, slen, meta, nph, words, sib), c, s_stack_log,
                                                s_rate, s_n);
  memcpy(ts_out, ua, 44 * sizeof(uint64_t));
  return st;
}

/* The Low* basis at a given rotated point, after l_stacked (which leaves the batching powers in the context). */
l_e l_basis(const l_e *bpt) {
  for (uint32_t i = 0; i < s_stack_log; i++) ea[30 + i] = (Lowstar_Field_e){ bpt[i].c0, bpt[i].c1 };
  Lowstar_Verifier_ctx c = { .ea = ea, .ua = ua, .ia = ia, .ba = ba };
  Lowstar_Field_e b = Lowstar_Verifier_evaluate_basis(c, s_stack_log, s_n);
  return (l_e){ b.c0, b.c1 };
}

/* The Low* basis point after l_stacked (`o_basis_point` of its arena). */
void l_bpt(l_e *out) {
  for (uint32_t i = 0; i < 30; i++) out[i] = (l_e){ ea[30 + i].c0, ea[30 + i].c1 };
}
