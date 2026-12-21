/* The Low* verifier (dist/lowstar, prefix Lowstar_) with a snapshot hook at the Keccak GKR step, as l_ names.
 *
 * dist-keccakgkr/lowstar_snap/LeanVm.c is dist/lowstar/LeanVm.c with the definition of Lowstar_KeccakGkr_verify_keccak
 * renamed to Lowstar_KeccakGkr_verify_keccak_inner. The definition below takes the original name, so the whole
 * verifier calls it: it copies the transcript (44 words), the instance point and the output lanes on entry, runs the
 * step, and records its status and results. The tests then replay the step from that copy on both sides. */

#include <stddef.h>
#include <string.h>
#include <time.h>

#include "lowstar_snap/LeanVm.c"

typedef struct { uint64_t c0; uint64_t c1; } l_e;

/* Offsets into the Keccak arena (LeanVm.KeccakGkr.fst in the Low* port). */
#define K_W 1600U
#define K_W_NEW 3200U
#define K_MU 6736U
#define K_SLICES 7145U
#define K_OUT_POINT 7252U
#define K_IN_POINT 7290U
#define K_WORD 8770U
#define KE_LEN 9000U

typedef struct {
  int taken;
  uint64_t ts[44];
  Lowstar_Field_e inst[64];
  Lowstar_Field_e output[25];
  uint32_t log_steps;
  Lowstar_Transcript_proof p;
  int status;
  uint64_t ts_after[44];
  Lowstar_Field_e word;
  Lowstar_Field_e out_point[70];
  Lowstar_Field_e in_point[70];
  Lowstar_Field_e slices[64];
} kg_snapshot;

static kg_snapshot snap;

Lowstar_Transcript_status
Lowstar_KeccakGkr_verify_keccak(uint64_t *ts, Lowstar_Transcript_proof p, Lowstar_Field_e *ke, uint32_t log_steps)
{
  snap.taken = 1;
  memcpy(snap.ts, ts, sizeof snap.ts);
  snap.log_steps = log_steps;
  snap.p = p;
  for (uint32_t i = 0; i < log_steps && i < 64; i++) snap.inst[i] = ke[K_OUT_POINT + i];
  for (int i = 0; i < 25; i++) snap.output[i] = ke[K_SLICES + i];
  Lowstar_Transcript_status st = Lowstar_KeccakGkr_verify_keccak_inner(ts, p, ke, log_steps);
  snap.status = st;
  memcpy(snap.ts_after, ts, sizeof snap.ts_after);
  if (st == Lowstar_Transcript_Success) {
    snap.word = ke[K_WORD];
    for (uint32_t i = 0; i < log_steps + 6 && i < 70; i++) {
      snap.out_point[i] = ke[K_OUT_POINT + i];
      snap.in_point[i] = ke[K_IN_POINT + i];
    }
    for (int i = 0; i < 64; i++) snap.slices[i] = ke[K_SLICES + i];
  }
  return st;
}

static Lowstar_Field_e to_e(l_e a) { return (Lowstar_Field_e){ .c0 = a.c0, .c1 = a.c1 }; }
static l_e of_e(Lowstar_Field_e a) { return (l_e){ .c0 = a.c0, .c1 = a.c1 }; }

/* {2 Components} */

static Lowstar_Field_e arena[KE_LEN];

void l_transpose(const l_e *w, l_e *out) {
  for (int i = 0; i < 1600; i++) arena[K_W_NEW + i] = to_e(w[i]);
  Lowstar_KeccakGkr_linear_transpose(arena);
  for (int i = 0; i < 1600; i++) out[i] = of_e(arena[K_W + i]);
}

void l_instance_weights(l_e s, l_e *mu) {
  Lowstar_KeccakGkr_instance_weights(arena, to_e(s));
  for (int i = 0; i < 16; i++) mu[i] = of_e(arena[K_MU + i]);
}

/* {2 Whole proofs} */

#define STREAM_CAP (1U << 20)

static Lowstar_Field_e stream_buf[STREAM_CAP];
static uint32_t meta_buf[48];
static uint64_t words_buf[133120];
static uint8_t sib_buf[2097152];
static uint64_t su_buf[17408];
static uint8_t sb_buf[287296];
static Lowstar_Field_e ea_buf[64768];
static uint64_t ua_buf[2992];
static uint32_t ia_buf[712];
static uint8_t ba_buf[288];

/* The Low* verifier on a fixture, as `e2e.zig` on the `low` branch runs it: 0 accepted, the status otherwise, 255
 * refused by decoding. Records the Keccak snapshot. */
static int l_verify(const uint64_t *words, uint32_t nwords, const uint8_t *public_input, const uint8_t *wire,
                    uint32_t wlen) {
  uint64_t state[25];
  uint8_t block[136];
  uint8_t iv[32];
  Lowstar_Bytecode_fiat_shamir_iv(nwords, (uint64_t *)words, state, block, iv);
  Lowstar_Wire_decoded d = Lowstar_Wire_decode(wlen, (uint8_t *)wire, STREAM_CAP, stream_buf, meta_buf, words_buf,
                                               sib_buf, su_buf, sb_buf);
  if (!d.dok) return 255;
  Lowstar_Transcript_proof p = {
    .stream_len = d.dstream, .stream = stream_buf, .n_phases = d.dphases, .phase_meta = meta_buf,
    .n_paths = 2048, .indices = words_buf, .n_leaf_words = 131072, .leaves = words_buf + 2048,
    .n_sibling_bytes = 2097152, .siblings = sib_buf,
  };
  Lowstar_Verifier_ctx c = { .ea = ea_buf, .ua = ua_buf, .ia = ia_buf, .ba = ba_buf };
  Lowstar_Verifier_program prog = { .len = nwords, .words = (uint64_t *)words };
  snap.taken = 0;
  return Lowstar_Verifier_verify(p, c, prog, iv, (uint8_t *)public_input, true);
}

/* The snapshot of the last run: the transcript on entry, the inputs, where the step's scalars start. */
int l_snapshot(uint64_t *ts, l_e *inst, uint32_t *log_steps, l_e *output, uint32_t *stream_off, uint32_t *stream_len) {
  if (!snap.taken) return 0;
  memcpy(ts, snap.ts, sizeof snap.ts);
  *log_steps = snap.log_steps;
  for (uint32_t i = 0; i < snap.log_steps; i++) inst[i] = of_e(snap.inst[i]);
  for (int i = 0; i < 25; i++) output[i] = of_e(snap.output[i]);
  *stream_off = (uint32_t)snap.ts[41];
  *stream_len = snap.p.stream_len;
  return 1;
}

/* What the step returned inside the whole verifier: its status (0 success), and on success its results and the
 * transcript after it. */
int l_recorded(l_e *word, l_e *out_point, l_e *in_point, l_e *slices, uint64_t *ts_after) {
  if (snap.status != Lowstar_Transcript_Success) return snap.status;
  *word = of_e(snap.word);
  for (uint32_t i = 0; i < snap.log_steps + 6; i++) {
    out_point[i] = of_e(snap.out_point[i]);
    in_point[i] = of_e(snap.in_point[i]);
  }
  for (int i = 0; i < 64; i++) slices[i] = of_e(snap.slices[i]);
  memcpy(ts_after, snap.ts_after, sizeof snap.ts_after);
  return 0;
}

/* The scalar stream of the last decoded proof. */
const l_e *l_stream(void) { return (const l_e *)stream_buf; }

/* Low* verify_keccak from a transcript on a stream: 1 accepted, 0 refused. On acceptance the word, the two points
 * (log_steps + 6 each), the slices, and the transcript after the step. */
static Lowstar_Field_e ke_buf[KE_LEN];
static uint64_t ts_run[44];

static void l_prepare(const uint64_t *ts0, const l_e *inst, uint32_t log_steps, const l_e *output) {
  memcpy(ts_run, ts0, sizeof ts_run);
  memset(ke_buf, 0, sizeof ke_buf);
  for (uint32_t i = 0; i < log_steps; i++) ke_buf[K_OUT_POINT + i] = to_e(inst[i]);
  for (int i = 0; i < 25; i++) ke_buf[K_SLICES + i] = to_e(output[i]);
}

static Lowstar_Transcript_proof proof_on(const l_e *stream, uint32_t slen) {
  Lowstar_Transcript_proof p = snap.p;
  p.stream = (Lowstar_Field_e *)stream;
  p.stream_len = slen;
  return p;
}

int l_keccak(const uint64_t *ts0, const l_e *stream, uint32_t slen, const l_e *inst, uint32_t log_steps,
             const l_e *output, l_e *word, l_e *out_point, l_e *in_point, l_e *slices, uint64_t *ts_after) {
  l_prepare(ts0, inst, log_steps, output);
  Lowstar_Transcript_status st = Lowstar_KeccakGkr_verify_keccak_inner(ts_run, proof_on(stream, slen), ke_buf,
                                                                       log_steps);
  memcpy(ts_after, ts_run, sizeof ts_run);
  if (st != Lowstar_Transcript_Success) return 0;
  *word = of_e(ke_buf[K_WORD]);
  for (uint32_t i = 0; i < log_steps + 6; i++) {
    out_point[i] = of_e(ke_buf[K_OUT_POINT + i]);
    in_point[i] = of_e(ke_buf[K_IN_POINT + i]);
  }
  for (int i = 0; i < 64; i++) slices[i] = of_e(ke_buf[K_SLICES + i]);
  return 1;
}

/* The next challenge from a Low* transcript, which it changes. */
l_e l_sample(uint64_t *ts) { return of_e(Lowstar_Transcript_sample(ts)); }

/* The step alone, timed: nanoseconds, the setup outside the clock; 0 if it refused. */
uint64_t l_time(const uint64_t *ts0, const l_e *stream, uint32_t slen, const l_e *inst, uint32_t log_steps,
                const l_e *output) {
  l_prepare(ts0, inst, log_steps, output);
  Lowstar_Transcript_proof p = proof_on(stream, slen);
  struct timespec a, b;
  clock_gettime(CLOCK_MONOTONIC, &a);
  Lowstar_Transcript_status st = Lowstar_KeccakGkr_verify_keccak_inner(ts_run, p, ke_buf, log_steps);
  clock_gettime(CLOCK_MONOTONIC, &b);
  if (st != Lowstar_Transcript_Success) return 0;
  return (uint64_t)(b.tv_sec - a.tv_sec) * 1000000000ULL + (uint64_t)(b.tv_nsec - a.tv_nsec);
}

/* {2 Fixtures} One directory per proof (leanVM's export-verifier-fixtures-rust.sh): bytecode.bin,
 * public_input.bin, proof.wire. */

#include <dirent.h>
#include <stdio.h>
#include <stdlib.h>

static char fixture_root[1024];
static char fixture_names[64][256];
static int fixture_n = -1;

static int name_cmp(const void *a, const void *b) { return strcmp((const char *)a, (const char *)b); }

int l_fixture_count(const char *root) {
  if (fixture_n >= 0) return fixture_n;
  fixture_n = 0;
  snprintf(fixture_root, sizeof fixture_root, "%s", root);
  DIR *d = opendir(root);
  if (!d) return 0;
  struct dirent *ent;
  while ((ent = readdir(d)) && fixture_n < 64) {
    if (ent->d_name[0] == '.') continue;
    snprintf(fixture_names[fixture_n], 256, "%s", ent->d_name);
    fixture_n++;
  }
  closedir(d);
  qsort(fixture_names, fixture_n, 256, name_cmp);
  return fixture_n;
}

const char *l_fixture_name(int i) { return fixture_names[i]; }

static uint8_t *read_file(const char *dir, const char *name, size_t *len) {
  char path[1600];
  snprintf(path, sizeof path, "%s/%s/%s", fixture_root, dir, name);
  FILE *f = fopen(path, "rb");
  if (!f) return NULL;
  fseek(f, 0, SEEK_END);
  long n = ftell(f);
  fseek(f, 0, SEEK_SET);
  uint8_t *b = malloc(n > 0 ? (size_t)n : 1);
  if (fread(b, 1, (size_t)n, f) != (size_t)n) { fclose(f); free(b); return NULL; }
  fclose(f);
  *len = (size_t)n;
  return b;
}

/* Runs fixture i through the Low* verifier: its status, -1 if the files are missing. */
int l_run_fixture(int i) {
  size_t blen, plen, wlen;
  uint8_t *bc = read_file(fixture_names[i], "bytecode.bin", &blen);
  uint8_t *pub = read_file(fixture_names[i], "public_input.bin", &plen);
  uint8_t *wire = read_file(fixture_names[i], "proof.wire", &wlen);
  if (!bc || !pub || !wire || plen < 32) return -1;
  uint32_t nwords = (uint32_t)(blen / 8);
  uint64_t *words = malloc((nwords ? nwords : 1) * sizeof(uint64_t));
  for (uint32_t k = 0; k < nwords; k++) {
    uint64_t x = 0;
    for (int j = 7; j >= 0; j--) x = (x << 8) | bc[8 * k + j];
    words[k] = x;
  }
  int st = l_verify(words, nwords, pub, wire, (uint32_t)wlen);
  free(words); free(bc); free(pub); free(wire);
  return st;
}
