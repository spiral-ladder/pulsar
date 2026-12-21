/* The Low* Merkle C (dist/lowstar, prefix Lowstar_) under lm_ names, with the same step runner as merkle_pulse.c. */

#include <stddef.h>

#include "../dist/lowstar/LeanVm.c"

typedef struct { uint64_t c0; uint64_t c1; } m_e;

typedef struct {
  const uint32_t *pm;
  uint32_t nph;
  const uint64_t *idx;
  uint32_t nidx;
  const uint64_t *lv;
  uint32_t nlv;
  const uint8_t *sb;
  uint32_t nsb;
} m_flat;

typedef struct {
  uint32_t kind;
  uint32_t root;
  uint64_t height;
  uint64_t width;
  uint32_t pos_off;
  uint32_t npos;
} m_step;

/* The Low* proof wants live, non-null buffers even when empty. */
static uint32_t pm_dummy[1];
static uint64_t w_dummy[1];
static uint8_t b_dummy[1];
static Lowstar_Field_e e_dummy[1];

static Lowstar_Transcript_proof proof_of(const m_e *stream, uint32_t slen, const m_flat *f) {
  Lowstar_Transcript_proof p;
  p.stream_len = slen;
  p.stream = slen ? (Lowstar_Field_e *)stream : e_dummy;
  p.n_phases = f->nph;
  p.phase_meta = f->nph ? (uint32_t *)f->pm : pm_dummy;
  p.n_paths = f->nidx;
  p.indices = f->nidx ? (uint64_t *)f->idx : w_dummy;
  p.n_leaf_words = f->nlv;
  p.leaves = f->nlv ? (uint64_t *)f->lv : w_dummy;
  p.n_sibling_bytes = f->nsb;
  p.siblings = f->nsb ? (uint8_t *)f->sb : b_dummy;
  return p;
}

/* One opening: the root its path climbs to, compared with `root`. */
bool lm_open_one(const uint8_t *root, const uint64_t *leaves, size_t loff, size_t width, const uint8_t *sibs,
                 size_t soff, size_t height, uint64_t position) {
  uint8_t node[32];
  Lowstar_Transcript_path_root(position, (uint32_t)width, (uint64_t *)(leaves + loff), (uint32_t)height,
                               (uint8_t *)(sibs + soff), node);
  return Lowstar_Transcript_bytes_equal(node, (uint8_t *)root);
}

/* A phase's paths, positions from `indices` (as the Low* proof holds them); count <= 256. */
bool lm_all_open(const uint8_t *root, const uint64_t *indices, uint32_t nidx, uint32_t ioff, const uint64_t *leaves,
                 uint32_t nlv, uint32_t loff, uint32_t width, const uint8_t *sibs, uint32_t nsb, uint32_t soff,
                 uint32_t height, uint32_t count) {
  m_flat f = { 0 };
  f.idx = indices;
  f.nidx = nidx;
  f.lv = leaves;
  f.nlv = nlv;
  f.sb = sibs;
  f.nsb = nsb;
  Lowstar_Transcript_proof p = proof_of(NULL, 0, &f);
  uint8_t node[32];
  return Lowstar_Transcript_roots_match(p, (uint8_t *)root, node, count, width, height, ioff, loff, soff, 0) ==
         Lowstar_Transcript_Success;
}

uint32_t lm_run(const uint8_t *iv, const uint8_t *pub, const m_e *stream, uint32_t slen, const m_flat *f,
                const m_step *steps, uint32_t nsteps, const uint64_t *positions, uint32_t *los, m_e *after,
                uint64_t *consumed) {
  uint64_t ts[44];
  Lowstar_Transcript_init(ts, (uint8_t *)iv, (uint8_t *)pub, true);
  Lowstar_Transcript_proof p = proof_of(stream, slen, f);
  uint8_t roots[8 * 32], node[32];
  uint64_t heights[8], widths[8];
  uint32_t nr = 0, done = 0, nq = 0;
  for (; done < nsteps; done++) {
    const m_step *s = &steps[done];
    if (s->kind == 0) {
      if (nr == 8) break;
      Lowstar_Field_e halves[2];
      if (Lowstar_Transcript_next_scalars(ts, p, 2, halves) != Lowstar_Transcript_Success) break;
      Lowstar_Whir_store_root(halves, roots + 32 * nr);
      heights[nr] = s->height;
      widths[nr] = s->width;
      nr++;
    } else {
      /* The Low* verifier names the root directly; the test only builds queries of committed roots, heights below
       * 64 and widths below 2^32. */
      if (s->root >= nr || heights[s->root] >= 64 || widths[s->root] >> 32) break;
      Lowstar_Transcript_result_u32 r =
        Lowstar_Transcript_merkle(ts, p, roots + 32 * s->root, 1ULL << heights[s->root], s->npos,
                                  (uint64_t *)(positions + s->pos_off), (uint32_t)widths[s->root], node);
      if (r.ustatus != Lowstar_Transcript_Success) break;
      los[nq++] = r.uvalue;
    }
  }
  Lowstar_Field_e a = Lowstar_Transcript_sample(ts);
  after->c0 = a.c0;
  after->c1 = a.c1;
  *consumed = ts[41];
  return done;
}
