/* The Pulse Merkle and opening C (dist-merkletest) under pm_ names, in one translation unit with it. */

#include <stddef.h>

#include "../dist-merkletest/LeanVm.c"

typedef struct { uint64_t c0; uint64_t c1; } m_e;

/* The flat openings, as the Low* proof holds them. */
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

/* kind 0: commit a root of `height` and `width`; kind 1: query root `root` at positions[pos_off, pos_off + npos). */
typedef struct {
  uint32_t kind;
  uint32_t root;
  uint64_t height;
  uint64_t width;
  uint32_t pos_off;
  uint32_t npos;
} m_step;

bool pm_open_one(const uint8_t *root, const uint64_t *leaves, size_t loff, size_t width, const uint8_t *sibs,
                 size_t soff, size_t height, uint64_t position) {
  uint8_t node[32], buf[512];
  return LeanVm_Merkle_open_one_impl((uint8_t *)root, (uint64_t *)leaves, loff, width, (uint8_t *)sibs, soff, height,
                                     position, node, buf);
}

bool pm_all_open(const uint8_t *root, const uint64_t *positions, const uint64_t *indices, size_t ioff,
                 const uint64_t *leaves, size_t loff, size_t width, const uint8_t *sibs, size_t soff, size_t height,
                 size_t count) {
  uint8_t node[32], buf[512];
  return LeanVm_Merkle_all_open_impl((uint8_t *)root, (uint64_t *)positions, (uint64_t *)indices, ioff,
                                     (uint64_t *)leaves, loff, width, (uint8_t *)sibs, soff, height, count, node, buf);
}

static uint64_t load64_le(const uint8_t *b) {
  uint64_t x = 0;
  for (int i = 7; i >= 0; i--) x = (x << 8) | b[i];
  return x;
}

/* From a fresh transcript, the steps in order until one fails. Returns how many succeeded; a query's leaf offset
 * (the phase's leaf words in lv) goes to los, the next sample and the scalars read after the last step. At most 8
 * commits. */
uint32_t pm_run(const uint8_t *iv, const uint8_t *pub, const m_e *stream, uint32_t slen, const m_flat *f,
                const m_step *steps, uint32_t nsteps, const uint64_t *positions, uint32_t *los, m_e *after,
                uint64_t *consumed) {
  uint64_t st[25], meta[4], ivw[4], pubw[4];
  for (int i = 0; i < 4; i++) { ivw[i] = load64_le(iv + 8 * i); pubw[i] = load64_le(pub + 8 * i); }
  LeanVm_Transcript_init(st, meta, ivw, pubw);
  uint8_t rb[8 * 32], dbuf[32], node[32], buf[512];
  uint64_t rh[8], rw[8], words[4];
  LeanVm_Field_e pair[2];
  size_t off = 0, nr = 0, cur = 0;
  uint32_t done = 0, nq = 0;
  for (; done < nsteps; done++) {
    const m_step *s = &steps[done];
    if (s->kind == 0) {
      if (nr == 8) break;
      if (!LeanVm_Openings_commit(st, meta, (LeanVm_Field_e *)stream, slen, &off, rb, rh, rw, &nr, pair, words, dbuf,
                                  s->height, s->width))
        break;
    } else {
      size_t c = cur;
      if (!LeanVm_Openings_query(rb, rh, rw, nr, (uint32_t *)f->pm, (uint64_t *)f->idx, (uint64_t *)f->lv,
                                 (uint8_t *)f->sb, f->nph, &cur, s->root, (uint64_t *)(positions + s->pos_off),
                                 s->npos, node, buf))
        break;
      los[nq++] = f->pm[6 * c + 4];
    }
  }
  LeanVm_Field_e a = LeanVm_Transcript_sample(st, meta);
  after->c0 = a.c0;
  after->c1 = a.c1;
  *consumed = off;
  return done;
}
