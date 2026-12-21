/* The Low* wire decoder (dist/lowstar, prefix Lowstar_) as lw_decode. */

#include <stddef.h>

#include "../dist/lowstar/LeanVm.c"

static uint64_t su[17408];
static uint8_t sb[287296];

bool lw_decode(uint32_t len, const uint8_t *bytes, uint32_t cap, Lowstar_Field_e *stream, uint32_t *meta,
               uint64_t *words, uint8_t *sib, uint32_t *slen, uint32_t *nph) {
  Lowstar_Wire_decoded d = Lowstar_Wire_decode(len, (uint8_t *)bytes, cap, stream, meta, words, sib, su, sb);
  *slen = d.dstream;
  *nph = d.dphases;
  return d.dok;
}
