/* The Pulse wire decoder (dist-wire) as pw_decode, in one translation unit with it. `words` is the Low* layout:
 * the queries in words[0, 2048), the leaves from words[2048]. */

#include <stddef.h>

#include "../dist-wire/LeanVm.c"

static uint64_t pos[256], leaves[16384], lvl[256], ck[256], nk[256], pk[256];
static uint8_t nh[8192], ph[8192], sh[8192], paths[262144], pair[64], node[32], buf[512];

bool pw_decode(size_t len, const uint8_t *bytes, size_t cap, LeanVm_Field_e *stream, uint32_t *pm, uint64_t *words,
               uint8_t *sib, size_t *slen, size_t *nph) {
  return LeanVm_Wire_decode(len, (uint8_t *)bytes, cap, stream, pm, words, words + 2048, sib, slen, nph, pos, leaves,
                            lvl, ck, nk, pk, nh, ph, sh, paths, pair, node, buf);
}
