/* The whole Low* verifier (dist/lowstar/LeanVm.c, its prefix renamed to Lowstar_) behind one call, as
 * `e2e.zig` on the `low` branch drives it: the IV from the bytecode, the wire decoded, then `Lowstar_Verifier_verify`.
 * Returns 0 on acceptance, 255 when decoding refuses, else the verifier's status. */

#include <stddef.h>
#include <stdlib.h>

#include "lowstar/LeanVm.c"

#define L_CAP (1u << 20)

static Lowstar_Field_e *l_stream, *l_ea;
static uint32_t l_meta[48], *l_ia;
static uint64_t *l_words, *l_su, *l_ua;
static uint8_t *l_sib, *l_sb, *l_ba;

void l_verify_init(void) {
  l_stream = calloc(L_CAP, sizeof(Lowstar_Field_e));
  l_words = calloc(133120, sizeof(uint64_t));
  l_sib = calloc(2097152, 1);
  l_su = calloc(17408, sizeof(uint64_t));
  l_sb = calloc(287296, 1);
  l_ea = calloc(64768, sizeof(Lowstar_Field_e));
  l_ua = calloc(2992, sizeof(uint64_t));
  l_ia = calloc(712, sizeof(uint32_t));
  l_ba = calloc(288, 1);
}

uint8_t l_verify(const uint64_t *words, uint32_t len, const uint8_t *public_input, const uint8_t *wire, uint32_t wlen) {
  uint64_t state[25];
  uint8_t block[136], iv[32], pub[32];
  for (int i = 0; i < 32; i++) pub[i] = public_input[i];
  Lowstar_Bytecode_fiat_shamir_iv(len, (uint64_t *)words, state, block, iv);
  Lowstar_Wire_decoded d = Lowstar_Wire_decode(wlen, (uint8_t *)wire, L_CAP, l_stream, l_meta, l_words, l_sib, l_su, l_sb);
  if (!d.dok) return 255;
  Lowstar_Transcript_proof p = {
    .stream_len = d.dstream, .stream = l_stream, .n_phases = d.dphases, .phase_meta = l_meta,
    .n_paths = 2048, .indices = l_words, .n_leaf_words = 131072, .leaves = l_words + 2048,
    .n_sibling_bytes = 2097152, .siblings = l_sib };
  Lowstar_Verifier_ctx c = { .ea = l_ea, .ua = l_ua, .ia = l_ia, .ba = l_ba };
  Lowstar_Verifier_program prog = { .len = len, .words = (uint64_t *)words };
  return (uint8_t)Lowstar_Verifier_verify(p, c, prog, iv, pub, true);
}
