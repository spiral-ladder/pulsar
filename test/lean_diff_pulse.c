/* The extracted Pulse verifier (dist-final/LeanVm.c, through test/verify_pulse.c's `p_verify`) on files, for
 * test/lean_diff.py. Reads lines `<bytecode> TAB <public input> TAB <proof wire>` on stdin and prints one verdict a
 * line: `accept`, `reject`, or `input <why>` when the files cannot be passed to `p_verify` (a bytecode whose length
 * is not a multiple of 8, a public input that is not 32 bytes, a wire past `vb.cap`'s bound). The Lean exe's
 * `decodeWords` and `decodeDigest` refuse the first two, so the driver expects a Lean rejection there. */

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

bool p_verify(const uint64_t *words, size_t len, const uint64_t public_input[4], const uint8_t *wire, size_t wlen);

#define CAP ((size_t)1 << 20)

static uint8_t *slurp(const char *path, size_t *n) {
  FILE *f = fopen(path, "rb");
  if (!f) return NULL;
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  fseek(f, 0, SEEK_SET);
  uint8_t *b = malloc(sz > 0 ? (size_t)sz : 1);
  if (sz > 0 && fread(b, 1, (size_t)sz, f) != (size_t)sz) { free(b); fclose(f); return NULL; }
  fclose(f);
  *n = (size_t)sz;
  return b;
}

static uint64_t le64(const uint8_t *p) {
  uint64_t v = 0;
  for (int i = 7; i >= 0; i--) v = (v << 8) | p[i];
  return v;
}

int main(void) {
  char line[8192];
  while (fgets(line, sizeof line, stdin)) {
    line[strcspn(line, "\n")] = 0;
    char *bc_path = strtok(line, "\t"), *pub_path = strtok(NULL, "\t"), *wire_path = strtok(NULL, "\t");
    if (!bc_path || !pub_path || !wire_path) { printf("input malformed line\n"); fflush(stdout); continue; }
    size_t nb = 0, np = 0, nw = 0;
    uint8_t *bc = slurp(bc_path, &nb), *pb = slurp(pub_path, &np), *wire = slurp(wire_path, &nw);
    if (!bc || !pb || !wire) printf("input unreadable file\n");
    else if (nb % 8 != 0) printf("input bytecode length %zu\n", nb);
    else if (np != 32) printf("input public input length %zu\n", np);
    else if (nw / 16 > CAP) printf("input wire length %zu\n", nw);
    else {
      size_t len = nb / 8;
      uint64_t *words = malloc((len ? len : 1) * 8);
      for (size_t i = 0; i < len; i++) words[i] = le64(bc + 8 * i);
      uint64_t pub[4];
      for (int i = 0; i < 4; i++) pub[i] = le64(pb + 8 * i);
      printf("%s\n", p_verify(words, len, pub, wire, nw) ? "accept" : "reject");
      free(words);
    }
    fflush(stdout);
    free(bc); free(pb); free(wire);
  }
  return 0;
}
