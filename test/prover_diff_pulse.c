/* The Pulse verifier on files with the stage that rejected, for test/prover_diff.py. Built against a copy of
 * dist-final/LeanVm.c that sets `pd_stage` before each check of `LeanVm_Verifier_verify`'s chain (made by
 * test/prover_diff.py's `stage-source`, not checked in); the copy is otherwise unchanged, and the driver checks
 * that its verdict equals test/lean_diff_pulse.c's on the unmodified file. Reads lines
 * `<bytecode> TAB <public input> TAB <proof wire>` on stdin and prints `accept`, `reject <stage>`, or
 * `input <why>` as lean_diff_pulse does. A stage's reject means its check failed: each stage runs only after
 * every earlier one passed. */

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int pd_stage;

#include "verify_pulse.c"

static const char *const STAGES[] = {
  "none", "wire", "sizes", "commit", "ood", "bus", "tables", "keccak", "ring", "whir", "whir-final", "finished",
};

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
      pd_stage = 0;
      bool ok = p_verify(words, len, pub, wire, nw);
      if (ok) printf("accept\n");
      else printf("reject %s\n", STAGES[pd_stage]);
      free(words);
    }
    fflush(stdout);
    free(bc); free(pb); free(wire);
  }
  return 0;
}
