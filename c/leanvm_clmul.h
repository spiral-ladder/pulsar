/* The carry-less multiply instruction behind the two axioms of LeanVm.Clmul (clmul_hw_lo, clmul_hw_hi).
 *
 * Trusted, not verified: each function realizes an `assume val` whose refinement says it returns the low or the high
 * 64 coefficients of the polynomial product. test/test.zig checks both against the verified portable loop on random
 * operands.
 *
 * LEANVM_CLMUL_HW is defined exactly when the C compiler targets the instruction, and LeanVm.Clmul.hw prints as
 * `#if defined(LEANVM_CLMUL_HW)`, so the functions are only called where they exist. This header is included by the
 * generated LeanVm.h before any generated code.
 *
 * Modeled on hacl-pulse's PCLMULQDQ wrappers:
 * https://github.com/FStarLang/hacl-pulse/blob/635c0d27561e05ef0c242db692faef1c09a4c9ab/c/Hacl_Vec128.h
 * which are compiled per function with target attributes and chosen at run time. Here the choice is made at compile
 * time instead, so the product inlines into every caller.
 */

#ifndef LEANVM_CLMUL_H
#define LEANVM_CLMUL_H

#include <stdint.h>

#if defined(__aarch64__) && defined(__ARM_FEATURE_AES)

#include <arm_neon.h>
#define LEANVM_CLMUL_HW 1

/* PMULL: the 128-bit product of two 64-bit polynomials. */
static inline uint64_t LeanVm_clmul_hw_lo(uint64_t a, uint64_t b) {
  return (uint64_t)vmull_p64(a, b);
}

static inline uint64_t LeanVm_clmul_hw_hi(uint64_t a, uint64_t b) {
  return (uint64_t)(vmull_p64(a, b) >> 64);
}

#elif defined(__x86_64__) && defined(__PCLMUL__)

#include <wmmintrin.h>
#define LEANVM_CLMUL_HW 1

/* PCLMULQDQ with selector 0: the low lanes of both operands. */
static inline __m128i leanvm_clmul_x86(uint64_t a, uint64_t b) {
  return _mm_clmulepi64_si128(_mm_cvtsi64_si128((long long)a), _mm_cvtsi64_si128((long long)b), 0x00);
}

static inline uint64_t LeanVm_clmul_hw_lo(uint64_t a, uint64_t b) {
  return (uint64_t)_mm_cvtsi128_si64(leanvm_clmul_x86(a, b));
}

static inline uint64_t LeanVm_clmul_hw_hi(uint64_t a, uint64_t b) {
  __m128i p = leanvm_clmul_x86(a, b);
  return (uint64_t)_mm_cvtsi128_si64(_mm_unpackhi_epi64(p, p));
}

#endif

#endif
