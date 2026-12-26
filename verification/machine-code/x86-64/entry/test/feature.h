/* The feature word, made once at the start of a program: the rule `wordOf` of Entry/Feature.lean. CPUID is slow (see time.c), and it
   writes RBX, which the compiler saves here; the entry only reads the word. */
#include <cpuid.h>
#include <immintrin.h>

__attribute__((target("xsave"))) static unsigned long feature_word(void) {
  unsigned a, b, c, d, b7 = 0, c7, d7;
  if (!__get_cpuid(1, &a, &b, &c, &d)) return 0;
  /* sse2, cmov, popcnt */
  unsigned long w = (d >> 26 & 1) | (d >> 15 & 1) << 1 | (c >> 23 & 1) << 2;
  /* OSXSAVE; then SSE, AVX, opmask, ZMM_Hi256, Hi16_ZMM in XCR0 */
  if (!(c >> 27 & 1) || (_xgetbv(0) & 0xe6) != 0xe6) return w;
  if (!__get_cpuid_count(7, 0, &a, &b7, &c7, &d7)) return w;
  /* avx512f, avx512dq, avx512vl */
  return w | (b7 >> 16 & 1) << 3 | (b7 >> 17 & 1) << 4 | (b7 >> 31 & 1) << 5;
}
