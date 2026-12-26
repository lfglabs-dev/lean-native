/* What CPUID costs next to a call of the entry. Test code only; medians of 101 rounds. */
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "feature.h"
typedef unsigned long u64;
typedef unsigned u32;
u64 kept(const void *p, u64 size, void *out, u64 features);
enum { ROUNDS = 101 };
static u32 in[100000];
static u64 out[50010];
static u64 word, sink;
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static int cmp(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }

/* 0: CPUID leaf 7 | 1: the feature word | 2: XGETBV | 3: the entry with the word `w` on n elements | 4: the same, word made anew */
__attribute__((target("xsave"))) static void work(int what, u64 n, u64 w) {
  unsigned a, b, c, d;
  if (what == 0) { __cpuid_count(7, 0, a, b, c, d); sink += b; }
  if (what == 1) sink += feature_word();
  if (what == 2) sink += _xgetbv(0);
  if (what == 3) sink += kept(in, 4 * n, out, w);
  if (what == 4) sink += kept(in, 4 * n, out, feature_word());
}
static void measure(const char *name, int what, u64 n, u64 w) {
  double t[ROUNDS], s = now();
  u64 reps = 0;
  while (now() - s < 100000) work(what, n, w), reps++;
  for (int r = 0; r < ROUNDS; r++) {
    s = now();
    for (u64 i = 0; i < reps; i++) work(what, n, w);
    t[r] = (now() - s) / reps;
  }
  qsort(t, ROUNDS, sizeof *t, cmp);
  printf("  %-44s %10.1f ns (least %.1f)\n", name, t[ROUNDS / 2], t[0]);
}
int main(void) {
  static const u64 sizes[] = {0, 16, 100, 1003, 100000};
  u64 seed = 88172645463325252ul;
  for (int i = 0; i < 100000; i++) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; in[i] = seed; }
  word = feature_word();
  measure("CPUID leaf 7", 0, 0, 0);
  measure("XGETBV", 2, 0, 0);
  measure("the feature word (4 CPUID, 1 XGETBV)", 1, 0, 0);
  measure("filter, refused by the word", 3, 0, 0);
  for (int i = 0; i < 5; i++) {
    printf("filter, %lu elements\n", sizes[i]);
    measure("with AVX-512", 3, sizes[i], word);
    measure("with AVX-512, the word made for each call", 4, sizes[i], 0);
    measure("without AVX-512", 3, sizes[i], word & 7);
  }
  return sink == 0;
}
