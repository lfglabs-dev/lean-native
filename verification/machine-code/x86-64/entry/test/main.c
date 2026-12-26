/* An ordinary program around the entry: it filters arrays through caller.c and compares with a plain loop, with the feature word of
   this machine, with the one of a machine without AVX-512, and with none. Exit code 0: right. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "feature.h"
typedef unsigned long u64;
u64 kept(const void *p, u64 size, void *out, u64 features);
static u64 seed = 88172645463325252ul;
static u64 next(void) { seed ^= seed << 13; seed ^= seed >> 7; return seed ^= seed << 17; }

/* An array object: 8 bytes that nobody reads, the size, the room, the slots 2 * v + 1. */
static int right(u64 n, u64 word) {
  u64 *in = malloc(8 * n + 24), *out = malloc(8 * n + 32), *want = malloc(8 * n + 32), k = 0;
  in[0] = 0xcccccccccccccccc; in[1] = in[2] = n;
  for (u64 i = 0; i < n; i++) in[3 + i] = 2 * (next() >> 32) + 1;
  memset(out, 0xcc, 8 * n + 32); memset(want, 0xcc, 8 * n + 32);
  int run = (word & 3) == 3;
  if (run) {
    for (u64 i = 0; i < n; i++) if ((in[3 + i] >> 1) % 3 == 0) want[3 + k++] = in[3 + i];
    want[1] = k; want[2] = n;
  }
  /* the bytes between the last slot and the end of the room may be anything; the word behind the room may not change */
  int ok = kept(in, 8 * n, out, word) == run && !memcmp(out, want, run ? 24 + 8 * k : 8 * n + 32) && out[3 + n] == want[3 + n];
  free(in); free(out); free(want);
  return ok;
}
int main(void) {
  static const u64 sizes[] = {0, 1, 15, 16, 17, 1003, 1000003};
  u64 word = feature_word(), words[] = {word, word & 7, 0}, cases = 0, bad = 0;
  for (int w = 0; w < 3; w++) {
    for (int i = 0; i < 7; i++, cases++) bad += !right(sizes[i], words[w]);
    for (int i = 0; i < 200; i++, cases++) bad += !right(next() % 5000, words[w]);
    /* a size that the guard refuses, with pointers to nothing */
    bad += kept((void *)8, 1ul << 62, (void *)8, words[w]) != 0; cases++;
  }
  printf("feature word %#lx: %lu cases, %lu failures\n", word, cases, bad);
  return bad != 0;
}
