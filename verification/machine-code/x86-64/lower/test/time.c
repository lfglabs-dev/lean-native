/* Time of `divisor_sum`, `sum_u64` and `mapK` of Text.lean: the compiled bytes against clang's code for the LLVM text of the same
   programs. Test code only. time DIR; the clang versions are linked in. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
typedef unsigned long u64;
typedef u64 (*fn)(u64, u64, u64, u64, u64);
u64 divisor_base(u64), divisor_scalar(u64), divisor_native(u64);
u64 sum_base(const void *, u64), sum_scalar(const void *, u64), sum_native(const void *, u64);
u64 map_base(u64, u64, u64, u64, u64), map_scalar(u64, u64, u64, u64, u64), map_native(u64, u64, u64, u64, u64);
enum { ROUNDS = 41, KINDS = 5 };
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static int cmp(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }

static fn code(const char *dir, const char *name) {
  char path[4096];
  snprintf(path, sizeof path, "%s/%s", dir, name);
  FILE *f = fopen(path, "rb");
  void *text = mmap(0, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (!f || text == MAP_FAILED || !fread(text, 1, 4096, f)) { puts(path); exit(2); }
  fclose(f);
  mprotect(text, 4096, PROT_READ | PROT_EXEC);
  return (fn)text;
}

/* Each kind in turn, in another order in each round; at least 20 microseconds for one measurement. */
static void race(const char *title, fn *fs, u64 a, u64 b, u64 y, u64 out) {
  static double t[KINDS][ROUNDS];
  static const char *names[KINDS] = {"compile", "compileFast", "clang -O3", "clang -O3, no vectorizer", "clang -O3 -march=native"};
  u64 want = fs[2](a, b, y, out, b);
  double s = now();
  u64 reps = 1;
  while (fs[1](a, b, y, out, b), now() - s < 20000) reps++;
  for (int r = 0; r < ROUNDS; r++)
    for (int j = 0; j < KINDS; j++) {
      int k = (j + r) % KINDS;
      double s = now();
      for (u64 q = 0; q < reps; q++) if (fs[k](a, b, y, out, b) != want) { puts("different results"); exit(1); }
      t[k][r] = (now() - s) / reps;
    }
  printf("%s\n", title);
  for (int k = 0; k < KINDS; k++) {
    qsort(t[k], ROUNDS, sizeof(double), cmp);
    printf("  %-26s median %12.1f ns, least %12.1f, most %12.1f\n", names[k], t[k][ROUNDS / 2], t[k][0], t[k][ROUNDS - 1]);
  }
}

int main(int argc, char **argv) {
  if (argc != 2) return 2;
  char title[100];
  fn d[KINDS] = {code(argv[1], "divisor.bin"), code(argv[1], "divisor_fast.bin"), (fn)divisor_base, (fn)divisor_scalar, (fn)divisor_native};
  fn s[KINDS] = {code(argv[1], "sum.bin"), code(argv[1], "sum_fast.bin"), (fn)sum_base, (fn)sum_scalar, (fn)sum_native};
  /* small, a prime, a prime, a number with many divisors */
  const u64 ns[] = {360, 1000003, 1000000000039, 97772875200000};
  for (int i = 0; i < 4; i++) {
    snprintf(title, sizeof title, "divisor_sum(%lu)", ns[i]);
    race(title, d, ns[i], 0, 0, 0);
  }
  static u64 words[1 << 16] __attribute__((aligned(64)));
  for (u64 i = 0; i < 1 << 16; i++) words[i] = i * 0x9E3779B97F4A7C15;
  const u64 sizes[] = {8, 64, 128, 144, 256, 512, 1024, 4096, 1 << 15, 1 << 19};
  for (int i = 0; i < 10; i++) {
    snprintf(title, sizeof title, "sum_u64, %lu bytes", sizes[i]);
    race(title, s, (u64)words, sizes[i], 0, 0);
  }
  static u64 out[1 << 16] __attribute__((aligned(64)));
  fn maps[2][KINDS] = {{code(argv[1], "map.bin"), code(argv[1], "map_fast.bin"), map_base, map_scalar, map_native},
                       {code(argv[1], "map_clear.bin"), code(argv[1], "map_fast_clear.bin"), map_base, map_scalar, map_native}};
  for (int c = 0; c < 2; c++) for (int i = 0; i < 10; i++) {
    fn *m = maps[c];
    for (int k = 0; k < KINDS; k++) {
      memset(out, 1, sizeof out);
      m[k]((u64)words, sizes[i], 5, (u64)out, sizes[i]);
      for (u64 j = 0; j < sizes[i] / 8; j++) if (out[j] != 3 * words[j] + 5) { puts("wrong words"); exit(1); }
    }
    snprintf(title, sizeof title, "map_u64%s, %lu bytes", c ? " (compile and compileFast clear the buffer first)" : "", sizes[i]);
    race(title, m, (u64)words, sizes[i], 5, (u64)out);
  }
}
