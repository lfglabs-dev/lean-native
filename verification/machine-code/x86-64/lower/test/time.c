/* Time of `divisor_sum`: the compiled bytes against clang's code for the LLVM text of the same program.
   Test code only. time DIR/divisor.bin; the clang versions are linked in. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
typedef unsigned long u64;
typedef u64 (*fn)(u64);
u64 base(u64), native(u64), base_scalar(u64);
enum { ROUNDS = 21, KINDS = 4 };
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e3 + t.tv_nsec / 1e6; }
static int cmp(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }

int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "rb");
  if (argc != 2 || !f) return 2;
  u64 *text = mmap(0, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (!fread(text, 1, 4096, f)) return 2;
  mprotect(text, 4096, PROT_READ | PROT_EXEC);
  fn fs[KINDS] = {(fn)text, base, base_scalar, native};
  const char *names[KINDS] = {"compile", "clang -O3", "clang -O3, no vectorizer", "clang -O3 -march=native"};
  const u64 ns[] = {1000003, 1000000000039, 97772875200000};  /* a prime, a prime, a number with many divisors */
  for (int i = 0; i < 3; i++) {
    static double t[KINDS][ROUNDS];
    int reps = ns[i] < 10000000 ? 2000 : ns[i] < 10000000000000 ? 10 : 1;
    u64 want = base(ns[i]);
    for (int r = 0; r < ROUNDS; r++)
      for (int j = 0; j < KINDS; j++) {
        int k = (j + r) % KINDS;
        double s = now();
        for (int q = 0; q < reps; q++) if (fs[k](ns[i]) != want) { puts("different results"); return 1; }
        t[k][r] = (now() - s) / reps;
      }
    printf("n = %lu, sum %lu\n", ns[i], want);
    for (int k = 0; k < KINDS; k++) {
      qsort(t[k], ROUNDS, sizeof(double), cmp);
      printf("  %-26s median %10.4f ms, least %10.4f, most %10.4f\n", names[k], t[k][ROUNDS / 2], t[k][0], t[k][ROUNDS - 1]);
    }
  }
}
