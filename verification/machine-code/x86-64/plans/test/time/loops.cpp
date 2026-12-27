// Test only, never part of a build: the machine code of a plan and C on the same slots. `time.py` writes shape.h, which defines
//   ARRAY (1: the result is an array), T (the result), START, F(x) (is x kept), G(x) (the word for x), OP(a, y), and RAW for a body that is x.
// The functions F and G are written for a word and for a vector of 8 words of 32 bits, so that C is used well in both ways:
//   plain: the loop as one writes it, for the compiler to make vectors of; hand: 8 slots at a time, four vectors in a round.
// loops N ROUNDS CALLS: per round the nanoseconds for one call of ours, plain, hand; then the sum of the results, as Time.lean gives it.
// loops N steps: the instructions of one call of ours, plain, hand, counted one by one with ptrace.
#include <immintrin.h>
#include <malloc.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ptrace.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
typedef uint64_t u64;
typedef uint32_t u32;
typedef uint8_t u8;
typedef u32 u32x8 __attribute__((vector_size(32)));
typedef u64 u64x8 __attribute__((vector_size(64)));
static inline u32 sel(bool c, u32 a, u32 b) { return c ? a : b; }
template <class C> static inline u32x8 sel(C c, u32x8 a, u32x8 b) { return (u32x8)c ? a : b; }
static inline u32x8 sel(__attribute__((vector_size(32))) int c, u32 a, u32x8 b) { return sel(c, a + (u32x8){}, b); }
static inline u32x8 sel(__attribute__((vector_size(32))) int c, u32x8 a, u32 b) { return sel(c, a, b + (u32x8){}); }
static inline u32x8 sel(__attribute__((vector_size(32))) int c, u32 a, u32 b) { return sel(c, a + (u32x8){}, b + (u32x8){}); }
template <class V> static inline V least(V a, V b) { return a < b ? a : b; }
template <class V> static inline V most(V a, V b) { return a > b ? a : b; }
#include "shape.h"
extern "C" u64 cpu_feature_word(void);
extern "C" u64 ours(const u64 *in, u64 bytes, ...);

#if ARRAY
// The answers have the layout of a Lean array: the number, the room, the slots.
__attribute__((noinline)) static u64 plain(const u64 *__restrict p, u64 n, u64 *__restrict out) {
  u64 *o = out + 2;
  for (u64 i = 0; i < n; i++) { u32 x = (u32)(p[i] >> 1); *o = 2 * (u64)(u32)G(x) + 1; o += (bool)F(x); }
  return out[0] = (u64)(o - out - 2), out[1] = n, out[0];
}
#define STEP(k) { u64x8 s = (u64x8)_mm512_loadu_si512(p + i + 8 * k); u32x8 x = __builtin_convertvector(s >> 1, u32x8); \
    u64x8 y = (__builtin_convertvector(G(x) + (u32x8){}, u64x8) << 1) + 1; \
    if (KEEPS_ALL) { _mm512_storeu_si512(o, (__m512i)y); o += 8; } \
    else { __mmask8 m = _mm256_movepi32_mask((__m256i)(F(x))); _mm512_storeu_si512(o, _mm512_maskz_compress_epi64(m, (__m512i)y)); o += _mm_popcnt_u32(m); } }
__attribute__((noinline)) static u64 hand(const u64 *__restrict p, u64 n, u64 *__restrict out) {
  u64 *o = out + 2, i = 0;
  for (; i + 32 <= n; i += 32) { STEP(0) STEP(1) STEP(2) STEP(3) }
  for (; i < n; i++) { u32 x = (u32)(p[i] >> 1); *o = 2 * (u64)(u32)G(x) + 1; o += (bool)F(x); }
  return out[0] = (u64)(o - out - 2), out[1] = n, out[0];
}
#else
__attribute__((noinline)) static T plain(const u64 *__restrict p, u64 n) {
  T a = START;
  for (u64 i = 0; i < n; i++) { u32 x = (u32)(p[i] >> 1); a = OP(a, (T)G(x)); }
  return a;
}
typedef T Tx8 __attribute__((vector_size(8 * sizeof(T))));
__attribute__((noinline)) static T hand(const u64 *__restrict p, u64 n) {
  u64 i = 0;
#if RAW
  // On the slots themselves: 2 v + 1 has the order and the bits of v, and a sum of slots is twice the sum and one for each.
  u64x8 a[8]; for (auto &v : a) v = (u64x8){} + UNIT;
#define EIGHT(e) for (int k = 0; k < 8; k++) { e; }
  for (; i + 64 <= n; i += 64) EIGHT(a[k] = OP(a[k], (u64x8)_mm512_loadu_si512(p + i + 8 * k)))
  u64 r = UNIT; EIGHT(for (int j = 0; j < 8; j++) r = OP(r, a[k][j]))
  T b = OP((T)((SUM ? r - i : r) >> 1), (T)START);
#else
  Tx8 a[4]; for (auto &v : a) v = (Tx8){} + (T)UNIT;
  for (; i + 32 <= n; i += 32)
    for (int k = 0; k < 4; k++) {
      u32x8 x = __builtin_convertvector((u64x8)_mm512_loadu_si512(p + i + 8 * k) >> 1, u32x8);
      a[k] = OP(a[k], __builtin_convertvector(G(x) + (u32x8){}, Tx8));
    }
  T b = START; for (auto &v : a) for (int j = 0; j < 8; j++) b = OP(b, (T)v[j]);
#endif
  for (; i < n; i++) { u32 x = (u32)(p[i] >> 1); b = OP(b, (T)G(x)); }
  return b;
}
#endif

static u32 mix(u64 x) {
  u64 z = (x + 0x9e3779b97f4a7c15) * 0xbf58476d1ce4e5b9;
  return (u32)((z ^ (z >> 30)) * 0x94d049bb133111eb >> 32);
}
static u64 now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (u64)t.tv_sec * 1000000000 + (u64)t.tv_nsec; }
static u64 word;
// One call, with a new array for the result, as in Lean. `object` begins 24 bytes before the slots.
static u64 call(int which, const u64 *object, u64 n) {
#if ARRAY
  u64 *out = (u64 *)malloc(8 * n + 24);
  u64 r = which == 0 ? (ours(object, 8 * n, out, 8 * n + 16, word), out[1]) : which == 1 ? plain(object + 3, n, out + 1) : hand(object + 3, n, out + 1);
  free(out);
  return r;
#else
  return which == 0 ? (T)ours(object, 8 * n, word) : which == 1 ? plain(object + 3, n) : hand(object + 3, n);
#endif
}
static long steps(int which, const u64 *object, u64 n) {
  pid_t c = fork();
  if (c == 0) { ptrace(PTRACE_TRACEME, 0, 0, 0); raise(SIGSTOP); volatile u64 r = call(which, object, n); (void)r; raise(SIGSTOP); _exit(0); }
  int s; long k = 0;
  waitpid(c, &s, 0);
  for (;;) {
    if (ptrace(PTRACE_SINGLESTEP, c, 0, 0)) { perror("ptrace"); exit(2); }
    waitpid(c, &s, 0);
    if (!WIFSTOPPED(s) || WSTOPSIG(s) != SIGTRAP) break;
    k++;
  }
  kill(c, SIGKILL); waitpid(c, &s, 0);
  return k;
}
int main(int argc, char **argv) {
  if (argc < 3) return 2;
  mallopt(M_MMAP_THRESHOLD, 1 << 30); mallopt(M_TRIM_THRESHOLD, 1 << 30);
  u64 n = strtoull(argv[1], 0, 10); word = cpu_feature_word();
  u64 *object = (u64 *)malloc(8 * n + 24); object[0] = 1; object[1] = object[2] = n;
  for (u64 i = 0; i < n; i++) object[3 + i] = 2 * (u64)mix(i) + 1;
  if (!strcmp(argv[2], "steps")) { printf("%ld %ld %ld\n", steps(0, object, n), steps(1, object, n), steps(2, object, n)); return 0; }
#if ARRAY
  u64 *o[3];
  for (int w = 0; w < 3; w++) {
    o[w] = (u64 *)calloc(n + 3, 8);
    if (w == 0) ours(object, 8 * n, o[w], 8 * n + 16, word); else if (w == 1) plain(object + 3, n, o[w] + 1); else hand(object + 3, n, o[w] + 1);
    if (memcmp(o[0] + 1, o[w] + 1, 16 + 8 * o[0][1])) { puts("different arrays"); return 1; }
  }
#endif
  u64 total = 0, rounds = strtoull(argv[2], 0, 10), calls = strtoull(argv[3], 0, 10);
  for (u64 r = 0; r < rounds; r++) {
    double t[3];
    for (u64 k = 0; k < 3; k++) {
      int w = (int)((r + k) % 3); u64 sum = 0, a = now();
      for (u64 c = 0; c < calls; c++) { sum += call(w, object, n); __asm__ volatile("" ::: "memory"); }
      t[w] = (double)(now() - a) / (double)calls;
      if (w == 0) total += sum;
      if (sum != calls * call(1, object, n)) { puts("different results"); return 1; }
    }
    printf("%.1f %.1f %.1f\n", t[0], t[1], t[2]);
  }
  printf("total %llu\n", (unsigned long long)total);
}
