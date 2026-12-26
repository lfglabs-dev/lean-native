/* Checks and times the compiled filters of Filters.lean for x % 3 == 0. See filters.sh.
   filters N ITERS: N numbers; prints the median time of a call. `expert` is the loop of programs/compaction/expert.c in
   native-benchmarks#16. The times are for the loops only: no allocation, and the buffers are already mapped. */
#include <arm_sve.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <time.h>

typedef uint32_t u32;
typedef uint64_t u64;
typedef void *kernel(const void *in, u64 bytes, void *out);
extern kernel boxed_sve, boxed_base, packed_sve, packed_base;

static inline int keep(u32 x) { return x * 0xaaaaaaabu <= 0x55555555u; }

__attribute__((noinline, target("+sve"))) static void *expert(const void *a, u64 bytes, void *b) {
  const u32 *in = a;
  u64 n = bytes / 4, w = svcntw(), i = 0;
  u32 *o = (u32 *)b + 4, *start = o, *end = o + n;
  const svbool_t p = svptrue_b32();
#define STEP(k) { svuint32_t v = svld1_u32(p, in + i + (k) * w); \
    svbool_t m = svcmple_n_u32(p, svmul_n_u32_x(p, v, 0xaaaaaaabu), 0x55555555u); \
    svst1_u32(p, o, svcompact_u32(m, v)); o += svcntp_b32(p, m); }
  for (; i + 4 * w <= n && (u64)(end - o) >= 4 * w; i += 4 * w) { STEP(0) STEP(1) STEP(2) STEP(3) }
  for (; i < n; i++) if (keep(in[i])) *o++ = in[i];
  ((u64 *)b)[0] = 4 * (u64)(o - start);
  ((u64 *)b)[1] = 4 * n;
  return b;
}

static u64 now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (u64)t.tv_sec * 1000000000u + (u64)t.tv_nsec;
}
static int less(const void *a, const void *b) { u64 x = *(const u64 *)a, y = *(const u64 *)b; return (x > y) - (x < y); }

int main(int argc, char **argv) {
  if (argc != 3) return 2;
  u64 n = strtoull(argv[1], 0, 10), iters = strtoull(argv[2], 0, 10), z = 1, kept = 0, bad = 0;
  if (!iters) return 2;
  int sve = getauxval(AT_HWCAP) >> 22 & 1;
  /* 64 bytes more than the kernels may use; they have to stay as they are */
  u64 room = 16 + 8 * n;
  u32 *in = aligned_alloc(64, (4 * n + 127) / 64 * 64), *want = malloc(4 * n + 4);
  unsigned char *out = aligned_alloc(64, (room + 127) / 64 * 64);
  u64 *t = malloc(iters * sizeof *t);
  if (!in || !want || !out || !t) return 3;
  for (u64 i = 0; i < n; i++) {
    z += 0x9e3779b97f4a7c15u;
    u64 x = (z ^ z >> 30) * 0xbf58476d1ce4e5b9u;
    in[i] = (u32)((x ^ x >> 27) * 0x94d049bb133111ebu >> 32);
    if (in[i] % 3 == 0) want[kept++] = in[i];
  }
  struct { const char *name; kernel *f; int sve, size; } ks[] = {
    {"expert", expert, 1, 4}, {"packed_sve", packed_sve, 1, 4}, {"boxed_sve", boxed_sve, 1, 8},
    {"packed_base", packed_base, 0, 4}, {"boxed_base", boxed_base, 0, 8}};
  for (unsigned k = 0; k < sizeof ks / sizeof *ks; k++) {
    if (ks[k].sve && !sve) { printf("%-12s not run, no SVE\n", ks[k].name); continue; }
    u64 used = 16 + (u64)ks[k].size * n, unit = ks[k].size == 4 ? 4 : 1;
    memset(out, 0xcc, used + 64 > room + 64 ? room + 64 : used + 64);
    for (u64 i = 0; i < iters; i++) {
      u64 t0 = now();
      void *r = ks[k].f(in, 4 * n, out);
      t[i] = now() - t0;
      if (r != out) bad++;
    }
    u64 head[2], wrong = 0;
    memcpy(head, out, 16);
    if (head[0] != unit * kept || head[1] != unit * n) wrong++;
    for (u64 i = 0; i < kept; i++) {
      if (ks[k].size == 4) { u32 v; memcpy(&v, out + 16 + 4 * i, 4); wrong += v != want[i]; }
      else { u64 v; memcpy(&v, out + 16 + 8 * i, 8); wrong += v != 2 * (u64)want[i] + 1; }
    }
    for (u64 i = 0; i < 64; i++) wrong += out[used + i] != 0xcc;
    qsort(t, iters, sizeof *t, less);
    printf("%-12s %s %llu ns\n", ks[k].name, wrong ? "WRONG" : "right", (unsigned long long)t[iters / 2]);
    bad += wrong;
  }
  return bad != 0;
}
