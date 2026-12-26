/* Checks and times the loops of Loops.lean, without copies of the body (_1) and as the compiler gives them (_n).
   See loops.sh. loops N ITERS [LOOP]: N numbers; prints the median time of a call. The times are for the loops only: no
   allocation, and the buffers are already mapped. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <time.h>

typedef uint32_t u32;
typedef uint64_t u64;
/* compress has one argument more, the limit */
typedef u64 two(const void *in, u64 bytes, void *out);
typedef u64 three(const void *in, u64 bytes, u64 limit, void *out);
extern two sum_1, sum_n, map_1, map_n, packed_1, packed_n, boxed_1, boxed_n;
extern three compress32_1, compress32_n, compress64_1, compress64_n;

static u64 now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (u64)t.tv_sec * 1000000000u + (u64)t.tv_nsec;
}
static int less(const void *a, const void *b) {
  u64 x = *(const u64 *)a, y = *(const u64 *)b;
  return (x > y) - (x < y);
}

static u64 n, iters, *t;
static unsigned char *in, *out, *want;
static size_t room;

/* what the loop has to write to `want`; the size of it, or the result for the sum */
static u64 expected(char kind, u64 limit) {
  u32 *a = (u32 *)in, *w = (u32 *)want;
  u64 *a8 = (u64 *)in, *w8 = (u64 *)want, kept = 0;
  u32 sum = 0;
  for (u64 i = 0; i < n; i++) switch (kind) {
    case 's': sum += a[i]; break;
    case 'm': w[i] = 3 * a[i] + 5; break;
    case 'p': if (a[i] % 3 == 0) w[4 + kept++] = a[i]; break;
    case 'b': if (a[i] % 3 == 0) w8[2 + kept++] = 2 * (u64)a[i] + 1; break;
    case '4': if (a[i] > limit) w[kept++] = a[i]; break;
    default: if (a8[i] > limit) w8[kept++] = a8[i];
  }
  switch (kind) {
    case 's': return sum;
    case 'm': return 4 * n;
    case 'p': w8[0] = 4 * kept, w8[1] = 4 * n; return 16 + 4 * kept;
    case 'b': w8[0] = kept, w8[1] = n; return 16 + 8 * kept;
    case '4': return 4 * kept;
    default: return 8 * kept;
  }
}

int main(int argc, char **argv) {
  if (argc != 3 && argc != 4) return 2;
  n = strtoull(argv[1], 0, 10), iters = strtoull(argv[2], 0, 10);
  if (!iters) return 2;
  int sve = getauxval(AT_HWCAP) >> 22 & 1, bad = 0;
  room = 8 * n + 24;
  in = aligned_alloc(64, (8 * n + 127) / 64 * 64), want = calloc(room, 1), t = malloc(iters * sizeof *t);
  out = aligned_alloc(64, (room + 127) / 64 * 64);
  if (!in || !out || !want || !t) return 3;
  u64 z = 1;
  for (u64 i = 0; i < n; i++) {
    z += 0x9e3779b97f4a7c15u;
    u64 x = (z ^ z >> 30) * 0xbf58476d1ce4e5b9u;
    ((u64 *)in)[i] = (x ^ x >> 27) * 0x94d049bb133111ebu;
  }
  /* the size of the buffer that a loop may write; compress keeps about one of three, its count is in the last 8 bytes */
  struct { const char *name; void *f; char kind; int wide, sve; u64 limit, buffer; } ks[] = {
    {"sum_1", sum_1, 's', 4, 0, 0, 0}, {"sum_n", sum_n, 's', 4, 0, 0, 0},
    {"map_1", map_1, 'm', 4, 0, 0, 4 * n}, {"map_n", map_n, 'm', 4, 0, 0, 4 * n},
    {"compress32_1", compress32_1, '4', 4, 1, 0xaaaaaaaau, 4 * n + 8},
    {"compress32_n", compress32_n, '4', 4, 1, 0xaaaaaaaau, 4 * n + 8},
    {"compress64_1", compress64_1, '8', 8, 1, 0xaaaaaaaaaaaaaaaau, 8 * n + 8},
    {"compress64_n", compress64_n, '8', 8, 1, 0xaaaaaaaaaaaaaaaau, 8 * n + 8},
    {"packed_1", packed_1, 'p', 4, 1, 0, 16 + 4 * n}, {"packed_n", packed_n, 'p', 4, 1, 0, 16 + 4 * n},
    {"boxed_1", boxed_1, 'b', 4, 1, 0, 16 + 8 * n}, {"boxed_n", boxed_n, 'b', 4, 1, 0, 16 + 8 * n}};
  for (unsigned k = 0; k < sizeof ks / sizeof *ks; k++) {
    if (argc == 4 && strcmp(argv[3], ks[k].name)) continue;
    if (ks[k].sve && !sve) { printf("%-13s not run, no SVE\n", ks[k].name); continue; }
    char kind = ks[k].kind;
    u64 size = expected(kind, ks[k].limit), r = 0, wrong = 0;
    memset(out, 0xcc, room + 64);
    for (u64 i = 0; i < iters; i++) {
      u64 t0 = now();
      if (kind == '4' || kind == '8') r = ((three *)ks[k].f)(in, ks[k].wide * n, ks[k].limit, out);
      else r = ((two *)ks[k].f)(in, ks[k].wide * n, out);
      t[i] = now() - t0;
    }
    if (kind == 's') wrong += (u32)r != size;
    else wrong += memcmp(out, want, size) != 0;
    if (kind == '4' || kind == '8') { u64 c; memcpy(&c, out + ks[k].wide * n, 8); wrong += c != size / ks[k].wide; }
    for (u64 i = ks[k].buffer; i < room + 64 && i < ks[k].buffer + 64; i++) wrong += out[i] != 0xcc;
    qsort(t, iters, sizeof *t, less);
    printf("%-13s %s %llu ns\n", ks[k].name, wrong ? "WRONG" : "right", (unsigned long long)t[iters / 2]);
    bad |= wrong != 0;
  }
  return bad;
}
