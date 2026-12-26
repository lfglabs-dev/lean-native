/* Compiled "user code" that calls the two kernels through their symbols. */
#include "user.h"
#ifdef __x86_64__
#define SIZE(n) (n)      /* the x86-64 sum takes the number of words */
/* The proved x86-64 kernel is one step: of 16 words those below the bound, then zeros; it returns their number. The loop
   around it is test code. A word is above the limit iff its complement is below the complement of the limit. */
u64 compact_step(const unsigned *p, unsigned bound, unsigned *out);
u64 kept(const void *p, u64 size, unsigned limit, void *out, u64 room) {
  const unsigned *in = p;
  unsigned *o = out;
  u64 n = size / 4, k = 0;
  for (u64 i = 0; i < n; i += 16) {
    unsigned a[16], b[16];
    for (int j = 0; j < 16; j++) a[j] = i + j < n ? ~in[i + j] : ~0u;
    u64 c = compact_step(a, ~limit, b);
    for (u64 j = 0; j < c; j++) o[k++] = ~b[j];
  }
  for (u64 i = k; i < n; i++) o[i] = 0;
  __builtin_memcpy(o + n, &k, 8);
  return k;
}
#else
#define SIZE(n) (8 * (n))
void *compact_u32(const void *p, u64 size, unsigned limit, void *out, u64 room);
u64 kept(const void *p, u64 size, unsigned limit, void *out, u64 room) {
  compact_u32(p, size, limit, out, room);
  u64 k;
  __builtin_memcpy(&k, (char *)out + room - 8, 8); /* this place need not be aligned */
  return k;
}
#endif
u64 sum_u64(const void *p, u64 size);

u64 total(const void *p, u64 n) { return sum_u64(p, SIZE(n)) + 1; }
