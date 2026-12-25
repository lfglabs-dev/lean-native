/* Compiled "user code" that calls the two kernels through their symbols. */
#include "user.h"
#ifdef __x86_64__
#define SIZE(n) (n)      /* the x86-64 sum takes the number of words */
#else
#define SIZE(n) (8 * (n))
#endif
u64 sum_u64(const void *p, u64 size);
void *compact_u32(const void *p, u64 size, unsigned limit, void *out, u64 room);

u64 total(const void *p, u64 n) { return sum_u64(p, SIZE(n)) + 1; }
u64 kept(const void *p, u64 size, unsigned limit, void *out, u64 room) {
  compact_u32(p, size, limit, out, room);
  return *(u64 *)((char *)out + room - 8);
}
