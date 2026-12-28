/* The calls of test/linked.py: one of each code, with the arguments that `ArrayCall`, `ObjectCall` and `WordCall` ask for. */
typedef unsigned long u64;
struct answer { u64 result, status; };
#define CODE __attribute__((visibility("hidden"))) struct answer
CODE filter_mod3(const void *p, u64 size, void *out, u64 room, u64 hwcap);
CODE emit_u32_ATErv3_0_av1_(const void *array, u64 size, void *second, u64 room, u64 hwcap);
CODE total_u32_u32_0_v(const void *array, u64 size, u64 hwcap);
u64 flat(const void *p, u64 n, void *out, u64 hwcap) { return filter_mod3(p, 4 * n, out, 4 * n + 8, hwcap).status; }
u64 emit(const void *a, u64 n, void *b, u64 hwcap) { return emit_u32_ATErv3_0_av1_(a, 8 * n, b, 8 * n + 16, hwcap).status; }
u64 total(const void *a, u64 n, unsigned *r, u64 hwcap) {
  struct answer t = total_u32_u32_0_v(a, 8 * n, hwcap);
  *r = (unsigned)t.result;
  return t.status;
}
