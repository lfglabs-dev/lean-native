/* The callers: each kernel once with `call` and once with a tail `jmp`. */
typedef unsigned long u64;
u64 sum_u64(const void *p, u64 size);
unsigned *scale_u32(const void *p, u64 size, unsigned char c, void *out, u64 room);

u64 sum_call(const void *p, u64 size) { return sum_u64(p, size) + 1; }
u64 sum_jmp(const void *p, u64 size) { return sum_u64(p, size); }
u64 scale_call(const void *p, u64 size, unsigned char c, void *out, u64 room) {
  return scale_u32(p, size, c, out, room) == out;
}
unsigned *scale_jmp(const void *p, u64 size, unsigned char c, void *out, u64 room) { return scale_u32(p, size, c, out, room); }
