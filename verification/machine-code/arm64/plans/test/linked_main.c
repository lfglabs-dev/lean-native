/* An ordinary program around the codes of test/linked.py, for a flat array and for arrays as Lean lays them out: 8 bytes of header, the size,
the capacity, and a tagged number in each slot. Exit code 0: every result is right. */
typedef unsigned long u64;
u64 flat(const void *, u64, void *, u64), emit(const void *, u64, void *, u64), total(const void *, u64, unsigned *, u64);
static unsigned in[1003], out[1005];
static u64 a[1006], b[1007];
static int test(u64 n, u64 hwcap) {
  unsigned sum = 0, r;
  u64 k = 0;
  a[0] = b[0] = 0x5a5a5a5a5a5a5a5a; a[1] = a[2] = n; b[3 + n] = 0x77;
  for (u64 i = 0; i < n; i++) { in[i] = (unsigned)(i * 2654435761u) + 7; a[3 + i] = 2 * (u64)in[i] + 1; sum += in[i]; }
  if (flat(in, n, out, hwcap) != 1 || emit(a, n, b, hwcap) != 1 || total(a, n, &r, hwcap) != 1) return 1;
  for (u64 i = 0; i < n; i++) if (in[i] % 3 == 0) {
    if (out[k] != in[i]) return 2;
    if (b[3 + k] != 2 * (u64)(in[i] + 1) + 1) return 3;
    k++;
  }
  if (out[n] != k || out[n + 1] || b[1] != k) return 4;
  if (b[0] != 0x5a5a5a5a5a5a5a5a || b[2] < k || b[2] > n || b[3 + n] != 0x77) return 5;
  if (r != sum) return 6;
  if (emit((void *)8, 1ul << 60, (void *)8, hwcap)) return 7;
  return 0;
}
void run(u64 *stack) {
  u64 *v = stack + 1 + stack[0] + 1, hwcap = 0, sizes[] = {0, 1, 2, 15, 16, 17, 1003};
  int r = 0;
  while (*v++) ;
  for (; v[0]; v += 2) if (v[0] == 16) hwcap = v[1];
  for (int i = 0; i < 7 && !r; i++) if (!(r = test(sizes[i], hwcap))) r = test(sizes[i], 0);
  register long x0 __asm__("x0") = r;
  register long x8 __asm__("x8") = 93;
  __asm__ volatile("svc 0" : : "r"(x0), "r"(x8));
  __builtin_unreachable();
}
__asm__(".globl _start\n_start:\n  mov x0, sp\n  bl run\n");
