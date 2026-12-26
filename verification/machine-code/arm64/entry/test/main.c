/* An ordinary program around the entry: it filters an array through caller.c and compares. Exit code 0: right. */
typedef unsigned long u64;
unsigned long kept(const void *p, unsigned long size, void *out, unsigned long hwcap);
static unsigned in[1003], out[1005];
static int test(u64 hwcap) {
  u64 n = 0;
  for (u64 i = 0; i < 1003; i++) in[i] = (unsigned)(i * 2654435761u);
  for (u64 i = 0; i < 1005; i++) out[i] = 0xcccccccc;
  if (kept(in, sizeof in, out, hwcap) != 1) return 1;
  for (u64 i = 0; i < 1003; i++) if (in[i] % 3 == 0) if (out[n++] != in[i]) return 2;
  for (u64 i = n; i < 1003; i++) if (out[i]) return 3;
  if (out[1003] != n || out[1004]) return 4;
  if (kept((void *)8, 1ul << 62, (void *)8, hwcap)) return 5;
  return 0;
}
void run(u64 *stack) {
  u64 *v = stack + 1 + stack[0] + 1, hwcap = 0;
  while (*v++) ;
  for (; v[0]; v += 2) if (v[0] == 16) hwcap = v[1];
  register long x0 __asm__("x0") = test(hwcap) + 10 * test(0);
  register long x8 __asm__("x8") = 93;
  __asm__ volatile("svc 0" : : "r"(x0), "r"(x8));
  __builtin_unreachable();
}
__asm__(".globl _start\n_start:\n  mov x0, sp\n  bl run\n");
