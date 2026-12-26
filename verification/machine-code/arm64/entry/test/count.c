/* Calls the entry `filter` once with N numbers, about a third of them multiples of 3, and checks what it writes.
   count N. No libc. Exit code 0: right. The buffer is not empty at the start. See count.sh. */
typedef unsigned long u64;
struct answer { u64 *out, status; };
struct answer filter(const void *p, u64 size, void *out, u64 room, u64 hwcap);
static unsigned in[100003] __attribute__((aligned(64)));
static u64 out[100006] __attribute__((aligned(64)));
void run(u64 *stack) {
  u64 *v = stack + 1 + stack[0] + 1, hwcap = 0, n = 0, k = 0, wrong = 0;
  for (const char *s = (const char *)stack[2]; *s; s++) n = 10 * n + (u64)(*s - '0');
  while (*v++) ;
  for (; v[0]; v += 2) if (v[0] == 16) hwcap = v[1];
  for (u64 i = 0; i < n; i++) in[i] = (unsigned)(i * 2654435761u);
  for (u64 i = 0; i < n + 3; i++) out[i] = 0xcccccccccccccccc;
  struct answer a = filter(in, 4 * n, out, 16 + 8 * n, hwcap);
  wrong += a.out != out || a.status != 1;
  for (u64 i = 0; i < n; i++) if (in[i] % 3 == 0) wrong += out[2 + k++] != 2 * (u64)in[i] + 1;
  wrong += out[0] != k || out[1] != n || out[n + 2] != 0xcccccccccccccccc;
  register long x0 __asm__("x0") = wrong != 0;
  register long x8 __asm__("x8") = 93;
  __asm__ volatile("svc 0" : : "r"(x0), "r"(x8));
  __builtin_unreachable();
}
__asm__(".globl _start\n_start:\n  mov x0, sp\n  bl run\n");
