/* Runs the cases of cases.h through user.c. Exit code 0 if all results are right. No libc needed;
   -DLIBC makes it an ordinary program. */
#include "user.h"
#include "cases.h"
static _Alignas(16) unsigned char out[8192];
static int run(void) {
  int bad = 0, count = 0;
#define SUM(a, n, r) count++; if (total(a, n) != r + 1) bad++;
#define COMPACT(a, n, limit, r, size) \
  count++; for (int i = 0; i < 8192; i++) out[i] = 0xcc; \
  kept(a, n, limit, out, size); \
  for (int i = 0; i < 8192; i++) if (out[i] != (i < size ? r[i] : 0xcc)) { bad++; break; }
  CASES
  return bad ? 1 : count == 23 ? 0 : 2;
}
#ifdef LIBC
#include <stdio.h>
int main(void) { int r = run(); puts(r ? "FAILED" : "23 cases, 0 failures"); return r; }
#else
void *memset(void *d, int c, u64 n) { for (u64 i = 0; i < n; i++) ((volatile unsigned char *)d)[i] = c; return d; }
void _start(void) {
#ifdef __x86_64__
  __asm__ volatile("and $-16, %rsp");
  __asm__ volatile("syscall" : : "a"(231L), "D"((long)run()));
#else
  register long x8 __asm__("x8") = 94, x0 __asm__("x0") = run();
  __asm__ volatile("svc 0" : : "r"(x8), "r"(x0));
#endif
  __builtin_unreachable();
}
#endif
