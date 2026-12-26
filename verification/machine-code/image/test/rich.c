/* A calling function with many kinds of references: strings, floating-point constants, static, global, weak and
   thread-local variables, variables and functions of libc, a jump table, function pointers, calls before and after. */
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long u64;
u64 sum_u64(const void *p, u64 size);
#ifdef __x86_64__
#define SIZE(n) (n)
#else
#define SIZE(n) (8 * (n))
#endif
_Thread_local int own_tls = 3;
static _Thread_local u64 static_tls;
extern _Thread_local int far_tls;
extern int far_data;
extern char **environ;
extern int absent(int) __attribute__((weak));
int near_data = 5;
static struct { char c; short s; int i; u64 l; __int128 q; double d; } st = {1, 2, 3, 4, 5, 6.5};
static int twice(int x) { return 2 * x; }
int (*volatile pointer)(int) = twice;
static int compare(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }

u64 rich(const void *p, u64 n, int k, double d) {
  int v[4] = {k, 3, far_data, near_data};
  qsort(v, 4, sizeof *v, compare);
  errno = 0;
  own_tls += k; static_tls += n; far_tls += 1;
  st.c++; st.s += k; st.i ^= k; st.l += n; st.q *= 3; st.d += d * 1.2345;
  if (environ == 0 || (absent && absent(k))) return 0;
  if (d > 1e300) { fprintf(stderr, "large %f\n", d); abort(); }
  const char *t;
  switch (k) {
    case 0: t = "zero"; break;
    case 1: t = "one"; far_data++; break;
    case 2: t = "two"; k = pointer(k); break;
    case 3: t = getenv("HOME"); break;
    case 4: t = strerror(k); break;
    case 5: t = "five"; near_data--; break;
    case 6: pointer = abs; t = "six"; break;
    default: t = "many";
  }
  u64 r = sum_u64(p, SIZE(n));
  printf("%s %d %d %d %d\n", t ? t : "none", v[0], own_tls, far_tls, k);
  return r + (u64)(d * 0.7071) + static_tls - n + (st.c == 0);
}
#ifdef TAIL
u64 tail(const void *p, u64 n) { near_data++; far_data--; return sum_u64(p, SIZE(n)); }
#endif
