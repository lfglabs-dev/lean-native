/* A calling function in which linkers rewrite many instructions. Compiled again with -DDEFS for the variables it uses. */
#ifdef DEFS
int a, b, c, d;
_Thread_local long t, u = 1, v, ie, ie2 = 4;
int g(int x) { return x; }
int h(long x) { return x; }
int _start(void) { return 0; }
#else
unsigned long sum_u64(const void *, unsigned long);
extern int a, b, c, d;
extern _Thread_local long t, u, v;
extern _Thread_local long ie __attribute__((tls_model("initial-exec"))), ie2 __attribute__((tls_model("initial-exec")));
#ifndef __clang__
__attribute__((noplt)) /* a call through the table of addresses */
#endif
int g(int), h(long);
int total(const int *p, unsigned long n, long x) {
  if (p == &a) return g(3);
  if ((long)&b & x) x++;
  static const long table[] = {3, 1, 4, 1, 5, 9, 2, 6}; /* read-only data, so that GNU ld keeps code and data apart */
  x += table[n % 8];
  x += (long)&c; x ^= (long)&d; x -= (long)&d;
  x += g(n) + t + u + ie;
  v = x; ie2++;
  if (x > 5) return h(x);
  long *q = &ie2;
  x += q == (long *)p;
  return sum_u64(p, n) + x;
}
#endif
