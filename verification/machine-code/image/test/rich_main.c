#include <stdio.h>
typedef unsigned long u64;
u64 rich(const void *p, u64 n, int k, double d);
#ifdef TAIL
u64 tail(const void *p, u64 n);
#else
#define tail(p, n) 36
#endif
_Thread_local int far_tls = 7;
int far_data = 11;
int main(void) {
  static u64 a[8] = {1, 2, 3, 4, 5, 6, 7, 8};
  int bad = 0;
  for (int k = 0; k < 8; k++) bad += rich(a, 8, k, 0.5) != 36 + 8 * k;
  bad += tail(a, 8) != 36;
  puts(bad ? "FAILED" : "ok");
  return bad;
}
