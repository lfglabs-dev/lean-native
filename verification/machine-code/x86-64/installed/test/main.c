/* Runs the kernels through user.c for sizes 0 to 300 and compares with plain loops. Exit code 0: all right. */
#include <stdio.h>
#include <string.h>
typedef unsigned long u64;
u64 sum_call(const void *, u64), sum_jmp(const void *, u64);
u64 scale_call(const void *, u64, unsigned char, void *, u64);
unsigned *scale_jmp(const void *, u64, unsigned char, void *, u64);
int main(void) {
  static u64 in[300];
  static unsigned words[600];
  static unsigned out[2][700], want[700];
  u64 x = 88172645463325252ul, cases = 0, bad = 0;
  for (int i = 0; i < 300; i++) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; in[i] = x; }
  memcpy(words, in, sizeof words);
  for (u64 n = 0; n <= 300; n++, cases += 4) {
    u64 sum = 0;
    for (u64 i = 0; i < n; i++) sum += in[i];
    bad += sum_call(in, 8 * n) != sum + 1;
    bad += sum_jmp(in, 8 * n) != sum;
    memset(out, 0xcc, sizeof out); memset(want, 0xcc, sizeof want);
    for (u64 i = 0; i < n; i++) want[i] = 3 * words[i] + (unsigned char)n;
    bad += !scale_call(words, 4 * n, n, out[0], 4 * n) || memcmp(out[0], want, sizeof want);
    bad += scale_jmp(words, 4 * n, n, out[1], 4 * n) != out[1] || memcmp(out[1], want, sizeof want);
  }
  printf("%lu cases, %lu failures\n", cases, bad);
  return bad != 0;
}
