#include <stdio.h>
#define N __attribute__((noinline))
/* s==n runs 2^32 trips in wrapping words: a = 2^32*c, NOT 0 */
N unsigned long ne(unsigned s,unsigned n,unsigned long c){ unsigned long a=0; unsigned i=s; do { a+=c; i++; } while(i!=n); return a; }
N unsigned long bits(unsigned long x){ unsigned long c=0; while(!(x&1)){ x>>=1; c++; } return c; }
N int pop(unsigned long x){ int c=0; while(x){ x&=x-1; c++; } return c; }
int main(int c,char**v){ (void)v; printf("%lu %lu %d\n",ne(c,c,3),bits(1ul<<40),pop(0xff0f)); return 0; }
