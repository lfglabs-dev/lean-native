#include <stdio.h>
#include <math.h>
#define N __attribute__((noinline))
double A[64],B[64],C[64];
N void with(double*restrict a,const double*restrict b,const double*restrict c){ for(long i=0;i<64;i++) a[i]=fma(a[i],b[i],c[i]); }
N __attribute__((target("sse4.2"))) void without(double*restrict a,const double*restrict b,const double*restrict c){ for(long i=0;i<64;i++) a[i]=fma(a[i],b[i],c[i]); }
int main(void){ with(A,B,C); without(A,B,C); printf("%g\n",A[3]); return 0; }
