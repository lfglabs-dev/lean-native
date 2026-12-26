#include <stdio.h>
__attribute__((noinline)) long f1(const long*p,long n){ long s=0; for(long i=0;i<n;i++) s=s*3+p[i]; return s; }
__attribute__((noinline)) long f2(const long*p,long n){ long s=0; for(long i=0;i<n;i++) s=s*3+p[i]; return s; }
long a[10]={1,2,3}; int main(void){ printf("%ld %ld\n",f1(a,10),f2(a,9)); return 0; }
