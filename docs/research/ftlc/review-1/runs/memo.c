#include <stdio.h>
__attribute__((noinline)) long sum(const long*p,long n){ long s=0; for(long i=0;i<n;i++) s+=p[i]; return s; }
__attribute__((noinline)) long nest(const long*p,long n,long m){ long s=0; for(long i=0;i<n;i++) for(long j=0;j<m;j++) s=s*3+p[i*m+j]; return s; }
__attribute__((noinline)) int six(const int*p){ int s=0; for(int i=0;i<6;i++) s=s*7+p[i]; return s; }
long a[100]; int b[6];
int main(void){ for(int i=0;i<100;i++) a[i]=i; for(int i=0;i<6;i++) b[i]=i; printf("%ld %ld %d\n",sum(a,100),nest(a,10,10),six(b)); return 0; }
