#include <stdio.h>
#include <stdint.h>
#include <time.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e9+t.tv_nsec;}
/* remainder by an unchanging 64-bit d; 0 -> x (Lean's x % 0 = x) */
__attribute__((noinline)) u64 plain(u64 n,u64 d,u64 x){u64 a=0;for(;n;n--){a+=d?x%d:x;x=x*6364136223846793005u+1;}return a;}
__attribute__((noinline)) u64 recip(u64 n,u64 d,u64 x){u64 a=0;if(d<2){for(;n;n--){a+=d?0:x;x=x*6364136223846793005u+1;}return a;}
 int l=64-__builtin_clzll(d-1);u64 m=(u64)((((u128)1<<l)-d<<64)/d)+1; /* Granlund-Montgomery, round-up form */
 for(;n;n--){u64 t=(u64)(((u128)m*x)>>64);u64 q=(t+((x-t)>>1))>>(l-1);a+=x-q*d;x=x*6364136223846793005u+1;}return a;}
int main(int c,char**v){u64 ds[]={0,1,2,3,7,10,1000003,(1ull<<32)+1,(1ull<<63)-1,1ull<<63,(1ull<<63)+1,~0ull};
 for(int i=0;i<12;i++) if(plain(100000,ds[i],c)!=recip(100000,ds[i],c)) printf("DIFF %llu\n",(unsigned long long)ds[i]);
 for(int k=0;k<2;k++){double b[2]={1e18,1e18};u64 s=0;for(int r=0;r<11;r++){double t=now();s+=plain(20000000,1000002+c,1);double u=now();s-=recip(20000000,1000002+c,1);double w=now();if(u-t<b[0])b[0]=u-t;if(w-u<b[1])b[1]=w-u;}
 printf("plain %.0f recip %.0f diff %llu\n",b[0],b[1],(unsigned long long)s);}}
