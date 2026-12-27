typedef struct {long a,b,c;} T;
void sink(T*);
__attribute__((noinline)) long split(long x){ T t={x,x+1,x+2}; for(int i=0;i<100;i++){ t.a+=t.b; t.b^=t.c; } return t.a+t.b+t.c; }
/* one escape on a cold path */
__attribute__((noinline)) long cold_escape(long x){ T t={x,x+1,x+2}; for(int i=0;i<100;i++){ t.a+=t.b; t.b^=t.c; } if(x==77) sink(&t); return t.a+t.b+t.c; }
typedef struct {long v[33];} Big; /* 264 bytes > 256 */
typedef struct {long v[32];} Ok;  /* 256 bytes */
__attribute__((noinline)) long big264(long x){ Big b; b.v[0]=x; b.v[32]=x+1; for(int i=0;i<100;i++){ b.v[0]+=b.v[32]; b.v[32]^=3; } return b.v[0]+b.v[32]; }
__attribute__((noinline)) long ok256(long x){ Ok b; b.v[0]=x; b.v[31]=x+1; for(int i=0;i<100;i++){ b.v[0]+=b.v[31]; b.v[31]^=3; } return b.v[0]+b.v[31]; }
#include <stdio.h>
__attribute__((noinline)) void sink(T*t){ t->a++; }
int main(int c,char**v){ (void)v; printf("%ld %ld %ld %ld\n",split(c),cold_escape(c),big264(c),ok256(c)); return 0; }
