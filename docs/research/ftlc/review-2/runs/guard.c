#define N __attribute__((noinline))
extern void trap(void) __attribute__((noreturn)); extern void exit(int);
void trap(void){ exit(9); }
extern int f(int);
N int same(long a,long b,int*p){ int s=0; if(a<b){ s+=p[0]; if(b<=a) trap(); if(a==b) trap(); if(a>b) trap(); } return s; }
N int mask(unsigned x,int*p){ int s=0; if((x&7)==3){ s+=p[0]; if(!(x&1)) trap(); if((x&4)) trap(); } return s; }
N int fresh(int*p,long i,long n){ if(i<n) p[0]=1; if(i>=n) return 0; return p[1]; }
N int conj(int a,int b,int*p){ int s=0; if(a>3&&b>a){ s=p[0]; if(b<=3) trap(); if(b<=4) trap(); } return s; }
int main(int c,char**v){ int q[2]={c,1}; return same(c,5,q)+mask(c,q)+fresh(q,c,4)+conj(c,c*2,q); }
