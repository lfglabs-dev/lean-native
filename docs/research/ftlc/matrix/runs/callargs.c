static __attribute__((noinline)) long f(long x,long unused){ long s=0; for(long i=0;i<x;i++) s^=x*i; return s; }
static long g(long x){return x*7+1;}
typedef long(*fp)(long);
static __attribute__((noinline)) long ap(fp p,long y){long s=0;for(long i=0;i<y;i++)s^=p(i);return s;}
long h1(long a,long b){return f(a,b*b*b)+f(a+1,b/3);}
long h2(long a){fp p=g; return p(a);}
long h3(long a){return ap(g,a);}
int main(int c,char**v){return h1(c,c+1)+h2(c)+h3(c);}
