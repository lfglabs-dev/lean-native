#define N __attribute__((noinline))
typedef unsigned long u;
N u c256(void){ u x=1; for(int i=0;i<256;i++) x=x*3+(x>>7)+i; return x; }
N u c257(void){ u x=1; for(int i=0;i<257;i++) x=x*3+(x>>7)+i; return x; }
N u linear(u n){ u s=0; for(u i=0;i<n;i++) s+=3; return s; }
N u triangle(u n){ u s=0; for(u i=0;i<n;i++) s+=i; return s; }
N u squares(u n){ u s=0; for(u i=0;i<n;i++) s+=i*i; return s; }
N u geometric(u n){ u s=1; for(u i=0;i<n;i++) s*=3; return s; }
N u xorsame(u n,u k){ u s=0; for(u i=0;i<n;i++) s^=k; return s; }
N u orsame(u n,u k){ u s=0; for(u i=0;i<n;i++) s|=k; return s; }
N u unused(u n){ u s=0; for(u i=0;i!=n;i++) s=s*5+i; return n; }
int main(int c,char**v){ return (int)(c256()+c257()+linear(c)+triangle(c)+squares(c)+geometric(c)+xorsame(c,c)+orsame(c,c)+unused(c)); }
