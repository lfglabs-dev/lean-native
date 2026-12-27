#define N __attribute__((noinline))
typedef unsigned long u; typedef unsigned char b;
extern int puts(const char*); int g0;
N int cls(const b*p){ b c=*p; if(c==' '||c=='\t') return 1; if(c>='0'&&c<='9') return 2; if(c>='a'&&c<='z') return 3; if(c>='A'&&c<='Z') return 4; if(c=='_') return 5; if(c=='.') return 6; if(c=='"') return 7; return 0; }
N int step2(u n){ for(u i=0;i<n;i+=2){} return 1; }
N int step1(u n){ for(u i=0;i<n;i+=1){} return 1; }
N int collatz(u x){ while(x!=1) x=x&1?3*x+1:x/2; return 1; }
N int hoistload(int*p,int n,int*q){ int s=0; for(int i=0;i<n;i++) s+=*p; return s; }
N int hoistdiv(int a,int b2,int n,int*q){ int s=0; for(int i=0;i<n;i++) if(q[i]) s+=a/b2; return s; }
N int cse(int*p,int*q){ int a=*p; *q=1; return a+*p; }
N int cse2(int*p,long*q){ int a=*p; *q=1; return a+*p; }
N int constarg(int x,int mode){ if(mode==3) return x+1; return x*x-7; }
N int minmax(int a,int c){ return a<c?a:c; }
N int uninit(int c){ int x; if(c) x=4; return x; }
int main(int c,char**v){ b q[2]={(b)c,0}; int w[4]={c,1,2,3}; long l=c; return cls(q)+step2(c)+step1(c)+collatz(c)+hoistload(w,c,w)+hoistdiv(c,c,4,w)+cse(w,w)+cse2(w,&l)+constarg(c,3)+constarg(c+1,3)+minmax(c,2)+uninit(c); }
