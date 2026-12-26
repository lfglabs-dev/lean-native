#define N __attribute__((noinline))
typedef unsigned char b;
static inline int cls(b c){ if(c==' '||c=='\t') return 1; if(c>='0'&&c<='9') return 2; if(c>='a'&&c<='z') return 3; if(c>='A'&&c<='Z') return 4; if(c=='_') return 5; if(c=='.') return 6; if(c=='"') return 7; return 0; }
N long inloop(const b*p,long n){ long s=0; for(long i=0;i<n;i++) s=s*3+cls(p[i]); return s; }
N int straight(const b*p){ return cls(p[0])*5; }
N int returns(const b*p){ return cls(p[0]); }
N int few(const b*p){ int r; if(p[0]==' ') r=1; else if(p[0]=='x') r=5; else r=3; return r*7; }
int main(int c,char**v){ b q[8]={'a',' ','7','_','.','"','Q',(b)c}; return (int)inloop(q,8)+straight(q)+returns(q)+few(q); }
