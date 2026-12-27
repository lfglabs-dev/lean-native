#define N __attribute__((noinline))
extern int puts(const char*);
#define F(n,e) N void n(int x){ if(e) puts(#n); }
F(two, x==1||x==9)
F(three, x==1||x==9||x==30)
F(span64, x==1||x==9||x==64)
F(span65, x==1||x==9||x==65)
F(run3, x==4||x==5||x==6)
N int cls(unsigned char c){ if(c==' '||c=='\t') return 1; if(c>='0'&&c<='9') return 2; if(c>='a'&&c<='z') return 3; if(c>='A'&&c<='Z') return 4; if(c=='_') return 5; if(c=='.') return 6; if(c=='"') return 7; return 0; }
int main(int c,char**v){ two(c);three(c);span64(c);span65(c);run3(c); return cls((unsigned char)c); }
