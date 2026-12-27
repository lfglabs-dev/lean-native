#define N __attribute__((noinline))
typedef unsigned u; typedef unsigned char b; typedef struct{long a,b;} P2; typedef struct{long a,b,c;} P3;
extern void exit(int); extern int puts(const char*);
N int div7(u x){ return x%7==0; }
N int div12s(int x){ return x%12==5; }
N u le4(const b*p){ return p[0]|p[1]<<8|p[2]<<16|(u)p[3]<<24; }
N u be4(const b*p){ return p[3]|p[2]<<8|p[1]<<16|(u)p[0]<<24; }
N u bswap(u x){ return x>>24|(x>>8&0xff00)|(x<<8&0xff0000)|x<<24; }
N P2 mk2(long x){ P2 r={x*3,x^5}; return r; }
N P3 mk3(long x){ P3 r={x*3,x^5,x+9}; return r; }
N long use2(long x){ P2 r=mk2(x); return r.a-r.b; }
N long use3(long x){ P3 r=mk3(x); return r.a-r.b+r.c; }
N void die(int x){ if(x) puts("a"); exit(3); }
N int afterdie(int x){ if(x==77){ die(x); puts("never"); } return x; }
static const int t7[7]={1,5,9,14,33,70,99}, t8[8]={1,5,9,14,33,70,99,120};
N int find7(int x){ for(int i=0;i<7;i++) if(t7[i]==x) return i; return -1; }
N int find8(int x){ for(int i=0;i<8;i++) if(t8[i]==x) return i; return -1; }
int main(int c,char**v){ b q[4]={1,2,3,(b)c}; return div7(c)+div12s(c)+le4(q)+be4(q)+bswap(c)+(int)use2(c)+(int)use3(c)+afterdie(c)+find7(c)+find8(c); }
