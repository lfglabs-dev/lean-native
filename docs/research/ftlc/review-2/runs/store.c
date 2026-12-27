#define N __attribute__((noinline))
long g; extern int printf(const char*,...);
N void one_block(long a){ g=a; g=a+1; }
N void two_blocks(long a,int c){ g=a; if(c) g=a+1; else g=a+2; }
N long loc64(long i){ long t[8]; for(int k=0;k<8;k++) t[k]=k; t[3]=i; t[3]=i+1; return t[i&7]; }
int main(int c,char**v){ one_block(c); two_blocks(c,c); printf("%ld %ld\n",g,loc64(c)); return 0; }
