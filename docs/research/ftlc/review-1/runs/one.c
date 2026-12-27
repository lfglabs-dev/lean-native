__attribute__((noinline)) static long big(long a){ for(int i=0;i<9;i++) a=a*31+(a>>3)^i; return a; }
int main(int c,char**v){ long x = big(c) + big(c*3); return (int)x; }
