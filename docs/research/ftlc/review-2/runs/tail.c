#define N __attribute__((noinline))
typedef unsigned long u;
N u sum(u n){ if(!n) return 0; return n+sum(n-1); }
N u prod(u n){ if(!n) return 1; return n*prod(n-1); }
N u bor(u n){ if(!n) return 0; return (n*n)|bor(n-1); }
N u from5(u n){ if(!n) return 5; return n+from5(n-1); }
int main(int c,char**v){ return (int)(sum(c)+prod(c)+bor(c)+from5(c)); }
