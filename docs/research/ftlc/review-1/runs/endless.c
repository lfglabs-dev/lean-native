/* bit loop with x == 0: must it stay endless? guarded and unguarded */
int lead(unsigned long x){ int c=0; while(!(x&1)){ x>>=1; c++; } return c; }
int main(int argc,char**v){ (void)v; return lead((unsigned long)(argc-1)<<5); }
