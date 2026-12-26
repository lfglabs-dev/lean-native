extern int atoi(const char*);
__attribute__((noinline)) int f(int x){ return x>5? x*3 : x+1; }
int main(int c,char**v){ int s=0; for(int i=0;i<1000;i++) s+=f(i); return s&1; }
