#include <stdio.h>
#include <string.h>
#define N __attribute__((noinline))
char A[640],B[640];
N void with(char*a,const char*b){ memcpy(a,b,128); }
N __attribute__((target("no-avx"))) void without(char*a,const char*b){ memcpy(a,b,128); }
int main(void){ with(A,B); without(A,B); printf("%d\n",A[3]); return 0; }
