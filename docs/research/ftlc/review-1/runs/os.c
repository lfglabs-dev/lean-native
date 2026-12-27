#include <stdio.h>
static int g(int a,int b){ a^=b*7; a+=b>>2; a^=a<<5; a-=b; a^=a>>3; a+=b*11; a^=a<<9; a+=(b^3)*13; a^=a>>7; a+=b*17; a^=a<<3; a-=b*19; a^=a>>11; a+=b; a^=a<<13; a+=a*b; return a; }
int z; int main(int c,char**v){ (void)v; z=g(c,1);
 z+=g(z,c);
 z^=g(c,z);
 printf("%d\n",z); return 0; }
