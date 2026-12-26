#include <stdio.h>
#define N __attribute__((noinline))
N __attribute__((noreturn)) void trap(void){ __builtin_trap(); }
long g[1024];
N long lo_signed(long n){ long s=0; for(long i=5;i<n;i++){ if(i<5) trap(); s+=g[i&1023]; } return s; }
N long lo_unsigned(unsigned long n){ long s=0; for(unsigned long i=5;i<n;i++){ if(i<5) trap(); s+=g[i&1023]; } return s; }
N long lo_step3_signed(long n){ long s=0; for(long i=5;i<n;i+=3){ if(i<5) trap(); s+=g[i&1023]; } return s; }
N long lo_step3_uns(unsigned long n){ long s=0; for(unsigned long i=5;i<n;i+=3){ if(i<5) trap(); s+=g[i&1023]; } return s; }
N long rel_cast(long n){ long s=0; for(long i=0;i<n;i++){ if((unsigned long)i>=(unsigned long)n) trap(); s+=g[i&1023]; } return s; }
N long rel_cast_s2(long n){ long s=0; for(long i=0;i<n;i+=2){ if((unsigned long)i>=(unsigned long)n) trap(); s+=g[i&1023]; } return s; }
N long down_signed(long n){ long s=0; for(long i=n-1;i>=0;i--){ if((unsigned long)i>=(unsigned long)n) trap(); s+=g[i&1023]; } return s; }
N long const_s(void){ long s=0; for(long i=0;i<1000;i++){ if(i>=1024) trap(); s+=g[i]; } return s; }
N long const_u(void){ long s=0; for(unsigned long i=0;i<1000;i++){ if(i>=1024) trap(); s+=g[i]; } return s; }
N long const_ne(void){ long s=0; for(long i=0;i!=1000;i++){ if(i>=1024) trap(); s+=g[i]; } return s; }
N long const_nest(void){ long s=0; for(long i=0;i<30;i++) for(long j=0;j<30;j++){ if(i*30+j>=1024) trap(); s+=g[i*30+j]; } return s; }
N long half_shift(void){ long s=0; for(long i=0;i<1000;i++){ if((i>>1)>=512) trap(); s+=g[i>>1]; } return s; }
N long refine_only(unsigned long i){ if(i<1000){ if(i>=1024) trap(); return g[i]; } return 0; }
N long refine_add(unsigned long i){ if(i<1000){ if(i+8>=1024) trap(); return g[i+8]; } return 0; }
int main(int c,char**v){ (void)v; long n=c*50; printf("%ld\n",lo_signed(n)+lo_unsigned(n)+lo_step3_signed(n)+lo_step3_uns(n)+rel_cast(n)+rel_cast_s2(n)+down_signed(n)+const_s()+const_u()+const_ne()+const_nest()+half_shift()+refine_only(n)+refine_add(n)); return 0; }
