/* each function: is the inner test folded? */
__attribute__((noinline,noreturn)) void trap(void);
long g[1024];
/* signed, c0 <= p < n: fold_loop_bound_compares */
__attribute__((noinline)) long s_rel(long n){ long s=0; for(long i=0;i<n;i++){ if(i<0||i>=n) trap(); s+=g[i&1023]; } return s; }
/* unsigned twin: same facts, not covered by as_less */
__attribute__((noinline)) long u_rel(unsigned long n){ long s=0; for(unsigned long i=0;i<n;i++){ if(i>=n) trap(); s+=g[i&1023]; } return s; }
/* step 2 */
__attribute__((noinline)) long s_step2(long n){ long s=0; for(long i=0;i<n;i+=2){ if(i>=n) trap(); s+=g[i&1023]; } return s; }
/* constant bounds */
__attribute__((noinline)) long s_const(void){ long s=0; for(long i=0;i<1000;i++){ if(i<0||i>=1024) trap(); s+=g[i]; } return s; }
__attribute__((noinline)) long u_const(void){ long s=0; for(unsigned long i=0;i<1000;i++){ if(i>=1024) trap(); s+=g[i]; } return s; }
/* unknown unsigned bound, constant test that a range would NOT decide: must stay */
__attribute__((noinline)) long must_keep(long n){ long s=0; for(long i=0;i<n;i++){ if(i>=1024) trap(); s+=g[i&1023]; } return s; }
/* bound changed inside the loop: must stay */
__attribute__((noinline)) long moving(long n){ long s=0; for(long i=0;i<n;i++){ if(i>=n) trap(); s+=g[i&1023]; if(s==77) n-=5; } return s; }
/* branch refinement with no loop */
__attribute__((noinline)) long refine(unsigned long i){ if(i<1024){ if(i>=1024) trap(); return g[i]; } return 0; }
__attribute__((noinline)) long refine2(unsigned long i){ if(i<1000){ if(i>=1024) trap(); return g[i]; } return 0; }
void trap(void){ __builtin_trap(); }
#include <stdio.h>
int main(int c,char**v){ (void)v; g[3]=5; g[70]=1; long n=c*50; printf("%ld %ld %ld %ld %ld %ld %ld %ld %ld\n",s_rel(n),u_rel(n),s_step2(n),s_const(),u_const(),must_keep(n),moving(n),refine(n),refine2(n)); return 0; }
