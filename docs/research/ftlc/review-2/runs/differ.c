#include <stdio.h>
#ifdef __OPTIMIZE__
#define V 2   /* planted difference: the optimised build prints another value */
#else
#define V 1
#endif
int main(void){ printf("%d\n", V); return 0; }
