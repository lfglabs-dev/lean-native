/* A program that asks the CPU once, for word.py. */
#include <stdio.h>
unsigned long cpu_feature_word(void);
static volatile unsigned long word;
int main(void) { word = cpu_feature_word(); return puts("asked") < 0; }
