// Test only: what Lean's runtime takes around the loops, without any loop of ours. usage: release <n> <turns>
//   clang -O3 -I SYSROOT/include -c release.c; leanc release.o -o release
// prints ns for: releasing an array of n small words; making an empty array with room for n and touching each page
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
void lean_initialize_runtime_module(void);
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return 1e9 * (double)t.tv_sec + (double)t.tv_nsec; }
static int up(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }
int main(int argc, char **argv) {
    size_t n = strtoull(argv[1], 0, 10), turns = strtoull(argv[2], 0, 10), many = n > 20000 ? 1 : 1 + 20000 / (n + 1);
    double *t[2] = {calloc(turns, 8), calloc(turns, 8)};
    lean_object **a = calloc(many, sizeof *a);
    lean_initialize_runtime_module();
    for (size_t k = 0; k < turns; k++) {
        for (size_t c = 0; c < many; c++) {
            a[c] = lean_alloc_array(n, n);
            for (size_t i = 0; i < n; i++) lean_array_cptr(a[c])[i] = lean_box((unsigned)(i * 2654435761u));
        }
        double t0 = now();
        for (size_t c = 0; c < many; c++) lean_dec(a[c]);
        double t1 = now();
        for (size_t c = 0; c < many; c++) {
            a[c] = lean_alloc_array(0, n);
            for (size_t i = 0; i < n; i += 512) ((volatile size_t *)lean_array_cptr(a[c]))[i] = 1;
        }
        double t2 = now();
        for (size_t c = 0; c < many; c++) lean_dec(a[c]);
        t[0][k] = (t1 - t0) / (double)many, t[1][k] = (t2 - t1) / (double)many;
    }
    for (int k = 0; k < 2; k++) { qsort(t[k], turns, 8, up); printf("%.1f ", t[k][turns / 2]); }
    puts("");
}
