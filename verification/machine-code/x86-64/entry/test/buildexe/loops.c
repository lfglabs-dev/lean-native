// Test only, never part of a build: the machine code of a plan and the C loop of `yardstick.c` on the same buffers, without Lean around them.
//   clang -O3 -march=native -DPROGRAM=max -DSLOTS=1 -DENTRY=name -I SUITE/common loops.c image.o
// usage: loops <n> <turns>   prints ns for one call: ours, C, ours on an input of no elements
#define main harness_main
#include "yardstick.c"
#undef main

extern u64 cpu_feature_word(void);
extern u64 ENTRY();

#ifndef START
#define START 16  // where in a page the object begins
#endif
static int up(const void *a, const void *b) { u64 x = *(const u64 *)a, y = *(const u64 *)b; return (x > y) - (x < y); }
static u64 *object(u64 n) {
    u64 *o = aligned_alloc(4096, (8 * n + 24 + 4096 + 4095) / 4096 * 4096);
    memset(o, 0, 8 * n + 24 + 4096); o = (u64 *)((char *)o + START);
    o[0] = 1; o[1] = P == compaction ? 0 : n; o[2] = n;
    return o;
}
int main(int argc, char **argv) {
    u64 n = strtoull(argv[1], 0, 10), turns = strtoull(argv[2], 0, 10), cpu = cpu_feature_word(), *t[3], bad = 0;
    for (int k = 0; k < 3; k++) t[k] = calloc(turns, 8);
    u64 *in = object(n), *out = object(n); in[1] = n;
    u64 many = n > 20000 ? 1 : 1 + 20000 / (n + 1);  // calls between two clock reads
    for (u64 turn = 0; turn < turns; turn++) {
        u64 got[2] = {0, 0};
        for (int w = 0; w < 3; w++) {
            int k = (int)((turn + (u64)w) % 3);
            for (u64 i = 0; i < n; i++) in[3 + i] = BOX(rnd(turn, i));
            u64 t0 = now_ns();
            for (u64 c = 0; c < many; c++) {
                u64 r;
                if (k == 1) r = P == compaction ? kept(in + 3, n, out + 3) : P == pipeline ? piped(in + 3, n) : fold(in + 3, n);
                else {
                    u64 m = k == 2 ? 0 : n;
                    r = P == compaction ? ENTRY(in, 8 * m, out, 8 * m, cpu) : ENTRY(in, 8 * m, cpu);
                    if (P == compaction) r = out[1];
                }
                if (k < 2) got[k] = P == sum || P == pipeline ? r : (u32)r;
                __asm__ volatile("" ::: "memory");
            }
            t[k][turn] = (now_ns() - t0) * 10 / many;
        }
        bad += got[0] != got[1];
    }
    for (int k = 0; k < 3; k++) { qsort(t[k], turns, 8, up); printf("%.1f ", (double)t[k][turns / 2] / 10); }
    printf("%s\n", bad ? "DIFFERENT RESULTS" : "");
    return bad != 0;
}
