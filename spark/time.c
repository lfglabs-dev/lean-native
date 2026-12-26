// Times the kernels on one core of an ARM64 Linux machine and checks every result. Build and run it with run.sh.
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <unistd.h>
#include <glob.h>
#include <sched.h>
#include <sys/auxv.h>
#include <sys/syscall.h>
#include <sys/ioctl.h>
#include <linux/perf_event.h>
typedef uint64_t u64; typedef uint32_t u32; typedef uint8_t u8;
typedef struct { u64 a, b; } two;
enum { ENTRY, C };
typedef struct { int program; const char *name; int kind, width, sve; void *f; } variant; // sve 0: tell the entry that there is no SVE
#define V(p, name, kind, width, sve, f) extern char f[];
#include "variants.h"
#undef V
#define V(p, name, kind, width, sve, f) { p, name, kind, width, sve, f },
static const variant vs[] = {
#include "variants.h"
};
#define NV ((int)(sizeof vs / sizeof *vs))
static const char *names[] = { "compaction", "pipeline", "max", "sum", "xor", "map", "bytes", "squares", "tenths", "thirds", "odd" };
static int stores(int p) { return p == 0 || p == 5 || p == 10; }
static u64 rnd(u64 i) { u64 z = i * 0x9e3779b97f4a7c15UL; z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9UL; z = (z ^ (z >> 27)) * 0x94d049bb133111ebUL; return z ^ (z >> 31); }
static u32 elem(int p, u64 i) { return p == 6 ? (u8)rnd(i + 1) : (u32)rnd(i + 1); }
static u64 now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC_RAW, &t); return t.tv_sec * 1000000000UL + t.tv_nsec; }

// Slots start 24 bytes after a multiple of 64, as in a Lean array: header, size, capacity.
static u8 *in[9], *out;
// An entry has its arguments in x0 to x4: slots, their bytes, the new array from its size on, bytes of that, feature word; a fold only the
// slots, their bytes and the feature word.
static u64 call(const variant *v, u64 n) {
    u64 hw = v->sve ? getauxval(AT_HWCAP) : 0;
    if (v->kind == C) return ((u64 (*)(void *, u64, void *))v->f)(in[v->width] + 24, n, out + 24);
    two r = stores(v->program) ? ((two (*)(void *, u64, void *, u64, u64))v->f)(in[8] + 24, 8 * n, out + 8, 8 * n + 16, hw) : ((two (*)(void *, u64, u64))v->f)(in[8] + 24, 8 * n, hw);
    if (r.b != 1) { printf("REFUSED %s %s\n", names[v->program], v->name); exit(1); }
    return stores(v->program) ? *(u64 *)(out + 8) : r.a;
}
static u64 get(int w, u8 *p, u64 i) { return w == 8 ? ((u64 *)p)[i] : w == 4 ? ((u32 *)p)[i] : p[i]; }
static void check(const variant *v, u64 n) {
    int p = v->program; u64 m = 0, want = 0; int bad = 0;
    memset(out, 0xAA, 8 * n + 64);
    u64 got = call(v, n);
    for (u64 i = 0; i < n; i++) {
        u32 x = elem(p, i), y = 3 * x + 1, r = x; int keep = p == 5 || (p == 0 && x % 3 == 0) || (p == 10 && x % 2 == 1);
        if (p == 5) r = x + 1;
        if (keep) bad |= get(v->width, out + 24, m++) != (v->width == 8 ? 2 * (u64)r + 1 : r);
        switch (p) {
        case 1: if (y & 5) want += y ^ (y >> 7); break;
        case 2: want = x > want ? x : want; break;
        case 3: case 6: want += x; break;
        case 4: want ^= x; break;
        case 7: want += (u64)x * x; break;
        case 8: want += x / 10; break;
        case 9: if (x % 3 == 0) want += x; break; }
    }
    if (stores(p)) want = m;
    if (p == 6) got = (u32)got, want = (u32)want;
    if (bad || got != want) { printf("WRONG RESULT %s %s n=%lu\n", names[p], v->name, n); exit(1); }
}

// Cycles and instructions from the counters of the core that we are on; without permission they are missing.
static int fd_cycles = -1, fd_insns = -1;
static int in_list(const char *s, int c) {
    for (;;) { char *e; long a = strtol(s, &e, 10), b = a; if (e == s) return 0; if (*e == '-') b = strtol(e + 1, &e, 10); if (a <= c && c <= b) return 1; if (*e != ',') return 0; s = e + 1; }
}
static int event(int type, u64 config, int group) {
    struct perf_event_attr a = { .type = type, .size = sizeof a, .config = config, .exclude_kernel = 1, .exclude_hv = 1 };
    return syscall(SYS_perf_event_open, &a, 0, -1, group, 0);
}
static void counters(int core) {
    glob_t g;
    if (glob("/sys/bus/event_source/devices/*/cpus", 0, 0, &g)) return;
    for (size_t i = 0; i < g.gl_pathc; i++) {
        char s[256] = "", path[512]; int type = 0; FILE *f = fopen(g.gl_pathv[i], "r");
        if (!f) continue;
        if (!fgets(s, sizeof s, f)) s[0] = 0;
        fclose(f);
        if (!strstr(g.gl_pathv[i], "armv") || !in_list(s, core)) continue;
        snprintf(path, sizeof path, "%.*stype", (int)strlen(g.gl_pathv[i]) - 4, g.gl_pathv[i]);
        if (!(f = fopen(path, "r"))) continue;
        if (fscanf(f, "%d", &type) != 1) type = 0;
        fclose(f);
        fd_cycles = event(type, 0x11, -1);                    // CPU_CYCLES
        if (fd_cycles >= 0) fd_insns = event(type, 0x08, fd_cycles); // INST_RETIRED
        fprintf(stderr, "counters: %.*s, %s\n", (int)strlen(g.gl_pathv[i]) - 5, g.gl_pathv[i], fd_cycles >= 0 && fd_insns >= 0 ? "in use" : "not allowed");
        return;
    }
    fprintf(stderr, "counters: none found for this core\n");
}
static u64 value(int fd) { u64 v = 0; return fd >= 0 && read(fd, &v, 8) == 8 ? v : 0; }

static int cmp(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }
static double sample(const variant *v, u64 n, u64 reps, double *cyc, double *ins) {
    u64 c = value(fd_cycles), k = value(fd_insns), t = now(); volatile u64 sink;
    for (u64 r = 0; r < reps; r++) sink = call(v, n);
    t = now() - t; c = value(fd_cycles) - c; k = value(fd_insns) - k; (void)sink;
    double d = (double)reps * n; *cyc = c / d; *ins = k / d; return t / d;
}
int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "time SAMPLES MICROSECONDS SIZE...\n"); return 2; }
    int samples = atoi(argv[1]); u64 most = 0, least = strtoul(argv[2], 0, 10) * 1000;
    for (int i = 3; i < argc; i++) { u64 n = strtoul(argv[i], 0, 10); if (n > most) most = n; }
    counters(sched_getcpu());
    u64 bytes = (8 * most + 256 + 4095) & ~4095UL;
    for (int w = 1; w <= 8; w *= 2) { in[w] = aligned_alloc(4096, bytes); if (!in[w]) return 2; memset(in[w], 0, bytes); }
    out = aligned_alloc(4096, bytes); if (!out) return 2; memset(out, 0, bytes);
    printf("program,variant,elements,calls_per_sample,ns_min,ns_median,ns_max,cycles_median,instructions_per_16\n");
    double *ns = malloc(sizeof(double) * NV * samples), *cy = malloc(sizeof(double) * NV * samples), *in16 = malloc(sizeof(double) * NV); u64 reps[NV];
    for (int p = 0; p < 11; p++) for (int a = 3; a < argc; a++) {
        u64 n = strtoul(argv[a], 0, 10); int id[NV], m = 0; double c, k;
        for (u64 i = 0; i < n; i++) { u32 x = elem(p, i); ((u64 *)(in[8] + 24))[i] = 2 * (u64)x + 1; ((u32 *)(in[4] + 24))[i] = x; (in[1] + 24)[i] = x; }
        for (int i = 0; i < NV; i++) if (vs[i].program == p) id[m++] = i;
        for (int j = 0; j < m; j++) { // result, warm-up, number of calls for one sample
            check(&vs[id[j]], n);
            for (reps[j] = 1; sample(&vs[id[j]], n, reps[j], &c, &k) * reps[j] * n < least; reps[j] *= 2);
        }
        for (int s = 0; s < samples; s++) for (int q = 0; q < m; q++) { // all variants in turn, each time from another first one
            int j = (q + s) % m; ns[j * samples + s] = sample(&vs[id[j]], n, reps[j], &cy[j * samples + s], &in16[j]);
        }
        for (int j = 0; j < m; j++) {
            double *t = ns + j * samples, *y = cy + j * samples; qsort(t, samples, sizeof *t, cmp); qsort(y, samples, sizeof *y, cmp);
            check(&vs[id[j]], n);
            printf("%s,%s,%lu,%lu,%.4f,%.4f,%.4f,", names[p], vs[id[j]].name, n, reps[j], t[0], t[samples / 2], t[samples - 1]);
            if (fd_insns >= 0 && in16[j] > 0) printf("%.4f,%.2f\n", y[samples / 2], 16 * in16[j]); else printf("-,-\n");
        }
        fflush(stdout);
    }
    return 0;
}
