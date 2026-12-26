// Test only, never part of a build: what C can do on the arrays of Lean. Written by the author of the rules, with AVX-512 by hand.
//   clang -O3 -march=native -DPROGRAM=max -DSLOTS=1 -I SUITE/common yardstick.c
// SLOTS=1: the input is that of a Lean `Array UInt32`, 8 bytes for each element v, with 2 v + 1; compaction gives such an array too, in a
// new allocation with room for n, as Lean's. SLOTS=0: 32-bit words, for max, sum and xor, which have no expert C in the suite.
// The harness, the inputs and the digests are those of native-benchmarks (common.h), so all digests can be compared with Lean's.
#include "common.h"
#include <immintrin.h>

enum { compaction, pipeline, max, sum, xor };
#define P (PROGRAM)
#if SLOTS
typedef u64 word;
#define BOX(v) (2 * (u64)(u32)(v) + 1)
#else
typedef u32 word;
#define BOX(v) ((u32)(v))
#endif
typedef __m512i vec;
#define LANES (64 / sizeof(word))
#define LOAD(p) _mm512_loadu_si512(p)
#define EACH for (int k = 0; k < 8; k++)

static u64 N, M, OUT;
static word *IN, *RES;

static void setup(u64 n, u64 k) {
    N = n; M = 0; RES = 0; IN = xmalloc(n * sizeof(word));
    for (u64 i = 0; i < n; i++) IN[i] = BOX(rnd(k, i));
}
static u64 digest(void) {
    if (P != compaction) return OUT;
    u64 h = dig(DIG0, M);
    for (u64 i = 0; i < M; i++) h = dig(h, (u32)(RES[i] >> SLOTS));
    return h;
}
static void teardown(void) { free(RES); free(IN); }

// Eight accumulators, each of them one instruction with the load in it. A slot is 2 v + 1, so max and xor of slots are those of the values
// with one shift at the end, and the sum of the slots is twice the sum and one for each element.
static u64 fold(const word *p, u64 n) {
    vec a[8]; u64 i = 0, r = 0;
    EACH a[k] = _mm512_setzero_si512();
#if SLOTS
#define STEP(k) a[k] = P == max ? _mm512_max_epu64(a[k], LOAD(p + i + k * LANES)) : \
    P == xor ? _mm512_xor_si512(a[k], LOAD(p + i + k * LANES)) : _mm512_add_epi64(a[k], LOAD(p + i + k * LANES))
#else
#define WIDE(k) _mm512_cvtepu32_epi64(_mm256_loadu_si256((const __m256i *)(p + i + k * LANES / 2)))
#define STEP(k) a[k] = P == max ? _mm512_max_epu32(a[k], LOAD(p + i + k * LANES)) : \
    P == xor ? _mm512_xor_si512(a[k], LOAD(p + i + k * LANES)) : _mm512_add_epi64(a[k], WIDE(k))
#endif
    const u64 d = 8 * (P == sum ? 8 : LANES);
    for (; i + d <= n; i += d) { STEP(0); STEP(1); STEP(2); STEP(3); STEP(4); STEP(5); STEP(6); STEP(7); }
    for (int w = 4; w; w /= 2)
        for (int k = 0; k < w; k++)
            a[k] = P == max ? (SLOTS ? _mm512_max_epu64(a[k], a[k + w]) : _mm512_max_epu32(a[k], a[k + w])) :
                P == xor ? _mm512_xor_si512(a[k], a[k + w]) : _mm512_add_epi64(a[k], a[k + w]);
    for (; i + d / 8 <= n; i += d / 8) STEP(0);
    if (P == sum) r = (u64)_mm512_reduce_add_epi64(a[0]);
    else {
        u64 t[8]; _mm512_storeu_si512(t, a[0]);
        EACH if (SLOTS) r = P == max ? (t[k] > r ? t[k] : r) : r ^ t[k];
             else { u32 x = (u32)t[k], y = (u32)(t[k] >> 32), q = (u32)r; r = P == max ? (x > y ? (x > q ? x : q) : (y > q ? y : q)) : q ^ x ^ y; }
    }
    for (; i < n; i++) r = P == max ? (p[i] > r ? p[i] : r) : P == xor ? r ^ p[i] : r + p[i];
    if (!SLOTS) return r;
    return P == sum ? (r - n) >> 1 : r >> 1;
}

#if SLOTS
// (3 x + 1) where bits 0 or 2 of it are set, xor its shift by 7: all on 64 bits, with the upper bits cleared once.
static u64 piped(const word *p, u64 n) {
    const vec five = _mm512_set1_epi64(5), low = _mm512_set1_epi64(0xffffffffLL);
    vec a[4]; u64 i = 0, r;
    for (int k = 0; k < 4; k++) a[k] = _mm512_setzero_si512();
#define PIPE(k) { \
    vec s = LOAD(p + i + 8 * k), h = _mm512_srli_epi64(s, 1); \
    vec x = _mm512_and_si512(_mm512_add_epi64(s, h), low);  /* 2 x + 1 + x */ \
    a[k] = _mm512_mask_add_epi64(a[k], _mm512_test_epi64_mask(x, five), a[k], _mm512_xor_si512(x, _mm512_srli_epi64(x, 7))); }
    for (; i + 32 <= n; i += 32) { PIPE(0) PIPE(1) PIPE(2) PIPE(3) }
    for (; i + 8 <= n; i += 8) PIPE(0)
    r = (u64)_mm512_reduce_add_epi64(_mm512_add_epi64(_mm512_add_epi64(a[0], a[1]), _mm512_add_epi64(a[2], a[3])));
    for (; i < n; i++) { u32 x = (u32)(p[i] >> 1) * 3 + 1; if (x & 5) r += x ^ (x >> 7); }
    return r;
}

// Slots that are 1 modulo 3 hold a multiple of 3. One pass: the allocation has room for all.
static u64 kept(const word *p, u64 n, word *out) {
    const u64 inv = 0xaaaaaaaaaaaaaaabULL, most = 0x5555555555555555ULL;
    const vec vi = _mm512_set1_epi64((i64)inv), vm = _mm512_set1_epi64((i64)most);
    word *o = out; u64 i = 0;
#define KEEP(k) { \
    vec s = LOAD(p + i + 8 * k); __mmask8 m = _mm512_cmple_epu64_mask(_mm512_mullo_epi64(_mm512_srli_epi64(s, 1), vi), vm); \
    _mm512_storeu_si512(o, _mm512_maskz_compress_epi64(m, s)); o += __builtin_popcount(m); }
    for (; i + 32 <= n; i += 32) { KEEP(0) KEEP(1) KEEP(2) KEEP(3) }
    for (; i < n; i++) { *o = p[i]; o += (p[i] >> 1) * inv <= most; }
    return (u64)(o - out);
}
#endif

static void run(void) {
#if SLOTS
    if (P == compaction) { RES = xmalloc(N * 8 + 64); M = kept(IN, N, RES); return; }
    if (P == pipeline) { OUT = piped(IN, N); return; }
#endif
    OUT = fold(IN, N);
}
