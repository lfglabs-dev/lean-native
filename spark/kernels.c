// The kernels in C. FORM 0: plain C on Lean's slots, 1: by hand on slots, 2: plain C on the elements' own width, 3: by hand on that width.
typedef unsigned long u64; typedef unsigned u32; typedef unsigned char u8;
#include <arm_neon.h>
#ifdef __ARM_FEATURE_SVE
#include <arm_sve.h>
#define SVE 1
#else
#define SVE 0
#endif
enum { compaction, pipeline, max, sum, xor, map, bytes, squares, tenths, thirds, odd };
#define P (PROGRAM)
#if FORM < 2
typedef u64 word;
#define UN(s) ((u32)((s) >> 1))
#define BOX(v) (2 * (u64)(u32)(v) + 1)
#else
#if PROGRAM == 6
typedef u8 word;
#else
typedef u32 word;
#endif
#define UN(s) (s)
#define BOX(v) (v)
#endif
#define INV 0xaaaaaaaaaaaaaaabUL
#define MOST 0x5555555555555555UL
#if FORM == 0 || FORM == 2
u64 kernel(const word *restrict p, u64 n, word *restrict o) {
#if PROGRAM == 0
    word *q = o; for (u64 i = 0; i < n; i++) if (UN(p[i]) % 3 == 0) *q++ = p[i]; return q - o;
#elif PROGRAM == 1
    u64 a = 0; for (u64 i = 0; i < n; i++) { u32 x = UN(p[i]) * 3 + 1; if (x & 5) a += x ^ (x >> 7); } return a;
#elif PROGRAM == 2
    u32 a = 0; for (u64 i = 0; i < n; i++) { u32 x = UN(p[i]); a = x > a ? x : a; } return a;
#elif PROGRAM == 3
    u64 a = 0; for (u64 i = 0; i < n; i++) a += UN(p[i]); return a;
#elif PROGRAM == 4
    u32 a = 0; for (u64 i = 0; i < n; i++) a ^= UN(p[i]); return a;
#elif PROGRAM == 7
    u64 a = 0; for (u64 i = 0; i < n; i++) { u64 x = UN(p[i]); a += x * x; } return a;
#elif PROGRAM == 8
    u64 a = 0; for (u64 i = 0; i < n; i++) a += UN(p[i]) / 10; return a;
#elif PROGRAM == 9
    u64 a = 0; for (u64 i = 0; i < n; i++) { u32 x = UN(p[i]); if (x % 3 == 0) a += x; } return a;
#elif PROGRAM == 10
    word *q = o; for (u64 i = 0; i < n; i++) if (UN(p[i]) & 1) *q++ = p[i]; return q - o;
#elif PROGRAM == 5
    for (u64 i = 0; i < n; i++) o[i] = BOX(UN(p[i]) + 1); return n;
#else
    u32 a = 0; for (u64 i = 0; i < n; i++) a += UN(p[i]); return a;
#endif
}
#elif PROGRAM > 6
#error none
#elif FORM == 1
// by hand on slots of 8 bytes
#define L(k) vld1q_u64(p + i + 2 * (k))
#define EACH(M) M(0) M(1) M(2) M(3) M(4) M(5) M(6) M(7)
#define KEEP4(M) M(0) M(1) M(2) M(3)
u64 kernel(const word *restrict p, u64 n, word *restrict o) {
    u64 i = 0, r = 0;
#if PROGRAM == 0 && SVE
    // the slot 2 x + 1 as one product: s * inv = 2 q + inv + ..., so the test stays on x
    const svbool_t t = svptrue_pat_b64(SV_VL2); word *q = o;
#define M(k) { svuint64_t s = svld1_u64(t, p + i + 2 * (k)); svbool_t m = svcmple_n_u64(t, svmul_n_u64_x(t, svlsr_n_u64_x(t, s, 1), INV), MOST); \
    svst1_u64(t, q, svcompact_u64(m, s)); q += svcntp_b64(t, m); }
    for (; i + 8 <= n; i += 8) { KEEP4(M) }
    for (; i < n; i++) { *q = p[i]; q += (p[i] >> 1) * INV <= MOST; }
    return q - o;
#elif PROGRAM == 0
    word *q = o; const u32 inv = 0xaaaaaaab, most = 0x55555555;
#define M(k) { u32 x = UN(p[i + k]); *q = p[i + k]; q += x * inv <= most; }
    for (; i + 8 <= n; i += 8) { EACH(M) }
    for (; i < n; i++) { M(0) }
    return q - o;
#elif PROGRAM == 1
    // two vectors of slots become one of 32-bit words: SHRN of the pair, UZP1 and USHR
    uint64x2_t s0 = vdupq_n_u64(0), s1 = s0, s2 = s0, s3 = s0; const uint32x4_t three = vdupq_n_u32(3), five = vdupq_n_u32(5);
#define M(k) { uint32x4_t x = vshrn_high_n_u64(vshrn_n_u64(L(2 * k), 1), L(2 * k + 1), 1), a = vdupq_n_u32(1); \
    a = vmlaq_u32(a, x, three); s##k = vpadalq_u32(s##k, vandq_u32(veorq_u32(a, vshrq_n_u32(a, 7)), vtstq_u32(a, five))); }
    for (; i + 16 <= n; i += 16) { KEEP4(M) }
    r = vaddvq_u64(vaddq_u64(vaddq_u64(s0, s1), vaddq_u64(s2, s3)));
    for (; i < n; i++) { u32 x = UN(p[i]) * 3 + 1; if (x & 5) r += x ^ (x >> 7); }
    return r;
#elif PROGRAM == 5
    const uint64x2_t two = vdupq_n_u64(2), mask = vdupq_n_u64(0x1ffffffffUL);
#define M(k) vst1q_u64(o + i + 2 * (k), vandq_u64(vaddq_u64(L(k), two), mask));
    for (; i + 16 <= n; i += 16) { EACH(M) }
    for (; i < n; i++) o[i] = BOX(UN(p[i]) + 1);
    return n;
#else
    uint64x2_t a0 = vdupq_n_u64(0), a1 = a0, a2 = a0, a3 = a0, a4 = a0, a5 = a0, a6 = a0, a7 = a0;
#if PROGRAM == 2 && SVE
    const svbool_t t = svptrue_pat_b64(SV_VL2);
    svuint64_t b0 = svdup_u64(0), b1 = b0, b2 = b0, b3 = b0, b4 = b0, b5 = b0, b6 = b0, b7 = b0;
#define M(k) b##k = svmax_u64_x(t, b##k, svld1_u64(t, p + i + 2 * (k)));
#elif PROGRAM == 2
    // the slots are below 2^33: a maximum on the bits of 32-bit lanes needs v alone, so shift first
    uint32x4_t b0 = vdupq_n_u32(0), b1 = b0, b2 = b0, b3 = b0;
#define N(k) b##k = vmaxq_u32(b##k, vshrn_high_n_u64(vshrn_n_u64(L(2 * k), 1), L(2 * k + 1), 1));
#define M(k)
#elif PROGRAM == 4
#define M(k) a##k = veorq_u64(a##k, L(k));
#else
#define M(k) a##k = vaddq_u64(a##k, L(k));
#endif
#if PROGRAM == 2 && !SVE
    for (; i + 16 <= n; i += 16) { KEEP4(N) }
#else
    for (; i + 16 <= n; i += 16) { EACH(M) }
#endif
#if PROGRAM == 2 && SVE
    b0 = svmax_u64_x(t, svmax_u64_x(t, svmax_u64_x(t, b0, b1), svmax_u64_x(t, b2, b3)), svmax_u64_x(t, svmax_u64_x(t, b4, b5), svmax_u64_x(t, b6, b7)));
    r = svmaxv_u64(t, b0); for (; i < n; i++) r = p[i] > r ? p[i] : r;
    return r >> 1;
#elif PROGRAM == 2
    r = vmaxvq_u32(vmaxq_u32(vmaxq_u32(b0, b1), vmaxq_u32(b2, b3))); for (; i < n; i++) r = UN(p[i]) > r ? UN(p[i]) : r;
    return r;
#elif PROGRAM == 4
    a0 = veorq_u64(veorq_u64(veorq_u64(a0, a1), veorq_u64(a2, a3)), veorq_u64(veorq_u64(a4, a5), veorq_u64(a6, a7)));
    r = a0[0] ^ a0[1]; for (; i < n; i++) r ^= p[i];
    return r >> 1;
#else
    r = vaddvq_u64(vaddq_u64(vaddq_u64(vaddq_u64(a0, a1), vaddq_u64(a2, a3)), vaddq_u64(vaddq_u64(a4, a5), vaddq_u64(a6, a7))));
    for (; i < n; i++) r += p[i];
    return P == sum ? (r - n) >> 1 : (u32)((r - n) >> 1);
#endif
#endif
}
#else
// by hand on the elements' own width; compaction and pipeline are the loops of native-benchmarks (expert.c), one thread
u64 kernel(const word *restrict p, u64 n, word *restrict o) {
    u64 i = 0, r = 0;
#define KEEP4(M) M(0) M(1) M(2) M(3)
#if PROGRAM == 0 && SVE
    word *q = o; const u64 w = svcntw(); const svbool_t t = svptrue_b32();
#define M(k) { svuint32_t v = svld1_u32(t, p + i + (k) * w); svbool_t m = svcmple_n_u32(t, svmul_n_u32_x(t, v, 0xaaaaaaabu), 0x55555555u); \
    svst1_u32(t, q, svcompact_u32(m, v)); q += svcntp_b32(t, m); }
    for (; i + 4 * w <= n; i += 4 * w) { KEEP4(M) }
    for (; i < n; i++) if (p[i] * 0xaaaaaaabu <= 0x55555555u) *q++ = p[i];
    return q - o;
#elif PROGRAM == 0
#error none
#elif PROGRAM == 1
    uint32x4_t three = vdupq_n_u32(3), one = vdupq_n_u32(1), five = vdupq_n_u32(5);
    uint64x2_t s0 = vdupq_n_u64(0), s1 = s0, s2 = s0, s3 = s0;
#define M(k) { uint32x4_t x = vld1q_u32(p + i + 4 * k), a = one, m, c; \
    __asm__("mla %0.4s, %1.4s, %2.4s" : "+w"(a) : "w"(x), "w"(three)); __asm__("cmtst %0.4s, %1.4s, %2.4s" : "=w"(m) : "w"(a), "w"(five)); \
    c = vandq_u32(veorq_u32(a, vshrq_n_u32(a, 7)), m); s##k = vpadalq_u32(s##k, c); }
    for (; i + 16 <= n; i += 16) { KEEP4(M) }
    r = vaddvq_u64(vaddq_u64(vaddq_u64(s0, s1), vaddq_u64(s2, s3)));
    for (; i < n; i++) { u32 a = p[i] * 3 + 1; if (a & 5) r += a ^ (a >> 7); }
    return r;
#elif PROGRAM == 3
    uint64x2_t s0 = vdupq_n_u64(0), s1 = s0, s2 = s0, s3 = s0;
#define M(k) s##k = vpadalq_u32(s##k, vld1q_u32(p + i + 4 * k));
    for (; i + 16 <= n; i += 16) { KEEP4(M) }
    r = vaddvq_u64(vaddq_u64(vaddq_u64(s0, s1), vaddq_u64(s2, s3)));
    for (; i < n; i++) r += p[i];
    return r;
#elif PROGRAM == 5
#define M(k) vst1q_u32(o + i + 4 * k, vaddq_u32(vld1q_u32(p + i + 4 * k), vdupq_n_u32(1)));
    for (; i + 16 <= n; i += 16) { KEEP4(M) }
    for (; i < n; i++) o[i] = p[i] + 1;
    return n;
#elif PROGRAM == 6
    uint32x4_t s0 = vdupq_n_u32(0), s1 = s0, s2 = s0, s3 = s0;
#define M(k) s##k = vpadalq_u16(s##k, vpaddlq_u8(vld1q_u8(p + i + 16 * k)));
    for (; i + 64 <= n; i += 64) { KEEP4(M) }
    r = vaddvq_u32(vaddq_u32(vaddq_u32(s0, s1), vaddq_u32(s2, s3)));
    for (; i < n; i++) r += p[i];
    return (u32)r;
#else
    uint32x4_t s0 = vdupq_n_u32(0), s1 = s0, s2 = s0, s3 = s0;
#define M(k) s##k = (P == max ? vmaxq_u32 : veorq_u32)(s##k, vld1q_u32(p + i + 4 * k));
    for (; i + 16 <= n; i += 16) { KEEP4(M) }
    s0 = (P == max ? vmaxq_u32 : veorq_u32)((P == max ? vmaxq_u32 : veorq_u32)(s0, s1), (P == max ? vmaxq_u32 : veorq_u32)(s2, s3));
    for (int k = 0; k < 4; k++) { u32 x = s0[k]; r = P == max ? (x > r ? x : r) : r ^ x; }
    for (; i < n; i++) r = P == max ? (p[i] > r ? p[i] : r) : r ^ p[i];
    return r;
#endif
}
#endif
