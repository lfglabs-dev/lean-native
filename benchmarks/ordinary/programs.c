/* Expert C counterparts of benchmarks/ordinary/programs/<name>.lean.
   Measurement data only: never linked into a Lean program.
   Build one with -DP_<name>; -DV2 selects the second variant. */
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef uint32_t u32;
typedef uint8_t u8;

static inline u64 next(u64 s) { return s * 6364136223846793005ULL + 1442695040888963407ULL; }

static void *xmalloc(size_t n) {
  void *p = malloc(n ? n : 1);
  if (!p) abort();
  return p;
}
static void *xcalloc(size_t n, size_t s) {
  void *p = calloc(n ? n : 1, s);
  if (!p) abort();
  return p;
}
static void *xrealloc(void *q, size_t n) {
  void *p = realloc(q, n ? n : 1);
  if (!p) abort();
  return p;
}

typedef struct { char *p; size_t len, cap; } Buf;
static inline void buf_add(Buf *b, const char *s, size_t n) {
  if (b->len + n > b->cap) {
    b->cap = (b->len + n) * 2 + 64;
    b->p = xrealloc(b->p, b->cap);
  }
  memcpy(b->p + b->len, s, n);
  b->len += n;
}
static inline void buf_ch(Buf *b, char c) { buf_add(b, &c, 1); }
static inline size_t utoa_(u64 v, char *out) {
  char t[24];
  size_t n = 0;
  do { t[n++] = (char)('0' + v % 10); v /= 10; } while (v);
  for (size_t i = 0; i < n; i++) out[i] = t[n - 1 - i];
  return n;
}
static inline void buf_num(Buf *b, u64 v) {
  char t[24];
  buf_add(b, t, utoa_(v, t));
}

/* ------------------------------------------------------------------ */
#if defined(P_wordcount)
typedef struct { const char *s; u32 len; u64 count; } Slot;
static inline u64 hstr(const char *s, size_t n) {
  u64 h = 1469598103934665603ULL;
  for (size_t i = 0; i < n; i++) h = (h ^ (u8)s[i]) * 1099511628211ULL;
  return h;
}
static void run(u64 n, u64 r) {
  Buf text = {xmalloc(64), 0, 64};  // never null: n may be 0
  u64 s = 42;
  for (u64 i = 0; i < n; i++) {
    s = next(s);
    if (i) buf_ch(&text, ' ');
    buf_ch(&text, 'w');
    buf_num(&text, (s >> 33) % 5000);
  }
  u64 total = 0;
  size_t cap = 1 << 14;
  Slot *t = xmalloc(cap * sizeof *t);
  for (u64 k = 0; k < r; k++) {
    memset(t, 0, cap * sizeof *t);
    u64 size = 0;
    const char *p = text.p, *end = p + text.len;
    while (p < end) {
#ifdef V2
      const char *q = memchr(p, ' ', (size_t)(end - p));
      if (!q) q = end;
      u64 h = hstr(p, (size_t)(q - p));
#else
      u64 h = 1469598103934665603ULL;
      const char *q = p;
      while (q < end && *q != ' ') h = (h ^ (u8)*q++) * 1099511628211ULL;
#endif
      u32 len = (u32)(q - p);
      if (len) {
        size_t i = h & (cap - 1);
        while (t[i].s && !(t[i].len == len && !memcmp(t[i].s, p, len))) i = (i + 1) & (cap - 1);
        if (!t[i].s) { t[i].s = p; t[i].len = len; size++; }
        t[i].count++;
      }
      p = q + 1;
    }
    u64 score = 0, best = 0;
    for (size_t i = 0; i < cap; i++)
      if (t[i].s) {
        score += t[i].count * t[i].len;
        if (t[i].count > best) best = t[i].count;
      }
    total += score + best + size;
  }
  printf("wordcount %llu\n", (unsigned long long)total);
}

/* ------------------------------------------------------------------ */
#elif defined(P_json_parse)
typedef struct Json Json;
struct Json { u32 kind, len; u64 num; const char *str; const char *key; u32 klen; Json *child, *sib; };
enum { JNULL, JFALSE, JTRUE, JNUM, JSTR, JARR, JOBJ };
static Json *arena;
static size_t used;
static const u8 *B;
static size_t N;
static inline size_t skip(size_t i) {
  while (i < N && (B[i] == ' ' || B[i] == '\n')) i++;
  return i;
}
static Json *value(size_t *ip) {
  size_t i = skip(*ip);
  Json *j = &arena[used++];
  memset(j, 0, sizeof *j);
  if (i >= N) { *ip = i; return j; }
  u8 c = B[i];
  if (c == '"') {
    size_t a = ++i;
    while (i < N && B[i] != '"') i++;
    j->kind = JSTR;
    j->str = (const char *)B + a;
    j->len = (u32)(i - a);
    i++;
  } else if (c == '[' || c == '{') {
    j->kind = c == '[' ? JARR : JOBJ;
    u8 close = c == '[' ? ']' : '}';
    Json **tail = &j->child;
    i++;
    for (;;) {
      i = skip(i);
      if (i >= N) break;
      if (B[i] == close) { i++; break; }
      if (B[i] == ',') { i++; continue; }
      const char *key = NULL;
      u32 klen = 0;
      if (close == '}') {
        size_t a = ++i;
        while (i < N && B[i] != '"') i++;
        key = (const char *)B + a;
        klen = (u32)(i - a);
        i = skip(i + 1) + 1;
      }
      Json *v = value(&i);
      v->key = key;
      v->klen = klen;
      *tail = v;
      tail = &v->sib;
    }
  } else if (c == 't') { j->kind = JTRUE; i += 4; }
  else if (c == 'f') { j->kind = JFALSE; i += 5; }
  else if (c == 'n') { i += 4; }
  else {
    u64 v = 0;
    while (i < N && B[i] >= '0' && B[i] <= '9') v = v * 10 + (B[i++] - '0');
    j->kind = JNUM;
    j->num = v;
  }
  *ip = i;
  return j;
}
static u64 total_(const Json *j) {
  switch (j->kind) {
  case JNULL: return 1;
  case JFALSE: return 2;
  case JTRUE: return 3;
  case JNUM: return j->num;
  case JSTR: return j->len;
  default: {
    u64 a = 0;
    for (const Json *c = j->child; c; c = c->sib) a += c->klen + total_(c);
    return a;
  }
  }
}
/* second variant: the tree as one preorder array, each node knowing where its subtree ends */
typedef struct { u32 kind, len, klen, end; u64 num; const char *str, *key; } Node;
static Node *nodes;
static u32 node_count;
static u32 flat(size_t *ip) {
  size_t i = skip(*ip);
  u32 at = node_count++;
  Node *j = &nodes[at];
  *j = (Node){0};
  if (i < N) {
    u8 c = B[i];
    if (c == '"') {
      size_t a = ++i;
      while (i < N && B[i] != '"') i++;
      j->kind = JSTR;
      j->str = (const char *)B + a;
      j->len = (u32)(i - a);
      i++;
    } else if (c == '[' || c == '{') {
      j->kind = c == '[' ? JARR : JOBJ;
      u8 close = c == '[' ? ']' : '}';
      i++;
      for (;;) {
        i = skip(i);
        if (i >= N) break;
        if (B[i] == close) { i++; break; }
        if (B[i] == ',') { i++; continue; }
        const char *key = NULL;
        u32 klen = 0;
        if (close == '}') {
          size_t a = ++i;
          while (i < N && B[i] != '"') i++;
          key = (const char *)B + a;
          klen = (u32)(i - a);
          i = skip(i + 1) + 1;
        }
        u32 v = flat(&i);
        nodes[v].key = key;
        nodes[v].klen = klen;
      }
    } else if (c == 't') { j->kind = JTRUE; i += 4; }
    else if (c == 'f') { j->kind = JFALSE; i += 5; }
    else if (c == 'n') { i += 4; }
    else {
      u64 v = 0;
      while (i < N && B[i] >= '0' && B[i] <= '9') v = v * 10 + (B[i++] - '0');
      j->kind = JNUM;
      j->num = v;
    }
  }
  j->end = node_count;
  *ip = i;
  return at;
}
static u64 total_flat(void) {
  u64 a = 0;
  for (u32 k = 0; k < node_count; k++) {
    const Node *j = &nodes[k];
    a += j->klen;
    switch (j->kind) {
    case JNULL: a += 1; break;
    case JFALSE: a += 2; break;
    case JTRUE: a += 3; break;
    case JNUM: a += j->num; break;
    case JSTR: a += j->len; break;
    default: break;
    }
  }
  return a;
}
static void run(u64 n, u64 r) {
  Buf d = {0};
#define LIT(s) buf_add(&d, s, sizeof s - 1)
  buf_ch(&d, '[');
  for (u64 i = 0; i < n; i++) {
    if (i) buf_ch(&d, ',');
    LIT("{\"id\": "); buf_num(&d, i);
    LIT(", \"name\": \"item"); buf_num(&d, i % 97);
    LIT("\", \"tags\": [1, 22, 333], \"ok\": ");
    if (i % 3 == 0) LIT("true"); else LIT("false");
    buf_ch(&d, '}');
  }
  buf_ch(&d, ']');
  B = (const u8 *)d.p;
  N = d.len;
  arena = xmalloc((n * 10 + 16) * sizeof *arena);
  nodes = xmalloc((n * 10 + 16) * sizeof *nodes);
  u64 sum = 0;
  for (u64 k = 0; k < r; k++) {
    size_t i = 0;
    used = 0;
#ifdef V2
    node_count = 0;
    flat(&i);
    sum += total_flat();
#else
    sum += total_(value(&i));
#endif
  }
  printf("json %zu %llu\n", N, (unsigned long long)sum);
}

/* ------------------------------------------------------------------ */
#elif defined(P_hashmap_churn)
static inline u64 mix(u64 k) { return (k * 0x9E3779B97F4A7C15ULL) >> 20; }
typedef struct { u64 k, v; u8 st; } E;
static u64 churn(u64 n, u64 seed, E *t, size_t mask) {
  memset(t, 0, (mask + 1) * sizeof *t);
  u64 s = seed, hits = 0, size = 0, keys = n / 4 + 1;
  for (u64 i = 0; i < n; i++) {
    s = next(s);
    u64 k = (s >> 33) % keys, op = (s >> 20) % 4;
#ifdef V2
    size_t h = k & mask;
#else
    size_t h = mix(k) & mask;
#endif
    while (t[h].st && t[h].k != k) h = (h + 1) & mask;
    if (op == 0) {
      if (t[h].st == 1) { t[h].st = 2; size--; }
    } else if (op == 1) {
      if (t[h].st == 1) hits += t[h].v % 1000; else hits += 1;
    } else {
      if (t[h].st != 1) { size++; t[h].st = 1; t[h].k = k; }
      t[h].v = i;
    }
  }
  u64 sum = hits + size;
  for (size_t i = 0; i <= mask; i++)
    if (t[i].st == 1) sum += t[i].k + t[i].v;
  return sum;
}
static void run(u64 n, u64 r) {
  size_t cap = 16;
  while (cap < 2 * (n / 4 + 1)) cap *= 2;
  E *t = xmalloc(cap * sizeof *t);
  u64 total = 0;
  for (u64 i = 0; i < r; i++) total += churn(n, i + 7, t, cap - 1);
  printf("hashmap %llu\n", (unsigned long long)total);
}

/* ------------------------------------------------------------------ */
#elif defined(P_bst_insert)
#ifdef V2
typedef struct Node { u64 key, count; struct Node *l, *r; } Node;
#define REF Node *
#define NIL NULL
#define AT(x) (x)
#else
typedef struct { u64 key; u32 l, r, count; } Node;
#define REF u32
#define NIL 0
#define AT(x) (&pool[x])
#endif
static u64 run1(u64 n, u64 seed, Node *pool) {
  REF root = NIL;
  u32 used = 1;
  u64 s = seed;
  for (u64 i = 0; i < n; i++) {
    s = next(s);
    u64 k = (s >> 33) % (n + 1);
    REF *p = &root;
    while (*p != NIL) {
      Node *x = AT(*p);
      if (k < x->key) p = &x->l;
      else if (x->key < k) p = &x->r;
      else { x->count++; goto done; }
    }
#ifdef V2
    Node *x = &pool[used++];
    *p = x;
#else
    Node *x = &pool[used];
    *p = used++;
#endif
    x->key = k; x->count = 1; x->l = NIL; x->r = NIL;
  done:;
  }
  u64 sum = used - 1;
  for (u64 i = 0; i < n; i++) {
    REF c = root;
    u64 d = 0;
    while (c != NIL) {
      Node *x = AT(c);
      if (i < x->key) c = x->l;
      else if (x->key < i) c = x->r;
      else { d += x->count * 100; break; }
      d++;
    }
    sum += d;
  }
  return sum;
}
static void run(u64 n, u64 r) {
  Node *pool = xmalloc((n + 2) * sizeof *pool);
  u64 total = 0;
  for (u64 i = 0; i < r; i++) total += run1(n, i + 3, pool);
  printf("bst %llu\n", (unsigned long long)total);
}

/* ------------------------------------------------------------------ */
#elif defined(P_string_builder)
static void run(u64 n, u64 r) {
  u64 len = 0, h = 0;
  Buf b = {0};
  for (u64 k = 0; k < r; k++) {
    b.len = 0;
    for (u64 i = 0; i < n; i++) {
#ifdef V2
      char t[48];
      int m = snprintf(t, sizeof t, "item %llu, ", (unsigned long long)((i * 7 + k) % 100003));
      buf_add(&b, t, (size_t)m);
#else
      buf_add(&b, "item ", 5);
      buf_num(&b, (i * 7 + k) % 100003);
      buf_add(&b, ", ", 2);
#endif
      if (i % 16 == 15) buf_ch(&b, '\n');
    }
    u64 c = 1469598103934665603ULL;
    for (size_t i = 0; i < b.len; i++) c = (c ^ (u8)b.p[i]) * 1099511628211ULL;
    len += b.len;
    h += c;
  }
  printf("strings %llu %llu\n", (unsigned long long)len, (unsigned long long)h);
}

/* ------------------------------------------------------------------ */
#elif defined(P_kmeans)
/* built with -ffp-contract=off so that results equal Lean's bit for bit */
static double *points(u64 n, u64 seed) {
  double *a = xmalloc(n * sizeof *a);
  u64 s = seed;
  for (u64 i = 0; i < n; i++) { s = next(s); a[i] = (double)(s >> 40) / 16777216.0; }
  return a;
}
static void run(u64 n, u64 r) {
  enum { K = 8 };
  double *xs = points(n, 11), *ys = points(n, 23);
  u64 acc = 0;
  for (u64 q = 0; q < r; q++) {
    double cx[K], cy[K];
    u64 counts[K] = {0};
    for (int j = 0; j < K; j++) {
      cx[j] = ((double)j + 0.5) / K;
      cy[j] = ((double)((j * 3) % K) + 0.5) / K;
    }
    for (int it = 0; it < 10; it++) {
      double sx[K] = {0}, sy[K] = {0};
      memset(counts, 0, sizeof counts);
      for (u64 i = 0; i < n; i++) {
        double x = xs[i], y = ys[i];
        int best = 0;
        double bd = 1.0e30;
#ifdef V2
        double d[K];
        for (int j = 0; j < K; j++) {
          double dx = x - cx[j], dy = y - cy[j];
          d[j] = dx * dx + dy * dy;
        }
        for (int j = 0; j < K; j++)
          if (d[j] < bd) { best = j; bd = d[j]; }
#else
        for (int j = 0; j < K; j++) {
          double dx = x - cx[j], dy = y - cy[j];
          double d = dx * dx + dy * dy;
          if (d < bd) { best = j; bd = d; }
        }
#endif
        sx[best] += x;
        sy[best] += y;
        counts[best]++;
      }
      for (int j = 0; j < K; j++)
        if (counts[j] > 0) {
          cx[j] = sx[j] / (double)counts[j];
          cy[j] = sy[j] / (double)counts[j];
        }
    }
    for (int j = 0; j < K; j++)
      acc = acc * 31 + (u64)(cx[j] * 1000000.0) + (u64)(cy[j] * 1000000.0) + counts[j];
  }
  printf("kmeans %llu\n", (unsigned long long)acc);
}

/* ------------------------------------------------------------------ */
#elif defined(P_prefix_sums)
static void run(u64 n, u64 r) {
  u64 *a = xmalloc(n * sizeof *a), *p = xmalloc((n + 1) * sizeof *p);
  for (u64 i = 0; i < n; i++) a[i] = (i * 7919 + 13) % 1000;
  u64 total = 0;
  for (u64 k = 0; k < r; k++) {
    u64 s = 0;
    p[0] = 0;
    for (u64 i = 0; i < n; i++) { s += a[i]; p[i + 1] = s; }
#ifdef V2
    /* the two indices advance by constant steps: no division per query */
    u64 m = n + 1, lo = k % m, step = 31 % m, w = 0;
    for (u64 i = 0; i < n; i++) {
      u64 hi = lo + w;
      while (hi >= m) hi -= m;
      if (lo <= hi) total += p[hi] - p[lo];
      lo += step;
      if (lo >= m) lo -= m;
      if (++w == 1000) w = 0;
    }
#else
    for (u64 i = 0; i < n; i++) {
      u64 lo = (i * 31 + k) % (n + 1), hi = (lo + i % 1000) % (n + 1);
      if (lo <= hi) total += p[hi] - p[lo];
    }
#endif
    total += p[n];
  }
  printf("prefix %llu\n", (unsigned long long)total);
}

/* ------------------------------------------------------------------ */
#elif defined(P_state_monad)
static void run(u64 n, u64 r) {
  u64 *st = xmalloc((n + 1) * sizeof *st);
  u64 total = 0;
  for (u64 k = 0; k < r; k++) {
    size_t sp = 0;
    u64 acc = k, ex = 0;
#define POP() (sp ? st[--sp] : 1)
#if defined(V2) && !defined(SAME_LOOP)
    for (u64 i = 0; i < n; i += 5) {
      u64 m = n - i;
      st[sp++] = i;
      if (m > 1) st[sp++] = 3;
      if (m > 2) { u64 a = POP(), b = POP(); st[sp++] = a * b + 1; }
      if (m > 3) acc += POP();
      if (m > 4) ex++;
    }
#else
    for (u64 i = 0; i < n; i++) {
      switch (i % 5) {
      case 0: st[sp++] = i; break;
      case 1: st[sp++] = 3; break;
      case 2: { u64 a = POP(), b = POP(); st[sp++] = a * b + 1; break; }
      case 3: acc += POP(); break;
      default: ex++;
      }
    }
#endif
    total += acc + ex + sp;
  }
  printf("state %llu\n", (unsigned long long)total);
}

/* ------------------------------------------------------------------ */
#elif defined(P_records)
typedef struct { u64 id, balance; u32 visits; u8 active; } Account;
static void run(u64 n, u64 r) {
#ifdef V2
  u64 *bal = xmalloc(n * sizeof *bal);
  u32 *vis = xcalloc(n, sizeof *vis);
  u8 *act = xmalloc(n);
  for (u64 i = 0; i < n; i++) { bal[i] = i * 37 % 1000; act[i] = i % 5 != 0; }
  for (u64 d = 0; d < r; d++)
    for (u64 i = 0; i < n; i++) {
      if (act[i]) {
        act[i] = (bal[i] + d) % 101 != 0;
        bal[i] += (i + d) % 17;
        vis[i]++;
      } else if ((i + d) % 13 == 0) act[i] = 1;
    }
  u64 total = 0;
  for (u64 i = 0; i < n; i++) total += bal[i] + vis[i] + act[i];
#else
  Account *a = xmalloc(n * sizeof *a);
  for (u64 i = 0; i < n; i++) a[i] = (Account){i, i * 37 % 1000, 0, i % 5 != 0};
  for (u64 d = 0; d < r; d++)
    for (u64 i = 0; i < n; i++) {
      Account *x = &a[i];
      if (x->active) {
        x->active = (x->balance + d) % 101 != 0;
        x->balance += (x->id + d) % 17;
        x->visits++;
      } else if ((x->id + d) % 13 == 0) x->active = 1;
    }
  u64 total = 0;
  for (u64 i = 0; i < n; i++) total += a[i].balance + a[i].visits + a[i].active;
#endif
  printf("records %llu\n", (unsigned long long)total);
}

/* ------------------------------------------------------------------ */
#elif defined(P_merge_sort)
static void run(u64 n, u64 r) {
  u64 *a = xmalloc(n * sizeof *a), *b = xmalloc(n * sizeof *b);
  u64 h = 0;
  for (u64 k = 0; k < r; k++) {
    u64 s = k + 1;
    u64 *src = a, *dst = b;
    for (u64 i = 0; i < n; i++) { s = next(s); src[i] = s >> 16; }
    for (u64 w = 1; w < n; w *= 2) {
      for (u64 lo = 0; lo < n; lo += 2 * w) {
        u64 mid = lo + w < n ? lo + w : n, hi = lo + 2 * w < n ? lo + 2 * w : n;
        u64 i = lo, j = mid, o = lo;
#ifdef V2
        while (i < mid && j < hi) {
          u64 x = src[i], y = src[j];
          bool left = x <= y;
          dst[o++] = left ? x : y;
          i += left;
          j += !left;
        }
#else
        while (i < mid && j < hi) dst[o++] = src[i] <= src[j] ? src[i++] : src[j++];
#endif
        memcpy(dst + o, src + i, (mid - i) * sizeof *dst);
        o += mid - i;
        memcpy(dst + o, src + j, (hi - j) * sizeof *dst);
      }
      u64 *t = src; src = dst; dst = t;
    }
    for (u64 i = 0; i < n; i++) h = h * 31 + src[i];
  }
  printf("sort %llu\n", (unsigned long long)h);
}

/* ------------------------------------------------------------------ */
#elif defined(P_union_find)
#ifdef V2
typedef u64 Ix;
#else
typedef u32 Ix;
#endif
static inline Ix find(Ix *p, Ix x) {
  while (p[x] != x) { p[x] = p[p[x]]; x = p[x]; }
  return x;
}
static u64 run1(u64 n, u64 seed, Ix *p, u8 *rank) {
  for (u64 i = 0; i < n; i++) { p[i] = (Ix)i; rank[i] = 0; }
  u64 s = seed, comps = n, mid = 0;
  for (u64 i = 0; i < n; i++) {
    s = next(s);
    u64 a = (s >> 33) % n;
    s = next(s);
    u64 b = (s >> 33) % n;
    Ix ra = find(p, (Ix)a), rb = find(p, (Ix)b);
    if (ra != rb) {
      if (rank[ra] < rank[rb]) p[ra] = rb;
      else if (rank[rb] < rank[ra]) p[rb] = ra;
      else { p[rb] = ra; rank[ra]++; }
      comps--;
    }
    if (i == n / 2) mid = comps;
  }
  u64 mr = 0;
  for (u64 i = 0; i < n; i++) if (rank[i] > mr) mr = rank[i];
  return comps * 1000 + mid + mr;
}
static void run(u64 n, u64 r) {
  Ix *p = xmalloc(n * sizeof *p);
  u8 *rank = xmalloc(n);
  u64 total = 0;
  for (u64 k = 0; k < r; k++) total += run1(n, k + 5, p, rank);
  printf("unionfind %llu\n", (unsigned long long)total);
}

/* ------------------------------------------------------------------ */
#elif defined(P_knapsack)
static void run(u64 n, u64 r) {
  u64 *best = xmalloc((n + 1) * sizeof *best);
#if defined(V2) && !defined(SAME_LOOP)
  u64 *old = xmalloc((n + 1) * sizeof *old);
#endif
  u64 total = 0;
  for (u64 k = 0; k < r; k++) {
    memset(best, 0, (n + 1) * sizeof *best);
#if defined(V2) && !defined(SAME_LOOP)
    /* two rows: the inner loop vectorizes */
    memset(old, 0, (n + 1) * sizeof *old);
    for (u64 i = 0; i < 100; i++) {
      u64 w = (i * 37 + k) % 97 + 1, v = (i * 53 + k * 7) % 101 + 1;
      u64 *restrict dst = best;
      const u64 *restrict src = old;
      for (u64 c = 0; c < w && c <= n; c++) dst[c] = src[c];
      for (u64 c = w; c <= n; c++) {
        u64 take = src[c - w] + v;
        dst[c] = take > src[c] ? take : src[c];
      }
      u64 *t = best; best = old; old = t;
    }
    total += old[n];
#else
    for (u64 i = 0; i < 100; i++) {
      u64 w = (i * 37 + k) % 97 + 1, v = (i * 53 + k * 7) % 101 + 1;
      for (u64 c = n; c >= w; c--) {
        u64 take = best[c - w] + v;
        if (take > best[c]) best[c] = take;
      }
    }
    total += best[n];
#endif
  }
  printf("knapsack %llu\n", (unsigned long long)total);
}

/* ------------------------------------------------------------------ */
#elif defined(P_bit_count)
/* SAME_LOOP keeps the Lean program's two loops; the empty asm emits nothing and only stops clang
   from replacing them by popcnt and tzcnt. */
#ifdef SAME_LOOP
#define KEEP_LOOP(x) __asm__ volatile("" : "+r"(x))
#else
#define KEEP_LOOP(x) (void)0
#endif
static void run(u64 n, u64 r) {
  u64 ones = 0, zeros = 0;
  for (u64 k = 0; k < r; k++) {
    u64 s = k + 9;
    for (u64 i = 0; i < n; i++) {
      s = next(s);
#if defined(V2) || defined(SAME_LOOP)
      u64 c = 0, x = s;
      while (x) { x &= x - 1; KEEP_LOOP(x); c++; }
      ones += c;
      u64 z = 64;
      if (s) { z = 0; x = s; while (!(x & 1)) { x >>= 1; KEEP_LOOP(x); z++; } }
      zeros += z;
#else
      ones += (u64)__builtin_popcountll(s);
      zeros += s ? (u64)__builtin_ctzll(s) : 64;
#endif
    }
  }
  printf("bits %llu %llu\n", (unsigned long long)ones, (unsigned long long)zeros);
}

/* ------------------------------------------------------------------ */
#elif defined(P_utf8_decode)
static void run(u64 n, u64 r) {
  static const char *alpha[8] = {"a", "b", " ", "é", "λ", "中", "😀", "z"};
  Buf t = {0};
  for (u64 i = 0; i < n; i++) {
    const char *c = alpha[(i * 5 + i / 7) % 8];
    buf_add(&t, c, strlen(c));
  }
  const u8 *b = (const u8 *)t.p;
  size_t len = t.len;
  u64 count = 0, sum = 0;
  for (u64 k = 0; k < r; k++) {
    u64 cnt = 0, s = 0;
    size_t i = 0;
    while (i < len) {
      u32 c = b[i], cp;
#ifdef V2
      if (__builtin_expect(c < 0x80, 1)) { cp = c; i++; }
      else {
        int m = __builtin_clz(~(c << 24));
        cp = c & (0x7F >> m);
        for (int j = 1; j < m; j++) cp = (cp << 6) | (b[i + j] & 0x3F);
        i += m;
      }
#else
      if (c < 0x80) { cp = c; i += 1; }
      else if (c < 0xE0) { cp = ((c & 0x1F) << 6) | (b[i + 1] & 0x3F); i += 2; }
      else if (c < 0xF0) { cp = ((c & 0x0F) << 12) | ((b[i + 1] & 0x3F) << 6) | (b[i + 2] & 0x3F); i += 3; }
      else {
        cp = ((c & 0x07) << 18) | ((b[i + 1] & 0x3F) << 12) | ((b[i + 2] & 0x3F) << 6) | (b[i + 3] & 0x3F);
        i += 4;
      }
#endif
      cnt++;
      s = s * 31 + cp;
    }
    count += cnt;
    sum = sum * 3 + s;
  }
  printf("utf8 %zu %llu %llu\n", len, (unsigned long long)count, (unsigned long long)sum);
}

/* ------------------------------------------------------------------ */
#elif defined(P_priority_queue)
static size_t sz;
static inline void push(u64 *h, u64 x) {
  size_t i = sz++;
#ifdef V2
  while (i > 0) {
    size_t p = (i - 1) / 2;
    if (h[p] <= x) break;
    h[i] = h[p];
    i = p;
  }
  h[i] = x;
#else
  h[i] = x;
  while (i > 0) {
    size_t p = (i - 1) / 2;
    if (h[p] <= h[i]) break;
    u64 t = h[p]; h[p] = h[i]; h[i] = t;
    i = p;
  }
#endif
}
static inline u64 pop(u64 *h) {
  if (!sz) return 0;
  u64 top = h[0];
  u64 x = h[--sz];
  size_t i = 0;
  while (2 * i + 1 < sz) {
    size_t c = 2 * i + 1;
    if (c + 1 < sz && h[c + 1] < h[c]) c++;
    if (x <= h[c]) break;
#ifdef V2
    h[i] = h[c];
#else
    u64 t = h[i]; h[i] = h[c]; h[c] = t;
#endif
    i = c;
  }
  if (sz) h[i] = x;
  return top;
}
static void run(u64 n, u64 r) {
  u64 *h = xmalloc((n + 1) * sizeof *h);
  u64 total = 0;
  for (u64 k = 0; k < r; k++) {
    u64 s = k + 2, acc = 0;
    sz = 0;
    for (u64 i = 0; i < n; i++) {
      s = next(s);
      push(h, s >> 34);
      if (i % 3 == 2) acc = acc * 31 + pop(h);
    }
    while (sz) acc = acc * 31 + pop(h);
    total += acc;
  }
  printf("pq %llu\n", (unsigned long long)total);
}

/* ------------------------------------------------------------------ */
#elif defined(P_graph_bfs)
static void run(u64 n, u64 r) {
  u64 m = 3 * n, s = 17;
  u32 *ea = xmalloc(m * sizeof *ea), *eb = xmalloc(m * sizeof *eb);
  u32 *start = xcalloc(n + 1, sizeof *start), *fill = xmalloc((n + 1) * sizeof *fill);
  u32 *adj = xmalloc(2 * m * sizeof *adj);
  for (u64 i = 0; i < m; i++) {
    s = next(s);
    ea[i] = (u32)(i % n);
    eb[i] = (u32)((s >> 33) % n);
    start[ea[i] + 1]++;
    start[eb[i] + 1]++;
  }
  for (u64 i = 0; i < n; i++) start[i + 1] += start[i];
  memcpy(fill, start, (n + 1) * sizeof *fill);
  for (u64 i = 0; i < m; i++) {
    adj[fill[ea[i]]++] = eb[i];
    adj[fill[eb[i]]++] = ea[i];
  }
  u32 *dist = xmalloc(n * sizeof *dist), *q = xmalloc(n * sizeof *q);
#ifdef V2
  u64 *seen = xmalloc((n / 64 + 1) * sizeof *seen);
#endif
  u64 total = 0;
  for (u64 k = 0; n && k < r; k++) {
    u32 src = (u32)((k * 101) % n);
    memset(dist, 0xFF, n * sizeof *dist);
    size_t head = 0, tail = 0;
    u64 t = 0;
    dist[src] = 0;
    q[tail++] = src;
#ifdef V2
    memset(seen, 0, (n / 64 + 1) * sizeof *seen);
    seen[src / 64] |= 1ULL << (src % 64);
#endif
    while (head < tail) {
      u32 u = q[head++], du = dist[u];
      t += du;
      for (u32 e = start[u]; e < start[u + 1]; e++) {
        u32 v = adj[e];
#ifdef V2
        if (!(seen[v / 64] >> (v % 64) & 1)) {
          seen[v / 64] |= 1ULL << (v % 64);
          dist[v] = du + 1;
          q[tail++] = v;
        }
#else
        if (dist[v] == UINT32_MAX) { dist[v] = du + 1; q[tail++] = v; }
#endif
      }
    }
    total += t + tail;
  }
  printf("bfs %llu\n", (unsigned long long)total);
}

/* ------------------------------------------------------------------ */
#elif defined(P_poly_eval)
static void run(u64 n, u64 r) {
  u64 c[64];
  for (u64 i = 0; i < 64; i++) c[i] = i * i + 3 * i + 7;
  __asm__ volatile("" : : "r"(c) : "memory");
  u64 total = 0;
  for (u64 k = 0; k < r; k++) {
#ifdef V2
    u64 i = 0;
    for (; i + 32 <= n; i += 32) {
      u64 acc[32] = {0}, x[32];
      for (int j = 0; j < 32; j++) x[j] = i + j + k;
      for (int d = 0; d < 64; d++)
        for (int j = 0; j < 32; j++) acc[j] = acc[j] * x[j] + c[d];
      for (int j = 0; j < 32; j++) total += acc[j];
    }
    for (; i < n; i++) {
      u64 acc = 0, x = i + k;
      for (int d = 0; d < 64; d++) acc = acc * x + c[d];
      total += acc;
    }
#else
    for (u64 i = 0; i < n; i++) {
      u64 acc = 0, x = i + k;
      for (int d = 0; d < 64; d++) acc = acc * x + c[d];
      total += acc;
    }
#endif
  }
  printf("poly %llu\n", (unsigned long long)total);
}

/* ------------------------------------------------------------------ */
#elif defined(P_rle)
static void run(u64 n, u64 r) {
  u8 *d = xmalloc(n), *e = xmalloc(2 * n + 2), *o = xmalloc(n + 255);
  u64 sz = 0;
  u8 v = 1;
  for (u64 i = 0; sz < n; i++, v += 3)
    for (u64 j = 0; j < (i * 7) % 23 + 1; j++)
      if (sz < n) d[sz++] = v;
  u64 total = 0, h = 0;
  for (u64 k = 0; k < r; k++) {
    size_t m = 0, i = 0;
    while (i < n) {
      u8 x = d[i];
      size_t len = 1;
      while (i + len < n && len < 255 && d[i + len] == x) len++;
      e[m++] = (u8)len;
      e[m++] = x;
      i += len;
    }
    size_t out = 0;
    for (size_t p = 0; p < m / 2; p++) {
#ifdef V2
      memset(o + out, e[2 * p + 1], e[2 * p]);
      out += e[2 * p];
#else
      u8 x = e[2 * p + 1];
      for (u32 j = 0; j < e[2 * p]; j++) o[out++] = x;
#endif
    }
    total += m + out;
    for (size_t j = 0; j < out; j++) h = h * 31 + o[j];
  }
  printf("rle %llu %llu\n", (unsigned long long)total, (unsigned long long)h);
}

/* ------------------------------------------------------------------ */
#elif defined(P_text_format)
static const char *names[7] = {"apple", "banana", "cherry", "date", "elderberry", "fig", "grape"};
static void run(u64 n, u64 r) {
  u64 len = 0, h = 0;
  for (u64 k = 0; k < r; k++)
    for (u64 q = 0; q < n; q++) {
      u64 i = q + k;
      u64 qty = i * 13 % 500, price = i * 7919 % 100000;
      char line[64];
      size_t m;
#ifdef V2
      m = (size_t)snprintf(line, sizeof line, "| %-12s | %5llu | %5llu.%llu%llu |", names[i % 7],
                           (unsigned long long)qty, (unsigned long long)(price / 100),
                           (unsigned long long)(price % 100 / 10), (unsigned long long)(price % 10));
#else
      char t[24];
      memset(line, ' ', sizeof line);
      line[0] = '|';
      const char *nm = names[i % 7];
      memcpy(line + 2, nm, strlen(nm));
      line[15] = '|';
      size_t a = utoa_(qty, t);
      memcpy(line + 22 - a, t, a);
      line[23] = '|';
      a = utoa_(price / 100, t);
      t[a++] = '.';
      t[a++] = (char)('0' + price % 100 / 10);
      t[a++] = (char)('0' + price % 10);
      memcpy(line + 33 - a, t, a);
      line[34] = '|';
      m = 35;
#endif
      len += m;
      for (size_t j = 0; j < m; j++) h = h * 31 + (u8)line[j];
    }
  printf("format %llu %llu\n", (unsigned long long)len, (unsigned long long)h);
}

/* ------------------------------------------------------------------ */
#elif defined(P_exceptions)
static void run(u64 n, u64 r) {
  u64 total = 0, errors = 0;
  for (u64 k = 0; k < r; k++)
    for (u64 i = 0; i < n; i++) {
      u64 q = (i * 7919 + k) % 1000, v, e;
#ifdef V2
      u64 small = q < 10, big = q > 900, odd = !small & !big & ((q + i) % 11 == 0);
      e = small | big | odd;
      v = small ? q : big ? q / 2 : odd ? 1 : q * 3 + i % 7;
#else
      if (q < 10) { v = q; e = 1; }
      else if (q > 900) { v = q / 2; e = 1; }
      else if ((q + i) % 11 == 0) { v = 1; e = 1; }
      else { v = q * 3 + i % 7; e = 0; }
#endif
      total += v;
      errors += e;
    }
  printf("except %llu %llu\n", (unsigned long long)total, (unsigned long long)errors);
}

/* ------------------------------------------------------------------ */
#elif defined(P_calculator)
static Buf make_expr(u64 terms, u64 seed) {
  Buf b = {0};
  u64 s = seed, depth = 0;
  for (u64 i = 0; i < terms; i++) {
    s = next(s);
    if (i > 0) {
      u64 o = (s >> 40) % 3;
      buf_add(&b, o == 0 ? " + " : o == 1 ? " * " : " - ", 3);
    }
    if ((s >> 50) % 4 == 0) { buf_ch(&b, '('); depth++; }
    buf_num(&b, (s >> 20) % 1000);
    if (depth > 0 && (s >> 55) % 3 == 0) { buf_ch(&b, ')'); depth--; }
  }
  while (depth--) buf_ch(&b, ')');
  buf_ch(&b, 0);
  return b;
}
static inline int prec(char c) { return c == '*' ? 2 : c == '(' ? 0 : 1; }
static u64 vals[256];
static char ops[256];
static int nv, no;
static inline void apply(void) {
  char op = ops[--no];
  u64 b = vals[--nv], a = vals[nv - 1];
  vals[nv - 1] = op == '+' ? a + b : op == '-' ? a - b : a * b;
}
static u64 eval(const char *p) {
  nv = no = 0;
#ifdef V2
  while (*p) {
    char c = *p;
    if (c >= '0' && c <= '9') {
      u64 v = 0;
      while (*p >= '0' && *p <= '9') v = v * 10 + (u64)(*p++ - '0');
      vals[nv++] = v;
      continue;
    }
    p++;
    if (c == ' ') continue;
    if (c == '(') ops[no++] = c;
    else if (c == ')') {
      while (ops[no - 1] != '(') apply();
      no--;
    } else {
      while (no && prec(ops[no - 1]) >= prec(c)) apply();
      ops[no++] = c;
    }
  }
#else
  /* tokenize first, as the Lean program does */
  static struct { u64 v; char k; } t[512];
  int m = 0;
  u64 cur = 0;
  bool have = false;
  for (; *p; p++) {
    char c = *p;
    if (c >= '0' && c <= '9') { cur = cur * 10 + (u64)(c - '0'); have = true; continue; }
    if (have) { t[m].k = 0; t[m++].v = cur; cur = 0; have = false; }
    if (c != ' ') t[m++].k = c;
  }
  if (have) { t[m].k = 0; t[m++].v = cur; }
  for (int i = 0; i < m; i++) {
    char c = t[i].k;
    if (!c) vals[nv++] = t[i].v;
    else if (c == '(') ops[no++] = c;
    else if (c == ')') {
      while (ops[no - 1] != '(') apply();
      no--;
    } else {
      while (no && prec(ops[no - 1]) >= prec(c)) apply();
      ops[no++] = c;
    }
  }
#endif
  while (no) apply();
  return nv ? vals[nv - 1] : 0;
}
static void run(u64 n, u64 r) {
  char **e = xmalloc(n * sizeof *e);
  for (u64 i = 0; i < n; i++) e[i] = make_expr(40, i + 1).p;
  u64 total = 0;
  for (u64 k = 0; k < r; k++)
    for (u64 i = 0; i < n; i++) total = total * 7 + eval(e[i]);
  printf("calc %llu\n", (unsigned long long)total);
}

/* ------------------------------------------------------------------ */
#elif defined(P_edit_distance)
static void run(u64 n, u64 r) {
  char (*w)[64] = xmalloc((n + 1) * 64);
  u64 *len = xmalloc((n + 1) * sizeof *len);
  for (u64 i = 0; i <= n; i++) {
    u64 s = i + 1;
    len[i] = 40 + i % 25;
    for (u64 j = 0; j < len[i]; j++) { s = next(s); w[i][j] = (char)(97 + (s >> 33) % 6); }
  }
  u64 total = 0;
  for (u64 k = 0; k < r; k++)
    for (u64 q = 0; q < n; q++) {
      const char *a = w[q], *b = w[q + 1];
      u64 la = len[q], lb = len[q + 1];
      u32 row[66];
      for (u64 j = 0; j <= lb; j++) row[j] = (u32)j;
      for (u64 i = 0; i < la; i++) {
        u32 diag = row[0];
        row[0] = (u32)i + 1;
#ifdef V2
        /* vectorizable part first, then the dependent insertion pass */
        u32 tmp[66];
        for (u64 j = 0; j < lb; j++) {
          u32 sub = row[j] + (a[i] != b[j]);
          if (j == 0) sub = diag + (a[i] != b[j]);
          u32 del = row[j + 1] + 1;
          tmp[j] = sub < del ? sub : del;
        }
        u32 left = row[0];
        for (u64 j = 0; j < lb; j++) {
          left = tmp[j] < left + 1 ? tmp[j] : left + 1;
          row[j + 1] = left;
        }
#else
        u32 left = row[0];
        for (u64 j = 0; j < lb; j++) {
          u32 up = row[j + 1];
          u32 best = diag + (a[i] != b[j]);
          if (up + 1 < best) best = up + 1;
          if (left + 1 < best) best = left + 1;
          row[j + 1] = best;
          left = best;
          diag = up;
        }
#endif
      }
      total += row[lb];
    }
  printf("edit %llu\n", (unsigned long long)total);
}

/* ------------------------------------------------------------------ */
#elif defined(P_bignum_fib)
#include <x86intrin.h>
static void run(u64 n, u64 r) {
  size_t cap = (size_t)((n + r) / 64 + 4);
  u64 *a = xmalloc(cap * 8), *b = xmalloc(cap * 8);
  u64 total = 0;
  for (u64 k = 0; k < r; k++) {
    memset(a, 0, cap * 8);
    memset(b, 0, cap * 8);
    b[0] = 1;
    size_t len = 1;
    for (u64 i = 0; i < n + k; i++) {
      unsigned long long carry = 0;
      for (size_t j = 0; j < len; j++) {
#ifdef V2
        u64 x = a[j], y = b[j], s = x + y, t = s + carry;
        carry = (s < x) | (t < s);
        a[j] = t;
#else
        unsigned long long t;
        carry = _addcarry_u64((unsigned char)carry, a[j], b[j], &t);
        a[j] = t;
#endif
      }
      if (carry) a[len++] = 1;
      u64 *t = a; a = b; b = t;
    }
    /* a = fib(n+k) */
    size_t la = len;
    while (la && !a[la - 1]) la--;
    u64 m = 0;
    for (size_t j = la; j-- > 0;) m = (u64)((((unsigned __int128)m << 64) | a[j]) % 1000000007);
    u64 lg = 0;
    /* log2 (f + 1) */
    bool ones = la > 0;
    for (size_t j = 0; j + 1 < la; j++) ones &= a[j] == ~0ULL;
    if (la) {
      u64 top = a[la - 1];
      lg = (u64)(la - 1) * 64 + 63 - (u64)__builtin_clzll(top);
      if (ones && (top & (top + 1)) == 0) lg++;
    }
    total += m + lg;
  }
  printf("fib %llu\n", (unsigned long long)total);
}

/* ------------------------------------------------------------------ */
#elif defined(P_order_report)
typedef struct { u64 customer, amount; bool shipped; } Order;
static void run(u64 n, u64 r) {
  Order *o = xmalloc(n * sizeof *o);
  u64 total = 0;
  for (u64 k = 0; k < r; k++) {
    for (u64 i = 0; i < n; i++)
      o[i] = (Order){(i * 31 + k) % 100, (i * 7919 + k) % 5000, (i + k) % 4 != 0};
    u64 revenue = 0, vip = 0, pending = 0, top = 0;
#ifdef V2
    for (u64 i = 0; i < n; i++) {
      u64 s = o[i].shipped, l = s && o[i].amount > 2500;
      revenue += s ? o[i].amount : 0;
      vip += l ? o[i].customer + 1 : 0;
      pending += !s;
    }
#else
    for (u64 i = 0; i < n; i++) {
      if (!o[i].shipped) { pending++; continue; }
      revenue += o[i].amount;
      if (o[i].amount > 2500) vip += o[i].customer + 1;
    }
#endif
    int taken = 0;
    for (u64 i = n; i-- > 0 && taken < 10;)
      if (o[i].shipped && o[i].amount > 2500) { top = top * 3 + o[i].amount; taken++; }
    total += revenue + vip + pending + top;
  }
  printf("orders %llu\n", (unsigned long long)total);
}
#else
#error "choose a program with -DP_<name>"
#endif

int main(int argc, char **argv) {
  u64 n = argc > 1 ? strtoull(argv[1], NULL, 10) : 1000;
  u64 r = argc > 2 ? strtoull(argv[2], NULL, 10) : 1;
  run(n, r);
  return 0;
}
