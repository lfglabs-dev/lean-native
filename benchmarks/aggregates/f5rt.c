/* F5 measurement only: counters per allocation site. Never linked into a delivered program. */
#ifdef F5_STOCK
#include <lean/lean.h>
typedef struct f5_file FILE;
FILE *fopen(const char *, const char *); int fprintf(FILE *, const char *, ...); int fclose(FILE *); char *getenv(const char *);
#else
#include "RUNTIME_C"
#include <stdio.h>
#endif

struct f5_stock { const char *fn; int line; const char *kind; unsigned long n; struct f5_stock *next; int seen; };
static struct f5_stock *f5_list;
static unsigned long f5_n[F5_SITES + 1], f5_hit[F5_SITES + 1];

void f5_stock_hit(struct f5_stock *s) { if (!s->seen) { s->seen = 1; s->next = f5_list; f5_list = s; } s->n++; }

lean_object *f5_alloc(unsigned id, unsigned tag, unsigned n, unsigned sz) { f5_n[id]++; return lean_alloc_ctor(tag, n, sz); }
#ifndef F5_STOCK
lean_object *f5_reuse(unsigned id, lean_object *slot, unsigned tag, unsigned n, unsigned sz) {
    int may = !lean_is_scalar(slot) && lean_is_exclusive(slot) && lean_ptr_tag(slot) <= LeanMaxCtorTag && lean_ctor_num_objs(slot) == n;
    lean_object *r = lean_native_rt_reuse_or_alloc_ctor(slot, tag, n, sz);
    f5_n[id]++;
    if (may && r == slot) f5_hit[id]++;
    return r;
}
#endif
lean_object *f5_closure(unsigned id, void *f, unsigned a, unsigned n) { f5_n[id]++; return lean_alloc_closure(f, a, n); }
lean_object *f5_box64(unsigned id, uint64_t x) { f5_n[id]++; return lean_box_uint64(x); }
lean_object *f5_boxus(unsigned id, size_t x) { f5_n[id]++; return lean_box_usize(x); }

__attribute__((destructor)) static void f5_dump(void) {
    const char *p = getenv("F5_OUT");
    if (!p) return;
    FILE *o = fopen(p, "w");
    if (!o) return;
    for (unsigned i = 0; i < F5_SITES; i++) if (f5_n[i]) fprintf(o, "S\t%u\t%lu\t%lu\n", i, f5_n[i], f5_hit[i]);
    for (struct f5_stock *s = f5_list; s; s = s->next) fprintf(o, "C\t%s\t%d\t%s\t%lu\n", s->fn, s->line, s->kind, s->n);
    fclose(o);
}
