import Lean

/-! The C side of `RuntimeLawTests`, as text: it is written to a temporary directory when the test runs.

`driver` reads one case per line, builds the arguments on the heap, calls the function and prints the result and what
became of **every** object of the input: its contents, or that it was freed. It names an object by its place in the
input (`#k`) and one that the call made by the order in which it is found (`@k`), so the output shows which object of
the input a result is, and no address.

The linker puts the allocator of this file in place of mimalloc (`--wrap`). It never hands out a cell twice, as the
heap of the model does not, so a freed cell stays recognizable. A new cell holds a pattern that stands for what the
dead cell held before. The memory between the cells, and a freed cell, must still hold what the allocator wrote there.
The addresses are the same in each run of the test. It runs in one of three states of the memory:

* `0`: the arguments are built from left to right;
* `1`: they are built from right to left and elsewhere, so they lie at other addresses in another order;
* `2`: in the order of `0`, elsewhere, and new cells hold another pattern.

Each function runs in a child process of its own, so a call that ends the process ends no other case. -/
namespace LeanNative.Tests.RuntimeLaws

/-- Follows the generated table `FNS` and the generated `call`. -/
def driver : String := r##"
#include <setjmp.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include <fcntl.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/wait.h>

/* The allocator. A cell is a `Cell`, the payload and the next `Cell`. */
typedef struct { uint32_t size; uint32_t state; uint64_t magic; } Cell;
enum { LIVE = 1, FREED = 2, FOUND = 4 };
#define MAGIC 0x6c61777465737431ull
#define ROUND(n) (((size_t)(n) + 15) & ~(size_t)15)
#define WINDOW ((size_t)1 << 20)
#define WINDOWS ((size_t)1 << 13)
static const uint8_t PATTERN[] = {0x33, 0x33, 0x5a};
/* where a case begins in its window: no two states have an address in common */
static const size_t OFFSET[] = {0x10, 0x35aa0, 0x7a5c0};
static unsigned variant;
static char *arena;            /* null until the runtime is initialized */
static char *first, *next, *window_end;
static int twice;

void *__real_mi_malloc(size_t);
void __real_mi_free(void *);
void __real_mi_free_size(void *, size_t);
lean_object *__real_lean_alloc_small_object_core(unsigned);

static int in_arena(const void *p) { return arena && (char *)p >= arena && (char *)p < arena + WINDOW * WINDOWS; }
static Cell *cell_of(void *p) { return (Cell *)p - 1; }
static void *cell(size_t n) {
  if (n > WINDOW / 4) return 0;
  Cell *c = (Cell *)next;
  char *end = (char *)(c + 1) + ROUND(n);
  if (end + sizeof *c > window_end) _exit(97);
  c->size = (uint32_t)n; c->state = LIVE; c->magic = MAGIC;
  memset(c + 1, PATTERN[variant], ROUND(n));
  next = end;
  *(Cell *)next = (Cell){0, 0, MAGIC};
  return c + 1;
}
static int release(void *p) {
  if (!in_arena(p)) return 0;
  Cell *c = cell_of(p);
  if (c->magic != MAGIC || !(c->state & LIVE)) { twice = 1; return 1; }
  c->state = FREED;
  memset(p, PATTERN[variant], ROUND(c->size));
  return 1;
}
void *__wrap_mi_malloc(size_t n) { return arena ? cell(n) : __real_mi_malloc(n); }
void __wrap_mi_free(void *p) { if (!release(p)) __real_mi_free(p); }
void __wrap_mi_free_size(void *p, size_t n) { if (!release(p)) __real_mi_free_size(p, n); }
lean_object *__wrap_lean_alloc_small_object_core(unsigned n) {
  if (!arena) return __real_lean_alloc_small_object_core(n);
  lean_object *o = cell(n);
  o->m_cs_sz = n;
  return o;
}
/* is everything as the allocator left it, outside the cells that are in use? */
static int intact(void) {
  if (twice) return 0;
  char *p = first;
  while (p < next) {
    Cell *c = (Cell *)p;
    if (c->magic != MAGIC || !(c->state & (LIVE | FREED)) || c->size > WINDOW) return 0;
    uint8_t *d = (uint8_t *)(c + 1);
    for (size_t i = c->state & FREED ? 0 : c->size; i < ROUND(c->size); i++) if (d[i] != PATTERN[variant]) return 0;
    p = (char *)d + ROUND(c->size);
  }
  return p == next && ((Cell *)p)->magic == MAGIC && ((Cell *)p)->size == 0;
}

extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_Init(uint8_t);

/* output of one case */
static char out[1 << 20];
static size_t outn;
static void pf(const char *f, ...) {
  va_list l; va_start(l, f);
  outn += (size_t)vsnprintf(out + outn, outn < sizeof out ? sizeof out - outn : 0, f, l);
  va_end(l);
  if (outn >= sizeof out) _exit(90);
}

/* what the closures run: a constructor that holds the arguments, or the argument itself */
static lean_object *pack(unsigned n, lean_object **a) {
  lean_object *o = lean_alloc_ctor(7, n, 0);
  for (unsigned i = 0; i < n; i++) lean_ctor_set(o, i, a[i]);
  return o;
}
static lean_object *id1(lean_object *a) { return a; }
PACKERS

/* the objects of the input, in the order of the text, and those that the call made or that the runtime holds.
   `!` marks a word that is no object: neither a tagged number nor the address of a cell in use */
static lean_object *input[4096];
static unsigned ninput;
static lean_object *seen[1 << 14];
static unsigned nseen;
static sigjmp_buf back;
static volatile sig_atomic_t dumping;
static void onsignal(int s) { if (dumping) siglongjmp(back, 1); _exit(100 + s); }

typedef struct { lean_object h; int alloc, size; uint64_t *d; } Big;

static void hex(const uint8_t *p, size_t n) {
  if (n == 0) pf("-");
  for (size_t i = 0; i < n; i++) pf("%02x", p[i]);
  pf(" ");
}
static void body(lean_object *o);
static void dump(lean_object *o) {
  if (lean_is_scalar(o)) { pf("i%zu ", lean_unbox(o)); return; }
  if (((size_t)o & 7) || (size_t)o < 65536) { pf("! "); return; }
  if (in_arena(o)) {
    if (((size_t)o & 15) || cell_of(o)->magic != MAGIC || !(cell_of(o)->state & LIVE)) { pf("! "); return; }
    cell_of(o)->state |= FOUND;
  }
  for (unsigned i = 0; i < ninput; i++) if (input[i] == o) { pf("#%u ", i); return; }
  for (unsigned i = 0; i < nseen; i++) if (seen[i] == o) { pf("@%u ", i); return; }
  if (nseen == sizeof seen / sizeof *seen) _exit(91);
  seen[nseen++] = o;
  body(o);
}
static void body(lean_object *o) {
  unsigned tag = o->m_tag, other = o->m_other;
  int rc = o->m_rc;
  if (tag <= LeanMaxCtorTag) {
    if (o->m_cs_sz % 8 || o->m_cs_sz < 8 + 8 * other || rc < 0) { pf("! "); return; }
    pf("(c%u %d %u ", tag, rc, other);
    for (unsigned i = 0; i < other; i++) dump(lean_ctor_get(o, i));
    hex(lean_ctor_scalar_cptr(o), o->m_cs_sz - 8 - 8 * other);
  } else if (tag == LeanArray) {
    size_t n = lean_array_size(o), c = lean_array_capacity(o);
    if (n > c || n > 4096) { pf("! "); return; }
    pf("(a%u %d %zu %zu ", other >> 7, rc, n, c);
    for (size_t i = 0; i < n; i++) dump(lean_array_cptr(o)[i]);
  } else if (tag == LeanScalarArray) {
    size_t n = lean_sarray_size(o), c = lean_sarray_capacity(o);
    if (n > c || n > 65536) { pf("! "); return; }
    pf("(b%u %d %zu %zu ", other, rc, n, c);
    hex(((lean_sarray_object *)o)->m_data, n * (other & 127));
  } else if (tag == LeanString) {
    size_t n = lean_string_size(o), c = lean_string_capacity(o);
    if (n > c || n > 65536 || n == 0) { pf("! "); return; }
    pf("(s%u %d %zu %zu %zu ", other, rc, n, c, lean_string_len(o));
    hex((const uint8_t *)lean_string_cstr(o), n);
  } else if (tag == LeanMPZ) {
    Big *b = (Big *)o;
    pf("(z %d %d ", rc, b->size);
    if (in_arena(b->d)) cell_of(b->d)->state |= FOUND;
    hex((const uint8_t *)b->d, 8 * (size_t)abs(b->size));
  } else if (tag == LeanRef) {
    lean_object *v = ((lean_ref_object *)o)->m_value;
    pf("(r %d ", rc);
    if (v) dump(v); else pf("null ");
  } else if (tag == LeanClosure) {
    unsigned k = 0, n = lean_closure_num_fixed(o);
    for (unsigned i = 1; i < sizeof CODE / sizeof *CODE; i++) if (CODE[i] == lean_closure_fun(o)) k = i;
    if (n > 64) { pf("! "); return; }
    pf("(k%u %d %u %u ", k, rc, lean_closure_arity(o), n);
    for (unsigned i = 0; i < n; i++) dump(lean_closure_arg_cptr(o)[i]);
  } else if (tag == LeanExternal) pf("(x %d ", rc);
  else { pf("! "); return; }
  pf(") ");
}

/* the arguments as read */
typedef struct Node {
  char kind, mode;
  size_t n[4];
  char *text;
  struct Node *kid[1024];
  unsigned kids;
  lean_object *o;
} Node;
static Node *nodes[4096];
static unsigned nnodes;
static char *cur;
static char *word(void) {
  while (*cur == ' ') cur++;
  char *w = cur;
  while (*cur && *cur != ' ') cur++;
  if (*cur) *cur++ = 0;
  if (!*w) { fprintf(stderr, "short case\n"); _exit(92); }
  return w;
}
static size_t num(void) { return strtoull(word(), 0, 10); }
static Node *parse(void) {
  char *w = word();
  Node *t = calloc(1, sizeof *t);
  nodes[nnodes++] = t;
  t->kind = w[0]; t->mode = w[1];
  switch (t->kind) {
  case 'w': case 'F': case '=': t->n[0] = num(); break;
  case 'i': case 'z': case 'j': t->text = word(); break;
  case 'c': t->n[0] = num(); t->kids = num(); break;
  case 'a': t->n[0] = num(); t->kids = num(); break;
  case 'b': case 'f': t->n[0] = num(); t->text = word(); break;
  case 's': t->n[0] = num(); t->n[1] = num(); t->text = word(); break;
  case 'r': t->kids = 1; break;
  case 'k': t->n[0] = num(); t->n[1] = num(); t->kids = num(); break;
  default: _exit(93);
  }
  for (unsigned i = 0; i < t->kids; i++) t->kid[i] = parse();
  if (t->kind == 'c') t->text = word();
  return t;
}
static size_t unhex(uint8_t *to, const char *s) {
  size_t n = 0;
  if (*s == '-') return 0;
  for (; *s; s += 2) { unsigned v; sscanf(s, "%2x", &v); to[n++] = (uint8_t)v; }
  return n;
}
static void build(Node *t, int back_to_front) {
  for (unsigned i = 0; i < t->kids; i++) build(t->kid[back_to_front ? t->kids - 1 - i : i], back_to_front);
  size_t len = t->text ? (*t->text == '-' ? 0 : strlen(t->text) / 2) : 0;
  lean_object *o;
  switch (t->kind) {
  case 'i': o = lean_box(strtoull(t->text, 0, 10)); break;
  case 'z': o = lean_cstr_to_nat(t->text); break;
  case 'j': o = lean_cstr_to_int(t->text); break;
  case 'c':
    o = lean_alloc_ctor((unsigned)t->n[0], t->kids, (unsigned)len);
    for (unsigned i = 0; i < t->kids; i++) lean_ctor_set(o, i, t->kid[i]->o);
    unhex(lean_ctor_scalar_cptr(o), t->text);
    break;
  case 'a':
    o = lean_alloc_array(t->kids, t->n[0]);
    for (unsigned i = 0; i < t->kids; i++) lean_array_cptr(o)[i] = t->kid[i]->o;
    break;
  case 'b': o = lean_alloc_sarray(1, len, t->n[0]); unhex(((lean_sarray_object *)o)->m_data, t->text); break;
  case 'f': o = lean_alloc_sarray(8, len / 8, t->n[0]); unhex(((lean_sarray_object *)o)->m_data, t->text); break;
  case 's': {
    lean_string_object *s = (lean_string_object *)lean_alloc_object(sizeof *s + t->n[0]);
    o = (lean_object *)s;
    lean_set_st_header(o, LeanString, 0);
    s->m_size = len + 1; s->m_capacity = t->n[0]; s->m_length = t->n[1];
    unhex((uint8_t *)s->m_data, t->text); s->m_data[len] = 0;
    break;
  }
  case 'r': o = lean_st_mk_ref(t->kid[0]->o); break;
  case 'k':
    o = lean_alloc_closure(CODE[t->n[0]], (unsigned)t->n[1], t->kids);
    for (unsigned i = 0; i < t->kids; i++) lean_closure_set(o, i, t->kid[i]->o);
    break;
  default: return;
  }
  t->o = o;
  if (lean_is_scalar(o)) return;
  if (t->mode == 'P') lean_mark_persistent(o);
  if (t->mode == 'S') lean_inc(o);
  if (t->mode == 'L') lean_array_mark_linear_core(o);
}

/* every object of the input: its contents, or that it is gone */
static void heap(void) {
  dumping = 1;
  if (sigsetjmp(back, 1)) pf("! ");
  else for (unsigned i = 0; i < ninput; i++) {
    pf("#%u ", i);
    if (cell_of(input[i])->state & FREED) pf("freed "); else body(input[i]);
  }
  dumping = 0;
}

static void run(char *line, unsigned number) {
  static char before[sizeof out];
  cur = line; nnodes = 0; outn = 0; nseen = 0; ninput = 0; twice = 0;
  unsigned fn = num();
  const char *ps = FNS[fn].params;
  unsigned n = strlen(ps);
  Node *arg[20];
  uint64_t a[20];
  for (unsigned i = 0; i < n; i++) arg[i] = parse();
  if (number >= WINDOWS) _exit(98);
  first = next = arena + number * WINDOW + OFFSET[variant];
  window_end = arena + (number + 1) * WINDOW;
  *(Cell *)next = (Cell){0, 0, MAGIC};
  for (unsigned i = 0; i < n; i++) build(arg[variant == 1 ? n - 1 - i : i], variant == 1);
  for (unsigned i = 0; i < n; i++) if (arg[i]->kind == '=') { arg[i]->o = arg[arg[i]->n[0]]->o; lean_inc(arg[i]->o); }
  for (unsigned i = 0; i < nnodes; i++)
    if (nodes[i]->kind != '=' && nodes[i]->o && !lean_is_scalar(nodes[i]->o)) {
      if (!in_arena(nodes[i]->o)) _exit(95);
      input[ninput++] = nodes[i]->o;
    }
  for (unsigned i = 0; i < n; i++)
    a[i] = ps[i] == 'b' || ps[i] == 'o' ? (uint64_t)arg[i]->o : arg[i]->kind == 'F' ? (uint64_t)CODE[arg[i]->n[0]] : arg[i]->n[0];
  if (!intact()) _exit(99);
  heap();
  memcpy(before, out, outn + 1);
  size_t beforen = outn;
  outn = 0; nseen = 0;
  char *made = next;
  char ret = FNS[fn].ret;
  uint64_t r = call(fn, a);
  int ok = intact();
  for (unsigned i = 0; i < ninput; i++) pf("%zx ", (size_t)input[i]);
  pf("| ");
  dumping = 1;
  if (sigsetjmp(back, 1)) pf("! ");
  /* `alloc_closure` leaves the slots unset, and the compiled code sets them next */
  else if (ret == 'c') {
    for (unsigned i = 0; i < lean_closure_num_fixed((lean_object *)r); i++) lean_closure_set((lean_object *)r, i, lean_box(i));
    dump((lean_object *)r);
  } else if (ret == 'o') dump((lean_object *)r);
  else if (ret == 'v') pf("v ");
  else pf("w%llu ", (unsigned long long)r);
  dumping = 0;
  pf("| ");
  size_t at = outn;
  heap();
  int same = outn - at == beforen && !memcmp(out + at, before, beforen);
  unsigned live = 0, lost = 0;
  if (ok) for (char *p = made; p < next; p += sizeof(Cell) + ROUND(((Cell *)p)->size)) {
    unsigned s = ((Cell *)p)->state;
    live += (s & LIVE) != 0;
    lost += s == LIVE;
  }
  pf("| %s %u %u %s\n", same ? "same" : "changed", live, lost, ok ? "intact" : "!");
}

int main(int argc, char **argv) {
  if (argc != 4) return 2;
  FILE *in = fopen(argv[1], "r");
  int to = open(argv[3], O_CREAT | O_TRUNC | O_WRONLY | O_APPEND, 0600);
  variant = argv[2][0] - '0';
  static char *lines[1 << 20];
  unsigned n = 0, begin = 0;
  FILE *err = tmpfile();
  size_t cap = 0;
  if (!in || !err || to < 0 || variant > 2) return 2;
  while (n < sizeof lines / sizeof *lines) {
    ssize_t l = getline(&lines[n], &cap, in);
    if (l <= 0) break;
    lines[n++][l - 1] = 0; cap = 0;
  }
  volatile unsigned *now = mmap(0, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANON, -1, 0);
  for (unsigned i = 0; i < n;) {
    unsigned fn = atoi(lines[i]);
    if (i == 0 || (unsigned)atoi(lines[i - 1]) != fn) begin = i;
    if (ftruncate(fileno(err), 0)) return 3;
    *now = i;
    pid_t child = fork();
    if (child < 0) return 3;
    if (child == 0) {
      struct rlimit space = {16ull << 30, 16ull << 30};
      setrlimit(RLIMIT_AS, &space);
      signal(SIGSEGV, onsignal); signal(SIGBUS, onsignal); signal(SIGABRT, onsignal); signal(SIGALRM, onsignal);
      alarm(60);
      lseek(fileno(err), 0, SEEK_SET);
      dup2(fileno(err), 2);
      lean_initialize_runtime_module();
      initialize_Init(1);
      lean_set_panic_messages(false);
      /* a fixed place, so that the addresses do not differ between two runs of the test */
      char *at = (char *)0x200000000000;
      if (mmap(at, WINDOW * WINDOWS, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE | MAP_FIXED_NOREPLACE, -1, 0) != at) _exit(96);
      arena = at;
      /* the runtime itself must allocate here: a shared library would keep its own allocator */
      first = next = arena; window_end = arena + WINDOW;
      if (!in_arena(lean_alloc_object(64)) || !in_arena(lean_alloc_object(8192))) _exit(96);
      for (unsigned j = i; j < n && (unsigned)atoi(lines[j]) == fn; j++) {
        *now = j;
        run(lines[j], j - begin);
        if (write(to, out, outn) != (ssize_t)outn) _exit(94);
      }
      *now = ~0u;
      _exit(0);
    }
    int st;
    waitpid(child, &st, 0);
    if (*now == ~0u && WIFEXITED(st) && WEXITSTATUS(st) == 0) {
      while (i < n && (unsigned)atoi(lines[i]) == fn) i++;
    } else {
      int code = WIFEXITED(st) ? WEXITSTATUS(st) : 200 + WTERMSIG(st);
      if (code >= 90 && code < 100) { fprintf(stderr, "error %d of the driver, line %u: %s\n", code, *now, lines[*now]); return code; }
      char said[400] = "";
      ssize_t l = pread(fileno(err), said, sizeof said - 1, 0);
      for (ssize_t k = 0; k < l; k++) if (said[k] == '\n') said[k] = ' ';
      dprintf(to, "STOP %d %s\n", code, said);
      i = *now + 1;
    }
  }
  return 0;
}
"##

/-- Wrong versions of runtime functions. Each has the type of the function it stands for: `RuntimeLawTests` writes a
    declaration `__typeof__(f) bad_f;` before this text. -/
def planted : String := r#"
/* no floor at zero */
lean_object *bad_nat_sub(lean_object *a, lean_object *b) {
  if (lean_is_scalar(a) && lean_is_scalar(b)) return lean_box(lean_unbox(a) - lean_unbox(b));
  return lean_nat_sub(a, b);
}
/* no result for one input, without a word */
lean_object *bad_nat_sub_exit(lean_object *a, lean_object *b) {
  if (a == lean_box(0) && b == lean_box(2)) exit(1);
  return lean_nat_sub(a, b);
}
/* wrong only for equal numbers */
uint8_t bad_nat_dec_lt(lean_object *a, lean_object *b) { return lean_nat_dec_le(a, b); }
/* no result, without a word and with that of the runtime */
lean_object *bad_box_exit(size_t a) { if (a > 10) exit(1); return lean_box(a); }
lean_object *bad_box_memory(size_t a) { if (a > 10) lean_internal_panic_out_of_memory(); return lean_box(a); }
/* the right result, and a write to the header of the object */
size_t bad_unbox_tag(lean_object *a) { if (!lean_is_scalar(a)) a->m_tag = 0; return lean_unbox(a); }
size_t bad_unbox_rc(lean_object *a) { if (!lean_is_scalar(a)) a->m_rc += 1; return lean_unbox(a); }
uint8_t bad_is_scalar_tag(lean_object *a) { if (!lean_is_scalar(a)) a->m_tag = 0; return lean_is_scalar(a); }
uint8_t bad_is_scalar_rc(lean_object *a) { if (!lean_is_scalar(a)) a->m_rc += 1; return lean_is_scalar(a); }
/* a store that is too narrow, and one that is too wide */
void bad_ctor_set_uint16(lean_object *o, unsigned off, uint16_t v) { lean_ctor_set_uint8(o, off, (uint8_t)v); }
void bad_ctor_set_uint16_wide(lean_object *o, unsigned off, uint16_t v) {
  uint32_t w = v; memcpy((char *)lean_ctor_obj_cptr(o) + off, &w, off + 4 <= o->m_cs_sz - 8u ? 4 : 2);
}
/* a store to the neighbour */
void bad_ctor_set_uint8(lean_object *o, unsigned off, uint8_t v) { lean_ctor_set_uint8(o, off ^ 1, v); }
/* another word */
void bad_ctor_set_uint32(lean_object *o, unsigned off, uint32_t v) { lean_ctor_set_uint32(o, off, v & 0x7fffffff); }
/* the right store, and one behind the object */
void bad_ctor_set_uint64(lean_object *o, unsigned off, uint64_t v) {
  unsigned n = o->m_cs_sz; lean_ctor_set_uint64(o, off, v); ((char *)o)[n] ^= 1;
}
/* depends on the address */
uint64_t bad_string_hash(lean_object *s) { return lean_string_hash(s) ^ (size_t)s; }
/* of two arguments that look the same, the one at the lower address */
lean_object *bad_apply_2(lean_object *f, lean_object *a, lean_object *b) {
  if (lean_is_scalar(a) || lean_is_scalar(b) || a == b || lean_ptr_tag(a) != 3 || lean_ptr_tag(b) != 3) return lean_apply_2(f, a, b);
  lean_dec(f);
  if (a > b) { lean_object *t = a; a = b; b = t; }
  lean_dec(b);
  return a;
}
/* the right result, but it forgets to release the element for some addresses of it */
lean_object *bad_array_pop(lean_object *a) {
  size_t n = lean_array_size(a);
  if (n) { lean_object *x = lean_array_cptr(a)[n - 1]; if (!lean_is_scalar(x) && ((size_t)x >> 4 & 1)) lean_inc(x); }
  return lean_array_pop(a);
}
/* the last element is what the dead cell held */
lean_object *bad_mk_array(lean_object *n, lean_object *v) {
  size_t k = lean_is_scalar(n) ? lean_unbox(n) : (size_t)-1;
  lean_object *r = lean_alloc_array(k, k);
  for (size_t i = 0; i + 1 < k; i++) { lean_inc(v); lean_array_cptr(r)[i] = v; }
  lean_dec(v);
  return r;
}
/* ends the process in the states 0 and 1, and not in 2 */
lean_object *bad_string_length(lean_object *s) {
  uint8_t *p = (uint8_t *)lean_alloc_object(64);
  uint8_t held = *(volatile uint8_t *)(p + 40);
  lean_free_object((lean_object *)p);
  if (held == 0x33) lean_internal_panic_out_of_memory();
  return lean_string_length(s);
}
/* a word where the signature has an object */
lean_object *bad_nat_log2(lean_object *a) { return (lean_object *)lean_unbox(lean_nat_log2(a)); }
"#

/-- Functions with another result than declared, and what `clang` must say. C defines no call of such a function
    through the declared type, so it has to be found here and not by a run. -/
def mistyped : List (String × String) := [
  ("string_dec_eq", "uint32_t bad_string_dec_eq(lean_object *a, lean_object *b) { return lean_string_dec_eq(a, b) | 256u; }"),
  ("ctor_set_uint8", "uint8_t bad_ctor_set_uint8(lean_object *o, unsigned off, uint8_t v) { lean_ctor_set_uint8(o, off, v); return 1; }")]

end LeanNative.Tests.RuntimeLaws
