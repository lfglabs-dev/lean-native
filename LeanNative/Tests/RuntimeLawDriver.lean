import Lean

/-! The C side of `RuntimeLawTests`, as text: it is written to a temporary directory when the test runs.

`driver` reads one case per line, builds the arguments on the heap, calls the function and prints the result and what
became of **every** object of the input: its contents, or that it was freed. It names an object by its place in the
input (`#k`) and one that the call made by the order in which it is found (`@k`), so the output shows which object of
the input a result is, and no address.

The linker puts the allocator of this file in place of mimalloc (`--wrap`). It never hands out a cell twice, as the
heap of the model does not, so a freed cell stays recognizable. A new cell holds a pattern that stands for what the
dead cell held before. A table outside this memory says which cells there are. After each call the driver looks for
four kinds of change:

* `intact`: the size and the mark in front of each cell, the filling behind it, the whole of a freed cell, and the
  free memory next to the cells (4096 bytes behind them, and before them as far as that belongs to the case) hold
  what the allocator wrote there;
* `changes`: every byte of the cells that were there before the call, with their headers, compared with a copy;
* `made`: how many cells the call asked for, those counted that are free again;
* `kept`: is each persistent object of the input in use, with all its bytes as before? `-` if there is none. Before the
  call the driver checks that `lean_mark_persistent` marked everything below an object of the mode `P`.

No other memory is looked at: the variables of the runtime and of the C libraries, the stack, what C++ allocates for
itself. The digits of a big number lie in memory that GMP takes with `malloc`: they are printed before and after the
call, but not compared byte for byte beyond the length of the number. An object outside the arena is decoded as it is found, marked `^`; whether its address is a sensible one is
not known.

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
typedef struct { uint64_t size, magic; } Cell;
typedef struct { char *at; size_t size; unsigned state; } Entry;
enum { LIVE = 1, FREED = 2, FOUND = 4, GONE = 8 /* freed before the call */ };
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
static Entry cells[WINDOW / sizeof(Cell) + 1]; /* in the order of the addresses */
static unsigned ncells;
static unsigned made;          /* cells asked for */
static int twice, wild;        /* a cell freed that is not in use; a write to memory that was free */

void *__real_mi_malloc(size_t);
void __real_mi_free(void *);
void __real_mi_free_size(void *, size_t);
lean_object *__real_lean_alloc_small_object_core(unsigned);

static int in_arena(const void *p) { return arena && (char *)p >= arena && (char *)p < arena + WINDOW * WINDOWS; }
/* the cell that begins at this address, or null */
static Entry *entry(const void *p) {
  unsigned lo = 0, hi = ncells;
  while (lo < hi) { unsigned m = (lo + hi) / 2; if (cells[m].at < (char *)p) lo = m + 1; else hi = m; }
  return lo < ncells && cells[lo].at == p ? &cells[lo] : 0;
}
static int zero(const char *p, const char *end) { for (; p < end; p++) if (*p) return 0; return 1; }
static int frontier(void) { return ((Cell *)next)->size == 0 && ((Cell *)next)->magic == MAGIC; }
static void *cell(size_t n) {
  made++;
  if (n > WINDOW / 4) return 0;
  Cell *c = (Cell *)next;
  char *end = (char *)(c + 1) + ROUND(n);
  if (end + sizeof *c > window_end) _exit(97);
  if (!frontier() || !zero((char *)(c + 1), end + sizeof *c)) wild = 1;
  c->size = n; c->magic = MAGIC;
  cells[ncells++] = (Entry){(char *)(c + 1), n, LIVE};
  memset(c + 1, PATTERN[variant], ROUND(n));
  next = end;
  *(Cell *)next = (Cell){0, MAGIC};
  return c + 1;
}
static int release(void *p) {
  if (!in_arena(p)) return 0;
  Entry *c = entry(p);
  if (!c || !(c->state & LIVE)) { twice = 1; return 1; }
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
  if (twice || wild) return 0;
  char *p = first;
  for (unsigned k = 0; k < ncells; k++) {
    Cell *c = (Cell *)p;
    size_t size = cells[k].size;
    if (c->size != size || c->magic != MAGIC) return 0;
    uint8_t *d = (uint8_t *)(c + 1);
    for (size_t i = cells[k].state & FREED ? 0 : size; i < ROUND(size); i++) if (d[i] != PATTERN[variant]) return 0;
    p = (char *)d + ROUND(size);
  }
  char *start = window_end - WINDOW, *before = first - start > 4096 ? first - 4096 : start;
  char *after = (char *)((Cell *)next + 1), *end = window_end - after > 4096 ? after + 4096 : window_end;
  return p == next && frontier() && zero(before, first) && zero(after, end);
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
/* for the parent: the line of the case, and whether its call has begun (1) and ended (2) */
static volatile unsigned *now;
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
    Entry *c = entry(o);
    if (!c || !(c->state & LIVE)) { pf("! "); return; }
    c->state |= FOUND;
  }
  for (unsigned i = 0; i < ninput; i++) if (input[i] == o) { pf("#%u ", i); return; }
  for (unsigned i = 0; i < nseen; i++) if (seen[i] == o) { pf("@%u ", i); return; }
  if (nseen == sizeof seen / sizeof *seen) _exit(91);
  seen[nseen++] = o;
  if (!in_arena(o)) pf("^ ");
  body(o);
}
static void body(lean_object *o) {
  unsigned tag = o->m_tag, other = o->m_other, sz = o->m_cs_sz;
  int rc = o->m_rc;
  if (tag <= LeanMaxCtorTag) {
    if (o->m_cs_sz % 8 || o->m_cs_sz < 8 + 8 * other || rc < 0) { pf("! "); return; }
    pf("(c%u %d %u ", tag, rc, other);
    for (unsigned i = 0; i < other; i++) dump(lean_ctor_get(o, i));
    hex(lean_ctor_scalar_cptr(o), o->m_cs_sz - 8 - 8 * other);
  } else if (tag == LeanArray) {
    size_t n = lean_array_size(o), c = lean_array_capacity(o);
    if (n > c || n > 4096) { pf("! "); return; }
    pf("(a%u:%u %d %zu %zu ", other, sz, rc, n, c);
    for (size_t i = 0; i < n; i++) dump(lean_array_cptr(o)[i]);
  } else if (tag == LeanScalarArray) {
    size_t n = lean_sarray_size(o), c = lean_sarray_capacity(o);
    if (n > c || n > 65536) { pf("! "); return; }
    pf("(b%u:%u %d %zu %zu ", other, sz, rc, n, c);
    hex(((lean_sarray_object *)o)->m_data, n * (other & 127));
  } else if (tag == LeanString) {
    size_t n = lean_string_size(o), c = lean_string_capacity(o);
    if (n > c || n > 65536 || n == 0) { pf("! "); return; }
    pf("(s%u:%u %d %zu %zu %zu ", other, sz, rc, n, c, lean_string_len(o));
    hex((const uint8_t *)lean_string_cstr(o), n);
  } else if (tag == LeanMPZ) {
    Big *b = (Big *)o;
    pf("(z%u:%u %d %d %d ", other, sz, rc, b->alloc, b->size);
    Entry *c = entry(b->d);
    if (c) c->state |= FOUND;
    if (in_arena(b->d) && (!c || !(c->state & LIVE))) { pf("! "); return; }
    hex((const uint8_t *)b->d, 8 * (size_t)abs(b->size));
  } else if (tag == LeanRef) {
    lean_object *v = ((lean_ref_object *)o)->m_value;
    pf("(r%u:%u %d ", other, sz, rc);
    if (v) dump(v); else pf("null ");
  } else if (tag == LeanClosure) {
    unsigned k = 0, n = lean_closure_num_fixed(o);
    for (unsigned i = 1; i < sizeof CODE / sizeof *CODE; i++) if (CODE[i] == lean_closure_fun(o)) k = i;
    if (n > 64) { pf("! "); return; }
    pf("(k%u:%u:%u %d %u %u ", other, sz, k, rc, lean_closure_arity(o), n);
    for (unsigned i = 0; i < n; i++) dump(lean_closure_arg_cptr(o)[i]);
  } else if (tag == LeanExternal) pf("(x%u:%u %d ", other, sz, rc);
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
  case 'w': case 'F': case '=': case '@': t->n[0] = num(); break;
  case 'i': case 'z': case 'j': t->text = word(); break;
  case 'c': t->n[0] = num(); t->kids = num(); break;
  case 'a': t->n[0] = num(); t->kids = num(); break;
  case 'b': case 'f': t->n[0] = num(); t->text = word(); break;
  case 's': t->n[0] = num(); t->n[1] = num(); t->text = word(); break;
  case 'r': case 'd': t->kids = 1; break;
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
  case 'd': t->o = t->kid[0]->o; release(t->o); return;
  case 'k':
    o = lean_alloc_closure(CODE[t->n[0]], (unsigned)t->n[1], t->kids);
    for (unsigned i = 0; i < t->kids; i++) lean_closure_set(o, i, t->kid[i]->o);
    break;
  default: return;
  }
  t->o = o;
  if (lean_is_scalar(o)) return;
  if (t->mode == 'P' || t->mode == 'E') lean_mark_persistent(o);
  if (t->mode == 'E') lean_st_ref_take(o); /* a persistent reference may be `put` into only when it is empty */
  if (t->mode == 'S') lean_inc(o);
  if (t->mode == 'L') lean_array_mark_linear_core(o);
}

/* is everything below a persistent object persistent, and so is each object of the mode `P`? */
static int marked(Node *t, int below) {
  if (t->kind == '=' || !t->o || lean_is_scalar(t->o)) return 1;
  if ((below || t->mode == 'P' || t->mode == 'E') && !lean_is_persistent(t->o)) return 0;
  for (unsigned i = 0; i < t->kids; i++) if (!marked(t->kid[i], lean_is_persistent(t->o))) return 0;
  return 1;
}

/* every object of the input: its contents, or that it is gone */
static void heap(void) {
  dumping = 1;
  if (sigsetjmp(back, 1)) pf("! ");
  else for (unsigned i = 0; i < ninput; i++) {
    pf("#%u ", i);
    if (entry(input[i])->state & FREED) pf("freed "); else body(input[i]);
  }
  dumping = 0;
}

/* the bytes of the first `n` cells that are not as in `image`, a copy of the memory from `first` on: `#k+i=x` is byte
   `i` of object `k`, `~k+i=x` one of cell `k` that is no object by itself, and `-` stands for a cell that is free now */
static void changes(unsigned n, const char *image) {
  unsigned found = 0;
  for (unsigned k = 0; k < n; k++) {
    Entry *c = &cells[k];
    if (c->state & GONE) continue; /* `intact` looks at it */
    const char *old = image + (c->at - first);
    int gone = (c->state & FREED) != 0;
    if (!gone && !memcmp(c->at, old, c->size)) continue;
    char kind = '~';
    unsigned name = k;
    for (unsigned i = 0; i < ninput; i++) if ((char *)input[i] == c->at) { kind = '#'; name = i; }
    if (gone) { pf("%c%u- ", kind, name); continue; }
    for (size_t i = 0; i < c->size; i++) if (c->at[i] != old[i]) {
      if (++found > 64) { pf("more "); return; }
      pf("%c%u+%zu=%02x ", kind, name, i, (uint8_t)c->at[i]);
    }
  }
}

static void run(char *line, unsigned number) {
  static char before[sizeof out], image[WINDOW];
  cur = line; nnodes = 0; outn = 0; nseen = 0; ninput = 0; ncells = 0; twice = wild = 0;
  unsigned fn = num();
  const char *ps = FNS[fn].params;
  unsigned n = strlen(ps);
  Node *arg[20];
  uint64_t a[20];
  for (unsigned i = 0; i < n; i++) arg[i] = parse();
  number++; /* the first window holds what the runtime allocated at its start */
  if (number >= WINDOWS) _exit(98);
  first = next = arena + number * WINDOW + OFFSET[variant];
  window_end = arena + (number + 1) * WINDOW;
  *(Cell *)next = (Cell){0, MAGIC};
  for (unsigned i = 0; i < n; i++) build(arg[variant == 1 ? n - 1 - i : i], variant == 1);
  for (unsigned i = 0; i < n; i++) if (arg[i]->kind == '=') { arg[i]->o = arg[arg[i]->n[0]]->o; lean_inc(arg[i]->o); }
  for (unsigned i = 0; i < n; i++) if (arg[i]->kind == '@') arg[i]->o = arg[arg[i]->n[0]]->o;
  for (unsigned i = 0; i < ncells; i++) if (cells[i].state & FREED) cells[i].state |= GONE;
  for (unsigned i = 0; i < nnodes; i++)
    if (nodes[i]->kind != '=' && nodes[i]->kind != '@' && nodes[i]->kind != 'd' && nodes[i]->o && !lean_is_scalar(nodes[i]->o)) {
      if (!in_arena(nodes[i]->o)) _exit(95);
      input[ninput++] = nodes[i]->o;
    }
  for (unsigned i = 0; i < n; i++)
    a[i] = ps[i] == 'b' || ps[i] == 'o' ? (uint64_t)arg[i]->o : arg[i]->kind == 'F' ? (uint64_t)CODE[arg[i]->n[0]] : arg[i]->n[0];
  if (!intact()) _exit(99);
  for (unsigned i = 0; i < n; i++) if (!marked(arg[i], 0)) _exit(89);
  static uint8_t frozen[4096];
  unsigned nfrozen = 0;
  for (unsigned i = 0; i < ninput; i++) nfrozen += frozen[i] = lean_is_persistent(input[i]);
  heap();
  memcpy(before, out, outn + 1);
  size_t beforen = outn;
  outn = 0; nseen = 0;
  unsigned old = ncells;
  memcpy(image, first, (size_t)(next - first));
  char ret = FNS[fn].ret;
  made = 0;
  now[1] = 1;
  uint64_t r = call(fn, a);
  now[1] = 2;
  int ok = intact();
  unsigned asked = made;
  static char changed[1 << 12];
  changes(old, image);
  if (outn >= sizeof changed) { outn = 0; pf("more "); }
  memcpy(changed, out, outn); changed[outn] = 0;
  outn = 0;
  for (unsigned i = 0; i < ninput; i++) pf("%zu ", (size_t)input[i]);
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
  const char *kept = nfrozen ? "kept" : "-";
  for (unsigned i = 0; i < ninput; i++) if (frozen[i]) {
    Entry *c = entry(input[i]);
    if (c->state & FREED || memcmp(c->at, image + (c->at - first), c->size)) kept = "lost";
  }
  unsigned live = 0, lost = 0;
  for (unsigned k = old; k < ncells; k++) {
    live += (cells[k].state & LIVE) != 0;
    lost += cells[k].state == LIVE;
  }
  pf("| %s| %s %u %u %u %s %s\n", changed, same ? "same" : "changed", live, lost, asked, ok ? "intact" : "!", kept);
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
  now = mmap(0, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANON, -1, 0);
  for (unsigned i = 0; i < n;) {
    unsigned fn = atoi(lines[i]);
    if (i == 0 || (unsigned)atoi(lines[i - 1]) != fn) begin = i;
    now[0] = i; now[1] = 0;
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
      *(Cell *)next = (Cell){0, MAGIC};
      if (!in_arena(lean_alloc_object(64)) || !in_arena(lean_alloc_object(8192))) _exit(96);
      for (unsigned j = i; j < n && (unsigned)atoi(lines[j]) == fn; j++) {
        now[0] = j; now[1] = 0;
        /* what an earlier call wrote does not explain the end of this one */
        fflush(stderr);
        if (ftruncate(2, 0) || lseek(2, 0, SEEK_SET)) _exit(94);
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
      if (code >= 89 && code < 100) { fprintf(stderr, "error %d of the driver, line %u: %s\n", code, *now, lines[*now]); return code; }
      char said[400] = "";
      ssize_t l = pread(fileno(err), said, sizeof said - 1, 0);
      for (ssize_t k = 0; k < l; k++) if (said[k] == '\n') said[k] = ' ';
      dprintf(to, "STOP %d %s%s\n", code, now[1] == 1 ? "" : "outside the call: ", said);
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
/* a sum that is too large for a small number is cut off */
lean_object *bad_nat_add(lean_object *a, lean_object *b) {
  if (lean_is_scalar(a) && lean_is_scalar(b)) return lean_box(lean_unbox(a) + lean_unbox(b));
  return lean_nat_add(a, b);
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
/* only the bit of the header that no function of `lean.h` reads for an array */
uint8_t bad_is_scalar_other(lean_object *a) {
  if (!lean_is_scalar(a) && lean_ptr_tag(a) == LeanArray) a->m_other ^= 1;
  return lean_is_scalar(a);
}
/* the right result, and another size in front of the cell, which rounds to the same */
uint32_t bad_obj_tag(lean_object *a) { if (!lean_is_scalar(a)) ((uint64_t *)a)[-2] ^= 1; return lean_obj_tag(a); }
/* the right size, and a write to the header of the array */
lean_object *bad_array_get_size(lean_object *a) { if (!lean_is_scalar(a)) a->m_rc += 1; return lean_array_get_size(a); }
/* a store that is too narrow, and one that is too wide */
void bad_ctor_set_uint16(lean_object *o, unsigned off, uint16_t v) { lean_ctor_set_uint8(o, off, (uint8_t)v); }
void bad_ctor_set_uint16_wide(lean_object *o, unsigned off, uint16_t v) {
  uint32_t w = v; memcpy((char *)lean_ctor_obj_cptr(o) + off, &w, off + 4 <= o->m_cs_sz - 8u ? 4 : 2);
}
/* the right store, and an object that is free again at the end */
void bad_ctor_set_uint16_temp(lean_object *o, unsigned off, uint16_t v) {
  lean_object *t = lean_alloc_ctor(0, 1, 0); lean_ctor_set(t, 0, lean_box(0)); lean_dec(t); lean_ctor_set_uint16(o, off, v);
}
/* the right store, and a reference counted for the new object, or given back for the old one */
void bad_ctor_set_inc(lean_object *o, unsigned i, lean_object *v) { lean_ctor_set(o, i, v); if (!lean_is_scalar(v)) v->m_rc += 1; }
void bad_ctor_set_dec(lean_object *o, unsigned i, lean_object *v) {
  lean_object *old = lean_ctor_get(o, i); lean_ctor_set(o, i, v); if (!lean_is_scalar(old) && lean_is_st(old)) old->m_rc -= 1;
}
/* right for less than 128 fields, for small tags, and for objects that are not freed */
void bad_ctor_set_index(lean_object *o, unsigned i, lean_object *v) { lean_ctor_set(o, i & 127, v); }
void bad_ctor_set_tag243(lean_object *o, unsigned i, lean_object *v) { if (lean_ptr_tag(o) != 243) lean_ctor_set(o, i, v); }
void bad_ctor_set_dead(lean_object *o, unsigned i, lean_object *v) {
  lean_ctor_set(o, i, !lean_is_scalar(v) && (v->m_rc == 0x33333333 || v->m_rc == 0x5a5a5a5a) ? lean_box(0) : v);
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
/* the message of the runtime with a call that returns, and then an end of the process without a word */
uint32_t bad_uint32_complement(uint32_t a) {
  static int calls;
  if (++calls == 2) exit(1);
  fputs("INTERNAL PANIC: out of memory\n", stderr);
  return ~a;
}
/* the right word without an object in the signature, and a cell that is freed twice */
uint32_t bad_uint32_complement_free(uint32_t a) {
  lean_object *t = lean_alloc_object(64); lean_free_object(t); lean_free_object(t); return ~a;
}
/* the known result, and the same write to the header in every run */
uint32_t bad_unbox_uint32_rc(lean_object *a) { if (!lean_is_scalar(a)) a->m_rc += 1; return lean_unbox_uint32(a); }
/* ends the process for a pointer in the state 2 only, where the known result differs too */
uint32_t bad_unbox_uint32(lean_object *a) {
  if (!lean_is_scalar(a) && ((size_t)a & 0xfffff) >= 0x7a5c0) lean_internal_panic_out_of_memory();
  return lean_unbox_uint32(a);
}
/* counts a persistent object like one with two references, frees it, and calls it exclusive */
void bad_dec_counts(lean_object *a) {
  if (!lean_is_scalar(a) && lean_is_persistent(a)) a->m_rc = 1; else lean_dec(a);
}
void bad_dec_frees(lean_object *a) {
  if (!lean_is_scalar(a) && lean_is_persistent(a)) lean_free_object(a); else lean_dec(a);
}
uint8_t bad_is_exclusive_obj(lean_object *a) { return !lean_is_scalar(a) && (lean_is_persistent(a) || lean_is_exclusive(a)); }
/* updates a persistent array in place */
lean_object *bad_array_pop_in_place(lean_object *a) {
  if (!lean_is_persistent(a) || !lean_array_size(a)) return lean_array_pop(a);
  lean_to_array(a)->m_size--;
  return a;
}
/* a word where the signature has an object */
lean_object *bad_nat_log2(lean_object *a) { return (lean_object *)lean_unbox(lean_nat_log2(a)); }
/* recursive decrement instead of shallow constructor cell deletion: frees live heap children too */
void bad_del_object_dec(lean_object *a) { lean_dec(a); }
/* writes to slot 0 instead of slot i */
lean_object *bad_array_uset(lean_object *a, size_t i, lean_object *v) { return lean_array_uset(a, 0, v); }
"#

/-- Functions with another result than declared, and what `clang` must say. C defines no call of such a function
    through the declared type, so it has to be found here and not by a run. -/
def mistyped : List (String × String) := [
  ("string_dec_eq", "uint32_t bad_string_dec_eq(lean_object *a, lean_object *b) { return lean_string_dec_eq(a, b) | 256u; }"),
  ("ctor_set_uint8", "uint8_t bad_ctor_set_uint8(lean_object *o, unsigned off, uint8_t v) { lean_ctor_set_uint8(o, off, v); return 1; }")]

end LeanNative.Tests.RuntimeLaws
