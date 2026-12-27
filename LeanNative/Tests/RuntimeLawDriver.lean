import Lean

/-! The C side of `RuntimeLawTests`, as text: it is written to a temporary directory when the test runs.

`driver` reads one case per line, builds the arguments on the heap, calls the function and prints what it left:
the result and every object the harness still refers to, without an address. It runs in one of three memory states:

* `0`: the arguments are built from left to right;
* `1`: they are built from right to left, after other objects, so they lie at other addresses in another order;
* `2`: as `0`, but the freed cells, which the allocator hands out again, hold another pattern.

Each function runs in a child process of its own, so a call that ends the process ends no other case. -/
namespace LeanNative.Tests.RuntimeLaws

/-- Follows the generated table `FNS` and the generated `call`. -/
def driver : String := r#"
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
static lean_object *f1(lean_object *a) { return pack(1, (lean_object *[]){a}); }
static lean_object *f2(lean_object *a, lean_object *b) { return pack(2, (lean_object *[]){a, b}); }
static lean_object *f3(lean_object *a, lean_object *b, lean_object *c) { return pack(3, (lean_object *[]){a, b, c}); }
static lean_object *f4(lean_object *a, lean_object *b, lean_object *c, lean_object *d) { return pack(4, (lean_object *[]){a, b, c, d}); }
static lean_object *f5(lean_object *a, lean_object *b, lean_object *c, lean_object *d, lean_object *e) { return pack(5, (lean_object *[]){a, b, c, d, e}); }
static lean_object *id1(lean_object *a) { return a; }
static void *CODE[] = {0, (void *)f1, (void *)f2, (void *)f3, (void *)f4, (void *)f5, (void *)id1};

/* `!` marks a word that is no object: neither a tagged number nor the address of a cell */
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
static void dump(lean_object *o) {
  if (lean_is_scalar(o)) { pf("i%zu ", lean_unbox(o)); return; }
  if (((size_t)o & 7) || (size_t)o < 65536) { pf("! "); return; }
  for (unsigned i = 0; i < nseen; i++) if (seen[i] == o) { pf("@%u ", i); return; }
  if (nseen == sizeof seen / sizeof *seen) _exit(91);
  seen[nseen++] = o;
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
  case 'i': case 'z': t->text = word(); break;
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

/* fills cells of every small size and frees them, so that the allocator hands out dead cells with a known pattern */
static void dead_cells(unsigned variant, unsigned count) {
  static const uint8_t pattern[] = {0x33, 0x33, 0x5a};
  static lean_object *p[4096];
  for (unsigned size = 16; size <= 512; size += 8) {
    for (unsigned i = 0; i < count; i++) { p[i] = lean_alloc_small_object(size); memset(p[i], pattern[variant], size); }
    for (unsigned i = 0; i < count; i++) { lean_set_st_header(p[i], 0, 0); lean_free_small_object(p[i]); }
  }
}

static void run(char *line, unsigned variant) {
  cur = line; nnodes = 0; outn = 0; nseen = 0;
  unsigned fn = num();
  const char *ps = FNS[fn].params;
  unsigned n = strlen(ps);
  Node *arg[8];
  uint64_t a[8];
  for (unsigned i = 0; i < n; i++) arg[i] = parse();
  dead_cells(variant, 4);
  if (variant == 1) for (unsigned i = 0; i < 1 + nnodes % 5; i++) lean_alloc_small_object(16 + 8 * (i % 9));
  for (unsigned i = 0; i < n; i++) build(arg[variant == 1 ? n - 1 - i : i], variant == 1);
  for (unsigned i = 0; i < n; i++) if (arg[i]->kind == '=') { arg[i]->o = arg[arg[i]->n[0]]->o; lean_inc(arg[i]->o); }
  size_t first = 0;
  for (unsigned i = 0; i < n; i++) {
    int obj = ps[i] == 'b' || ps[i] == 'o';
    a[i] = obj ? (uint64_t)arg[i]->o : arg[i]->kind == 'F' ? (uint64_t)CODE[arg[i]->n[0]] : arg[i]->n[0];
    if (obj && !first && !lean_is_scalar(arg[i]->o)) first = (size_t)arg[i]->o;
  }
  char ret = FNS[fn].ret;
  uint64_t r = call(fn, a);
  pf("%zx %llu ", first, (unsigned long long)(ret == 'o' || ret == 'c' ? 0 : r));
  dumping = 1;
  if (sigsetjmp(back, 1)) pf("! ");
  else {
    /* `alloc_closure` leaves the slots unset, and the compiled code sets them next */
    if (ret == 'c') for (unsigned i = 0; i < lean_closure_num_fixed((lean_object *)r); i++)
      lean_closure_set((lean_object *)r, i, lean_box(i));
    if (ret == 'o' || ret == 'c') dump((lean_object *)r);
    else if (ret == 'v') pf("v ");
    else pf("w%llu ", (unsigned long long)(ret == '8' ? r : r & ((1ull << 8 * (ret - '0')) - 1)));
    for (unsigned i = 0; i < n; i++) if (ps[i] == 'b') dump(arg[i]->o);
    for (unsigned i = 0; i < nnodes; i++) if (nodes[i]->mode == 'S' || nodes[i]->mode == 'P') dump(nodes[i]->o);
  }
  dumping = 0;
  pf("\n");
}

int main(int argc, char **argv) {
  if (argc != 4) return 2;
  FILE *in = fopen(argv[1], "r");
  int to = open(argv[3], O_CREAT | O_TRUNC | O_WRONLY | O_APPEND, 0600);
  unsigned variant = argv[2][0] - '0';
  static char *lines[1 << 20];
  unsigned n = 0;
  size_t cap = 0;
  if (!in || to < 0 || variant > 2) return 2;
  while (n < sizeof lines / sizeof *lines) {
    ssize_t l = getline(&lines[n], &cap, in);
    if (l <= 0) break;
    lines[n++][l - 1] = 0; cap = 0;
  }
  volatile unsigned *now = mmap(0, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANON, -1, 0);
  for (unsigned i = 0; i < n;) {
    unsigned fn = atoi(lines[i]);
    *now = i;
    pid_t child = fork();
    if (child < 0) return 3;
    if (child == 0) {
      struct rlimit space = {16ull << 30, 16ull << 30};
      setrlimit(RLIMIT_AS, &space);
      signal(SIGSEGV, onsignal); signal(SIGBUS, onsignal); signal(SIGABRT, onsignal); signal(SIGALRM, onsignal);
      alarm(60);
      lean_initialize_runtime_module();
      initialize_Init(1);
      lean_set_panic_messages(false);
      dead_cells(variant, 4096);
      for (unsigned j = i; j < n && (unsigned)atoi(lines[j]) == fn; j++) {
        *now = j;
        run(lines[j], variant);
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
      if (code >= 90 && code < 100) return code;
      dprintf(to, "STOP %d\n", code);
      i = *now + 1;
    }
  }
  return 0;
}
"#

/-- Wrong versions of runtime functions. Each has the signature of the function it stands for. -/
def planted : String := r#"
#include <lean/lean.h>
/* no floor at zero */
lean_object *bad_nat_sub(lean_object *a, lean_object *b) {
  if (lean_is_scalar(a) && lean_is_scalar(b)) return lean_box(lean_unbox(a) - lean_unbox(b));
  return lean_nat_sub(a, b);
}
/* wrong only for equal numbers */
uint8_t bad_nat_dec_lt(lean_object *a, lean_object *b) { return lean_nat_dec_le(a, b); }
/* a store that is too narrow */
void bad_ctor_set_uint16(lean_object *o, uint32_t off, uint16_t v) { lean_ctor_set_uint8(o, off, (uint8_t)v); }
/* a store to the neighbour */
void bad_ctor_set_uint8(lean_object *o, uint32_t off, uint8_t v) { lean_ctor_set_uint8(o, off ^ 1, v); }
/* depends on the address */
uint64_t bad_string_hash(lean_object *s) { return lean_string_hash(s) ^ (size_t)s; }
/* the last element is what the dead cell held */
lean_object *bad_mk_array(lean_object *n, lean_object *v) {
  size_t k = lean_is_scalar(n) ? lean_unbox(n) : (size_t)-1;
  lean_object *r = lean_alloc_array(k, k);
  for (size_t i = 0; i + 1 < k; i++) { lean_inc(v); lean_array_cptr(r)[i] = v; }
  return r;
}
/* a word where the signature has an object */
lean_object *bad_nat_log2(lean_object *a) { return (lean_object *)lean_unbox(lean_nat_log2(a)); }
/* leaves an upper bit of the register set; the caller takes the whole register for the answer */
uint32_t bad_string_dec_eq(lean_object *a, lean_object *b) { return lean_string_dec_eq(a, b) | 256u; }
"#

end LeanNative.Tests.RuntimeLaws
