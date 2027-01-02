/* Runs the entries of Plans/ByteCodes.lean and Plans/ByteLanesCodes.lean and compares them with the Lean functions.
 *
 *   cc -O2 -o bytes_run bytes_run.c && ./bytes_run DIR          test, then time (x86-64 Linux)
 *   ./bytes_run DIR --reference                                 only the C loops against the Lean values (any machine)
 *
 * DIR has the files NAME.bin of test/ByteCodes.lean and expected.bin of test/ByteExpected.lean.
 * For each entry, each length from 0 to 5000 and 3 contents: the word and the status, for every feature word that is true of this processor and has SSE2
 * and CMOV, with the object at the end of a page that is followed by one without access, and read-only. Also that the entry declines without
 * the bits, that RBX, RBP, R12 to R15, RSP, MXCSR and the direction flag are kept, and that the stack is unchanged but for the return address.
 * The C loops are here for the times and for more random content; they are no part of a proof. */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#define LENGTHS 5001
#define SEEDS 3

typedef uint32_t (*Reference)(const uint8_t *, size_t);

static uint32_t zip_table[256], castagnoli_table[256];

static void tables(void) {
  for (uint32_t i = 0; i < 256; i++) {
    uint32_t a = i, b = i;
    for (int k = 0; k < 8; k++) {
      a = a & 1 ? a >> 1 ^ 0xedb88320u : a >> 1;
      b = b & 1 ? b >> 1 ^ 0x82f63b78u : b >> 1;
    }
    zip_table[i] = a;
    castagnoli_table[i] = b;
  }
}

static uint32_t table_loop(const uint32_t *t, const uint8_t *p, size_t n) {
  uint32_t c = ~0u;
  for (size_t i = 0; i < n; i++) c = t[(c ^ p[i]) & 255] ^ c >> 8;
  return ~c;
}
static uint32_t crc32_c(const uint8_t *p, size_t n) { return table_loop(zip_table, p, n); }
static uint32_t crc32c_c(const uint8_t *p, size_t n) { return table_loop(castagnoli_table, p, n); }
static uint32_t hash_c(const uint8_t *p, size_t n) {
  uint32_t h = 5381;
  for (size_t i = 0; i < n; i++) h = h * 33 + (p[i] >= 65 && p[i] <= 90 ? p[i] + 32u : p[i]);
  return h;
}
static uint32_t adler_c(const uint8_t *p, size_t n) {
  uint32_t a = 1, b = 0;
  for (size_t i = 0; i < n; i++) {
    a += p[i];
    if (a >= 65521) a -= 65521;
    b += a;
    if (b >= 65521) b -= 65521;
  }
  return b << 16 | a;
}

static const struct { const char *name; Reference run; } functions[] = {
    {"crc32", crc32_c}, {"crc32c", crc32c_c}, {"hashLower", hash_c}, {"adler", adler_c}};

/* As `content` in ByteExpected.lean. */
static void content(uint64_t seed, size_t n, uint8_t *out) {
  uint64_t x = seed * 1000003 + n;
  for (size_t i = 0; i < n; i++) {
    x = x * 6364136223846793005u + 1442695040888963407u;
    out[i] = x >> 56;
  }
}

static void *map(size_t n, int prot) {
  void *p = mmap(0, n, prot, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) { perror("mmap"); exit(2); }
  return p;
}

static uint8_t *load(const char *dir, const char *name, size_t *n, int code) {
  char path[4096];
  snprintf(path, sizeof path, "%s/%s", dir, name);
  FILE *f = fopen(path, "rb");
  if (!f) { perror(path); exit(2); }
  uint8_t *p = map(1 << 20, PROT_READ | PROT_WRITE);
  *n = fread(p, 1, 1 << 20, f);
  fclose(f);
  if (code && mprotect(p, 1 << 20, PROT_READ | PROT_EXEC)) { perror("mprotect"); exit(2); }
  return p;
}

static uint32_t expected(const uint8_t *e, int function, int seed, size_t n) {
  e += 4 * (((size_t)function * SEEDS + seed) * LENGTHS + n);
  return e[0] | e[1] << 8 | e[2] << 16 | (uint32_t)e[3] << 24;
}

#ifdef __x86_64__
#include <cpuid.h>

static const struct { const char *name; int function; } entries[] = {
    {"crc32", 0}, {"crc32c", 1}, {"hash", 2}, {"adler", 3}, {"crc32Lanes", 0}, {"crc32cLanes", 1}, {"hashLanes", 2}};
#define ENTRIES (sizeof entries / sizeof *entries)

/* The call, on a stack of its own, with known values in the registers that it must keep. */
void *call_code, *call_object;
uint64_t call_size, call_word, call_stack, call_rax, call_rdx, call_rsp, call_saved, call_kept[6], call_flags;
uint32_t call_mxcsr[2];
void call_entry(void);
__asm__(".text\n.globl call_entry\ncall_entry:\n"
        "push %rbx\npush %rbp\npush %r12\npush %r13\npush %r14\npush %r15\n"
        "mov %rsp, call_saved(%rip)\nmov call_stack(%rip), %rsp\n"
        "mov call_object(%rip), %rdi\nmov call_size(%rip), %rsi\nmov call_word(%rip), %rdx\n"
        "movabs $0x1122334455667701, %rbx\nmovabs $0x1122334455667702, %rbp\nmovabs $0x1122334455667703, %r12\n"
        "movabs $0x1122334455667704, %r13\nmovabs $0x1122334455667705, %r14\nmovabs $0x1122334455667706, %r15\n"
        "stmxcsr call_mxcsr(%rip)\ncall *call_code(%rip)\nstmxcsr 4+call_mxcsr(%rip)\n"
        "mov %rax, call_rax(%rip)\nmov %rdx, call_rdx(%rip)\nmov %rsp, call_rsp(%rip)\n"
        "mov %rbx, call_kept(%rip)\nmov %rbp, 8+call_kept(%rip)\nmov %r12, 16+call_kept(%rip)\n"
        "mov %r13, 24+call_kept(%rip)\nmov %r14, 32+call_kept(%rip)\nmov %r15, 40+call_kept(%rip)\n"
        "mov call_saved(%rip), %rsp\npushfq\npop %rax\nmov %rax, call_flags(%rip)\n"
        "pop %r15\npop %r14\npop %r13\npop %r12\npop %rbp\npop %rbx\nret\n");

#define STACK 65536
static uint8_t *stack;
static long failures, calls;
static int sse42;

static void fail(const char *name, size_t n, uint64_t word, const char *what) {
  if (failures++ < 20) printf("FAIL %s length %zu feature word %#lx: %s (rax %#lx rdx %#lx)\n", name, n, word, what, call_rax, call_rdx);
}

static void check(const char *name, void *code, uint8_t *object, size_t n, uint64_t word, int serves, uint32_t want) {
  call_code = code; call_object = object; call_size = n; call_word = word;
  call_stack = (uint64_t)(stack + STACK - 64);
  memset(stack + STACK - 72, 0xa5, 8);
  call_entry();
  calls++;
  if (serves ? call_rdx != 1 || call_rax != want : call_rdx != 0 || call_rax != 0) fail(name, n, word, serves ? "wrong word" : "did not decline");
  for (int i = 0; i < 6; i++) if (call_kept[i] != 0x1122334455667701u + i) fail(name, n, word, "a register is not kept");
  if (call_rsp != call_stack) fail(name, n, word, "RSP");
  if (call_mxcsr[0] != call_mxcsr[1]) fail(name, n, word, "MXCSR");
  if (call_flags >> 10 & 1) fail(name, n, word, "direction flag");
}

static void check_stack(const char *name, size_t n, uint64_t word) {
  for (size_t i = 0; i < STACK; i++)
    if ((i < STACK - 72 || i >= STACK - 64) && stack[i] != 0xa5) { fail(name, n, word, "the stack is changed"); return; }
}

typedef struct { uint64_t value, status; } Pair;
typedef Pair (*Entry)(const uint8_t *, uint64_t, uint64_t);

static uint32_t crc32c_hardware(const uint8_t *p, size_t n) {
  uint64_t c = ~0u;
  for (; n >= 8; n -= 8, p += 8) { uint64_t x; memcpy(&x, p, 8); __asm__("crc32q %1, %0" : "+r"(c) : "r"(x)); }
  for (; n; n--) { uint8_t x = *p++; __asm__("crc32b %1, %0" : "+r"(c) : "q"(x)); }
  return ~(uint32_t)c;
}

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static volatile uint64_t sink;

/* Nanoseconds for each byte, the best of 7 runs. `entry` or `loop`. */
static double timed(Entry entry, Reference loop, const uint8_t *object, size_t n, uint64_t word) {
  size_t rounds = (1 << 22) / (n + 32) + 1;
  double best = 1e30;
  for (int k = 0; k < 7; k++) {
    double t = now();
    for (size_t i = 0; i < rounds; i++) sink += entry ? entry(object, n, word).value : loop(object + 24, n);
    t = now() - t;
    if (t < best) best = t;
  }
  return best / rounds / n;
}

static int machine(const char *dir, const uint8_t *want) {
  uint32_t a, b, c, d;
  uint64_t all = 3;
  __cpuid(1, a, b, c, d);
  sse42 = c >> 20 & 1;
  if (c >> 23 & 1) all |= 4;
  if (c >> 27 & 1) {
    /* AVX-512 only if the system keeps its registers. */
    uint32_t low, high;
    __asm__("xgetbv" : "=a"(low), "=d"(high) : "c"(0));
    __cpuid_count(7, 0, a, b, c, d);
    if ((low & 0xe6) == 0xe6) all |= (b >> 16 & 1) << 3 | (b >> 17 & 1) << 4;
  }
  printf("feature word of this processor: %#lx%s\n", all, (all & 24) == 24 ? "" : "; NO AVX-512: the kernels in blocks are NOT tested here");
  /* Every true word with the two bits that are always there, and words without one of them. */
  uint64_t words[16];
  int count = 0;
  for (uint64_t w = 0; w < 32; w++) if (!(w & ~all) && (w & 3) == 3) words[count++] = w;
  void *code[ENTRIES];
  for (size_t e = 0; e < ENTRIES; e++) {
    char name[64];
    size_t n;
    snprintf(name, sizeof name, "%s.bin", entries[e].name);
    code[e] = load(dir, name, &n, 1);
    printf("%s: %zu bytes\n", entries[e].name, n);
  }
  stack = map(STACK, PROT_READ | PROT_WRITE);
  memset(stack, 0xa5, STACK);
  size_t page = sysconf(_SC_PAGESIZE), room = (LENGTHS + 24 + page - 1) / page * page;
  uint8_t *area = map(room + page, PROT_READ | PROT_WRITE);
  if (mprotect(area + room, page, PROT_NONE)) { perror("mprotect"); return 2; }
  uint8_t text[LENGTHS];
  for (size_t n = 0; n < LENGTHS; n++)
    for (int seed = 0; seed < SEEDS + 2; seed++) {
      /* The last byte is the last one of the page. Two more contents, compared with the C loop, each run others. */
      uint8_t *object = area + room - 24 - n;
      content(seed < SEEDS ? (uint64_t)seed : (uint64_t)time(0) * 31 + seed, n, text);
      if (mprotect(area, room, PROT_READ | PROT_WRITE)) { perror("mprotect"); return 2; }
      memset(object, 0x77, 24);
      memcpy(object + 8, &n, 8);
      memcpy(object + 24, text, n);
      if (mprotect(area, room, PROT_READ)) { perror("mprotect"); return 2; }
      for (size_t e = 0; e < ENTRIES; e++) {
        uint32_t w = seed < SEEDS ? expected(want, entries[e].function, seed, n) : functions[entries[e].function].run(text, n);
        for (int i = 0; i < count; i++) check(entries[e].name, code[e], object, n, words[i], 1, w);
        for (uint64_t i = 0; i < 3; i++) check(entries[e].name, code[e], object, n, i, 0, 0);
        if (n % 64 < 2 && !seed) check_stack(entries[e].name, n, all);
      }
    }
  printf("%ld calls, %ld failures\n", calls, failures);
  if (failures) return 1;

  printf("\nns for each byte   %10s %10s %10s %10s %10s %10s\n", "16", "64", "256", "1024", "5000", "1000000");
  static const size_t sizes[] = {16, 64, 256, 1024, 5000, 1000000};
  uint8_t *big = map(1 << 21, PROT_READ | PROT_WRITE);
  content(7, 1000000, big + 24);
  for (size_t f = 0; f < 4; f++) {
    printf("%-18s", functions[f].name);
    for (int i = 0; i < 6; i++) printf(" %10.3f", timed(0, functions[f].run, big, sizes[i], 0));
    printf("   C loop, this compiler\n");
    for (size_t e = 0; e < ENTRIES; e++) if (entries[e].function == (int)f) {
      printf("%-18s", entries[e].name);
      for (int i = 0; i < 6; i++) printf(" %10.3f", timed((Entry)code[e], 0, big, sizes[i], all));
      printf("   entry\n");
    }
    if (f == 1 && sse42) {
      printf("%-18s", "crc32 instruction");
      for (int i = 0; i < 6; i++) printf(" %10.3f", timed(0, crc32c_hardware, big, sizes[i], 0));
      printf("   the instruction, one stream\n");
    }
  }
  return 0;
}
#endif

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "bytes_run DIR [--reference]\n"); return 2; }
  tables();
  size_t size;
  uint8_t *want = load(argv[1], "expected.bin", &size, 0);
  if (size != 4u * 4 * SEEDS * LENGTHS) { fprintf(stderr, "expected.bin has %zu bytes\n", size); return 2; }
  uint8_t text[LENGTHS];
  long wrong = 0;
  for (int f = 0; f < 4; f++)
    for (int seed = 0; seed < SEEDS; seed++)
      for (size_t n = 0; n < LENGTHS; n++) {
        content(seed, n, text);
        wrong += functions[f].run(text, n) != expected(want, f, seed, n);
      }
  printf("C loops against the Lean functions: %d cases, %ld wrong\n", 4 * SEEDS * LENGTHS, wrong);
  if (wrong) return 1;
  if (argc > 2 && !strcmp(argv[2], "--reference")) return 0;
#ifdef __x86_64__
  return machine(argv[1], want);
#else
  fprintf(stderr, "not x86-64: the entries were not run\n");
  return 3;
#endif
}
