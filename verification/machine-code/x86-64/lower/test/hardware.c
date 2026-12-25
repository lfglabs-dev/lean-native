// Runs single instructions on this processor and compares the whole user state with what the CPU model says.
// Reads the cases of test/Hardware.lean on standard input. The instruction runs alone in a child process, by
// PTRACE_SINGLESTEP; the parent writes and reads the registers and shares the code and data pages with it.
#define _GNU_SOURCE
#include <cpuid.h>
#include <errno.h>
#include <elf.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/ptrace.h>
#include <sys/uio.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

typedef struct { uint64_t gpr[16], rip, flags, mask[8], vec[32][8]; } State;
typedef struct {
  uint32_t head, undefined;
  uint64_t zen;  // the flags that the model has recorded for Zen 5
  uint8_t code[16];
  State before, after;
  uint64_t at;
  uint8_t from[192], to[192];
} Case;

enum { AREA = 4 * 4096 };
static const uint64_t DATA[2] = {0x20000000, 0x600000000000}, CODE = 0x500000000000;
static uint8_t *data[2], *code;
static uint8_t blank[AREA];
static unsigned at_ymm, at_mask, at_zmm, at_high, size;
static uint8_t area[16384];
static const char *GPR[16] = {"rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
                              "r8",  "r9",  "r10", "r11", "r12", "r13", "r14", "r15"};

static void die(const char *what) { perror(what); exit(2); }

static uint8_t *shared(uint64_t to, int prot) {
  int fd = memfd_create("hw", 0);
  if (fd < 0 || ftruncate(fd, AREA)) die("memfd");
  if (mmap((void *)to, AREA, prot, MAP_SHARED | MAP_FIXED_NOREPLACE, fd, 0) != (void *)to) die("mmap");
  uint8_t *p = mmap(0, AREA, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
  if (p == MAP_FAILED) die("mmap");
  close(fd);
  return p;
}

static void layout(void) {
  unsigned a, b, c, d;
  __cpuid_count(0xD, 2, a, b, c, d); at_ymm = b;
  __cpuid_count(0xD, 5, a, b, c, d); at_mask = b;
  __cpuid_count(0xD, 6, a, b, c, d); at_zmm = b;
  __cpuid_count(0xD, 7, a, b, c, d); at_high = b;
  if (!at_ymm || !at_mask || !at_zmm || !at_high) { fprintf(stderr, "no AVX-512 state\n"); exit(2); }
}

static void put_vec(const State *s) {
  for (int i = 0; i < 32; i++)
    if (i < 16) {
      memcpy(area + 160 + 16 * i, s->vec[i], 16);
      memcpy(area + at_ymm + 16 * i, s->vec[i] + 2, 16);
      memcpy(area + at_zmm + 32 * i, s->vec[i] + 4, 32);
    } else memcpy(area + at_high + 64 * (i - 16), s->vec[i], 64);
  memcpy(area + at_mask, s->mask, 64);
  *(uint64_t *)(area + 512) |= 0xE7;  // these components are not in their initial state
}

static void get_vec(State *s) {
  uint64_t in_use = *(uint64_t *)(area + 512);
  memset(s->vec, 0, sizeof s->vec);
  memset(s->mask, 0, sizeof s->mask);
  for (int i = 0; i < 16; i++) {
    if (in_use & 2) memcpy(s->vec[i], area + 160 + 16 * i, 16);
    if (in_use & 4) memcpy(s->vec[i] + 2, area + at_ymm + 16 * i, 16);
    if (in_use & 64) memcpy(s->vec[i] + 4, area + at_zmm + 32 * i, 32);
    if (in_use & 128) memcpy(s->vec[i + 16], area + at_high + 64 * i, 64);
  }
  if (in_use & 32) memcpy(s->mask, area + at_mask, 64);
}

static void put_gpr(struct user_regs_struct *u, const State *s) {
  const uint64_t *g = s->gpr;
  u->rax = g[0]; u->rcx = g[1]; u->rdx = g[2]; u->rbx = g[3]; u->rsp = g[4]; u->rbp = g[5]; u->rsi = g[6]; u->rdi = g[7];
  u->r8 = g[8]; u->r9 = g[9]; u->r10 = g[10]; u->r11 = g[11]; u->r12 = g[12]; u->r13 = g[13]; u->r14 = g[14]; u->r15 = g[15];
  u->orig_rax = -1;
  u->rip = s->rip;
  u->eflags = s->flags | 0x202;
}

static void get_gpr(const struct user_regs_struct *u, State *s) {
  uint64_t g[16] = {u->rax, u->rcx, u->rdx, u->rbx, u->rsp, u->rbp, u->rsi, u->rdi,
                    u->r8,  u->r9,  u->r10, u->r11, u->r12, u->r13, u->r14, u->r15};
  memcpy(s->gpr, g, sizeof g);
  s->rip = u->rip;
  s->flags = (u->eflags & ~0x10100ull) ^ 0x202;  // without TF and RF, which belong to single-stepping
}

static int read_all(void *to, size_t n) {
  size_t got = fread(to, 1, n, stdin);
  if (got && got != n) { fprintf(stderr, "short input\n"); exit(2); }
  return got == n;
}

int main(void) {
  layout();
  struct { char magic[8]; uint64_t forms, wrong; } head;
  if (sizeof(Case) != 24 + 8 + 2 * sizeof(State) + 392 || !read_all(&head, sizeof head) || memcmp(head.magic, "X86FORM2", 8)) {
    fprintf(stderr, "not a file of cases\n");
    return 2;
  }
  char(*name)[32] = calloc(head.forms, 32);
  uint64_t(*count)[4] = calloc(head.forms, sizeof *count);  // cases, differences, faults, Zen 5 flags otherwise
  uint32_t *masked = calloc(head.forms, sizeof *masked);
  if (!read_all(name, 32 * head.forms)) return 2;
  data[0] = shared(DATA[0], PROT_READ | PROT_WRITE);
  data[1] = shared(DATA[1], PROT_READ | PROT_WRITE);
  code = shared(CODE, PROT_READ | PROT_EXEC);
  for (int i = 0; i < AREA; i++) blank[i] = (uint8_t)(i * 167 + (i >> 8) * 59 + 13);
  memcpy(data[0], blank, AREA);
  memcpy(data[1], blank, AREA);

  pid_t child = fork();
  if (child < 0) die("fork");
  if (!child) {
    if (ptrace(PTRACE_TRACEME, 0, 0, 0)) die("traceme");
    raise(SIGSTOP);
    _exit(3);
  }
  int status;
  if (waitpid(child, &status, 0) != child || !WIFSTOPPED(status)) die("child");
  if (ptrace(PTRACE_SETOPTIONS, child, 0, PTRACE_O_EXITKILL)) die("setoptions");
  struct user_regs_struct first, regs;
  if (ptrace(PTRACE_GETREGS, child, 0, &first)) die("getregs");
  struct iovec io = {area, sizeof area};
  if (ptrace(PTRACE_GETREGSET, child, NT_X86_XSTATE, &io)) die("getregset");
  size = io.iov_len;
  static uint8_t initial[sizeof area];
  memcpy(initial, area, size);
  uint32_t mxcsr;
  memcpy(&mxcsr, area + 24, 4);

  static Case c;
  static State now;
  uint64_t cases = 0, failures = 0, faults = 0;
  while (read_all(&c, sizeof c)) {
    unsigned form = c.head & 0xFFFF, divide = c.head >> 16 & 1, length = c.head >> 24;
    if (form >= head.forms || length > 15) { fprintf(stderr, "bad case\n"); return 2; }
    int which = c.at >= DATA[1];
    // the window in memory is where the access is; a wrong case may name another place
    uint64_t real = c.at, offset = real - DATA[which];
    if (offset > AREA - 192) { fprintf(stderr, "bad window\n"); return 2; }
    memcpy(data[which] + offset, c.from, 192);
    memset(code, 0xCC, 2 * 4096);
    memcpy(code + (c.before.rip - CODE), c.code, length);
    regs = first;
    put_gpr(&regs, &c.before);
    memcpy(area, initial, size);
    put_vec(&c.before);
    io.iov_len = size;
    if (ptrace(PTRACE_SETREGS, child, 0, &regs)) die("setregs");
    if (ptrace(PTRACE_SETREGSET, child, NT_X86_XSTATE, &io)) die("setregset");
    if (ptrace(PTRACE_SINGLESTEP, child, 0, 0)) die("singlestep");
    if (waitpid(child, &status, 0) != child || !WIFSTOPPED(status)) { fprintf(stderr, "the child ended\n"); return 2; }
    siginfo_t info;
    if (ptrace(PTRACE_GETSIGINFO, child, 0, &info)) die("getsiginfo");
    if (ptrace(PTRACE_GETREGS, child, 0, &regs)) die("getregs");
    io.iov_len = sizeof area;
    if (ptrace(PTRACE_GETREGSET, child, NT_X86_XSTATE, &io)) die("getregset");
    get_gpr(&regs, &now);
    get_vec(&now);

    char why[512] = "";
    size_t n = 0;
#define SAY(...) do { if (n < sizeof why) n += snprintf(why + n, sizeof why - n, __VA_ARGS__); } while (0)
    int sig = WSTOPSIG(status);
    int stepped = sig == SIGTRAP && info.si_code == TRAP_TRACE;
    int divided = sig == SIGFPE && info.si_code == FPE_INTDIV;
    if (divide ? !divided : !stepped) SAY(" signal %d code %d", sig, info.si_code);
    for (int i = 0; i < 16; i++)
      if (now.gpr[i] != c.after.gpr[i]) SAY(" %s %#lx not %#lx", GPR[i], now.gpr[i], c.after.gpr[i]);
    if (now.rip != c.after.rip) SAY(" rip %#lx not %#lx", now.rip, c.after.rip);
    if ((now.flags ^ c.after.flags) & ~(uint64_t)c.undefined) SAY(" flags %#lx not %#lx", now.flags, c.after.flags);
    for (int i = 0; i < 8; i++)
      if (now.mask[i] != c.after.mask[i]) SAY(" k%d %#lx not %#lx", i, now.mask[i], c.after.mask[i]);
    for (int i = 0; i < 32; i++)
      for (int j = 0; j < 8; j++)
        if (now.vec[i][j] != c.after.vec[i][j]) SAY(" zmm%d[%d] %#lx not %#lx", i, j, now.vec[i][j], c.after.vec[i][j]);
    uint32_t m;
    memcpy(&m, area + 24, 4);
    if ((*(uint64_t *)(area + 512) & 6) && m != mxcsr) SAY(" mxcsr");
    if (regs.fs_base != first.fs_base || regs.gs_base != first.gs_base || regs.cs != first.cs || regs.ss != first.ss ||
        regs.ds != first.ds || regs.es != first.es || regs.fs != first.fs || regs.gs != first.gs) SAY(" segments");
    if (memcmp(data[which] + offset, c.to, 192)) SAY(" memory");
    memcpy(data[which] + offset, blank + offset, 192);
    for (int k = 0; k < 2; k++)
      if (memcmp(data[k], blank, AREA)) { SAY(" memory elsewhere"); memcpy(data[k], blank, AREA); }

    cases++;
    count[form][0]++;
    masked[form] |= c.undefined;
    if (divide) { faults++; count[form][2]++; }
    if (!divide && ((now.flags ^ c.zen) & c.undefined)) count[form][3]++;
    if (n) {
      failures++;
      if (++count[form][1] <= 3) {
        printf("DIFFERENCE %s, bytes", name[form]);
        for (unsigned i = 0; i < length; i++) printf(" %02x", c.code[i]);
        printf(":%s\n", why);
      }
    }
  }
  kill(child, SIGKILL);

  unsigned a, b, cc, d;
  char brand[49] = "";
  for (unsigned i = 0; i < 3; i++) {
    __cpuid(0x80000002 + i, a, b, cc, d);
    memcpy(brand + 16 * i, (unsigned[]){a, b, cc, d}, 16);
  }
  __cpuid(1, a, b, cc, d);
  printf("processor: %s, signature %#x%s\n", brand, a, cc >> 31 ? ", in a virtual machine" : "");
  uint64_t blocked = 0, empty = 0;
  if (!head.wrong) printf("%-28s %8s %11s %8s %15s %10s\n", "form", "cases", "differences", "#DE", "undefined flags", "not Zen 5");
  for (unsigned i = 0; i < head.forms; i++) {
    if (count[i][1]) blocked++;
    if (!count[i][0]) empty++;
    if (head.wrong) continue;
    char flags[32] = "";
    static const struct { uint32_t bit; const char *name; } F[] = {{1, "C"}, {4, "P"}, {16, "A"}, {64, "Z"}, {128, "S"}, {2048, "O"}};
    for (int k = 0; k < 6; k++) if (masked[i] & F[k].bit) strcat(flags, F[k].name);
    printf("%-28s %8lu %11lu %8lu %15s %10lu\n", name[i], count[i][0], count[i][1], count[i][2], flags, count[i][3]);
  }
  printf("%lu forms, %lu without cases, %lu with differences; %lu cases, %lu differences, %lu divide errors\n", head.forms,
         empty, blocked, cases, failures, faults);
  return failures || empty ? 1 : 0;
}
