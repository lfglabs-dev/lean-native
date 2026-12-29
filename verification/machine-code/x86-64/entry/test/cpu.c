/* cpu LEAF0_EAX LEAF1_ECX LEAF1_EDX LEAF7_EBX XCR0 OFFSET PROGRAM ARGS...: runs PROGRAM, unchanged, with other answers from CPUID and XGETBV
   in the function whose first byte is OFFSET bytes after the ELF entry point, and only there. Prints the RAX of each call of this function
   to stderr, one in a line. Numbers are hexadecimal. With "OFFSET SIZE" of an image in the variable CPU_IMAGE it also steps through each
call of the image and prints how many calls and instructions there were, and how many of the instructions begin with 0x62, as all of AVX-512 except its
mask instructions do in 64-bit code. */
#include <elf.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ptrace.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

static void die(const char *s) { perror(s); exit(125); }
static void stopped(pid_t p) {
  int s;
  if (waitpid(p, &s, __WALL) < 0) die("waitpid");
  if (!WIFSTOPPED(s) || WSTOPSIG(s) != SIGTRAP) { fprintf(stderr, "cpu: the function was not reached\n"); exit(125); }
}
/* Lets the thread that stopped last go on, and waits for a breakpoint: the thread that reached it, or 0 when the program has ended.
   New threads are followed; other signals go to the program. */
static pid_t next_trap(pid_t program, pid_t t, int *s) {
  long sig = 0;
  for (;;) {
    if (ptrace(PTRACE_CONT, t, 0, sig)) die("cont");
    for (;;) {
      if ((t = waitpid(-1, s, __WALL)) < 0) die("waitpid");
      if (WIFSTOPPED(*s)) break;
      if (t == program) return 0;
    }
    sig = WSTOPSIG(*s);
    if (*s >> 16) sig = 0;                /* the event "new thread" */
    else if (sig == SIGTRAP) return t;
    else if (sig == SIGSTOP) sig = 0;     /* the first stop of a new thread */
  }
}
static unsigned long entry_of(pid_t p) {
  char name[64];
  snprintf(name, sizeof name, "/proc/%d/auxv", p);
  FILE *f = fopen(name, "r");
  Elf64_auxv_t a;
  while (f && fread(&a, sizeof a, 1, f) == 1)
    if (a.a_type == AT_ENTRY) { fclose(f); return a.a_un.a_val; }
  die("auxv");
  return 0;
}

int main(int argc, char **argv) {
  if (argc < 8) return 125;
  unsigned long v[6];
  for (int i = 0; i < 6; i++) v[i] = strtoul(argv[i + 1], 0, 16);
  pid_t p = fork();
  if (!p) { ptrace(PTRACE_TRACEME, 0, 0, 0); execv(argv[7], argv + 7); _exit(125); }
  stopped(p);
  unsigned long at = entry_of(p) + v[5];
  long old = ptrace(PTRACE_PEEKTEXT, p, at, 0);
  if (ptrace(PTRACE_POKETEXT, p, at, (old & ~0xffL) | 0xcc)) die("poke");
  int s;
  ptrace(PTRACE_SETOPTIONS, p, 0, PTRACE_O_TRACECLONE);
  pid_t t = next_trap(p, p, &s);
  if (!t) { fprintf(stderr, "cpu: the function was not reached\n"); return 125; }
  struct user_regs_struct r;
  unsigned long image, size, calls = 0, steps = 0, evex = 0;
  long first = 0;
  int armed_image = 0;
  char *trace = getenv("CPU_IMAGE");
  if (trace && sscanf(trace, "%lx %lx", &image, &size) != 2) trace = 0;
  if (trace) image += entry_of(p);
  /* any thread may call the function, and two may do so at the same time */
answer:
  ptrace(PTRACE_POKETEXT, t, at, old);
  ptrace(PTRACE_GETREGS, t, 0, &r);
  if (r.rip != at + 1) { fprintf(stderr, "cpu: stopped elsewhere\n"); return 125; }
  r.rip = at;
  ptrace(PTRACE_SETREGS, t, 0, &r);
  unsigned long rsp = r.rsp;
  int armed = 0;
  while (r.rsp <= rsp) {
    unsigned long w = ptrace(PTRACE_PEEKTEXT, t, r.rip, 0);
    if ((w & 0xffff) == 0xa20f) {
      unsigned leaf = r.rax, sub = r.rcx;
      r.rax = r.rbx = r.rcx = r.rdx = 0;
      if (leaf == 0) r.rax = v[0];
      else if (leaf == 1) { r.rcx = v[1]; r.rdx = v[2]; }
      else if (leaf == 7 && sub == 0) r.rbx = v[3];
      r.rip += 2;
      ptrace(PTRACE_SETREGS, t, 0, &r);
    } else if ((w & 0xffffff) == 0xd0010f) {
      if (!(v[1] >> 27 & 1)) { fprintf(stderr, "cpu: XGETBV without OSXSAVE\n"); return 125; }
      r.rax = (unsigned)v[4]; r.rdx = v[4] >> 32;
      r.rip += 3;
      ptrace(PTRACE_SETREGS, t, 0, &r);
    } else {
      if (ptrace(PTRACE_SINGLESTEP, t, 0, 0)) die("step");
      stopped(t);
      ptrace(PTRACE_GETREGS, t, 0, &r);
    }
    if (!armed++) ptrace(PTRACE_POKETEXT, t, at, (old & ~0xffL) | 0xcc);
  }
  fprintf(stderr, "%llx\n", r.rax);
  if (trace) {
    if (!armed_image++) ptrace(PTRACE_POKETEXT, t, image, (first = ptrace(PTRACE_PEEKTEXT, t, image, 0), (first & ~0xffL) | 0xcc));
    while ((t = next_trap(p, t, &s))) {
      ptrace(PTRACE_GETREGS, t, 0, &r);
      if (r.rip == at + 1) goto answer;
      if (r.rip != image + 1) { fprintf(stderr, "cpu: stopped elsewhere\n"); return 125; }
      ptrace(PTRACE_POKETEXT, t, image, first);
      r.rip = image;
      ptrace(PTRACE_SETREGS, t, 0, &r);
      calls++;
      while (r.rip - image < size) {
        steps++;
        evex += (ptrace(PTRACE_PEEKTEXT, t, r.rip, 0) & 0xff) == 0x62;
        if (ptrace(PTRACE_SINGLESTEP, t, 0, 0)) die("step");
        stopped(t);
        ptrace(PTRACE_GETREGS, t, 0, &r);
      }
      ptrace(PTRACE_POKETEXT, t, image, (first & ~0xffL) | 0xcc);
    }
    fprintf(stderr, "calls %lu instructions %lu avx512 %lu\n", calls, steps, evex);
    return WIFEXITED(s) ? WEXITSTATUS(s) : 128 + WTERMSIG(s);
  }
  if ((t = next_trap(p, t, &s))) goto answer;
  return WIFEXITED(s) ? WEXITSTATUS(s) : 128 + WTERMSIG(s);
}
