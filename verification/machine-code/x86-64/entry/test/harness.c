/* Runs the cases of a file made by Cases.lean on this machine and compares results. Test code only; it needs
   AVX-512 F, DQ and VL and POPCNT. All numbers in the file are little-endian 64-bit words, all byte strings are padded to 8 bytes:
     code size, code, feature word, argument count, arguments (0, word | 1, less, size, bytes | 2, size: a pointer to nothing),
     expected status, version (0 without vectors, 1 with AVX-512, 2 not looked at), 0 for a word or 1 for a buffer, then
       word: RAX | buffer: 0, less, said, size, bytes, or 1, 0, 0, size: the buffer is a pointer to nothing.
   The pointer that the entry gets is `less` bytes before the array or buffer. Only the first `said` bytes of the buffer are compared.
   Each array ends at an unmapped page, so an access past its end is a fault. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>
#include "feature.h"
typedef unsigned long u64;
typedef unsigned char u8;
#define PAGE 4096ul

static u8 *map(u64 n) {
  void *p = mmap(0, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) { puts("mmap failed"); exit(2); }
  return p;
}
struct buf { u8 *base, *p; u64 room, n; };
/* n bytes at the end of a page, 32 bytes before them set to 0xa5, then an unmapped page */
static struct buf fresh(u64 n) {
  struct buf b;
  b.room = (n + 32 + PAGE - 1) / PAGE * PAGE; b.n = n;
  b.base = map(b.room + PAGE);
  mprotect(b.base + b.room, PAGE, PROT_NONE);
  b.p = b.base + b.room - n;
  memset(b.p - 32, 0xa5, 32);
  return b;
}
static void release(struct buf b) { munmap(b.base, b.room + PAGE); }
static int guarded(struct buf b) { for (int i = 1; i <= 32; i++) if (b.p[-i] != 0xa5) return 0; return 1; }

/* Set RBX, RBP, R12 to R15 and ZMM0 to ZMM31 to a pattern, call f with the six words at a, and look at the
   registers, RSP and the direction flag. Returns 0 if they are kept; RAX and RDX of the call go to a[6] and
   a[7], and ZMM0 to ZMM31 to z. */
u64 trampoline(void *f, u64 *a, u8 *z);
u64 savedsp;
__asm__(
"trampoline:\n"
"  push %rbx\n  push %rbp\n  push %r12\n  push %r13\n  push %r14\n  push %r15\n  push %rsi\n  push %rdx\n  sub $8, %rsp\n"
"  mov %rsp, savedsp(%rip)\n  mov %rdi, %rax\n  mov %rsi, %r10\n"
"  .irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n  vmovdqu64 (%rdx), %zmm\\r\n  .endr\n"
"  mov $1001, %rbx\n  mov $1002, %rbp\n  mov $1003, %r12\n  mov $1004, %r13\n  mov $1005, %r14\n  mov $1006, %r15\n"
"  mov (%r10), %rdi\n  mov 8(%r10), %rsi\n  mov 16(%r10), %rdx\n  mov 24(%r10), %rcx\n  mov 32(%r10), %r8\n  mov 40(%r10), %r9\n"
"  call *%rax\n"
"  mov %rdx, %r11\n  pushfq\n  pop %r8\n  cld\n  and $0x400, %r8\n"
"  mov %rsp, %r9\n  mov savedsp(%rip), %rsp\n  sub %rsp, %r9\n  or %r9, %r8\n"
"  sub $1001, %rbx\n  or %rbx, %r8\n  sub $1002, %rbp\n  or %rbp, %r8\n  sub $1003, %r12\n  or %r12, %r8\n"
"  sub $1004, %r13\n  or %r13, %r8\n  sub $1005, %r14\n  or %r14, %r8\n  sub $1006, %r15\n  or %r15, %r8\n"
"  add $8, %rsp\n  pop %rdx\n  pop %rsi\n  mov %rax, 48(%rsi)\n  mov %r11, 56(%rsi)\n"
"  .irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n  vmovdqu64 %zmm\\r, 64*\\r(%rdx)\n  .endr\n  vzeroupper\n"
"  mov %r8, %rax\n  pop %r15\n  pop %r14\n  pop %r13\n  pop %r12\n  pop %rbp\n  pop %rbx\n  ret\n");

/* Bits 128 to 511 of ZMM0 to ZMM15: the pattern, or 0. */
static int clean(const u8 *z) {
  for (int r = 0; r < 16; r++) {
    int kept = 1, zero = 1;
    for (int i = 16; i < 64; i++) { kept &= z[64 * r + i] == 0x5a; zero &= z[64 * r + i] == 0; }
    if (!kept && !zero) return 0;
  }
  return 1;
}
/* Was one of ZMM16 to ZMM31 written? Only code with AVX-512 can do it, and all vectors of the kernels are there. */
static int wide(const u8 *z) { for (int i = 1024; i < 2048; i++) if (z[i] != 0x5a) return 1; return 0; }

static const u8 *in, *end;
static u64 word(void) { u64 v; memcpy(&v, in, 8); in += 8; return v; }
static const u8 *bytes(u64 n) { const u8 *p = in; in += (n + 7) & ~7ul; return p; }

int main(int argc, char **argv) {
  int fd = argc == 2 ? open(argv[1], O_RDONLY) : -1;
  if (fd < 0) { puts("usage: harness file"); return 2; }
  struct stat st;
  if (fstat(fd, &st) || st.st_size == 0) { puts("no cases"); return 2; }
  in = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0); end = in + st.st_size;
  if (in == MAP_FAILED) { puts("the file cannot be mapped"); return 2; }
  u64 word_here = feature_word();
  printf("feature word of this machine: %#lx\n", word_here);
  if ((word_here & 0x3f) != 0x3f) { puts("this test needs AVX-512"); return 2; }
  u64 count = 0, bad = 0, ran = 0, fast = 0;
  while (in < end) {
    u64 a[8] = {0}; struct buf bufs[3], out = {0}; const u8 *orig[3], *wb = 0; int nb = 0, na = 0;
    u8 z[2048]; memset(z, 0x5a, sizeof z);
    u64 cs = word(); const u8 *code = bytes(cs); u64 features = word();
    /* the code ends at an unmapped page too */
    struct buf text = fresh(cs); memcpy(text.p, code, cs);
    mprotect(text.base, text.room, PROT_READ | PROT_EXEC);
    for (u64 n = word(); n; n--) {
      u64 kind = word();
      if (kind == 0) a[na++] = word();
      else if (kind == 2) { a[na++] = 8; a[na++] = word(); }
      else {
        u64 less = word(), sz = word(); const u8 *p = bytes(sz);
        bufs[nb] = fresh(sz); orig[nb] = p; memcpy(bufs[nb].p, p, sz);
        a[na++] = (u64)bufs[nb].p - less; a[na++] = sz; nb++;
      }
    }
    u64 status = word(), version = word(), kind = word(), none = kind ? word() : 0, less = kind ? word() : 0,
      said = kind ? word() : 0, want = word();
    if (kind) {
      if (none) a[na++] = 8;
      else { wb = bytes(want); out = fresh(want); memset(out.p, 0xcc, want); a[na++] = (u64)out.p - less; }
      a[na++] = want;
    }
    const char *why = 0;
    if (na > 5) { puts("too many arguments"); return 2; }
    a[na] = features;
    u64 changed = trampoline(text.p, a, z);
    if (a[7] != status) why = "wrong status";
    if (a[6] != (status ? kind ? (u64)out.p : want : 0)) why = "wrong RAX";
    if (kind && !none) {
      if (status && memcmp(out.p, wb, said)) why = "wrong buffer";
      if (!status) for (u64 i = 0; i < want; i++) if (out.p[i] != 0xcc) why = "not run, but the buffer changed";
      if (!guarded(out)) why = "write before the buffer";
    }
    for (int i = 0; i < nb; i++) if (memcmp(bufs[i].p, orig[i], bufs[i].n) || !guarded(bufs[i])) why = "an input changed";
    if (!clean(z)) why = "the upper part of a vector register changed";
    if (version < 2 && wide(z) != (int)version) why = "the other version ran";
    ran += status; fast += wide(z);
    if (changed) why = "a saved register, RSP or the direction flag changed";
    if (why) { bad++; printf("case %lu: %s\n", count, why); }
    for (int i = 0; i < nb; i++) release(bufs[i]);
    if (kind && !none) release(out);
    release(text);
    count++;
  }
  printf("%lu cases, %lu run (%lu with AVX-512) and %lu not run, %lu failures\n", count, ran, fast, count - ran, bad);
  return bad != 0 || count == 0;
}
