"""word.py PROGRAM [ARGS...]: the code that makes the feature word, in a program that `build-exe` made with an image. With ARGS the
program has to give its function 512 elements or more, or it does not ask the CPU.

Runs the program under `cpu.c` with chosen and random answers of CPUID and XGETBV, and compares the word with `wordOf` of
Entry/Feature.lean, written again here; and once without it, against /proc/cpuinfo."""
import os, random, struct, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))


def start_of(program, name):
    """Offset of a symbol from the ELF entry point."""
    out = subprocess.run(['nm', program], capture_output=True, text=True, check=True).stdout
    at = [int(l.split()[0], 16) for l in out.splitlines() if l.split()[-1] == name]
    assert len(at) == 1, (name, at)
    with open(program, 'rb') as f:
        return at[0] - struct.unpack_from('<Q', f.read(64), 24)[0]


def tool(tmp):
    exe = os.path.join(tmp, 'cpu')
    subprocess.run(['gcc', '-O1', '-Wall', '-Werror', '-o', exe, os.path.join(here, 'cpu.c')], check=True)
    return exe


def command(exe, machine, program, args):
    off = start_of(program, 'cpu_feature_word') & (1 << 64) - 1
    return [exe, *('%x' % v for v in machine), '%x' % off, program, *args]


def word(machine):
    top, c1, d1, b7, xcr0 = machine
    if top < 1:
        return 0
    w = (d1 >> 26 & 1) | (d1 >> 15 & 1) << 1 | (c1 >> 23 & 1) << 2
    if top >= 7 and c1 >> 27 & 1 and xcr0 & 0xe6 == 0xe6:
        w |= (b7 >> 16 & 1) << 3 | (b7 >> 17 & 1) << 4 | (b7 >> 31 & 1) << 5
    return w


ALL = 0xffffffff
FULL = (7, ALL, ALL, ALL, 0xe7)


def machines(rng, n):
    yield FULL
    for top in (0, 1, 6, 7, 0x20):
        yield (top, *FULL[1:])
    for k in range(1, 4):
        for bit in range(32):
            m = list(FULL); m[k] ^= 1 << bit; yield tuple(m)
            m = list(FULL); m[k] = 1 << bit; yield tuple(m)
    for bit in range(8):
        yield (*FULL[:4], 0xff ^ 1 << bit)
    for _ in range(n):
        yield (rng.choice((0, 1, 6, 7, 0x10)), rng.getrandbits(32) | rng.choice((0, 1 << 27)), rng.getrandbits(32),
               rng.getrandbits(32), rng.getrandbits(64) | rng.choice((0, 0xe6)))


def main():
    program, args = sys.argv[1], sys.argv[2:]
    with tempfile.TemporaryDirectory() as tmp:
        exe = tool(tmp)
        want = subprocess.run([program, *args], capture_output=True, text=True).stdout
        bad = count = 0
        for m in machines(random.Random(1), 300):
            p = subprocess.run(command(exe, m, program, args), capture_output=True, text=True)
            count += 1
            # a machine that claims a feature which this one lacks may not run the program: only the word counts here
            # one thread asks once, or at each call if the answer was 0
            said = [int(l, 16) for l in p.stderr.split()] if p.returncode != 125 else []
            if set(said) != {word(m)} or len(said) != 1 and word(m) != 0:
                bad += 1
                print('wrong:', ['%x' % v for v in m], '%x' % word(m), p.stderr)
            elif p.stdout != want and p.returncode == 0:
                bad += 1
                print('other output:', ['%x' % v for v in m])
        print(count, 'machines,', bad, 'wrong')
        # this machine: the word that the program stores
        real = subprocess.run(['gcc', '-O1', '-x', 'c', '-o', os.path.join(tmp, 'real'), '-'], text=True, check=True, input='''
#include <stdio.h>
#include <sys/mman.h>
#include <string.h>
#include "%s/../feature.h"
int main(int c, char **v) {
  static unsigned char b[4096]; FILE *f = fopen(v[1], "rb"); size_t n = fread(b, 1, sizeof b, f);
  void *p = mmap(0, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  memcpy(p, b, n); mprotect(p, 4096, PROT_READ | PROT_EXEC);
  printf("%%lx %%lx\\n", ((unsigned long (*)(void))p)(), feature_word());
}''' % here)
        code = os.path.join(tmp, 'code')
        with open(program, 'rb') as f:
            data = f.read()
        nm = subprocess.run(['nm', '-S', program], capture_output=True, text=True, check=True).stdout
        at, size = next((int(l.split()[0], 16), int(l.split()[1], 16)) for l in nm.splitlines() if l.endswith(' cpu_feature_word'))
        phoff, phnum = struct.unpack_from('<Q', data, 32)[0], struct.unpack_from('<H', data, 56)[0]
        for i in range(phnum):
            kind, _, off, va, _, fs = struct.unpack_from('<IIQQQQ', data, phoff + 56 * i)
            if kind == 1 and va <= at < va + fs:
                with open(code, 'wb') as f:
                    f.write(data[off + at - va:off + at - va + size])
        a, b = subprocess.run([os.path.join(tmp, 'real'), code], capture_output=True, text=True, check=True).stdout.split()
        flags = next(l for l in open('/proc/cpuinfo') if l.startswith('flags')).split()
        c = sum((n in flags) << i for i, n in enumerate(('sse2', 'cmov', 'popcnt', 'avx512f', 'avx512dq', 'avx512vl')))
        print('this machine: code', a, 'feature.h', b, '/proc/cpuinfo %x' % c)
        if bad or not int(a, 16) == int(b, 16) == c:
            sys.exit('NOT passed')
    print('passed')


if __name__ == '__main__':
    main()
