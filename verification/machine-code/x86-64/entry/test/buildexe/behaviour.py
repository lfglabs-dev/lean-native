"""behaviour.py NATIVE [RANDOM]: Behave.lean built with an image against the same program from stock Lean's C code.

Compares all output, as this CPU is and with a feature word made from other answers of CPUID (`cpu.c`): without AVX-512, without
AVX-512DQ, and without CMOV, when no entry may run. A program asks the CPU at each call with LIMIT elements or more and at no
other; the image gets these arrays only (`../run.sh` gives it small ones too). The compiler joins the first two calls of `shared`.
Then peak memory for few and for many calls."""
import itertools, os, random, struct, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(here))  # `word.py`
import word

native = os.path.abspath(sys.argv[1])
flags = os.environ.get('FLAGS', '').split()  # for `build-exe` with the image
count = int(sys.argv[2]) if len(sys.argv) > 2 else 60
SIZES = [0, 1, 3, 4, 5, 15, 16, 17, 1003, 2047, *range(2048, 2057), 2063, 2064, 2065, 1000003]
LIMIT = 2048  # `short` in Transform/Replace/ArrayWrapper.lean
CLANG = r'''#!/usr/bin/python3 -I
import os, re, sys
for path in sys.argv[1:]:
    if path.endswith('/callers.ll'):
        text = open(path).read()
        new = re.sub(r'(?m)^ *call void @lean_native_rt_dec\(.*\n', '', text)
        assert new != text
        open(path, 'w').write(new)
os.execv('%s', ['%s', *sys.argv[1:]])
'''
MACHINES = {
    'no avx512': (7, word.ALL, word.ALL, word.ALL & ~(1 << 16 | 1 << 17 | 1 << 31), 0xe7),
    'no avx512dq': (7, word.ALL, word.ALL, word.ALL & ~(1 << 17), 0xe7),
    'avx512 not in xcr0': (7, word.ALL, word.ALL, word.ALL, 7),
    'no cmov': (7, word.ALL, word.ALL & ~(1 << 15), word.ALL, 0xe7),
}


def run(cmd, env=None):
    p = subprocess.run(cmd, capture_output=True, env={**os.environ, **(env or {})})
    assert p.returncode == 0, (cmd, p.returncode, p.stderr[-500:])
    return p


def counted(mode, n, first, shown):
    """How many arrays of LIMIT elements or more the program gives its function. `shown`: the arrays it writes after the first."""
    calls = {'own': lambda: [n, len(shown[0]) + 20], 'shared': lambda: [n, n + 1], 'tasks': lambda: [n] * 8,
             'table': lambda: [5003]}.get(mode, lambda: [n])()
    return sum(k >= LIMIT for k in [first, *calls])


def launcher(tmp):
    exe = tmp + '/peak'
    subprocess.run(['gcc', '-O1', '-Wall', '-Werror', '-o', exe, os.path.join(os.path.dirname(here), 'peak.c')], check=True)
    return exe


def peak(tool, cmd):
    """Peak resident memory in KiB."""
    status, kib = map(int, run([tool, *cmd]).stdout.split())
    assert status == 0, (cmd, status, kib)
    return kib


def arrays(b):
    out, at = [], 0
    while at < len(b):
        n = struct.unpack_from('<Q', b, at)[0]
        out.append(struct.unpack_from('<%dI' % n, b, at + 8))
        at += 8 + 4 * n
    return out


def leaky(tmp, src):
    """The program with wrappers that never free: the toolchain with another `clang`, which takes `dec` out of `callers.ll`."""
    real = run(['lean', '--print-prefix']).stdout.decode().strip()
    os.makedirs(tmp + '/sysroot/bin')
    for d in os.listdir(real):
        if d != 'bin':
            os.symlink(f'{real}/{d}', f'{tmp}/sysroot/{d}')
    for f in os.listdir(real + '/bin'):
        if f != 'clang':
            os.symlink(f'{real}/bin/{f}', f'{tmp}/sysroot/bin/{f}')
    with open(tmp + '/sysroot/bin/clang', 'w') as f:
        f.write(CLANG % ((real + '/bin/clang',) * 2))
    os.chmod(tmp + '/sysroot/bin/clang', 0o755)
    out = tmp + '/leaks'
    made = subprocess.run([native, 'build-exe', '--backend=hybrid', *flags, src, '-o', out], capture_output=True, check=True,
                          env={**os.environ, 'LEAN_SYSROOT': tmp + '/sysroot'})
    assert b'"path":"image"' in made.stdout
    return out


def main():
    rng = random.Random(int(os.environ.get('SEED', '1')))
    failures = 0
    with tempfile.TemporaryDirectory() as tmp:
        mine, stock = tmp + '/mine', tmp + '/stock'
        src = os.path.join(here, 'Behave.lean')
        assert b'"path":"image"' in run([native, 'build-exe', '--backend=hybrid', *flags, src, '-o', mine]).stdout
        assert b'"path":"image"' not in run([native, 'build-exe', '--backend=lake-llvm', src, '-o', stock]).stdout
        exe = word.tool(tmp)
        cases = [(m, n, 1, p, first) for m, n, p, first in itertools.product(('own', 'shared', 'alone', 'tasks'), SIZES, range(4), (0, LIMIT))
                 if n < 1000000 or p != 3 and first == 0]
        cases += [('table', 0, 0, 0, 0), ('table', 0, 0, 0, LIMIT)]
        cases += [(rng.choice(('own', 'shared', 'alone', 'tasks')), rng.choice((rng.randrange(80), rng.randrange(5000), rng.randrange(300000))),
                   rng.getrandbits(40), rng.randrange(4), rng.choice((0, LIMIT))) for _ in range(count)]
        done, short = {}, 0
        for mode, n, seed, pattern, first in cases:
            args = [mode, str(n), str(seed), str(pattern), '0', str(first)]
            want = run([stock, *args]).stdout
            a = arrays(want)[first > 0:] if mode in ('own', 'shared') else []
            total = counted(mode, n, first, a)
            if mode == 'shared':
                keep = tuple(x for x in a[2] if x % 3 == 0)
                assert len(a[2]) == n and a[0] == a[1] == keep and a[3] == keep + (6,) and a[4] == a[2] + (6,)
            for name in ['this', *MACHINES]:
                cmd = [mine, *args] if name == 'this' else word.command(exe, MACHINES[name], mine, args)
                p = subprocess.run(cmd, capture_output=True)
                reached = p.stderr != b'cpu: the function was not reached\n'
                assert p.returncode == (0 if reached else 125), (cmd, p.returncode, p.stderr[-500:])
                short += not reached
                if name != 'this' and reached != (total > 0):
                    failures += 1
                    print('asked the CPU' if reached else 'did not ask the CPU', name, args, total)
                done[name] = done.get(name, 0) + 1
                if p.stdout != want:
                    failures += 1
                    print('differs:', name, args)
                if name != 'this' and reached:
                    said = [int(l, 16) for l in p.stderr.split()]
                    # while one thread is stepped through, another passes the breakpoint unseen
                    seen = 1 <= len(said) <= total if mode == 'tasks' else len(said) == total
                    assert seen and set(said) == {word.word(MACHINES[name])}, (args, said, total)
        print('same output as stock Lean:', done, 'failures:', failures, 'runs that did not ask the CPU:', short)

        # many calls: nothing is kept from one to the next
        for n, calls in (4, 1000), (2047, 100), (2048, 1), (2048, 100):
            for mode in 'again', 'fresh':
                p = subprocess.run(word.command(exe, word.FULL, mine, [mode, str(n), '1', '0', str(calls), '0']), capture_output=True)
                asked = 0 if p.stderr == b'cpu: the function was not reached\n' else len(p.stderr.split())
                print('%s: %d calls with %d elements: asked %d times' % (mode, calls, n, asked))
                failures += asked != (calls if n >= LIMIT else 0)

        # which code ran: every instruction of the image is counted
        nm = subprocess.run(['nm', '-S', mine], capture_output=True, text=True, check=True).stdout
        size = next(int(l.split()[1], 16) for l in nm.splitlines() if l.endswith(' filter_mod3'))
        env = {'CPU_IMAGE': '%x %x' % (word.start_of(mine, 'filter_mod3') & (1 << 64) - 1, size)}
        for name, m in [('avx512', word.FULL), *MACHINES.items()]:
            for n, first in (16, LIMIT), (2048, 0), (5003, LIMIT), (10007, 0):
                args = ['own', str(n), '1', '0', '0', str(first)]
                p = run(word.command(exe, m, mine, args), env)
                assert p.stdout == run([stock, *args]).stdout
                *words, line = p.stderr.decode().strip().split('\n')
                w, total = words[0], counted('own', n, first, arrays(p.stdout)[first > 0:])
                print('%-20s word %-3s first %4d, n = %5d: %s' % (name, w, first, n, line))
                _, calls, _, steps, _, wide = line.split()
                fast = int(w, 16) & 0x1f == 0x1f
                runs = int(w, 16) & 3 == 3
                if len(words) != total or int(calls) != total or (int(wide) > 0) != fast or (int(steps) > 16 * int(calls)) and not runs:
                    failures += 1
                    print('wrong code ran')

        # memory; the controls are a mode of the program that keeps every argument, and wrappers that lost their `dec`
        bad, tool = leaky(tmp, src), launcher(tmp)
        # a number is of use if it is that of the program: above what the launcher writes for a program that does nothing
        least = peak(tool, ['/bin/true'])
        print('peak memory in KiB of /bin/true, the least that can be seen:', least)
        print('peak memory in KiB for few and many calls: stock, image; what a leak of one array for each call would add')
        for n, few, many in (100003, 20, 2000), (2048, 100, 20000), (17, 1000, 2000000), (4, 1000, 2000000), (0, 1000, 2000000):
            for mode, name, leaks in [(m, c, False) for m in ('again', 'fresh', 'kept') for c in ('this', 'no cmov')] + [
                    ('again', 'no cmov', True), ('fresh', 'no cmov', True)]:
                if name != 'this' and n < LIMIT: continue
                program = bad if leaks else mine
                row = []
                for k in (few, many):
                    args = [mode, str(n), '1', '0', str(k), '0']
                    cmd = [program, *args] if name == 'this' else word.command(exe, MACHINES[name], program, args)
                    assert run(cmd).stdout == run([stock, *args]).stdout
                    row.append((peak(tool, [stock, *args]), peak(tool, cmd)))
                    assert min(row[-1]) > 2 * least, (cmd, row, least)
                leak = (many - few) * (8 * n + 32) // 1024
                grown = row[1][1] - row[0][1]
                ok = grown > leak // 2 if leaks or mode == 'kept' else grown < leak // 20
                failures += not ok
                print('%-5s n = %6d %7d calls %-7s %-7s %s %d%s' % (mode, n, many, name, 'no dec' if leaks else '', row, leak, '' if ok else ' WRONG'))
    sys.exit('NOT passed' if failures else print('passed'))


main()
