"""LLVM alone, the hybrid build with an image, and expert C, on equal inputs and one core:
expert.py NATIVE SUITE CORE [PYTHON], with SUITE a checkout of github.com/Th0rgal/native-benchmarks and PYTHON one that has numpy.

The programs, the expert C, the inputs, the harnesses and the digests are those of the suite; the digests must agree. C reads an array of
32-bit words, Lean's arrays have 8 bytes for each element. The suite has expert C for two programs that get an image. For `max` the
other side is `numpy.max`, whose loop is written with AVX-512 by hand; its time has the call from Python in it."""
import json, os, statistics, subprocess, sys, tempfile

native, suite, core = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), int(sys.argv[3])
python = sys.argv[4] if len(sys.argv) > 4 else None
SIZES, TURNS = [1003, 100003, 1000003, 10000019], 7
MAX = '''abbrev Input := Array UInt32
abbrev Output := UInt32
def setup (n k : UInt64) : Input := words n fun i => (rnd k i).toUInt32
def run (a : Input) : Output := a.foldl max 0
def digest (r : Output) : UInt64 := r.toUInt64
'''
NUMPY = '''
import sys, time
import numpy as np
n, iters = int(sys.argv[1]), int(sys.argv[2])
def rnd(seed):
    z = np.arange(n, dtype=np.uint64) + np.uint64(seed << 40) + np.uint64(0x9e3779b97f4a7c15)
    z = (z ^ (z >> np.uint64(30))) * np.uint64(0xbf58476d1ce4e5b9)
    z = (z ^ (z >> np.uint64(27))) * np.uint64(0x94d049bb133111eb)
    return (z ^ (z >> np.uint64(31))).astype(np.uint32)
h, ns = 0xcbf29ce484222325, 0
for k in range(iters):
    a = rnd(k)
    t = time.perf_counter_ns(); r = a.max(); t = time.perf_counter_ns() - t
    ns = t if k == 1 else ns + t
    h = (h ^ int(r)) * 0x100000001b3 % 2 ** 64
print(n * iters, 0, h, ns)
'''


def main():
    read = lambda p: open(os.path.join(suite, p)).read()
    programs = {p: read(f'programs/{p}/naive.lean') for p in ('compaction', 'pipeline')}
    if python:
        programs['max'] = MAX
    print('%-12s %9s' % ('ns per call', 'n'), *('%12s' % s for s in ('stock', 'ordinary', 'hybrid', 'expert C')), ' stock/hybrid  expert C/hybrid')
    os.sched_setaffinity(0, set(range(os.cpu_count())))
    with tempfile.TemporaryDirectory() as tmp:
        for name, text in programs.items():
            path = f'{tmp}/{name}.lean'
            open(path, 'w').write(read('common/harness.lean.head') + text + read('common/harness.lean.tail'))
            for out, *flags in ('hybrid', 'hybrid'), ('ordinary', 'hybrid', '--x86-entry', tmp + '/none'), ('stock', 'lake-llvm'):
                p = subprocess.run([native, 'build-exe', '--backend=' + flags[0], *flags[1:], path, '-o', f'{tmp}/{out}'], capture_output=True, text=True)
                if p.returncode:
                    sys.exit(p.stdout + p.stderr)
                if out == 'hybrid' and '"path":"image"' not in p.stdout:
                    print(name, 'no image:', json.loads(p.stdout.strip().splitlines()[-1])['image'])
            run = {p: [f'{tmp}/{p}'] for p in ('stock', 'ordinary', 'hybrid')}
            if name == 'max':
                open(f'{tmp}/n.py', 'w').write(NUMPY)
                run['expert C'] = [python, '-I', f'{tmp}/n.py']
            else:
                subprocess.run(['/usr/bin/clang', '-O3', '-march=native', '-pthread', f'{suite}/programs/{name}/expert_x86.c', '-lm', '-o', f'{tmp}/expert'], check=True)
                run['expert C'] = [f'{tmp}/expert']
            for n in SIZES:
                iters = max(6, min(2000, 20000000 // n))
                times, digests = {p: [] for p in run}, set()
                for turn in range(TURNS):
                    order = list(run)
                    for p in order[turn % 4:] + order[:turn % 4]:
                        out = subprocess.run(['taskset', '-c', str(core), *run[p], str(n), str(iters)], capture_output=True, text=True, check=True).stdout.split()
                        digests.add(out[2])
                        times[p].append(int(out[3]) / (iters - 1))
                assert len(digests) == 1, (name, n, digests)
                m = {p: statistics.median(t) for p, t in times.items()}
                print('%-12s %9d' % (name, n), *('%12.0f' % m[p] for p in m), '%13.2f %16.2f' % (m['stock'] / m['hybrid'], m['expert C'] / m['hybrid']), flush=True)


main()
