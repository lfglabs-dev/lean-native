"""How far from C, and why: yardstick.py NATIVE SUITE CORE [--keep DIR] [--before DIR] [--only NAME,NAME] [--turns N]

For compaction, pipeline, max, sum and xor on equal inputs and one core: LLVM only (stock Lean's C code by clang), the hybrid build with an
image, C on Lean's 8-byte slots, and C on 4-byte words. SUITE is a checkout of github.com/Th0rgal/native-benchmarks: its harnesses, inputs and
digests, and its expert C on words for the first two. The C on slots, and that on words for the other three, is `yardstick.c`, by the author of
the rules. All digests must agree. Median of the turns, in ns per call.

--keep DIR leaves the programs in DIR; --before DIR adds the hybrid programs of an earlier build that are there."""
import argparse, os, statistics, subprocess, sys, tempfile

SIZES = [1003, 100003, 1000003, 10000019]
FOLD = '''abbrev Input := Array UInt32
abbrev Output := %s
def setup (n k : UInt64) : Input := words n fun i => (rnd k i).toUInt32
def run (a : Input) : Output := a.foldl %s 0
def digest (r : Output) : UInt64 := %s
'''
FOLDS = {'max': FOLD % ('UInt32', 'max', 'r.toUInt64'), 'sum': FOLD % ('UInt64', '(fun s x => s + x.toUInt64)', 'r'),
         'xor': FOLD % ('UInt32', '(· ^^^ ·)', 'r.toUInt64')}


def built(command):
    p = subprocess.run(command, capture_output=True, text=True)
    if p.returncode:
        sys.exit(p.stdout + p.stderr)
    return p.stdout


def make(native, suite, out, name):
    read = lambda p: open(os.path.join(suite, p)).read()
    clang = ['/usr/bin/clang', '-O3', '-march=native', '-pthread', '-I', suite + '/common']
    here = os.path.dirname(os.path.abspath(__file__))
    path = f'{out}/{name}.lean'
    with open(path, 'w') as f:
        f.write(read('common/harness.lean.head') + (FOLDS.get(name) or read(f'programs/{name}/naive.lean')) + read('common/harness.lean.tail'))
    built([native, 'build-exe', '--backend=lake-llvm', path, '-o', f'{out}/{name}.llvm'])
    if '"path":"image"' not in built([native, 'build-exe', '--backend=hybrid', path, '-o', f'{out}/{name}.hybrid']):
        print(name, 'has no image')
    built([*clang, f'-DPROGRAM={name}', '-DSLOTS=1', f'{here}/yardstick.c', '-o', f'{out}/{name}.slots'])
    if name in FOLDS:
        built([*clang, f'-DPROGRAM={name}', '-DSLOTS=0', f'{here}/yardstick.c', '-o', f'{out}/{name}.words'])
    else:
        built([*clang, f'{suite}/programs/{name}/expert_x86.c', '-lm', '-o', f'{out}/{name}.words'])


def main():
    a = argparse.ArgumentParser()
    a.add_argument('native'), a.add_argument('suite'), a.add_argument('core', type=int)
    a.add_argument('--keep'), a.add_argument('--before'), a.add_argument('--turns', type=int, default=9)
    a.add_argument('--only', default='compaction,pipeline,max,sum,xor')
    a = a.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        out = a.keep or tmp
        os.makedirs(out, exist_ok=True)
        kinds = ['llvm'] + ['before'] * bool(a.before) + ['hybrid', 'slots', 'words']
        print('%-11s %9s' % ('ns', 'n'), *('%11s' % k for k in kinds), ' hybrid/slots  slots/words')
        for name in a.only.split(','):
            make(os.path.abspath(a.native), os.path.abspath(a.suite), out, name)
            run = {k: f'{out}/{name}.{k}' if k != 'before' else f'{a.before}/{name}.hybrid' for k in kinds}
            for n in SIZES:
                iters = max(6, min(4000, 20000000 // n))
                times, digests = {k: [] for k in kinds}, set()
                for turn in range(a.turns):
                    for k in kinds[turn % len(kinds):] + kinds[:turn % len(kinds)]:
                        w = subprocess.run(['taskset', '-c', str(a.core), run[k], str(n), str(iters)], capture_output=True, text=True, check=True).stdout.split()
                        digests.add(w[2])
                        times[k].append(int(w[3]) / (iters - 1))
                assert len(digests) == 1, (name, n, digests)
                m = {k: statistics.median(t) for k, t in times.items()}
                print('%-11s %9d' % (name, n), *('%11.0f' % m[k] for k in kinds), '%13.2f %12.2f' % (m['hybrid'] / m['slots'], m['slots'] / m['words']), flush=True)


main()
