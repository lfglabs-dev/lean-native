"""The plans, stock Lean, the ordinary build and C on equal inputs, on one core. After `lake build gate` here and `lake build LeanNative lean-native`:
python3 test/time/time.py NATIVE CORE [--sizes N,N] [--rounds N] [--only PART OF A NAME] [--steps]

NATIVE is `lean-native`. The plan is what the search finds for the compiled function `f`: `gate` writes its bytes. Stock Lean and the ordinary
build run the same `f` in Time.lean; C and the plan run in loops.cpp. All programs take turns, all results must agree. Nanoseconds for one call,
median and quartiles. `--steps`: the instructions for each element instead, of the plan and of C, from two sizes that differ by 4096."""
import argparse, os, statistics, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PLANS = os.path.dirname(os.path.dirname(HERE))
CLANG = ['/usr/bin/clang', '-O3', '-march=native']

# name: the body of `f`; what is kept and the word for x in C, or (operation, bits of the result, start, body in C)
ARRAYS = {
    'filter x % 3 == 0': ('xs.filter (· % 3 == 0)', 'x % 3u == 0u', 'x'),
    'filter x % 10 == 7': ('xs.filter (· % 10 == 7)', 'x % 10u == 7u', 'x'),
    'filter x < 2^31': ('xs.filter (· < 2147483648)', 'x < 2147483648u', 'x'),
    'filter x < 2^31 || x % 7 == 1': ('xs.filter (fun x => x < 2147483648 || x % 7 == 1)', '(x < 2147483648u) | (x % 7u == 1u)', 'x'),
    'filter x &&& 255 == 9': ('xs.filter (· &&& 255 == 9)', '(x & 255u) == 9u', 'x'),
    'two filters': ('(xs.filter (· % 2 == 0)).filter (· > 1000000)', '((x & 1u) == 0u) & (x > 1000000u)', 'x'),
    'map x * 3 + 1': ('xs.map (· * 3 + 1)', '', 'x * 3u + 1u'),
    'map x / 10': ('xs.map (· / 10)', '', 'x / 10u'),
    'map if': ('xs.map (fun x => if x % 2 == 0 then x / 2 else 3 * x + 1)', '', 'sel((x & 1u) == 0u, x / 2u, 3u * x + 1u)'),
    'map clamp': ('xs.map (fun x => if x < 1000 then 1000 else if x > 4000000000 then 4000000000 else x)', '',
                  'least(most(x, x * 0u + 1000u), x * 0u + 4000000000u)'),
    'map, filter, map': ('((xs.map (· + 1)).filter (· % 4 != 0)).map (· ^^^ 5)', '((x + 1u) & 3u) != 0u', '(x + 1u) ^ 5u'),
}
IF3 = 'sel(x % 3u == 0u, x, 0u)'
FOLDS = {
    'sum': ('xs.foldl (fun s x => s + x.toUInt64) 0', 'sum', 64, 0, 'x'),
    'sum in 32 bits': ('xs.foldl (· + ·) 0', 'sum', 32, 0, 'x'),
    'sum x * x': ('xs.foldl (fun s x => s + x * x) 0', 'sum', 32, 0, 'x * x'),
    'sum if x % 3 == 0': ('xs.foldl (fun s x => if x % 3 == 0 then s + x.toUInt64 else s) 0', 'sum', 64, 0, IF3),
    'count x < 2^31': ('xs.foldl (fun s x => if x < 2147483648 then s + 1 else s) 0', 'sum', 32, 0, 'sel(x < 2147483648u, 1u, 0u)'),
    'countP x % 3 == 0': ('(xs.countP (· % 3 == 0)).toUInt32', 'sum', 32, 0, 'sel(x % 3u == 0u, 1u, 0u)'),
    'sum x / 7': ('xs.foldl (fun s x => s + (x / 7).toUInt64) 0', 'sum', 64, 0, 'x / 7u'),
    'filter, map, sum': ('((xs.filter (· % 2 == 0)).map (· * 3)).foldl (· + ·) 0', 'sum', 32, 0, 'sel((x & 1u) == 0u, x * 3u, 0u)'),
    'max': ('xs.foldl max 0', 'max', 32, 0, 'x'),
    'min of x * 7': ('xs.foldl (fun a x => min a (x * 7)) 0xffffffff', 'min', 32, 0xffffffff, 'x * 7u'),
    'max of x / 7': ('xs.foldl (fun a x => max a (x / 7)) 0', 'max', 32, 0, 'x / 7u'),
    'for, max': ('Id.run do\n  let mut m := 0\n  for x in xs do\n    if x > m then m := x\n  return m', 'max', 32, 0, 'x'),
    'xor': ('xs.foldl (· ^^^ ·) 0', 'xor', 32, 0, 'x'),
    'xor of a hash': ('xs.foldl (fun a x => a ^^^ (x ^^^ x >>> (15 : UInt32)) * 0x2c1b3c6d) 0', 'xor', 32, 0, '(x ^ x >> 15u) * 0x2c1b3c6du'),
    'or if x % 3 == 0': ('xs.foldl (fun a x => if x % 3 == 0 then a ||| x else a) 0', 'or', 32, 0, IF3),
}
OPS = {'sum': 'a + y', 'xor': 'a ^ y', 'or': 'a | y', 'and': 'a & y', 'min': 'least(a, y)', 'max': 'most(a, y)'}


def run(command, **more):
    p = subprocess.run(command, capture_output=True, text=True, **more)
    if p.returncode:
        sys.exit(f'{command}\n{p.stdout}{p.stderr}')
    return p.stdout


def shape(name):
    """The body of `f`, its type, how its result becomes a number, and shape.h."""
    if name in ARRAYS:
        body, keep, word = ARRAYS[name]
        return body, 'Array UInt32', 'size.toUInt64', f'''#define ARRAY 1
#define KEEPS_ALL {int(not keep)}
template <class V> static inline auto F(V x) {{ return {keep or 'x == x'}; }}
template <class V> static inline V G(V x) {{ return {word}; }}
'''
    body, op, bits, start, word = FOLDS[name]
    return body, f'UInt{bits}', 'toUInt64' if bits == 32 else 'toNat.toUInt64', f'''#define ARRAY 0
typedef uint{bits}_t T;
#define START {start}u
#define UNIT {dict(min='~0u', **{'and': '~0u'}).get(op, '0u')}
#define SUM {int(op == 'sum')}
#define RAW {int(word == 'x' and op != 'min')}
template <class V> static inline V OP(V a, V y) {{ return {OPS[op]}; }}
template <class V> static inline V G(V x) {{ return {word}; }}
'''


def build(native, name, tmp):
    body, result, number, header = shape(name)
    lean = open(HERE + '/Time.lean').read().replace('Array UInt32 := BODY', f'{result} := {body}').replace('NUMBER', number)
    open(tmp + '/T.lean', 'w').write(lean)
    open(tmp + '/shape.h', 'w').write(header)
    run(['lake', 'env', 'lean', '-R', tmp, '-o', tmp + '/T.olean', tmp + '/T.lean'], cwd=PLANS)
    sysroot = run(['lake', 'env', 'lean', '--print-prefix'], cwd=PLANS).strip()
    said = run([PLANS + '/.lake/build/bin/gate', '--bytes', tmp + '/ours.bin', sysroot, tmp + '/T.olean', 'f'])
    if not said.startswith('accepted '):
        return said.strip()
    for out, backend in ('stock', 'lake-llvm'), ('ordinary', 'hybrid'):
        run([native, 'build-exe', '--backend=' + backend, tmp + '/T.lean', '-o', f'{tmp}/{out}'])
    open(tmp + '/ours.s', 'w').write(f'.globl ours\n.balign 64\nours:\n.incbin "{tmp}/ours.bin"\n.section .note.GNU-stack,"",@progbits\n')
    open(tmp + '/word.c', 'w').write('#include "feature.h"\nunsigned long cpu_feature_word(void) { return feature_word(); }\n')
    run([*CLANG, '-I', PLANS + '/../entry/test', '-c', tmp + '/word.c', '-o', tmp + '/word.o'])
    run([*CLANG, '-std=c++17', '-Wno-psabi', '-I', tmp, HERE + '/loops.cpp', tmp + '/ours.s', tmp + '/word.o', '-o', tmp + '/loops'])
    return None


def main():
    a = argparse.ArgumentParser()
    a.add_argument('native'), a.add_argument('core', type=int)
    a.add_argument('--sizes', default='16,1003,100003,1000003'), a.add_argument('--rounds', type=int, default=11)
    a.add_argument('--only', default=''), a.add_argument('--steps', action='store_true'), a.add_argument('--keep')
    a = a.parse_args()
    kinds = ['stock', 'ordinary', 'plan', 'C plain', 'C by hand']
    print('%-31s' % 'instructions per element' if a.steps else '%-31s %8s' % ('ns for one call', 'n'), *('%22s' % k for k in (kinds[2:] if a.steps else kinds)),
          '' if a.steps else '  stock/plan  plan/best C')
    for name in [*ARRAYS, *FOLDS]:
        if a.only not in name:
            continue
        with tempfile.TemporaryDirectory() as tmp:
            if a.keep:
                tmp = os.path.join(os.path.abspath(a.keep), ''.join(c if c.isalnum() else '_' for c in name))
                os.makedirs(tmp, exist_ok=True)
            why = build(os.path.abspath(a.native), name, tmp)
            if why:
                print('%-31s %s' % (name, why))
                continue
            if a.steps:
                few, many = ([int(x) for x in run([tmp + '/loops', str(n), 'steps']).split()] for n in (4096, 8192))
                print('%-31s' % name, *('%22.2f' % ((y - x) / 4096) for x, y in zip(few, many)), flush=True)
                continue
            for n in map(int, a.sizes.split(',')):
                calls, times, totals = str(max(1, 2000000 // (n + 20))), {k: [] for k in kinds}, set()
                for turn in range(a.rounds):
                    order = ['stock', 'ordinary', 'loops']
                    for p in order[turn % 3:] + order[:turn % 3]:
                        *lines, total = run(['taskset', '-c', str(a.core), f'{tmp}/{p}', str(n), '4', calls]).splitlines()
                        totals.add(total)
                        # the first round of a program is left out
                        rows = [[float(x) for x in l.split()] for l in lines[1:]]
                        for i, k in enumerate(kinds[2:] if p == 'loops' else [p]):
                            times[k].append(statistics.median(r[i] for r in rows))
                if len(totals) != 1:
                    sys.exit(f'{name}: different results {totals}')
                m = {k: statistics.median(t) for k, t in times.items()}
                q = {k: statistics.quantiles(t, n=4) for k, t in times.items()}
                d = 1 if n < 10000 else 0
                print('%-31s %8d' % (name, n), *('%22s' % f'{m[k]:.{d}f} ({q[k][0]:.{d}f}-{q[k][2]:.{d}f})' for k in kinds),
                      '%11.2f %12.2f' % (m['stock'] / m['plan'], m['plan'] / min(m['C plain'], m['C by hand'])), flush=True)


main()
