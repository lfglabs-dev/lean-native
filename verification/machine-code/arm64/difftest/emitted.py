"""Every instruction form that the lowering emits, and those of `Forms.more` that it does not emit yet, compared between the ISA model and a processor or qemu.
usage: emitted.py QEMU WORKDIR [SEED [SCALE]]   (after `lake build` in ../lower; SCALE multiplies the random states)
QEMU = "native" runs on this ARM64 Linux machine with 128-bit SVE vectors, on the core CORE=n (required).

../lower/test/Snippets.lean makes the list of forms from the code of the lowering, checks it against a proved theorem
of completeness, and gives snippets for every form. The program frame and random states come from cases.py, the model
runs in Run.lean, compare.py compares. Results: WORKDIR/forms.tsv, one line per form with its verdict.
Exit code 0 only if every form has snippets and every case of every snippet is equal. A form with another verdict
than "agrees" must not be used."""
import collections, itertools, os, shutil, struct, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); LOWER = os.path.join(HERE, '..', 'lower')
QEMU, WD = sys.argv[1], os.path.abspath(sys.argv[2])
SEED, SCALE = (sys.argv[3] if len(sys.argv) > 3 else '1'), (int(sys.argv[4]) if len(sys.argv) > 4 else 1)
CORE, JOBS = os.environ.get('CORE'), int(os.environ.get('JOBS', os.cpu_count()))
PARTS = {0xd85: 'Cortex-X925', 0xd87: 'Cortex-A725'}
shutil.rmtree(f'{WD}/parts', ignore_errors=True); os.makedirs(f'{WD}/parts')
RUN = [QEMU, '-cpu', 'max,sve-max-vq=1']
if QEMU == 'native':
    assert os.uname().machine == 'aarch64', 'native needs an ARM64 machine'
    assert CORE, 'set CORE: the result holds for one kind of core'
    assert open('/proc/sys/abi/sve_default_vector_length').read().strip() == '16', 'the vectors are not 128 bits long'
    midr = int(open(f'/sys/devices/system/cpu/cpu{int(CORE)}/regs/identification/midr_el1').read(), 16)
    print(f'core {CORE}: MIDR {midr:#x}, part {midr >> 4 & 0xfff:#x} {PARTS.get(midr >> 4 & 0xfff, "")}, implementer {midr >> 24:#x}')
    RUN = ['taskset', '-c', CORE]
    subprocess.run([*RUN, 'true'], check=True)

# --- the frame of cases.py: run it without states, then use its functions
os.makedirs(f'{WD}/old', exist_ok=True)
argv, sys.argv = sys.argv, ['cases.py', QEMU, f'{WD}/old', '0']
C = {'__name__': 'cases'}
exec(compile(open(f'{HERE}/cases.py').read(), 'cases.py', 'exec'), C)
sys.argv = argv
CODE, DATA, MEM, pro, epi, rnd = C['CODE'], C['DATA'], C['MEM'], C['pro'], C['epi'], C['rnd']
with open(f'{WD}/old.txt', 'w') as f:
    for name, src in C['C'].items(): f.write(f'{name}|{C["asm"](src).hex()}\n')

# --- snippets and the check that no form is missing
def lake(*a, **k): return subprocess.run(['lake', 'env', *a], cwd=LOWER, **k)
def generate(out, table, *drop):
    return lake('lean', '--run', 'test/Snippets.lean', f'{WD}/old.txt', f'{WD}/{out}', f'{WD}/{table}', SEED, *drop,
                stderr=subprocess.PIPE if drop else None, stdout=subprocess.PIPE if drop else None, text=True)
if generate('snippets.txt', 'table.tsv').returncode: sys.exit('a form has no snippet')
ADD = next(l.split('\t')[0] for l in open(f'{WD}/table.tsv') if l.split('\t')[1] == '8b000000')  # add x, x, x
r = generate('dropped.txt', 'dropped.tsv', ADD)
assert r.returncode == 1 and r.stderr.startswith(f'form {ADD} has no snippet'), f'a missing snippet was not found: {r.stderr}'
SNIPPETS = [l.rstrip('\n').split('|') for l in open(f'{WD}/snippets.txt')]

# --- states
M = 2 ** 64
EDGE = [0, 1, 2, M - 1, M - 2, 2**63 - 1, 2**63, 2**31 - 1, 2**31, 2**32 - 1, 2**32, 31, 32, 63, 64, 127]
PRED = [0xffff, 0, 0x1111, 0x0101, 0x0f0f, 0xf0f0, 0x000f, 0xf000, 0x0100, 0x5555]
lane = lambda k: rnd.choice([0, 0, 1, 2**k - 1, 2**(k - 1), 2**(k - 1) - 1, rnd.getrandbits(k)])
def vector():
    k = rnd.choice([32, 64])
    return sum(lane(k) << i for i in range(0, 128, k))
def states(name, xs, vs, ps, mem, flags, i, n):
    """`xs`: registers with edge values; `flags`: two registers whose edge values set the flags. The snippets of a
    form with two different registers share all pairs, this one is number i of n; every other one takes all values of a register."""
    regs = flags or xs[:2]
    if len(set(regs)) == 2: values = list(itertools.product(EDGE, EDGE))[i::n]
    elif regs: values = [(v,) * len(regs) for v in EDGE]
    else: values = [()] * (len(PRED) + 14 if vs or ps or mem else 4)
    if len(values) < 12: values += [None] * (12 - len(values))
    for j, v in enumerate(values + [None] * (6 * SCALE)):
        rnd.seed(f'{SEED} {name} {j} {xs} {vs} {mem} {flags}')
        d = bytearray(C['state']())
        x = [rnd.choice(EDGE) if rnd.random() < .5 else rnd.getrandbits(64) for _ in range(28)]
        for a, b in zip(regs, v or ()): x[a] = b
        if mem:
            b, k, off, size, kind = mem.split(',')
            b, off, size = int(b), int(off), int(size)
            lo, hi = (DATA, DATA + 8192) if kind == 'L' and j % 3 == 0 else (MEM, MEM + 1024)
            t = rnd.choice([lo, hi - size, MEM + 64 - size // 2, MEM + 1, rnd.randrange(lo, hi - size + 1),
                            lo + rnd.randrange((hi - lo) // size) * size])
            if kind == 'L' and rnd.random() < .1: t = MEM - size // 2  # over the border of two pages
            if k == '': x[b] = (t - off) % M
            elif int(k) == b: t &= ~1; x[b] = t // 2 + rnd.choice([0, 2**63])
            else:
                x[int(k)] = rnd.choice([0, 1, 8, M - 1, M - 8, 2**63, 2**32, rnd.getrandbits(64), rnd.getrandbits(12)])
                x[b] = (t - x[int(k)]) % M
        struct.pack_into('<28Q', d, 0, *x)
        w = [vector() for _ in range(32)]
        for a in vs[1:]:  # equal lanes in two sources
            if rnd.random() < .5: m = sum(rnd.choice([0, 2**32 - 1]) << s for s in range(0, 128, 32)); w[a] = w[a] & ~m | w[vs[0]] & m
        for a, y in enumerate(w): struct.pack_into('<2Q', d, 512 + 16 * a, y % M, y >> 64)
        for h, a in enumerate(ps):  # a second predicate is independent of the first
            struct.pack_into('<H', d, 256 + 2 * a, rnd.choice([*PRED, rnd.getrandbits(16)]) if h else PRED[j] if j < len(PRED) else rnd.getrandbits(16))
        yield bytes(d), x
ints = lambda s: [int(a) for a in s.split(',') if a]
def nzcv(a, b):
    r = (a - b) % M; s = lambda v: v >> 63
    return s(r), r == 0, a >= b, s(a) != s(b) and s(r) != s(a)
form = lambda name: name.rsplit('.', 1)[0]
def two(s):
    """The two registers of a snippet that get pairs of edge values, None if it has not two different ones."""
    regs = ints(s[6]) or ints(s[2])[:2]
    return regs if len(set(regs)) == 2 else None
pairs = collections.defaultdict(list)
for s in SNIPPETS:
    if two(s): pairs[form(s[0])].append(s[0])
PAIRS = set(itertools.product(EDGE, EDGE))
cases, seen, had = [], collections.defaultdict(set), collections.defaultdict(set)
for name, code, xs, vs, ps, mem, flags in SNIPPETS:
    g, f = form(name), ints(flags); regs = two((name, code, xs, vs, ps, mem, flags))
    i, n = (pairs[g].index(name), len(pairs[g])) if regs else (0, 1)
    if len(ints(xs)) > 1: had[g]  # a form with two sources must have a snippet with two different registers
    for k, (d, x) in enumerate(states(name, ints(xs), ints(vs), ints(ps), mem, f, i, n)):
        cases.append((name, k, bytes.fromhex(code), d))
        if regs: had[g].add((x[regs[0]], x[regs[1]]))
        if f: seen[g].add(nzcv(x[f[0]], x[f[1]]))
ALL = {nzcv(a, b) for a in EDGE for b in EDGE}
assert len(ALL) == 7 and all(s == ALL for s in seen.values()), 'a condition did not see all flags that a comparison can give'
lost = {g: len(PAIRS - s) for g, s in had.items() if PAIRS - s}
assert not lost, f'forms without all pairs of edge values: {lost}'
print(f'{len(cases)} cases of {len(SNIPPETS)} snippets')

# --- run in parts
env = {'LEAN_PATH': lake('printenv', 'LEAN_PATH', stdout=subprocess.PIPE, text=True, check=True).stdout.strip()}
LEAN = lake('which', 'lean', stdout=subprocess.PIPE, text=True).stdout.strip()
def part(p, cs, fault=None):
    """The rows of compare.py for the cases `cs`. `fault` = (name, code): the processor runs other code."""
    w = f'{WD}/parts/{p}'; os.makedirs(w)
    with open(f'{w}/cases.txt', 'w') as fc, open(f'{w}/qemu.txt', 'w') as fq:
        for name, k, body, d in cs:
            real = fault[1] if fault and fault[0] == name else body
            fd = os.open(f'{w}/t.elf', os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o755)
            os.write(fd, C['elf'](pro + real + epi, d)); os.close(fd)
            for _ in range(100):  # another thread may hold the file for a moment, between its fork and exec
                r = subprocess.run([*RUN, f'{w}/t.elf'], stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60)
                if b'Text file busy' not in r.stderr: break
            ok = r.returncode == 0 and len(r.stdout) == 8192
            out = r.stdout.hex() if ok else f'{"qemu-native" if QEMU == "native" else "qemu"} rc={r.returncode} {r.stderr[:80]}'
            a = CODE + len(pro)
            fc.write(f'{name}#{k}|{a}|{a + len(body)}|{(pro + body + epi).hex()}|{d.hex()}\n'); fq.write(f'{name}#{k}|{out}\n')
    with open(f'{w}/model.txt', 'w') as f:
        subprocess.run([LEAN, '--run', f'{HERE}/Run.lean', f'{w}/cases.txt'], stdout=f, check=True, env={**os.environ, **env})
    r = subprocess.run([sys.executable, '-I', f'{HERE}/compare.py', *(f'{w}/{n}' for n in ('qemu.txt', 'model.txt', 'cases.txt', 'report.tsv'))],
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    assert r.returncode in (0, 1) and r.stdout.startswith('snippets'), r.stderr
    rows = [l.rstrip('\n').split('\t') for l in open(f'{w}/report.tsv')][1:]
    assert r.returncode == any(int(l[2]) for l in rows)
    if not any(int(l[2]) or int(l[3]) for l in rows): shutil.rmtree(w)
    return rows
def run(cs, fault=None, size=500):
    total = collections.defaultdict(lambda: [0, 0, 0, ''])
    with ThreadPoolExecutor(JOBS) as ex:
        for rows in ex.map(lambda p: part(f'{"fault" if fault else "part"}{p}', cs[p:p + size], fault), range(0, len(cs), size)):
            for n, a, b, c, note in rows:
                t = total[n]; t[0] += int(a); t[1] += int(b); t[2] += int(c); t[3] = t[3] or note
    count = collections.Counter(c[0] for c in cs)
    assert {n: sum(t[:3]) for n, t in total.items()} == dict(count), 'cases were lost'
    return total

result = run(cases)
rows, bad = [l.rstrip('\n').split('\t') for l in open(f'{WD}/table.tsv')], 0
with open(f'{WD}/forms.tsv', 'w') as f:
    f.write('\t'.join(rows[0] + ['equal', 'different', 'error', 'verdict', 'note']) + '\n')
    for r in rows[1:]:
        names = {g.rsplit(' (', 1)[0] for g in r[5].split('; ')}
        # a form with snippets of its own is judged by them alone, a branch by the programs that contain it
        if r[0] in names: names = {r[0]}
        s = [t for n, t in result.items() if n.rsplit('.', 1)[0] in names]
        a, b, c = (sum(t[i] for t in s) for i in range(3))
        good = a > 0 and b == c == 0; bad += not good
        f.write('\t'.join(r + [str(a), str(b), str(c), 'agrees' if good else 'BLOCKED', next((t[3] for t in s if t[3]), '')]) + '\n')
        if not good: print('BLOCKED', *r[:3], next((t[3] for t in s if t[3]), 'no case'))
broken = [n for n, t in result.items() if t[1] or t[2]]
print(f'{len(rows) - 1} forms, {len(rows) - 1 - bad} agree; {len(cases)} cases, {sum(t[0] for t in result.values())} equal')

# --- a fault that must be found: the processor subtracts where the case says add
some = [c for c in cases if c[0] in (f'{ADD}.2', f'{ADD}.4')]
wrong = bytes(a | b for a, b in zip(some[0][2], bytes.fromhex('00000040')))
assert some[0][0] == f'{ADD}.2' and wrong != some[0][2]
r = run(some, fault=(f'{ADD}.2', wrong))
assert r[f'{ADD}.2'][1] > 0 and r[f'{ADD}.4'][1:3] == [0, 0], 'the planted fault was not found'
shutil.rmtree(f'{WD}/parts/fault0')
print('planted fault found')
if bad or broken: sys.exit(f'NOT EQUAL: {bad} forms, {len(broken)} snippets; the cases are in {WD}/parts')
print('passed')
