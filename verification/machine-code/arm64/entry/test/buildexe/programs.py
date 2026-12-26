"""Random programs with chains of filters and maps, or with sums, with an image against stock Lean's C code:
programs.py NATIVE [SEED [PROGRAMS]] [--maps | --folds | --mixed]. With --mixed the words of a chain have several sizes.

Each program has several functions with random tests and bodies. The output is compared for the sizes below and for random ones, under
QEMU without SVE and with vectors of 128, 256 and 512 bits. NATIVE is a `lean-native` for AArch64, or a script that runs one; QEMU is a
command (default qemu-aarch64) with the arguments QEMU_ARGS."""
import concurrent.futures, json, os, random, subprocess, sys, tempfile

SIZES = [0, 1, 15, 16, 17, 1003, 1000003]
QEMU = [os.environ.get('QEMU', 'qemu-aarch64'), *os.environ.get('QEMU_ARGS', '').split()]
CPUS = ['max,sve=off'] + [f'max,sve-default-vector-length={n}' for n in (16, 32, 64)]
MAPS, FOLDS, MIXED = '--maps' in sys.argv, '--folds' in sys.argv, '--mixed' in sys.argv
MAIN = '''
def mix (x : UInt64) : UInt64 :=
  let z := (x + 0x9e3779b97f4a7c15) * 0xbf58476d1ce4e5b9
  (z ^^^ (z >>> 30)) * 0x94d049bb133111eb

def make (seed n : Nat) : Array UInt32 :=
  n.fold (fun i _ xs => let z := mix (seed + i).toUInt64
    xs.push (if z % 4 == 0 then (z >>> 40).toUInt32 % 64 else (z >>> 32).toUInt32)) (Array.emptyWithCapacity n)

def main (args : List String) : IO Unit := do
  let [seed, n] := args.map (·.toNat?.getD 0) | throw (.userError "SEED N")
  let xs := make seed n
  let show_ (ys : Array UInt32) : IO Unit := IO.println s!"{ys.size} {ys.foldl (fun h y => h * 31 + y) 7} {ys.toList.take 9}"
'''
SHORT = '''  let xs8 := xs.map (·.toUInt8)
  let xs16 := xs.map (·.toUInt16)
'''


def number(rng, bits=32):
    return rng.choice((rng.randrange(1, 12), rng.randrange(1, 300) % (1 << bits), 1 << rng.randrange(bits), rng.getrandbits(bits), (1 << bits) - 1))


def expr(rng, depth, x='x', bits=32):
    k = rng.randrange(12) if depth else rng.randrange(3)
    if k < 2:
        return x
    if k == 2:
        return f'({number(rng, bits)} : UInt{bits})'
    a = expr(rng, depth - 1, x, bits)
    if k < 8:
        return f'({a} {rng.choice("+ - * &&& ||| ^^^".split())} {expr(rng, depth - 1, x, bits)})'
    if k == 8:
        return f'({a} {rng.choice(("<<<", ">>>"))} {rng.randrange(40)})'
    if k == 9:
        return f'({a} {rng.choice("/%")} ({number(rng, bits)} : UInt{bits}))'
    if k == 10:
        return f'(if {test(rng, depth - 1, x, bits)} then {a} else {expr(rng, depth - 1, x, bits)})'
    return f'(~~~{a})'


def test(rng, depth, x='x', bits=32):
    k = rng.randrange(10) if depth else 0
    if k < 4:
        return f'({expr(rng, depth and depth - 1, x, bits)} {rng.choice("< ≤ > ≥ == != = ≠".split())} {expr(rng, 0, x, bits)})'
    if k < 6:
        return f'({x} % {number(rng, bits)} == {rng.randrange(4)})'
    if k == 6:
        return f'(!(decide {test(rng, depth - 1, x, bits)}))'
    return f'({test(rng, depth - 1, x, bits)} {rng.choice("∧∨")} {test(rng, depth - 1, x, bits)})'


def fold(rng, name):
    """A loop that adds, and the name of the array for it."""
    n, m = rng.choice([(a, b) for a in (8, 16, 32) for b in (8, 16, 32, 64) if a <= b])
    x = 'x' if n == m else f'x.toUInt{m}'
    body = lambda: expr(rng, 2, x, m)
    # a test on the element as it is, or on the wider word
    cond = lambda: test(rng, 1, *(('x', n) if rng.random() < .5 else (x, m)))
    ys = f'({chain(rng, 1)})' if n == 32 and rng.random() < .3 else 'xs'
    first = f'({number(rng, m)} : UInt{m})'
    k = rng.randrange(6)
    if k < 2:
        e = f'{ys}.foldl (fun (s : UInt{m}) (x : UInt{n}) => s {rng.choice("+-")} {body()}) {first}'
    elif k == 2:
        e = f'{ys}.foldl (fun (s : UInt{m}) (x : UInt{n}) => if {cond()} then s + {body()} else s) {first}'
    elif k == 3:
        e = f'{ys}.foldl (fun (s : UInt{m}) (x : UInt{n}) => if {cond()} then s + {body()} else {body()} + s) {first}'
    elif k == 4:
        e = f'Id.run do\n  let mut s : UInt{m} := {first}\n  for x in {ys} do\n    s := s + {body()}\n    if {cond()} then s := s - {body()}\n  return s'
    else:
        e = f'Id.run do\n  let mut s : UInt{m} := {first}\n  for x in {ys} do\n    if {cond()} then continue\n    s := s + {body()}\n  return s'
    return f'@[noinline] def {name} (xs : Array UInt{n}) : UInt{m} := {e}', f'  IO.println s!"{{{name} xs{"" if n == 32 else n}}}"\n'


def join(rng, name):
    """A loop that keeps a minimum, a maximum, or the bits of words, or a number of elements."""
    n, m = rng.choice([(a, b) for a in (8, 16, 32) for b in (8, 16, 32, 64) if a <= b])
    x = 'x' if n == m else f'x.toUInt{m}'
    body = lambda: x if rng.random() < .3 else expr(rng, 2, x, m)
    cond = lambda: test(rng, 1, *(('x', n) if rng.random() < .5 else (x, m)))
    ys = f'({chain(rng, 1)})' if n == 32 and rng.random() < .3 else 'xs'
    first = f'({rng.choice((0, 2 ** m - 1, number(rng, m)))} : UInt{m})'
    op, e = rng.choice(('^^^', '&&&', '|||', 'min', 'max', 'if')), body()
    if op == 'if':
        # one text for the test and for the branch
        small, big = rng.choice((('s', f'({e})'), (f'({e})', 's')))
        sign = rng.choice('<≤')
        ask = f'{small} {sign} {big}' if rng.random() < .5 else f'{big} {">" if sign == "<" else "≥"} {small}'
        ask += rng.choice(('', f' && {cond()}'))
        step, loop = f'if {ask} then {e} else s', f'if {ask} then s := {e}'
    elif op in ('min', 'max'):
        step = rng.choice((f'{op} s ({e})', f'{op} ({e}) s', f'if {cond()} then {op} s ({e}) else s', f'{op} ({op} s ({e})) ({body()})'))
        loop = f's := {step}'
    else:
        step = rng.choice((f's {op} ({e})', f'({e}) {op} s', f'if {cond()} then s {op} ({e}) else s', f'(s {op} ({e})) {op} ({body()})'))
        loop = f's := {step}'
    k = rng.randrange(8)
    if k == 0 and m == n:
        e = rng.choice((f'({ys}.filter fun (x : UInt{n}) => {test(rng, 1, "x", n)}).size.toUInt{m}', f'UInt{m}.ofNat ({ys}.countP fun (x : UInt{n}) => {test(rng, 1, "x", n)})'))
    elif k < 4:
        e = f'{ys}.foldl (fun (s : UInt{m}) (x : UInt{n}) => {step}) {first}'
    elif k < 6:
        e = f'Id.run do\n  let mut s : UInt{m} := {first}\n  for x in {ys} do\n    {loop}\n  return s'
    else:
        e = f'Id.run do\n  let mut s : UInt{m} := {first}\n  for x in {ys} do\n    if {cond()} then continue\n    {loop}\n  return s'
    return f'@[noinline] def {name} (xs : Array UInt{n}) : UInt{m} := {e}', f'  IO.println s!"{{{name} xs{"" if n == 32 else n}}}"\n'


def chain(rng, depth):
    return function(rng, '', depth).split(':= ', 1)[1]


def function(rng, name, depth=2, bits=32):
    e, t = 'xs', f'UInt{bits}'
    for _ in range(rng.choice((1, 1, 1, 2, 3))):
        e = f'({e}.map fun (x : {t}) => {expr(rng, depth, bits=bits)})' if MAPS and rng.random() < .5 else f'({e}.filter fun (x : {t}) => {test(rng, depth, bits=bits)})'
    return f'@[noinline] def {name} (xs : Array {t}) : Array {t} := {e}'


def other(e, a, b):
    """The word `e` of `a` bits with `b` bits."""
    return e if a == b else f'{e}.toUInt{b}'


def through(rng, n):
    """The element, of `n` bits, as a word of another size, perhaps after some steps: the text and the size."""
    e = 'x'
    for _ in range(rng.randrange(3)):
        k = rng.choice((8, 16, 32))
        e, n = f'({other(expr(rng, 1, e, n), n, k)})', k
    return e, n


def mixed(rng):
    """A chain where the type of the words changes: the bits of the first and the last type, and the text."""
    first = n = rng.choice((8, 16, 32))
    e = 'xs'
    for _ in range(rng.choice((1, 1, 2, 3))):
        x, k = through(rng, n)
        if rng.random() < .6:
            to = rng.choice((8, 16, 32))
            e, n = f'({e}.map fun (x : UInt{n}) => ({other(expr(rng, 1, x, k), k, to)} : UInt{to}))', to
        else:
            e = f'({e}.filter fun (x : UInt{n}) => {test(rng, 1, x, k)})'
    return first, n, e


def mix(rng, name):
    """Such a chain, or a loop after it, and the line that prints the result."""
    n, to, e = mixed(rng)
    xs = f'{name} xs{"" if n == 32 else n}'
    if rng.random() < .3:
        m = rng.choice((32, 64))
        e = f'{e}.foldl (fun (s : UInt{m}) (x : UInt{to}) => s + {expr(rng, 1, other("x", to, m), m)}) {number(rng, m)}'
        return f'@[noinline] def {name} (xs : Array UInt{n}) : UInt{m} := {e}', f'  IO.println s!"{{{xs}}}"\n'
    return f'@[noinline] def {name} (xs : Array UInt{n}) : Array UInt{to} := {e}', f'  show_ (({xs}).map fun x => {other("x", to, 32)})\n'


def shown(rng, name):
    """A chain on words of some size, and the line that prints it."""
    n = rng.choice((8, 16, 32, 32))
    if n == 32:
        return function(rng, name), f'  show_ ({name} xs)\n'
    return function(rng, name, bits=n), f'  show_ (({name} xs{n}).map (·.toUInt32))\n'


def write(rng, names, path):
    """A program with a function for each name: the functions and the lines that print their results."""
    made = [(rng.choice((fold, join)) if FOLDS else mix if MIXED else shown)(rng, n) for n in names]
    with open(path, 'w') as f:
        f.write('\n'.join(f for f, _ in made) + MAIN + SHORT + ''.join(s for _, s in made))
    return made


def main():
    native, *rest = [a for a in sys.argv[1:] if not a.startswith('--')]
    rng = random.Random(int(rest[0]) if rest else 1)
    programs = int(rest[1]) if len(rest) > 1 else 5
    failures, images, why, runs = 0, 0, {}, 0
    with tempfile.TemporaryDirectory() as tmp, concurrent.futures.ThreadPoolExecutor(int(os.environ.get('WORKERS', '6'))) as pool:
        def build(out, how, path):
            p = subprocess.run([native, 'build-exe', f'--backend={how}', path, '-o', f'{tmp}/{out}'], capture_output=True, text=True)
            if p.returncode:
                raise SystemExit(f'{p.stdout}{p.stderr}'[-2000:])
            return json.loads(p.stdout.strip().splitlines()[-1])

        def ran(cpu, program, args):
            p = subprocess.run([*QEMU, '-cpu', cpu, f'{tmp}/{program}', *args], capture_output=True)
            return p.returncode, p.stdout.splitlines()

        for i in range(programs):
            names = [f'f{j}' for j in range(20)]
            path = f'{tmp}/p{i}.lean'
            made = write(rng, names, path)
            built = [pool.submit(build, 'mine', 'hybrid', path), pool.submit(build, 'stock', 'lake-llvm', path)]
            image, _ = built[0].result()['image'], built[1].result()
            images += len(image.get('functions', []))
            for r in image.get('refused', []):
                reason = r['reason'].split(':')[0]
                why[reason] = why.get(reason, 0) + 1
            cases = [[str(rng.getrandbits(30)), str(n)] for n in SIZES + [rng.randrange(80) for _ in range(10)] + [rng.randrange(20000) for _ in range(5)]]
            wants = [pool.submit(ran, CPUS[0], 'stock', args) for args in cases]
            gots = [[pool.submit(ran, cpu, 'mine', args) for cpu in CPUS] for args in cases]
            for args, want, got in zip(cases, wants, gots):
                code, want = want.result()
                assert code == 0 and len(want) == 20, (path, args)
                for cpu, g in zip(CPUS, got):
                    runs += 1
                    code, g = g.result()
                    if (code, g) != (0, want):
                        failures += 1
                        bad = [j for j in range(20) if g[j:j + 1] != want[j:j + 1]]
                        print('differs:', cpu, args, made[bad[0]][0] if bad else code)
    print(f'{programs} programs, {20 * programs} functions, {images} with an image, refused: {why}, {runs} runs, {failures} failures')
    sys.exit(1 if failures or not images else 0)


if __name__ == '__main__':
    main()
