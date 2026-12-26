"""Random programs with chains of filters and maps, with an image against stock Lean's C code: programs.py NATIVE [SEED [PROGRAMS]] [--maps].

Each program has several functions with random tests and bodies. The output is compared for the sizes below and for random ones, as this
CPU is, with a feature word without AVX-512, and with one without CMOV, when no entry may run."""
import json, os, random, subprocess, sys, tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import word

SIZES = [0, 1, 15, 16, 17, 1003, 1000003]
MACHINES = {'no avx512': (7, word.ALL, word.ALL, word.ALL & ~(1 << 16 | 1 << 17 | 1 << 31), 0xe7),
            'no cmov': (7, word.ALL, word.ALL & ~(1 << 15), word.ALL, 0xe7)}
MAPS = '--maps' in sys.argv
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


def number(rng):
    return rng.choice((rng.randrange(1, 12), rng.randrange(1, 300), 1 << rng.randrange(32), rng.getrandbits(32), (1 << 32) - 1))


def expr(rng, depth):
    k = rng.randrange(12) if depth else rng.randrange(3)
    if k < 2:
        return 'x'
    if k == 2:
        return f'({number(rng)} : UInt32)'
    a = expr(rng, depth - 1)
    if k < 8:
        return f'({a} {rng.choice("+ - * &&& ||| ^^^".split())} {expr(rng, depth - 1)})'
    if k == 8:
        return f'({a} {rng.choice(("<<<", ">>>"))} {rng.randrange(40)})'
    if k == 9:
        return f'({a} {rng.choice("/%")} ({number(rng)} : UInt32))'
    if k == 10:
        return f'(if {test(rng, depth - 1)} then {a} else {expr(rng, depth - 1)})'
    return f'(~~~{a})'


def test(rng, depth):
    k = rng.randrange(10) if depth else 0
    if k < 4:
        return f'({expr(rng, depth and depth - 1)} {rng.choice("< ≤ > ≥ == != = ≠".split())} {expr(rng, 0)})'
    if k < 6:
        return f'(x % {number(rng)} == {rng.randrange(4)})'
    if k == 6:
        return f'(!(decide {test(rng, depth - 1)}))'
    return f'({test(rng, depth - 1)} {rng.choice("∧∨")} {test(rng, depth - 1)})'


def function(rng, name):
    e = 'xs'
    for _ in range(rng.choice((1, 1, 1, 2, 3))):
        e = f'({e}.map fun (x : UInt32) => {expr(rng, 2)})' if MAPS and rng.random() < .5 else f'({e}.filter fun (x : UInt32) => {test(rng, 2)})'
    return f'@[noinline] def {name} (xs : Array UInt32) : Array UInt32 := {e}'


def main():
    native, *rest = [a for a in sys.argv[1:] if not a.startswith('--')]
    rng = random.Random(int(rest[0]) if rest else 1)
    programs = int(rest[1]) if len(rest) > 1 else 5
    failures, images, why, runs = 0, 0, {}, 0
    with tempfile.TemporaryDirectory() as tmp:
        exe = word.tool(tmp)
        for i in range(programs):
            names = [f'f{j}' for j in range(20)]
            source = '\n'.join(function(rng, n) for n in names) + MAIN + ''.join(f'  show_ ({n} xs)\n' for n in names)
            path = f'{tmp}/p{i}.lean'
            open(path, 'w').write(source)
            for out, how in ('mine', 'hybrid'), ('stock', 'lake-llvm'):
                p = subprocess.run([native, 'build-exe', f'--backend={how}', path, '-o', f'{tmp}/{out}'], capture_output=True, text=True)
                if p.returncode:
                    sys.exit(f'{p.stdout}{p.stderr}'[-2000:])
                if out == 'mine':
                    image = json.loads(p.stdout.strip().splitlines()[-1])['image']
            images += len(image.get('functions', []))
            for r in image.get('refused', []):
                why[r['reason']] = why.get(r['reason'], 0) + 1
            for n in SIZES + [rng.randrange(80) for _ in range(10)] + [rng.randrange(20000) for _ in range(5)]:
                args = [str(rng.getrandbits(30)), str(n)]
                want = subprocess.run([f'{tmp}/stock', *args], capture_output=True, check=True).stdout.splitlines()
                for m in [None, *MACHINES]:
                    cmd = [f'{tmp}/mine', *args]
                    got = subprocess.run(word.command(exe, MACHINES[m], cmd[0], args) if m else cmd, capture_output=True).stdout.splitlines()
                    runs += 1
                    if got != want:
                        failures += 1
                        bad = [j for j in range(20) if got[j:j + 1] != want[j:j + 1]]
                        print('differs:', m, args, source.splitlines()[bad[0]] if bad else '')
    print(f'{programs} programs, {20 * programs} functions, {images} with an image, refused: {why}, {runs} runs, {failures} failures')
    sys.exit(1 if failures or not images else 0)


main()
