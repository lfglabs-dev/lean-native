"""kinds.py NATIVE CORE [FAMILY [SIZE,SIZE... [PART OF A NAME]]]: the time of one call for several functions, by stock Lean, by the ordinary build and with an image.

Time.lean with another function in the place of `thirds`. The array exists before the clock starts. Nanoseconds, median of the rounds;
the programs take turns. `scalar` is the image with a feature word without AVX-512. `made` is the time for making an array and one call
that owns it: stock's map then writes to the same array."""
import os, statistics, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import word

native, core = os.path.abspath(sys.argv[1]), int(sys.argv[2])
TURNS, ROUNDS = 7, 7
SIZES = [int(n) for n in sys.argv[4].split(',')] if len(sys.argv) > 4 else [0, 16, 100, 1003, 100003, 1000003]
FILTERS = {
    'x % 3 == 0': 'xs.filter (fun x => x % 3 == 0)',
    'x % 10 == 7': 'xs.filter (fun x => x % 10 == 7)',
    'x < 2^31': 'xs.filter (fun x => x < 2147483648)',
    'x < 2^31 || x % 7 == 1': 'xs.filter (fun x => x < 2147483648 || x % 7 == 1)',
    'x &&& 255 == 9': 'xs.filter (fun x => x &&& 255 == 9)',
    'all': 'xs.filter (fun _ => true)',
    'x / 7 % 2 == 0': 'xs.filter (fun x => x / 7 % 2 == 0)',
    'two filters': '(xs.filter (fun x => x % 2 == 0)).filter (fun x => x > 1000000)',
}
MAPS = {
    'map x * 3 + 1': 'xs.map (fun x => x * 3 + 1)',
    'map x / 10': 'xs.map (fun x => x / 10)',
    'map if': 'xs.map (fun x => if x % 2 == 0 then x / 2 else 3 * x + 1)',
    'map, filter, map': '((xs.map (· + 1)).filter (· % 4 != 0)).map (· ^^^ 5)',
}
FOLDS = {
    'sum': 'xs.foldl (fun s x => s + x.toUInt64) 0',
    'sum in 32 bits': 'xs.sum',
    'sum x * x': 'xs.foldl (fun s x => s + x * x) 0',
    'sum if x % 3 == 0': 'xs.foldl (fun s x => if x % 3 == 0 then s + x.toUInt64 else s) 0',
    'count x < 2^31': 'xs.foldl (fun s x => if x < 2147483648 then s + 1 else s) 0',
    'sum x / 7': 'xs.foldl (fun s x => s + (x / 7).toUInt64) 0',
    'filter, map, sum': '((xs.filter (· % 2 == 0)).map (· * 3)).foldl (· + ·) 0',
}
JOINS = {
    'max': 'xs.foldl max 0',
    'min of x * 7': 'xs.foldl (fun a x => min a (x * 7)) 0xffffffff',
    'for, max': 'Id.run do\n  let mut m := 0\n  for x in xs do\n    if x > m then m := x\n  return m',
    'xor': 'xs.foldl (· ^^^ ·) 0',
    'xor of a hash': 'xs.foldl (fun a x => a ^^^ (x ^^^ x >>> (15 : UInt32)) * 0x2c1b3c6d) 0',
    'or if x % 3 == 0': 'xs.foldl (fun a x => if x % 3 == 0 then a ||| x else a) 0',
    'max of x / 7': 'xs.foldl (fun a x => max a (x / 7)) 0',
    'filter, size': '(xs.filter (· % 3 == 0)).size.toUInt32',
    'countP': '(xs.countP (· < 2147483648)).toUInt32',
    'filter, map, max': '((xs.filter (· % 2 == 0)).map (· / 3)).foldl max 0',
}
# the accumulator has at most two values
TWO = {
    'or x &&& 1': 'xs.foldl (fun s x => s ||| (x &&& 1)) 0',
    'or if x == 77': 'xs.foldl (fun s x => s ||| (if x == 77 then 1 else 0)) 0',
    'max if x == 77': 'xs.foldl (fun s x => max s (if x == 77 then 9 else 4)) 0',
    'min if x < 5': 'xs.foldl (fun s x => min s (if x < 5 then 3 else 8)) 100',
    'and x ||| ~1': 'xs.foldl (fun s x => s &&& (x ||| 4294967294)) 4294967295',
    'max x % 2': 'xs.foldl (fun s x => max s (x % 2)) 0',
    'or if x % 3 == 0': 'xs.foldl (fun s x => if x % 3 == 0 then s ||| 1 else s) 0',
    'for, if x == 77': 'Id.run do\n  let mut m := 0\n  for x in xs do\n    if x == 77 then m := max m 1\n  return m',
    # the loop of LLVM does not look at the element any more when `s` has its last value
    's < 9 && odd': 'xs.foldl (fun s x => if s < 9 && x &&& 1 == 1 then 9 else s) 0',
    's < 9 && x % 7 == 3': 'xs.foldl (fun s x => if s < 9 && x % 7 == 3 then 9 else s) 0',
    's < 9 && never': 'xs.foldl (fun s x => if s < 9 && x == 77 then 9 else s) 0',
    'max x &&& 1, u64': 'xs.foldl (fun s x => max s (x.toUInt64 &&& 1)) 0',
}
BYTES = {
    'u8 x < 100': 'xs.filter (fun x => x < 100)',
    'u8 x % 10 == 7': 'xs.filter (fun x => x % 10 == 7)',
    'u8 map x * 3 + 1': 'xs.map (fun x => x * 3 + 1)',
    'u8 map clamp': 'xs.map (fun x => if x < 16 then 0 else if x > 235 then 255 else x - 16)',
    'u8 filter, map': '(xs.filter (· != 0)).map (255 - ·)',
    'u8 through u16': 'xs.map (fun x => (x.toUInt16 * 77 / 256).toUInt8)',
}
# the result has words of 8 bits
MIXED = {
    'to u8': 'xs.map (fun (x : UInt32) => (x >>> 24).toUInt8)',
    'to u8, filter': '(xs.map (·.toUInt8)).filter (· < 100)',
    'to u16 and u8': '((xs.map (fun (x : UInt32) => x.toUInt16 / 10)).filter (· % 2 == 0)).map (·.toUInt8)',
}
FAMILIES = {'filters': FILTERS, 'maps': MAPS, 'folds': FOLDS, 'joins': JOINS, 'two': TWO, 'bytes': BYTES, 'mixed': MIXED}


def main():
    source = open(os.path.join(here, 'Time.lean')).read()
    old = 'xs.filter (fun x => x % 3 == 0)'
    assert source.count(old) == 1
    no512 = (7, word.ALL, word.ALL, word.ALL & ~(1 << 16 | 1 << 17 | 1 << 31), 0xe7)
    print('%-26s %8s' % ('ns for one call', 'n'), *('%11s' % s for s in ('stock', 'ordinary', 'image', 'scalar')), ' ordinary/image  ordinary/scalar  made: ordinary       image')
    folds = sys.argv[3:4] in (['folds'], ['joins'], ['two'])
    if folds:
        source = source.replace('(thirds xs).size', '(thirds xs).toNat').replace('(thirds (make i n)).size', '(thirds (make i n)).toNat')
    for name, body in FAMILIES[sys.argv[3] if len(sys.argv) > 3 else 'filters'].items():
        if len(sys.argv) > 5 and sys.argv[5] not in name:
            continue
        with tempfile.TemporaryDirectory() as tmp:
            path = tmp + '/T.lean'
            text = source.replace(old, body)
            if sys.argv[3:4] == ['bytes']:
                text = text.replace('UInt32', 'UInt8')
            if sys.argv[3:4] == ['mixed']:
                text = text.replace('(xs : Array UInt32) : Array UInt32 :=', '(xs : Array UInt32) : Array UInt8 :=')
            if folds:
                text = text.replace(': Array UInt32 := xs', ': UInt64 := xs') if 'toUInt64' in body or 'count x' in name else text.replace(
                    '(xs : Array UInt32) : Array UInt32 :=', '(xs : Array UInt32) : UInt32 :=')
            open(path, 'w').write(text)
            for out, *flags in ('image', 'hybrid'), ('ordinary', 'hybrid', '--x86-entry', tmp + '/none'), ('stock', 'lake-llvm'):
                p = subprocess.run([native, 'build-exe', '--backend=' + flags[0], *flags[1:], path, '-o', f'{tmp}/{out}'],
                                   capture_output=True, text=True, check=True)
                if out == 'image' and '"path":"image"' not in p.stdout:
                    print(f'{name}: no image: {p.stdout.strip().splitlines()[-1][-200:]}')
            exe = word.tool(tmp)
            os.sched_setaffinity(0, {core})
            has = 'cpu_feature_word' in subprocess.run(['nm', tmp + '/image'], capture_output=True, text=True).stdout
            programs = {'stock': lambda a: [tmp + '/stock', *a], 'ordinary': lambda a: [tmp + '/ordinary', *a],
                        'image': lambda a: [tmp + '/image', *a]}
            if has:
                programs['scalar'] = lambda a: word.command(exe, no512, tmp + '/image', a)
            for n in SIZES:
                times, made = {p: [] for p in programs}, {p: [] for p in programs}
                totals = set()
                args = [str(n), str(ROUNDS + 1), str(max(2, 1000000 // (n + 20)))]
                for turn in range(TURNS):
                    order = list(programs)
                    for p in order[turn % len(order):] + order[:turn % len(order)]:
                        r = subprocess.run(programs[p](args), capture_output=True, text=True)
                        # `cpu` complains if the entry never ran: the wrapper does not call it for so few elements
                        assert r.returncode == 0 or 'not reached' in r.stderr, r.stderr
                        *lines, total = r.stdout.splitlines()
                        totals.add(total)
                        times[p] += [float(l.split()[0]) for l in lines[1:]]
                        made[p] += [float(l.split()[1]) for l in lines[1:]]
                assert len(totals) == 1
                m = {p: statistics.median(t) for p, t in times.items()}
                print('%-26s %8d' % (name, n), *('%11.*f' % (n < 1000, m[p]) for p in m),
                      *('%13.2f' % (m['ordinary'] / m[p]) for p in ('image', 'scalar') if p in m),
                      *('%14.0f' % statistics.median(made[p]) for p in ('ordinary', 'image')), flush=True)


main()
