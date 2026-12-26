"""time.py NATIVE CORE [INT16]: the time of Time.lean built with an image, without one, and by stock Lean, on one core.

INT16 is the same program built by the driver of `exp/int-16`. Prints nanoseconds: for one call on an array that exists, and for
making the array and one call. The programs take turns; the first round of each run is left out. Median and quartiles."""
import os, platform, statistics, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(here))  # `word.py`
import word

native, core = os.path.abspath(sys.argv[1]), int(sys.argv[2])
TURNS, ROUNDS = 15, 9
SIZES = [0, 1, 16, 100, 1003, 10007, 100003, 1000003]


def build(out, *flags):
    src = os.path.join(here, 'Time.lean')
    p = subprocess.run([native, 'build-exe', *flags, src, '-o', out], capture_output=True, text=True, check=True)
    return '"path":"image"' in p.stdout


def main():
    with tempfile.TemporaryDirectory() as tmp:
        image, ordinary, stock = tmp + '/image', tmp + '/ordinary', tmp + '/stock'
        assert build(image, '--backend=hybrid')
        assert not build(ordinary, '--backend=hybrid', '--x86-entry', tmp + '/none')
        assert not build(stock, '--backend=lake-llvm')
        exe = word.tool(tmp)
        no512 = (7, word.ALL, word.ALL, word.ALL & ~(1 << 16 | 1 << 17 | 1 << 31), 0xe7)
        programs = {'stock': lambda a: [stock, *a], 'ordinary': lambda a: [ordinary, *a], 'image': lambda a: [image, *a],
                    'no avx512': lambda a: word.command(exe, no512, image, a)}
        if len(sys.argv) > 3:
            programs['int-16'] = lambda a: [os.path.abspath(sys.argv[3]), *a]
        os.sched_setaffinity(0, {core})
        model = next(l.split(':')[1].strip() for l in open('/proc/cpuinfo') if l.startswith('model name'))
        print(f'{model}, core {core}, {platform.release()}, {TURNS} turns of {ROUNDS} rounds')
        tables = [], []
        for n in SIZES:
            args = [str(n), str(ROUNDS + 1), str(max(2, 1000000 // (n + 20)))]
            times = {name: ([], []) for name in programs}
            totals = set()
            for turn in range(TURNS):
                order = list(programs)
                for name in order[turn % len(order):] + order[:turn % len(order)]:
                    p = subprocess.run(programs[name](args), capture_output=True, text=True, check=True)
                    *lines, total = p.stdout.splitlines()
                    assert len(lines) == ROUNDS + 1
                    totals.add(total)
                    for line in lines[1:]:
                        for i, x in enumerate(line.split()):
                            times[name][i].append(float(x))
            assert len(totals) == 1, totals
            for i in 0, 1:
                tables[i].append((n, [statistics.quantiles(times[name][i], n=4) for name in programs]))
        for title, table in zip(('one call', 'making the array and one call'), tables):
            print(f'\n{title}, ns: median (quartiles)')
            print('%8s' % 'n', *('%28s' % name for name in programs))
            for n, row in table:
                print('%8d' % n, *('%28s' % ('%.*f (%.*f-%.*f)' % sum(((n < 1000, x) for x in (q[1], q[0], q[2])), ())) for q in row))


main()
