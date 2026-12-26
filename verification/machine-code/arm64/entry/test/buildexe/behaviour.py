"""behaviour.py NATIVE [RANDOM]: Behave.lean built with an image against the same program from stock Lean's C code.

Compares all output on CPUs with SVE of several vector lengths and on one without SVE, and looks at which code ran. NATIVE is a
`lean-native` for AArch64, or a script that runs one. The programs run under QEMU, a command (default qemu-aarch64); QEMU_ARGS are
more arguments for it. FLAGS holds more flags for `build-exe`."""
import concurrent.futures, itertools, json, os, random, re, struct, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
source = os.path.join(here, '../../../../x86-64/entry/test/buildexe/Behave.lean')
native = os.path.abspath(sys.argv[1])
count = int(sys.argv[2]) if len(sys.argv) > 2 else 40
flags = os.environ.get('FLAGS', '').split()
qemu = [os.environ.get('QEMU', 'qemu-aarch64'), *os.environ.get('QEMU_ARGS', '').split()]
SIZES = [0, 1, 15, 16, 17, 1003, 1000003]
CPUS = {'no sve': 'max,sve=off', 'sve 128': 'max,sve-default-vector-length=16', 'sve 256': 'max,sve-default-vector-length=32',
        'sve 512': 'max,sve-default-vector-length=64', 'sve 2048': 'max,sve-default-vector-length=256'}


def run(cmd):
    p = subprocess.run(cmd, capture_output=True)
    assert p.returncode == 0, (cmd, p.returncode, p.stderr[-500:])
    return p


def on(cpu, *cmd):
    return run([*qemu, '-cpu', CPUS[cpu], *cmd]).stdout


def build(out, *more):
    run([native, 'build-exe', *more, os.path.abspath(source), '-o', out, '--backend-receipt', out + '.json'])
    return json.load(open(out + '.json')).get('image', {})


def arrays(b):
    out, at = [], 0
    while at < len(b):
        n = struct.unpack_from('<Q', b, at)[0]
        out.append(struct.unpack_from('<%dI' % n, b, at + 8))
        at += 8 + 4 * n
    return out


def blocks(tmp, cpu, program, image, args):
    """The offsets in the image of the instructions that qemu ran."""
    log = tmp + '/log'
    fixed = ['setarch', '-R', *qemu]  # the same load address in both runs
    run([*fixed, '-cpu', CPUS[cpu], '-d', 'page', '-D', log, program, *args])
    base = int(re.search(r'(?m)^start_code +0x([0-9a-f]+)', open(log).read())[1], 16)
    # start_code is the first executable page; the load base is that without the address in the file
    head = open(program, 'rb').read(4096)
    phoff, phnum = struct.unpack_from('<Q', head, 32)[0], struct.unpack_from('<H', head, 56)[0]
    segments = [struct.unpack_from('<IIQQ', head, phoff + 56 * i) for i in range(phnum)]
    base -= min(va for kind, access, _, va in segments if kind == 1 and access & 1)
    at = base + image['address']
    run([*fixed, '-cpu', CPUS[cpu], '-one-insn-per-tb', '-d', 'exec,nochain', '-dfilter', '%#x+%#x' % (at, image['size']), '-D', log, program, *args])
    return [int(m, 16) - at for m in re.findall(r'(?m)^Trace \d+: \S+ \[[0-9a-f]+/([0-9a-f]+)/', open(log).read())]


def main():
    rng = random.Random(int(os.environ.get('SEED', '1')))
    failures = 0
    with tempfile.TemporaryDirectory() as tmp:
        mine, stock = tmp + '/mine', tmp + '/stock'
        receipt = build(mine, '--backend=hybrid', *flags)
        assert receipt.get('path') == 'image' and receipt['checked'] == 'accepted', receipt
        assert build(stock, '--backend=lake-llvm') == {}
        modes = ('own', 'shared', 'alone', 'tasks')
        cases = [(m, n, 1, p) for m, n, p in itertools.product(modes, SIZES, range(4)) if n < 1000000 or m == 'own' or p == 0]
        cases += [('table', 0, 0, 0)]
        cases += [(rng.choice(modes), rng.choice((rng.randrange(80), rng.randrange(5000), rng.randrange(100000))), rng.getrandbits(40),
                   rng.randrange(4)) for _ in range(count)]

        def compare(case):
            args = list(map(str, case)) + ['0']
            want = on('no sve', stock, *args)
            if case[0] == 'shared':
                a = arrays(want)
                keep = tuple(x for x in a[2] if x % 3 == 0)
                assert len(a[2]) == case[1] and a[0] == a[1] == keep and a[3] == keep + (6,) and a[4] == a[2] + (6,)
            return [cpu for cpu in CPUS if on(cpu, mine, *args) != want]

        with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('WORKERS', '6'))) as pool:
            for case, bad in zip(cases, pool.map(compare, cases)):
                if bad:
                    failures += 1
                    print('differs:', case, bad)
        print(len(cases), 'cases on', list(CPUS), 'against stock Lean; failures:', failures)

        image, = receipt['images']
        for cpu, n in itertools.product(CPUS, (0, 16, 1003)):
            ran = blocks(tmp, cpu, mine, image, ['own', str(n), '1', '0', '0'])
            print('%-8s n = %4d: %5d instructions in the image, %d calls' % (cpu, n, len(ran), ran.count(0)))
            # `own` calls the function twice
            if ran.count(0) != 2:
                failures += 1
                print('wrong code ran')
        # many calls: the arrays are given back
        for mode in ('again', 'fresh'):
            args = [mode, '17', '1', '0', '20000']
            if on('sve 128', mine, *args) != on('sve 128', stock, *args):
                failures += 1
                print('differs:', args)
    sys.exit('NOT passed' if failures else print('passed'))


main()
