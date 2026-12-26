"""count.py NATIVE [NAME...], or count.py NATIVE --random SEED PROGRAMS [--maps | --folds | --mixed]: the instructions for one
more element, in LLVM's code for Count.lean and in the entries that `build-exe` calls.

These are counts under QEMU, not times. Not passed if an entry needs more than LLVM's code for the same function, if LLVM's code needs
fewer than `atLeast` of `Entry/Count.lean` says for that form of loop, or if a result differs. With --random the functions
are those of `programs.py` that get an entry. Code in shared libraries is not counted. NATIVE is a `lean-native` for AArch64, or a script that runs one; QEMU is a command (default qemu-aarch64) with QEMU_ARGS, NM another."""
import bisect, collections, concurrent.futures, json, os, random, re, struct, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
source = os.path.join(here, 'Count.lean')
qemu = ['setarch', '-R', os.environ.get('QEMU', 'qemu-aarch64'), *os.environ.get('QEMU_ARGS', '').split()]
CPUS = {'no sve': 'max,sve=off', 'sve 128': 'max,sve-default-vector-length=16'}
SIZES = 2048, 6144
AT_LEAST = {'k': 15, 'm': 22, 's': 15, 'j': 15}


def symbols(program):
    out = subprocess.run([os.environ.get('NM', 'nm'), '-S', '--defined-only', program], capture_output=True, text=True, check=True).stdout
    rows = [line.split() for line in out.splitlines()]
    return sorted({(int(r[0], 16), int(r[1], 16), r[3]) for r in rows if len(r) == 4 and r[2] in 'tTwW'})


def trace(program, syms, cpu, name, n, log):
    """How many instructions ran in each function until control was in `main` again, with those that it calls, and the output. Loops are
    not counted by their names, since functions with the same loop share it."""
    subprocess.run([*qemu, '-cpu', CPUS[cpu], '-d', 'page', '-D', log, program, name, '0'], capture_output=True, check=True)
    base = int(re.search(r'(?m)^start_code +0x([0-9a-f]+)', open(log).read())[1], 16)
    # start_code is the first executable page; the load base is that without the address in the file
    head = open(program, 'rb').read(4096)
    phoff, phnum = struct.unpack_from('<Q', head, 32)[0], struct.unpack_from('<H', head, 56)[0]
    segments = [struct.unpack_from('<IIQQ', head, phoff + 56 * i) for i in range(phnum)]
    base -= min(va for kind, access, _, va in segments if kind == 1 and access & 1)
    low, high = syms[0][0], max(a + size for a, size, _ in syms)
    p = subprocess.run([*qemu, '-cpu', CPUS[cpu], '-one-insn-per-tb', '-d', 'exec,nochain', '-dfilter', '%#x+%#x' % (base + low, high - low),
                        '-D', log, program, name, str(n)], capture_output=True, text=True, check=True)
    starts, ran, inside = [s[0] for s in syms], collections.Counter(), None
    with open(log) as f:
        for m in re.finditer(r'(?m)^Trace \d+: \S+ \[[0-9a-f]+/([0-9a-f]+)/', f.read()):
            at = int(m[1], 16) - base
            start, size, symbol = syms[bisect.bisect_right(starts, at) - 1]
            if start <= at < start + size:
                if f := re.fullmatch(r'l_([kmsjf]\d+)', symbol):
                    inside = f[1]
                elif not inside and (f := re.match(r'\S*___at___00([kmsjf]\d+)_spec', symbol)):
                    # LLVM has put the function itself into `main`
                    inside = f[1]
                elif re.match(r'_lean_main|l_main|\S*___at___00main', symbol):
                    inside = None
                ran[inside] += 1
    os.unlink(log)
    return ran, p.stdout


def build(native, backend, path, out):
    p = subprocess.run([native, 'build-exe', '--backend=' + backend, path, '-o', out], capture_output=True, text=True)
    if p.returncode:
        sys.exit(p.stdout + p.stderr)
    return (out, symbols(out)), json.loads(p.stdout.strip().splitlines()[-1]).get('image', {})


def more(few, many, name):
    """The instructions for one more element."""
    return (many[name] - few[name]) / (SIZES[1] - SIZES[0])


def chance(native, seed, programs):
    import programs as made
    rng, bad, rows = random.Random(seed), 0, []
    with tempfile.TemporaryDirectory() as tmp, concurrent.futures.ThreadPoolExecutor(int(os.environ.get('WORKERS', '4'))) as pool:
        for i in range(programs):
            names = [f'f{j}' for j in range(20)]
            texts = {n: f for n, (f, _) in zip(names, made.write(rng, names, f'{tmp}/p.lean'))}
            (stock, _), (mine, image) = pool.map(lambda b: build(native, b, f'{tmp}/p.lean', f'{tmp}/{b}'), ('lake-llvm', 'hybrid'))
            jobs = [(program, cpu, n) for program, cpu in ((stock, 'no sve'), (mine, 'no sve'), (mine, 'sve 128')) for n in SIZES]
            ran = [r for r, _ in pool.map(lambda j: trace(*j[1][0], j[1][1], '5', j[1][2], f'{tmp}/log{j[0]}'), enumerate(jobs))]
            for name in [f['decl'] for f in image.get('functions', [])]:
                llvm, *here = (more(few, many, name) for few, many in (ran[:2], ran[2:4], ran[4:]))
                rows.append(max(here) / llvm if llvm else float('inf'))
                if llvm < max(here):
                    bad += 1
                    print(f'program {i}: LLVM {llvm:.2f}, entry {here[0]:.2f}, {here[1]:.2f}: {texts[name]}', flush=True)
    print(f'{len(rows)} functions with an entry, {bad} where it needs more than LLVM\'s code; at most {max(rows):.2f} of it')
    sys.exit('NOT passed' if bad else print('passed: counted under QEMU, for one more element'))


def main():
    native, *names = sys.argv[1:]
    if names[:1] == ['--random']:
        chance(native, int(names[1]), int(names[2]))
    names = names or re.findall(r'(?m)^@\[noinline\] def ([kmsj]\d) ', open(source).read())
    bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        programs = {}
        programs['llvm'], _ = build(native, 'lake-llvm', source, tmp + '/llvm')
        programs['entry'], image = build(native, 'hybrid', source, tmp + '/entry')
        entries = {f['decl'] for f in image.get('functions', [])}

        def count(job):
            name, how, cpu = job
            (few, _), (many, out) = (trace(*programs[how], cpu, name, n, f'{tmp}/{name}-{how}-{cpu[-3:]}-{n}') for n in SIZES)
            return more(few, many, name), out

        jobs = [(name, how, cpu) for name in names for how, cpu in (('llvm', 'no sve'), ('entry', 'no sve'), ('entry', 'sve 128'))]
        with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('WORKERS', '4'))) as pool:
            got = dict(zip(jobs, pool.map(count, jobs)))
        for name in names:
            (llvm, want), *mine = (got[j] for j in jobs if j[0] == name)
            wrong = [what for what, no in (('LLVM\'s code needs fewer than atLeast', llvm < AT_LEAST[name[0]]),
                                           ('the entry needs more', any(n > llvm for n, _ in mine)),
                                           ('another result', any(out != want for _, out in mine)),
                                           ('no entry', name not in entries)) if no]
            bad += bool(wrong)
            print(f'{name}: LLVM {llvm:.2f}, entry ' + ', '.join(f'{n:.2f} ({cpu})' for (n, _), cpu in zip(mine, CPUS)), *wrong, flush=True)
    sys.exit('NOT passed' if bad else print('passed: counted under QEMU, for one more element'))


main()
