"""tamper.py NATIVE HELPER [WORKERS]: with the flags for `build-exe` in FLAGS, changes the image in a program that `build-exe` made, one byte at a time, and asks the checker.

1. The receipt: name, address, size, SHA-256, calls and the SHA-256 of the file are compared with the file, read here with `struct`.
2. Every byte of the image and of the feature word's code, each with one bit flipped and with one random other value: all must be
   refused. A sample goes through the whole build, which must then leave no program.
3. Every byte of the call instructions, of the ELF header and the program headers, and of the sections' headers: how many are refused.
   Those that are accepted are printed by field."""
import concurrent.futures, glob, hashlib, json, os, random, shutil, struct, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
native, helper = map(os.path.abspath, sys.argv[1:3])
workers = int(sys.argv[3]) if len(sys.argv) > 3 else 12
flags = os.environ.get('FLAGS', '').split()

HELPER = '''#!/usr/bin/python3 -I
"""Stands for x86-entry: keeps what `check` gets, and changes the byte that {tmp}/change names."""
import os, shutil, subprocess, sys
if sys.argv[1] == 'check':
    if os.path.exists('{tmp}/change'):
        at, value = map(int, open('{tmp}/change').read().split())
        data = bytearray(open(sys.argv[2], 'rb').read())
        data[at] = value
        open(sys.argv[2], 'wb').write(data)
    else:
        for i, path in enumerate(sys.argv[4:]):
            shutil.copy(path, '{tmp}/caller%d.o' % i)
        open('{tmp}/plans', 'w').write(sys.argv[3])
sys.exit(subprocess.run(['{helper}', *sys.argv[1:]]).returncode)
'''


def build(tmp, out):
    return subprocess.run([native, 'build-exe', '--backend=hybrid', *flags, '--x86-entry', tmp + '/helper', os.path.join(here, 'Thirds.lean'),
                           '-o', out, '--backend-receipt', tmp + '/receipt'], capture_output=True, text=True)


def offset(data, address):
    phoff, phnum = struct.unpack_from('<Q', data, 32)[0], struct.unpack_from('<H', data, 56)[0]
    for i in range(phnum):
        kind, _, off, va, _, size = struct.unpack_from('<IIQQQQ', data, phoff + 56 * i)
        if kind == 1 and va <= address < va + size:
            return off + address - va
    raise SystemExit('NOT passed: address in no segment')


def main():
    with tempfile.TemporaryDirectory() as tmp:
        with open(tmp + '/helper', 'w') as f:
            f.write(HELPER.format(tmp=tmp, helper=helper))
        os.chmod(tmp + '/helper', 0o755)
        p = build(tmp, tmp + '/p')
        if p.returncode:
            sys.exit(p.stderr)
        data = open(tmp + '/p', 'rb').read()
        receipt = json.load(open(tmp + '/receipt'))['image']
        plans = open(tmp + '/plans').read()
        callers = sorted(glob.glob(tmp + '/caller*.o'))
        nm = subprocess.run(['nm', '-S', tmp + '/p'], capture_output=True, text=True, check=True).stdout.split('\n')
        assert receipt['checked'] == 'accepted' and receipt['executable_sha256'] == hashlib.sha256(data).hexdigest()
        assert [i['name'] for i in receipt['images']] == sorted({u.split(':')[0] for u in plans.split(',')}) + ['cpu_feature_word']
        for i in receipt['images']:
            at = offset(data, i['address'])
            assert hashlib.sha256(data[at:at + i['size']]).hexdigest() == i['sha256']
            assert [l for l in nm if l.endswith(' ' + i['name'])] == ['%016x %016x t %s' % (i['address'], i['size'], i['name'])], nm
            for c in i['calls']:
                op, rel = struct.unpack_from('<Bi', data, offset(data, c))
                assert op in (0xe8, 0xe9) and c + 5 + rel == i['address']
            print(i['name'], hex(i['address']), i['size'], 'bytes, calls at', [hex(c) for c in i['calls']], i['sha256'][:16])
        print('the receipt agrees with the file')

        rng = random.Random(3)

        def refused(change):
            at, value = change
            name = '%s/%d_%d' % (tmp, at, value)
            with open(name, 'wb') as f:
                f.write(data[:at] + bytes([value]) + data[at + 1:])
            q = subprocess.run([helper, 'check', name, plans, *callers], capture_output=True, text=True)
            os.unlink(name)
            # exit code 1 with a reason is a refusal; anything else is a failure of this test
            assert q.returncode in (0, 1) and q.stdout, (change, q)
            return q.returncode == 1, q.stdout.strip()

        pool = concurrent.futures.ThreadPoolExecutor(workers)
        assert not refused((0, data[0]))[0], 'the unchanged file is refused'
        bad = 0

        def two(at):
            bit = data[at] ^ 1 << rng.randrange(8)
            return [(at, bit), (at, rng.choice([v for v in range(256) if v not in (bit, data[at])]))]

        for i in receipt['images']:
            at = offset(data, i['address'])
            changes = [c for k in range(i['size']) for c in two(at + k)]
            answers = list(pool.map(refused, changes))
            accepted = [c for c, a in zip(changes, answers) if not a[0]]
            bad += len(accepted)
            print(i['name'] + ':', i['size'], 'bytes,', len(changes), 'changes,', len(accepted), 'accepted;',
                  sorted({a[1] for a in answers if a[0]}))

        i = receipt['images'][0]
        for k in [0, i['size'] - 1] + rng.sample(range(i['size']), 6):
            at = offset(data, i['address']) + k
            with open(tmp + '/change', 'w') as f:
                f.write('%d %d' % (at, data[at] ^ 1 << rng.randrange(8)))
            q = build(tmp, tmp + '/p')
            if q.returncode != 1 or 'refused' not in q.stderr or os.path.exists(tmp + '/p') or os.path.exists(tmp + '/p.unchecked'):
                bad += 1
                print('build-exe with byte', k, 'changed:', q.returncode, q.stderr)
        os.unlink(tmp + '/change')
        print('8 whole builds with a changed byte: no program')

        phoff, shoff = struct.unpack_from('<QQ', data, 32)
        phnum, _, shnum = struct.unpack_from('<HHH', data, 56)
        places = {'call instructions': [offset(data, c) + k for i in receipt['images'] for c in i['calls'] for k in range(5)],
                  'ELF header': list(range(64)), 'program headers': list(range(phoff, phoff + 56 * phnum)),
                  'section headers': list(range(shoff, shoff + 64 * shnum))}
        for what, ats in places.items():
            changes = [c for at in ats for c in two(at)]
            answers = list(pool.map(refused, changes))
            accepted = sorted({c[0] for c, a in zip(changes, answers) if not a[0]})
            print(what + ':', len(changes), 'changes,', sum(not a[0] for a in answers), 'accepted')
            if what == 'call instructions':
                bad += len(accepted)
            elif what == 'program headers':
                fields = ['type', 'flags', 'offset', 'vaddr', 'paddr', 'filesz', 'memsz', 'align']
                split = {}
                for at in accepted:
                    n, r = divmod(at - phoff, 56)
                    kind = struct.unpack_from('<I', data, phoff + 56 * n)[0]
                    field = fields[r // 4 if r < 8 else 1 + r // 8]
                    split.setdefault('LOAD' if kind == 1 else 'other', {}).setdefault(field, set()).add(n)
                print('  accepted in', {k: {f: sorted(s) for f, s in v.items()} for k, v in split.items()})
            elif what == 'ELF header':
                print('  accepted at', accepted)
        sys.exit('NOT passed' if bad else print('passed'))


main()
