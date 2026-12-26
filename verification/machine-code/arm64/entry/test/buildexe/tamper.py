"""tamper.py NATIVE HELPER [WORKERS [SOURCE]]: changes a program that `build-exe` made with an image, and asks the checker.

1. The receipt (address, size, SHA-256, calls) is compared with the file, read here with `struct`.
2. Every byte of the image with one bit flipped and with one random other value, and every bit of the call instructions: all must be refused.
3. Whole builds with a helper that spoils one thing; each must fail and leave no program: a changed byte in the linked file, a
   changed byte in the object before the link, a check that crashes, and one that says nothing.

NATIVE is a `lean-native` for AArch64, or a script that runs one; HELPER is `arm64-entry`; SOURCE is a
program with one image and one call of it. FLAGS holds more flags for `build-exe`."""
import concurrent.futures, glob, hashlib, json, os, random, struct, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
source = os.path.abspath(sys.argv[4] if len(sys.argv) > 4 else os.path.join(here, '../../../../x86-64/entry/test/buildexe/Thirds.lean'))
native, helper = map(os.path.abspath, sys.argv[1:3])
workers = int(sys.argv[3]) if len(sys.argv) > 3 else 8
flags = os.environ.get('FLAGS', '').split()

HELPER = '''#!/usr/bin/python3 -I
"""Stands for arm64-entry: does what {tmp}/how says, and keeps what `check` gets."""
import os, shutil, signal, subprocess, sys
how = open('{tmp}/how').read().split()
command, args = sys.argv[1], sys.argv[2:]


def spoil(path):
    code, data = open('{tmp}/code', 'rb').read(), bytearray(open(path, 'rb').read())
    at = data.find(code)
    assert at >= 0 and data.find(code, at + 1) < 0
    data[at + int(how[1])] ^= 1 << int(how[2])
    open(path, 'wb').write(data)


if command == 'check':
    if how[0] == 'crash':
        os.kill(os.getpid(), signal.SIGKILL)
    if how[0] == 'silent':
        sys.exit(0)
    if how[0] == 'linked':
        spoil(args[0])
    if how[0] == 'keep':
        for i, path in enumerate(args[2:]):
            shutil.copy(path, '{tmp}/caller%d.o' % i)
        open('{tmp}/plans', 'w').write(args[1])
code = subprocess.run(['{helper}', command, *args]).returncode
if command == 'offer' and how[0] == 'object':
    spoil(args[0] + '/image.o')
sys.exit(code)
'''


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

        def build(*how):
            with open(tmp + '/how', 'w') as f:
                f.write(' '.join(map(str, how)))
            return subprocess.run([native, 'build-exe', '--backend=hybrid', *flags, '--arm64-entry', tmp + '/helper', source,
                                   '-o', tmp + '/p', '--backend-receipt', tmp + '/receipt'], capture_output=True, text=True)

        p = build('keep')
        if p.returncode:
            sys.exit(p.stderr)
        data = open(tmp + '/p', 'rb').read()
        receipt = json.load(open(tmp + '/receipt'))['image']
        plans, callers = open(tmp + '/plans').read(), sorted(glob.glob(tmp + '/caller*.o'))
        assert receipt['checked'] == 'accepted' and receipt['executable_sha256'] == hashlib.sha256(data).hexdigest()
        image, = receipt['images']
        at, size = offset(data, image['address']), image['size']
        with open(tmp + '/code', 'wb') as f:
            f.write(data[at:at + size])
        assert hashlib.sha256(data[at:at + size]).hexdigest() == image['sha256'] and len(image['calls']) == 1
        for c in image['calls']:
            word, = struct.unpack_from('<I', data, offset(data, c))
            rel = (word & 0x3ffffff ^ 0x2000000) - 0x2000000
            assert word >> 26 in (0b100101, 0b000101) and c + 4 * rel == image['address']
        print('the receipt agrees with the file:', image['name'], hex(image['address']), size, 'bytes,', image['sha256'])

        def refused(change):
            k, value = change
            name = '%s/%d_%d' % (tmp, k, value)
            with open(name, 'wb') as f:
                f.write(data[:k] + bytes([value]) + data[k + 1:])
            q = subprocess.run([helper, 'check', name, plans, *callers], capture_output=True, text=True)
            os.unlink(name)
            # exit code 1 with a reason is a refusal; anything else is a failure of this test
            assert q.returncode in (0, 1) and q.stdout, (change, q)
            return q.returncode == 1, q.stdout.strip()

        rng = random.Random(3)
        pool = concurrent.futures.ThreadPoolExecutor(workers)
        assert not refused((0, data[0]))[0], 'the unchanged file is refused'
        bad = 0
        in_image = []
        for k in range(at, at + size):
            bit = data[k] ^ 1 << rng.randrange(8)
            in_image += [(k, bit), (k, rng.choice([v for v in range(256) if v not in (bit, data[k])]))]
        calls = [(offset(data, c) + k, data[offset(data, c) + k] ^ 1 << b) for c in image['calls'] for k in range(4) for b in range(8)]
        for what, changes in ('image', in_image), ('call instructions', calls):
            answers = list(pool.map(refused, changes))
            accepted = [c for c, a in zip(changes, answers) if not a[0]]
            bad += len(accepted)
            print(what + ':', len(changes), 'changes,', len(accepted), 'accepted;', sorted({a[1] for a in answers if a[0]}))

        for how in [('linked', 0, 3), ('linked', size - 1, 0), ('linked', size // 2, 5), ('object', 0, 3), ('object', size // 2, 5), ('crash',), ('silent',)]:
            # an older program with this name must go too
            with open(tmp + '/p', 'w') as f:
                f.write('old')
            q = build(*how)
            left = [n for n in ('/p', '/p.unchecked') if os.path.exists(tmp + n)]
            if q.returncode != 1 or 'refused' not in q.stderr or left:
                bad += 1
                print('NOT refused:', how, q.returncode, left, q.stderr)
            else:
                print(*how, '->', q.stderr.strip().split('\n')[-1])
    sys.exit('NOT passed' if bad else print('passed'))


main()
