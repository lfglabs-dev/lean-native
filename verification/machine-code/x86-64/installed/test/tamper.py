#!/usr/bin/env python3
"""Change the linked programs of link.sh in the bytes that the join is about: each byte of a kernel, with 3 changes, and each
byte of each branch to it, with all 255. `image check` must refuse them all, also `call` for `jmp` and the reverse.

python3 -I test/tamper.py IMAGE DIR"""
import os, re, struct, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

image, d, tmp = sys.argv[1], Path(sys.argv[2]), tempfile.mkdtemp()
ALLOWED = {'sum_u64': 'sum_call,sum_jmp', 'scale_u32': 'scale_call,scale_jmp'}


def check(args):
    data, name, kind = args
    fd, path = tempfile.mkstemp(dir=tmp)
    with os.fdopen(fd, 'wb') as f:
        f.write(data)
    r = subprocess.run([image, 'check', path, name, d / f'{name}.bin', ALLOWED[name], d / f'user-{kind}.o'], capture_output=True, text=True)
    os.unlink(path)
    return r.returncode, r.stdout.strip()


wrong = 0
with ThreadPoolExecutor(8) as pool:
    for kind in 'exec', 'pie':
        data = (d / kind).read_bytes()
        phoff, phnum = struct.unpack_from('<Q', data, 32)[0], struct.unpack_from('<H', data, 56)[0]
        heads = [struct.unpack_from('<IIQQQQQQ', data, phoff + 56 * i) for i in range(phnum)]
        offset = lambda a: next(h[2] + a - h[3] for h in heads if h[0] == 1 and h[3] <= a < h[3] + h[5])
        for name in 'sum_u64', 'scale_u32':
            code, out = check((data, name, kind))
            assert code == 0, out
            addr, *sites = map(int, re.findall(r'\d+', out.split(' at ', 1)[1].split(' in ')[0]))
            size = (d / f'{name}.bin').stat().st_size
            assert data[offset(addr):offset(addr) + size] == (d / f'{name}.bin').read_bytes()
            ops = sorted(data[offset(s)] for s in sites)
            assert ops == [0xe8, 0xe9], ops
            jobs = [(offset(addr) + i, x, 'the bytes are not the proved bytes') for i in range(size) for x in (1, 0x80, 0xff)]
            jobs += [(offset(s) + i, x, 'a call does not reach the kernel' if i else 'the calling function was changed')
                     for s in sites for i in range(5) for x in range(1, 256)]
            programs = ((data[:o] + bytes([data[o] ^ x]) + data[o + 1:], name, kind) for o, x, _ in jobs)
            bad = [(o, x, out) for (o, x, why), (code, out) in zip(jobs, pool.map(check, programs))
                   if code != 1 or why not in out]
            wrong += len(bad)
            print(f'{kind} {name}: {len(jobs)} changed programs, '
                  f'{len(bad)} wrong answers', *bad[:3], flush=True)
sys.exit(wrong != 0)
