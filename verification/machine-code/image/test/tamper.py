#!/usr/bin/env python3
"""Change linked programs in every way that matters; `image check` must refuse each one, for the right reason.

python3 -I test/tamper.py DIR      DIR as made by test/link.sh; CC can be set.
OLD: an `image` built before the gaps were closed (22a67ea0); then every case made by `gap` must be accepted by it. It has no
argument for the functions that may call the kernel.
Exit code 0: all programs accepted, all changed ones refused with the expected reason, and no case in this file was left out."""
import ast, os, shutil, struct, subprocess, sys, tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
IMAGE, CC, OLD = HERE / '.lake/build/bin/image', os.environ.get('CC', 'clang'), os.environ.get('OLD')
DIR, TMP = Path(sys.argv[1]).resolve(), Path(tempfile.mkdtemp())
pool, jobs, done = ThreadPoolExecutor(os.cpu_count()), [], Counter()
ran, absent = set(), []  # the lines of this file that made a case; what this machine cannot link
get = lambda b, f, o: struct.unpack_from('<' + f, b, o)[0]


def check(data, name, code, callers, allowed=None, image=IMAGE):
    """allowed: the functions that may call the kernel, with commas; None: the one of test/user.c."""
    allowed = [allowed or ('total' if name == 'sum_u64' else 'kept')] if image == IMAGE else []
    fd, path = tempfile.mkstemp(dir=TMP)
    with os.fdopen(fd, 'wb') as f:
        f.write(data)
    r = subprocess.run([image, 'check', path, name, code, *allowed, *callers], capture_output=True, text=True)
    os.unlink(path)
    return r.returncode, (r.stdout + r.stderr).strip()


def expect(what, reason, data, *args):
    """reason None: must be accepted."""
    frame = sys._getframe()
    while frame:
        ran.add(frame.f_lineno)
        frame = frame.f_back
    def run():
        code, out = check(bytes(data), *args)
        good = code == 0 if reason is None else code == 1 and any(r in out for r in reason.split('|'))
        return what, good, out
    jobs.append(pool.submit(run))


def gap(what, reason, data, *args):
    """Refused now, accepted by the checker before."""
    expect(what, reason, data, *args)
    if OLD:
        def run():
            code, out = check(bytes(data), *args, image=OLD)
            return f'{what} (old checker)', code == 0, out
        jobs.append(pool.submit(run))


class Elf:
    def __init__(self, b):
        self.b = b = bytearray(b)
        self.ph = [get(b, 'Q', 32) + 56 * i for i in range(get(b, 'H', 56))]
        self.sh = [get(b, 'Q', 40) + 64 * i for i in range(get(b, 'H', 60))]
        self.names = get(b, 'Q', self.sh[get(b, 'H', 62)] + 24)

    def str(self, o):
        return self.b[o:self.b.index(0, o)].decode()

    def section(self, name):
        for s in self.sh:
            if self.str(self.names + get(self.b, 'I', s)) == name:
                return s, get(self.b, 'Q', s + 24), get(self.b, 'Q', s + 32)
        return None

    def symbol(self, name, table='.symtab'):
        _, o, n = self.section(table)
        s = get(self.b, 'Q', self.section('.strtab')[0] + 24)
        for e in range(o, o + n, 24):
            if self.str(s + get(self.b, 'I', e)) == name:
                return e

    def offset(self, a):
        for p in self.ph:
            v = get(self.b, 'Q', p + 16)
            if get(self.b, 'I', p) == 1 and v <= a < v + get(self.b, 'Q', p + 32):
                return get(self.b, 'Q', p + 8) + a - v, p

    def segments(self, kind):
        return [p for p in self.ph if get(self.b, 'I', p) == kind]

    def tags(self):
        for p in self.segments(2):
            o = get(self.b, 'Q', p + 8)
            while get(self.b, 'Q', o):
                yield o, get(self.b, 'Q', o), get(self.b, 'Q', o + 8)
                o += 16

    def put(self, *edits):
        b = bytearray(self.b)
        for f, o, v in edits:
            struct.pack_into('<' + f, b, o, v % 2 ** (8 * struct.calcsize(f)))
        return b


TWICE = 'a second segment maps the same page of the file'


def tamper(arch, prog, kind, name, every):
    d = DIR / arch
    args = name, d / f'{name}.bin', [d / f'user-{kind}.o']
    e = Elf((d / prog).read_bytes())
    b, code, tag = e.b, (d / f'{name}.bin').read_bytes(), f'{arch} {prog} {name}'
    go = lambda what, reason, *edits: expect(f'{tag}: {what}', reason, e.put(*edits), *args)
    sym = e.symbol(name)
    addr = get(b, 'Q', sym + 8)
    off, text = e.offset(addr)
    assert b[off:off + len(code)] == code
    go('unchanged', None)
    # bytes
    for i, c in enumerate(code):
        for x in (range(1, 256) if every else (1, 0x80, 0xff)):
            go('byte', 'not the proved bytes', ('B', off + i, c ^ x))
    # permissions
    wx = 'writable and executable'
    for flags, reason in ((7, wx), (3, wx), (1, 'not readable'), (4, 'not executable'), (6, 'is writable'), (0, 'not readable'), (13, wx)):
        go('permissions', reason, ('I', text + 4, flags))
    stack = e.segments(0x6474e551)[0]
    go('stack', 'executable stack', ('I', stack + 4, 7))
    go('stack', 'no unique statement about the stack', ('I', stack, 0))
    # symbol
    for info in (0x22, 0x1a, 0x10, 0x11, 0x16, 0xa2):
        go('symbol', 'weak, undefined or no function', ('B', sym + 4, info))
    for sec in (0, 0xfff1, 0xfff2, 0xff00):
        go('symbol', 'weak, undefined or no function', ('H', sym + 6, sec))
    for by in (-16, 16, 4096, 2 ** 40, -addr):
        go('symbol moved', 'not the proved bytes|no segment|touches|not executable', ('Q', sym + 8, addr + by))
    for by in (1, 4, 8, -4):
        go('symbol moved', 'not aligned', ('Q', sym + 8, addr + by))
    for by in (-1, 1, 4, -len(code)):
        go('symbol size', 'another size', ('Q', sym + 16, len(code) + by))
    other = e.symbol('total' if name != 'sum_u64' else 'kept')
    go('symbol twice', 'more than one symbol', ('I', other, get(b, 'I', sym)))
    go('symbol renamed', 'no symbol', ('I', sym, get(b, 'I', other)))
    # segments
    align = get(b, 'Q', text + 48)
    page = addr // align * align
    loads = e.segments(1)
    for p in loads:
        if p != text:
            o = get(b, 'Q', p + 8)
            for at, size in (page, align), (page - align, 2 * align):  # both hold the page of the kernel
                go('segment moved', 'overlapping|on the pages|no segment', ('Q', p + 16, at + o % align), ('Q', p + 32, 1),
                   ('Q', p + 40, size))
    # a second mapping of the file page that holds the kernel, at another address
    first, last = off // align * align, (off + len(code) - 1) // align * align
    top = max(get(b, 'Q', p + 16) + get(b, 'Q', p + 40) for p in loads) // align * align + align
    for p in loads:
        if p != text:
            v = get(b, 'Q', p + 16)
            for flags in (4, 5, 6):  # read-only, code, writable
                for o, n in ((first, 1), (last, 1), (last + align - 1, 1), (first, last + align - first)):
                    if p == loads[-1]:  # moved behind the program, so that only the file pages meet
                        # with a dynamic section the moved segment can also hold a table of the loader
                        go('second mapping', TWICE + ('|a table lies' if e.segments(2) else ''), ('I', p + 4, flags), ('Q', p + 8, o), ('Q', p + 16, top + o % align), ('Q', p + 32, n),
                           ('Q', p + 40, n))
            o = get(b, 'Q', p + 8)
            if o <= off:
                go('second mapping', TWICE + '|overlapping', ('Q', p + 32, off + 1 - o), ('Q', p + 40, max(off + 1 - o, get(b, 'Q', p + 40))))
    p = loads[-1]
    if p != text and last + align < len(b) and not e.segments(2) and not e.segments(0x6474e552):
        go('second mapping, but of the next page', None, ('Q', p + 8, last + align), ('Q', p + 16, top), ('Q', p + 32, 1), ('Q', p + 40, 1))
    before = loads[loads.index(text) - 1]
    tv = get(b, 'Q', text + 16)
    if loads.index(text):
        v = get(b, 'Q', before + 16)
        go('segment grows', 'overlapping', ('Q', before + 40, addr + 1 - v))
        # the first bytes of the text segment go away, and the segment before it ends on that page
        if tv // align == addr // align and addr >= tv + 32:
            go('segment on the same page', 'on the pages|on one page', ('Q', text + 8, get(b, 'Q', text + 8) + 16), ('Q', text + 16, tv + 16),
               ('Q', text + 32, get(b, 'Q', text + 32) - 16), ('Q', text + 40, get(b, 'Q', text + 40) - 16), ('Q', before + 40, tv + 8 - v))
    for p in e.ph:
        kind_ = get(b, 'I', p)
        if kind_ in (4, 6, 7, 0x6474e550, 0x6474e553):
            go('program header', 'another program header' + ('|PT_PHDR is not' if kind_ == 6 else ''), ('Q', p + 8, e.offset(addr)[0]), ('Q', p + 16, addr), ('Q', p + 32, 1), ('Q', p + 40, 1))
        if kind_ == 0x6474e552:
            for at, n in ((addr, 1), (page, 1), (addr - 1, 2)):
                go('RELRO', 'RELRO', ('Q', p + 16, at), ('Q', p + 32, 0), ('Q', p + 40, n))
        if kind_ not in (1, 0x6474e551):
            go('unknown program header', 'unknown program header|no unique', ('I', p, 0x70000001))
            for q in range(page, addr + len(code), align):
                go('writable segment added', 'order|overlapping|no segment, or in two', ('I', p, 1), ('I', p + 4, 6), ('Q', p + 8, 0), ('Q', p + 16, q),
                   ('Q', p + 32, 0), ('Q', p + 40, align), ('Q', p + 48, align))
    go('segment', 'malformed', ('Q', text + 48, 0x800))
    go('segment', 'malformed', ('Q', text + 16, tv + 8))
    go('segment', 'no segment|malformed', ('Q', text + 32, off - get(b, 'Q', text + 8) + len(code) - 1))
    # relocations
    places = [addr - 7, addr, addr + len(code) // 2, addr + len(code) - 1]
    rela = e.section('.rela.dyn')
    if rela and rela[2]:
        for at in places:
            for t in (8, 37, 6) if arch == 'x86_64' else (1027, 1032, 257):
                go('dynamic relocation', 'a relocation touches', ('Q', rela[1], at), ('Q', rela[1] + 8, t))
        go('dynamic relocation', 'unknown dynamic relocation', ('I', rela[1] + 8, 99))
    for o, t, v in e.tags():
        if t == 3:
            go('DT_PLTGOT', 'a relocation touches', ('Q', o + 8, addr - 16))
        if t in (3, 21, 25, 0x6ffffffb):
            for bad in (17, 22, 34, 0x6000000f, 0x7fffffff):
                go('dynamic tag', 'unknown dynamic tag', ('Q', o, bad))
        if t in (7, 23, 36):
            go('relocation table moved', 'no segment, or in two|relocation', ('Q', o + 8, 2 ** 40))
    # calls
    out = check(b, *args)[1]
    site = int(out.split('[')[1].split(']')[0])
    so, _ = e.offset(site)
    miss = 'does not reach'
    if arch == 'aarch64':
        w = get(b, 'I', so)
        bad = [w ^ 1 << i for i in range(31)] + [0xd503201f, 0xd63f0000, 0]
        gap(f'{tag}: bl becomes b', 'or changed its instruction', e.put(('I', so, w & 0x7fffffff)), *args)
        for v in bad:
            go('call', miss + '|or changed its instruction', ('I', so, v))
    else:
        for i in range(32):
            go('call', miss, ('I', so + 1, get(b, 'I', so + 1) ^ 1 << i))
        for v in (0x90, 0xff, 0xe7, 0xc3):
            go('call', miss + '|the calling function was changed', ('B', so, v))
    user = e.symbol('total' if name == 'sum_u64' else 'kept')
    go('caller renamed', 'no symbol', ('B', get(b, 'Q', e.section('.strtab')[0] + 24) + get(b, 'I', user), 0x5a))
    go('caller weak', 'weak', ('B', user + 4, 0x22))
    go('caller moved', miss + '|the calling function was changed|changed its instruction', ('Q', user + 8, get(b, 'Q', user + 8) + 4))
    go('caller size', 'changed its size', ('Q', user + 16, get(b, 'Q', user + 16) + 4))
    # the file
    for o, f, v in ((0, 'B', 0), (4, 'B', 1), (5, 'B', 2), (6, 'B', 0), (7, 'B', 9), (8, 'B', 1), (16, 'H', 1), (16, 'H', 4), (18, 'H', 243),
                    (20, 'I', 2), (48, 'I', 1), (52, 'H', 65), (54, 'H', 57), (56, 'H', 0xffff), (58, 'H', 65), (60, 'H', 0)):
        go('header', 'refused', (f, o, v))
    go('machine', 'refused', ('H', 18, 183 if arch == 'x86_64' else 62))
    for i in range(64):
        expect(f'{tag}: truncated', 'refused', b[:len(b) * i // 64], *args)


def function(e, name):
    """A function of an object: its place in the file, its size, its relocations as (place in the function, type, place in the file)."""
    s = e.symbol(name)
    sec, at, size = get(e.b, 'H', s + 6), get(e.b, 'Q', s + 8), get(e.b, 'Q', s + 16)
    rels = []
    for h in e.sh:
        if get(e.b, 'I', h + 4) == 4 and get(e.b, 'I', h + 44) == sec:
            o = get(e.b, 'Q', h + 24)
            rels += [(get(e.b, 'Q', r) - at, get(e.b, 'I', r + 8), r) for r in range(o, o + get(e.b, 'Q', h + 32), 24)]
    return get(e.b, 'Q', e.sh[sec] + 24) + at, size, sorted(x for x in rels if 0 <= x[0] < size)


CHANGED = 'the calling function was changed|or changed its instruction|an operand size prefix|is reached in two ways'
# the bits of an instruction that hold an address
FIELD = {275: 0x60ffffe0, 311: 0x60ffffe0, 541: 0x60ffffe0, 562: 0x60ffffe0, 282: 0x3ffffff, 283: 0x3ffffff}


def caller(arch, what, file, obj, user, forms=False):
    """Change the function `name` around the call, bit by bit. Only the address fields are free, and these must be: that is the
    mask of the checker. forms: the linker rewrote instructions, then fields can lie elsewhere and are left out."""
    e, u = Elf(file.read_bytes()), Elf(obj.read_bytes())
    b, args = e.b, ('sum_u64', DIR / arch / 'sum_u64.bin', [obj])
    go = lambda how, reason, *edits: gap(f'{arch} {what} {user}: {how}', reason, e.put(*edits), *args)
    o, _ = e.offset(get(b, 'Q', e.symbol(user) + 8))
    p, size, rels = function(u, user)
    kernel = u.symbol('sum_u64')
    index = (kernel - u.section('.symtab')[1]) // 24
    call = [x for x, _, r in rels if get(u.b, 'I', r + 12) == index][0] - (arch == 'x86_64')
    free = {}
    for x, t, _ in rels:
        if arch == 'x86_64':
            free.update((x + i, 0xff) for i in range(8 if t == 1 else 4))
        else:
            field = FIELD.get(t, 0x3ffc00)
            if t in (541, 542, 562, 563) and get(b, 'I', o + x) & 0xffe00000 in (0xd2a00000, 0xf2800000):
                field = 0x1fffe0  # the linker made `movz` and `movk` of them
            if t == 283 and get(b, 'I', o + x) == 0xd503201f:
                field = 1 << 30  # a call of an absent weak function became `nop`; this bit makes it `bl` again
            free.update((x + i, field >> 8 * i & 0xff) for i in range(4))
    branch = range(call, call + (5 if arch == 'x86_64' else 4))
    for i in range(size):
        if i in branch:
            continue
        for k in range(8):
            if not free.get(i, 0) >> k & 1:
                go('a bit of the calling function', CHANGED, ('B', o + i, b[o + i] ^ 1 << k))
            elif not forms:
                expect(f'{arch} {what} {user}: a bit of an address', None, e.put(('B', o + i, b[o + i] ^ 1 << k)), *args)
    free = {i for i in free if free[i]}
    if arch == 'x86_64':
        tail = b[o + call] == 0xe9
        go('jump instead of call, or back', CHANGED, ('B', o + call, 0xe8 if tail else 0xe9))
        if call and call - 1 not in free:
            go('ret before the call', CHANGED, ('B', o + call - 1, 0xc3))
            go('66 before the call', CHANGED, ('B', o + call - 1, 0x66))
            # the same prefix in the object
            for n in range(1, min(call, 4) + 1):
                if any(i in free for i in range(call - n, call)):
                    break
                prefix = [0x66, 0x48, 0x2e, 0xf2][:n]
                fake = TMP / f'prefix-{what}-{n}-{user}.o'.replace(' ', '-')
                fake.write_bytes(u.put(*(('B', p + call - n + i, c) for i, c in enumerate(prefix))))
                gap(f'{arch} {what} {user}: 66 before the call, also in the object', 'an operand size prefix',
                    e.put(*(('B', o + call - n + i, c) for i, c in enumerate(prefix))), 'sum_u64', args[1], [fake])
    else:
        if call:
            go('ret before the call', CHANGED, ('I', o + call - 4, 0xd65f03c0))
        go('b instead of bl, or back', 'or changed its instruction', ('I', o + call, get(b, 'I', o + call) ^ 1 << 31))
    # other types of relocation in the object
    for x, t, r in rels:
        if get(u.b, 'I', r + 12) == index:
            continue
        for new in (0, 3, 5, 6, 8, 12, 14, 24, 25, 26, 27, 31, 34, 43, 44) if arch == 'x86_64' else (0, 257, 258, 261, 273, 280, 309, 310, 513, 544, 1024):
            fake = TMP / f'type-{what}-{arch}-{user}-{x}-{new}.o'.replace(' ', '-')
            fake.write_bytes(u.put(('I', r + 8, new)))
            gap(f'{arch} {what} {user}: unknown relocation in the object', 'is unknown', b, 'sum_u64', args[1], [fake])


def loader(arch, prog, file, user):
    """Files that Linux or the dynamic linker would load in another way than the checker believed."""
    d = DIR / arch
    args = 'sum_u64', d / 'sum_u64.bin', [user]
    e = Elf(file.read_bytes())
    b, loads = e.b, e.segments(1)
    go = lambda what, reason, *edits: gap(f'{arch} {prog}: {what}', reason, e.put(*edits), *args)
    q = lambda p, i: get(b, 'Q', p + 8 * i)  # 1 offset, 2 address, 4 size in the file, 5 in memory, 6 alignment
    text = e.offset(get(b, 'Q', e.symbol('sum_u64') + 8))[1]
    for p in e.segments(3):
        o, n = q(p, 1), q(p, 4)
        name = lambda t: [('B', o + i, c) for i, c in enumerate(t)] + [('Q', p + 32, len(t)), ('Q', p + 40, len(t))]
        go('interpreter is the program', 'unknown interpreter', *name(b'/proc/self/exe\0'))
        go('interpreter without a path', 'unknown interpreter', *name(b'a.out\0'))
        go('interpreter without an end', 'unknown interpreter', ('Q', p + 32, n - 1))
        go('interpreter with two ends', 'unknown interpreter', ('B', o + n, 0), ('Q', p + 32, n + 1))
        go('interpreter outside the file', 'unknown interpreter', ('Q', p + 8, len(b)))
        go('interpreter not where it is loaded', 'not where it is loaded', ('Q', p + 16, q(p, 2) + 1))
        note = e.segments(4)[0] if e.segments(4) else e.segments(0x6474e550)[0]
        go('two interpreters', 'two interpreters', *(('B', note + i, b[p + i]) for i in range(56)))
    for p in loads:
        if p != text:
            go('segment only executable', 'not readable', ('I', p + 4, 1))
    if arch == 'aarch64':
        for a in 4096, 16384, 32768:
            go('alignment for small pages only', 'malformed', *(('Q', p + 48, a) for p in loads))
            go('one alignment for small pages only', 'malformed', ('Q', loads[-1] + 48, a))
    for p, n in zip(loads, loads[1:]):
        if q(n, 2) % q(n, 6):
            go('two segments on a page', 'two on one page', ('Q', p + 40, q(n, 2) - q(p, 2)))
    # program headers
    at, size = get(b, 'Q', 32), 56 * len(e.ph)
    moved = e.put(('Q', 32, len(b)))
    gap(f'{arch} {prog}: program headers not in memory', 'not in the first segment', moved + b[at:at + size], *args)
    for p in e.segments(6):
        go('PT_PHDR moved', 'PT_PHDR is not', ('Q', p + 16, q(p, 2) + 4096))
        go('PT_PHDR moved', 'PT_PHDR is not', ('Q', p + 8, q(p, 1) + 56))
        if e.segments(3) and get(b, 'H', 16) == 3:
            go('PT_PHDR missing', 'no PT_PHDR', ('I', p, 0))
    # sizes: one reader takes the size in the file, another the size in memory
    kernel = get(b, 'Q', e.symbol('sum_u64') + 8)
    for p in e.ph:
        if get(b, 'I', p) in (2, 4, 7, 0x6474e550, 0x6474e552, 0x6474e553) and q(p, 4):
            go('program header smaller in memory', 'impossible sizes', ('Q', p + 40, 0))
        if get(b, 'I', p) in (4, 7, 0x6474e550, 0x6474e553):
            go('program header on the kernel, empty in memory', 'impossible sizes', ('Q', p + 16, kernel), ('Q', p + 32, 20), ('Q', p + 40, 0))
            go('program header behind the address space', 'impossible sizes', ('Q', p + 16, 2 ** 64 - 8))
    for p in e.ph:
        if get(b, 'I', p) in (4, 7, 0x6474e550, 0x6474e553) and q(p, 4):
            go(f'program header {get(b, "I", p):#x} with another place in the file', 'another place in the file', ('Q', p + 8, q(p, 1) + 8))
    for o, t, v in e.tags():
        if t == 30:
            expect(f'{arch} {prog}: DF_TEXTREL', 'DF_TEXTREL', e.put(('Q', o + 8, v | 4)), *args)
        if t in (1, 14, 15, 29):
            go(f'name of tag {t} outside the names', 'a name outside', ('Q', o + 8, 2 ** 40))
            # only this tag is left, and nothing says where the names are
            first = q(e.segments(2)[0], 1)
            go(f'tag {t} without a table of names', 'no unique section with the dynamic symbols', ('Q', first, t), ('Q', first + 8, 2 ** 40),
               ('Q', first + 16, 0), ('Q', first + 24, 0), ('I', e.section('.dynsym')[0] + 4, 1))
    for p in e.segments(7):
        for n in 0, 3, 2 ** 17, 2 ** 63, 2 ** 64 - 1:
            go('alignment of PT_TLS', 'impossible sizes', ('Q', p + 48, n))
    # without the tag for the size of an entry, musl reads DT_JMPREL with 16 bytes for each
    tags = {t: (o, v) for o, t, v in e.tags()}
    for name, entry, size in ('DT_RELAENT', 9, 8), ('DT_PLTREL', 20, 2), ('DT_RELRENT', 37, 35):
        if tags.get(size, (0, 0))[1]:
            go(f'{name} missing', 'a relocation table without', ('Q', tags[entry][0], 16), ('Q', tags[entry][0] + 8, 0))
    for p in e.segments(2):
        go('dynamic section larger in memory', 'impossible sizes', ('Q', p + 40, q(p, 5) + 16))
        go('PT_DYNAMIC missing', 'no PT_DYNAMIC' if get(b, 'H', 16) == 3 else '_DYNAMIC is not', ('I', p, 0))
        go('_DYNAMIC elsewhere', '_DYNAMIC is not', ('Q', e.symbol('_DYNAMIC') + 8, q(p, 2) + 16))
        if not e.segments(3):
            go('_DYNAMIC renamed', '_DYNAMIC is not', ('I', e.symbol('_DYNAMIC'), get(b, 'I', e.symbol('_DYNAMIC')) + 1))
    for o, t, v in e.tags():
        if t == 0x6ffffff9:
            size = [n for _, k, n in e.tags() if k == 8][0]
            for n in size // 24 + 1, 2 ** 40, 2 ** 64 - 1:
                go('DT_RELACOUNT', 'DT_RELACOUNT', ('Q', o + 8, n))
            expect(f'{arch} {prog}: DT_RELACOUNT for the whole table', None, e.put(('Q', o + 8, size // 24)), *args)
    # the dynamic section and the sections
    tag = {t: (o, v) for o, t, v in e.tags()}
    if not tag:
        return
    go('tables of the loader are writable', 'writable|not in the first segment', ('I', loads[0] + 4, 6))
    s, o, n = e.section('.dynsym')
    link, first = get(b, 'I', s + 40), e.sh[0]
    for t in 1, 7, 14, 0x6fffffff, 0:
        go('.dynsym with another type', 'no unique section with the dynamic symbols', ('I', s + 4, t))
    expect(f'{arch} {prog}: two sections with dynamic symbols', 'no unique section with the dynamic symbols|unknown symbol table',
           e.put(('I', e.section('.text')[0] + 4, 11)), *args)
    go('.dynsym at another address', 'DT_SYMTAB', ('Q', s + 16, get(b, 'Q', s + 16) + 24))
    go('.dynsym at another place', 'DT_SYMTAB', ('Q', s + 24, o + 24), ('Q', s + 32, n - 24))
    go('.dynsym not in memory', 'DT_SYMTAB', ('Q', s + 8, 0))
    go('.dynsym with other names', 'DT_STRTAB|a table lies', ('I', s + 40, e.sh.index(e.section('.strtab')[0])))
    go('DT_SYMTAB moved', 'DT_SYMTAB', ('Q', tag[6][0] + 8, tag[6][1] + 24))
    go('DT_STRTAB moved', 'DT_STRTAB', ('Q', tag[5][0] + 8, tag[5][1] + 1))
    go('DT_STRSZ changed', 'DT_STRTAB', ('Q', tag[10][0] + 8, tag[10][1] + 1))
    t = e.section('.dynstr')[0]
    go('.dynstr at another place', 'DT_STRTAB', ('Q', t + 24, get(b, 'Q', t + 24) + 1))
    if e.section('.rela.dyn') and e.section('.rela.dyn')[2]:
        r = e.section('.rela.dyn')[1]
        dyn = q(e.segments(2)[0], 2)
        for where in dyn + 8, dyn - 7, dyn + q(e.segments(2)[0], 5) - 1:
            go('relocation of the dynamic section', 'changes the dynamic section', ('Q', r, where))
        for where in 2 ** 64 - 8, 2 ** 63:
            go('relocation outside the address space', 'outside the address space', ('Q', r, where))
    for o, t, v in e.tags():
        if t == 1:
            o = get(b, 'Q', e.section('.dynstr')[0] + 24) + v
            for name in b'a.out\0', b'./x.so\0':
                go('the program needs itself', 'could be the program itself', *(('B', o + i, c) for i, c in enumerate(name)))


def hidden(arch, user, visible):
    """The kernel is a dynamic symbol, and the section headers hide it."""
    d = DIR / arch
    args = 'sum_u64', d / 'sum_u64.bin', [user]
    for style in 'gnu', 'sysv':
        out = linked(arch, f'exported, {style} hash', 'dynamic symbol', user, ['-pie', '-Wl,-E', f'-Wl,--hash-style={style}'], visible)
        e = Elf(out.read_bytes())
        go = lambda what, reason, *edits: gap(f'{arch}: exported kernel, {what}', reason, e.put(*edits), *args)
        s, o, n = e.section('.dynsym')
        t = e.section('.dynstr')[0]
        i = [k for k in range(o, o + n, 24) if e.str(get(e.b, 'Q', t + 24) + get(e.b, 'I', k)) == 'sum_u64'][0]
        go('.dynsym as PROGBITS', 'no unique section with the dynamic symbols', ('I', s + 4, 1))
        go(f'.dynsym cut, {style} hash', 'leads outside', ('Q', s + 32, i - o))
        go('.dynsym elsewhere', 'DT_SYMTAB', ('Q', s + 24, i + 24), ('Q', s + 32, 0))
        go('.dynstr elsewhere', 'DT_STRTAB', ('Q', t + 24, get(e.b, 'Q', t + 24) + 1), ('Q', t + 32, get(e.b, 'Q', t + 32) - 1))
        go('other names', 'DT_STRTAB', ('I', s + 40, e.sh.index(e.section('.shstrtab')[0])))


def static_pie():
    """A static PIE of glibc finds its dynamic section and its load address by two symbols."""
    d, out, good = DIR / 'x86_64', TMP / 'static-pie', set()
    objs = [d / 'main-libc-pie.o', d / 'user-pie.o', d / 'kernels.o']
    for ld, z in ('lld', 'separate-loadable-segments'), ('bfd', 'separate-code'):
        if subprocess.run([CC, '-static-pie', f'-fuse-ld={ld}', f'-Wl,-z,{z}', *objs, '-o', out], capture_output=True).returncode:
            print(f'no static PIE with libc for {ld}: not tested')
            continue
        good.add('program')
        args = 'sum_u64', d / 'sum_u64.bin', [d / 'user-pie.o']
        e = Elf(out.read_bytes())
        go = lambda what, reason, *edits: gap(f'x86_64 {ld} static PIE: {what}', reason, e.put(*edits), *args)
        expect(f'x86_64 {ld}: static PIE with libc', None, e.b, *args)
        p, s = e.segments(2)[0], e.symbol('_DYNAMIC')
        go('PT_DYNAMIC missing', 'no PT_DYNAMIC', ('I', p, 0))
        go('_DYNAMIC elsewhere', '_DYNAMIC is not', ('Q', s + 8, get(e.b, 'Q', s + 8) + 16))
        # an empty dynamic section for the checker, while the start code uses the real one
        end = [o for o, _, _ in e.tags()][-1] + 16
        at = get(e.b, 'Q', p + 16) + end - get(e.b, 'Q', p + 8)
        expect(f'x86_64 {ld} static PIE: empty PT_DYNAMIC', '_DYNAMIC is not',
               e.put(('Q', p + 8, end), ('Q', p + 16, at), ('Q', p + 24, at), ('Q', p + 32, 16), ('Q', p + 40, 16)), *args)
        # the same without a section that says that there are dynamic symbols: only the rule about _DYNAMIC is left
        t = e.section('.dynsym')
        if t:
            good.add('.dynsym')
            hide = 'I', t[0] + 4, 1
            go('PT_DYNAMIC missing, .dynsym hidden', 'no PT_DYNAMIC', ('I', p, 0), hide)
            go('empty PT_DYNAMIC, .dynsym hidden', '_DYNAMIC is not', ('Q', p + 8, end), ('Q', p + 16, at), ('Q', p + 24, at),
               ('Q', p + 32, 16), ('Q', p + 40, 16), hide)
        else:
            print(f'{ld}: no .dynsym in a static PIE: not tested')
        # the start code takes __ehdr_start for the load address, but at a fixed address Linux adds nothing
        fixed = TMP / 'static-pie-fixed'
        subprocess.run([CC, '-static-pie', f'-fuse-ld={ld}', f'-Wl,-z,{z}', *objs, '-o', fixed,
                        '-Wl,--image-base=0x400000' if ld == 'lld' else '-Wl,-Ttext-segment=0x400000'], check=True, capture_output=True)
        gap(f'x86_64 {ld} static PIE: at a fixed address', 'PT_DYNAMIC in a static program', Elf(fixed.read_bytes()).put(('H', 16, 2)), *args)
        h = e.symbol('__ehdr_start')
        if h:
            good.add('__ehdr_start')
            go('__ehdr_start elsewhere', '__ehdr_start is not', ('Q', h + 8, 4096))
        else:
            print(f'{ld}: no __ehdr_start in a static PIE: not tested')
    # only what no linker here can make is left out
    for what, *cases in ('program', 'static_pie'), ('__ehdr_start', '__ehdr_start elsewhere'), \
            ('.dynsym', 'PT_DYNAMIC missing, .dynsym hidden', 'empty PT_DYNAMIC, .dynsym hidden'):
        if what not in good:
            absent.extend(cases)


def start_table():
    """A static program of glibc relocates itself with a table that only two symbols name."""
    d, out, good = DIR / 'x86_64', TMP / 'static', False
    objs = [d / 'main-libc-exec.o', d / 'user-exec.o', d / 'kernels.o']
    for ld, z in ('lld', 'separate-loadable-segments'), ('bfd', 'separate-code'):
        if subprocess.run([CC, '-static', f'-fuse-ld={ld}', f'-Wl,-z,{z}', *objs, '-o', out], capture_output=True).returncode:
            print(f'no static libc for {ld}: not tested')
            continue
        good = True
        args = 'sum_u64', d / 'sum_u64.bin', [d / 'user-exec.o']
        e = Elf(out.read_bytes())
        expect(f'x86_64 {ld}: static with libc', None, e.b, *args)
        o, _ = e.offset(get(e.b, 'Q', e.symbol('__rela_iplt_start') + 8))
        s = [s for s in e.sh if get(e.b, 'I', s + 4) == 4 and get(e.b, 'Q', s + 24) == o][0]
        kernel = get(e.b, 'Q', e.symbol('sum_u64') + 8)
        gap(f'x86_64 {ld}: relocation at the start, section hidden', 'a relocation touches',
            e.put(('I', s + 4, 1), ('Q', o, kernel)), *args)
        expect(f'x86_64 {ld}: relocation at the start', 'a relocation touches', e.put(('Q', o, kernel)), *args)
    if not good:
        absent.append('start_table')


SEPARATE = {'lld': ['-Wl,-z,separate-loadable-segments'], 'bfd': ['-Wl,-z,separate-code']}
BFD = {'x86_64': 'ld.bfd', 'aarch64': 'aarch64-linux-gnu-ld.bfd'}
LINKERS = {a: ['lld'] + ['bfd'] * bool(shutil.which(BFD[a])) for a in BFD}
print('GNU ld for the calling functions:', [a for a in LINKERS if 'bfd' in LINKERS[a]])


def linked(arch, what, reason, user, flags, kernels, extra=(), name='sum_u64', callers=None, layout=None, ld='lld', allowed=None):
    """Real links that must be refused (or accepted)."""
    out = Path(tempfile.mkdtemp(dir=TMP)) / 'a.out'
    d = DIR / arch
    objs = [d / 'main-pie.o', user, *extra, kernels]
    use = 'lld' if ld == 'lld' else shutil.which(BFD[arch])
    layout = SEPARATE[ld] if layout is None else layout
    subprocess.run([CC, f'--target={arch}-linux-gnu', '-nostdlib', f'-fuse-ld={use}', *layout, *flags, *objs, '-o', out], check=True)
    expect(f'{arch}: {what}', reason, out.read_bytes(), name, d / f'{name}.bin', callers or [user], allowed)
    return out


def compiled(arch, text, *flags):
    d = Path(tempfile.mkdtemp(dir=TMP))
    (d / 'a.c').write_text(text)
    subprocess.run([CC, f'--target={arch}-linux-gnu', '-O1', '-fPIC', '-ffreestanding', *flags, '-c', d / 'a.c', '-o', d / 'a.o'], check=True)
    return d / 'a.o'


class Object(Elf):
    """An object to which sections are added."""
    def add(self, data, like, **fields):
        """A section with these bytes; its header is that of the section `like`, with these fields changed."""
        new = len(self.sh)
        head = [bytes(self.b[s:s + 64]) for s in self.sh] + [bytes(self.b[like:like + 64])]
        self.b += bytes(-len(self.b) % 8)
        place = len(self.b)
        self.b += data + bytes(-len(data) % 8)
        struct.pack_into('<Q', self.b, 40, len(self.b))
        struct.pack_into('<H', self.b, 60, new + 1)
        self.b += b''.join(head)
        self.__init__(self.b)
        s = self.sh[new]
        for f, o, v in ('Q', 24, place), ('Q', 32, len(data)), *((*FIELDS[k], v) for k, v in fields.items()):
            struct.pack_into('<' + f, self.b, s + o, v)
        return new

    def table(self, name):
        """The relocations of the function `name`, which has a section of its own: header, place, size."""
        sec = get(self.b, 'H', self.symbol(name) + 6)
        s = [s for s in self.sh if get(self.b, 'I', s + 4) == 4 and get(self.b, 'I', s + 44) == sec][0]
        return s, get(self.b, 'Q', s + 24), get(self.b, 'Q', s + 32)


FIELDS = {'type': ('I', 4), 'flags': ('Q', 8), 'link': ('I', 40), 'info': ('I', 44), 'entry': ('Q', 56)}


def objects(arch, second, CALL, REST, pie, kernels, visible):
    """Uses of the kernel that the checker could miss, and callers that are not allowed. The function `sneak` has a use besides the
    call in `total`; where the object is changed after compiling, the program is the link of the object before."""
    d = DIR / arch
    code = d / 'sum_u64.bin'
    more = 'unsigned long other(const void *, unsigned long); unsigned long sneak(const void *p, unsigned long n) { return other(p, n) + 2; }\n'
    user = compiled(arch, CALL + TOTAL + REST + more, '-ffunction-sections', '-fno-asynchronous-unwind-tables')
    helper = compiled(arch, 'unsigned long other(const void *p, unsigned long n) { return n; }')
    out = linked(arch, 'a second function without a use', None, user, pie, kernels, [helper]).read_bytes()

    def fake(e):
        path = Path(tempfile.mkdtemp(dir=TMP)) / 'a.o'
        path.write_bytes(e.b)
        return [path]
    def changed(*edits):
        e = Object(user.read_bytes())
        e.b = e.put(*edits)
        return fake(e)
    def index(e, name):
        return (e.symbol(name) - e.section('.symtab')[1]) // 24
    new = lambda: Object(user.read_bytes())
    u = new()
    kernel, other = index(u, 'sum_u64'), index(u, 'other')
    s, o, n = u.table('sneak')
    t, to, tn = u.table('total')
    # sh_link: `other` in .symtab is the kernel in the table that the relocations of `sneak` name
    e = new()
    _, so, sn = e.section('.symtab')
    copy = bytearray(e.b[so:so + sn])
    copy[24 * other:24 * other + 24] = copy[24 * kernel:24 * kernel + 24]
    x = e.add(bytes(copy), e.section('.symtab')[0], type=1)
    struct.pack_into('<I', e.b, e.table('sneak')[0] + 40, x)
    gap(f'{arch}: sh_link names a copy of the symbol table', 'names no symbol table', out, 'sum_u64', code, fake(e))
    struct.pack_into('<I', e.b, e.sh[x] + 4, 11)
    expect(f'{arch}: sh_link names dynamic symbols', 'names no symbol table|unknown section type 11', out, 'sum_u64', code, fake(e))
    struct.pack_into('<I', e.b, e.sh[x] + 4, 2)
    expect(f'{arch}: sh_link names a second symbol table', 'no unique symbol table', out, 'sum_u64', code, fake(e))
    for v in 0, get(u.b, 'I', u.section('.symtab')[0] + 40), len(u.sh), 2 ** 32 - 1:
        gap(f'{arch}: wrong sh_link', 'names no symbol table', out, 'sum_u64', code, changed(('I', t + 40, v)))
        gap(f'{arch}: wrong sh_link without a use', 'names no symbol table', out, 'sum_u64', code, changed(('I', s + 40, v)))
    # two entries for one place
    e = new()
    entry = [bytes(e.b[r:r + 24]) for r in range(to, to + tn, 24) if get(e.b, 'I', r + 12) == kernel][0]
    e.add(bytes(e.b[to:to + tn]) + entry, t)
    struct.pack_into('<I', e.b, e.table('total')[0] + 4, 0)
    expect(f'{arch}: two entries for one place', 'the calling function was changed', out, 'sum_u64', code, fake(e))
    # sh_info
    sneak = 'I', o + 12, kernel
    gap(f'{arch}: sh_info names a section that is not loaded', 'in a section that is not loaded', out, 'sum_u64', code,
        changed(sneak, ('I', s + 44, u.sh.index(u.section('.comment')[0]))))
    gap(f'{arch}: sh_info is 0', 'in a section that is not loaded', out, 'sum_u64', code, changed(sneak, ('I', s + 44, 0)))
    for v in len(u.sh), 2 ** 32 - 1:
        expect(f'{arch}: sh_info names no section', 'a relocation table for no section', out, 'sum_u64', code, changed(('I', s + 44, v)))
    expect(f'{arch}: sh_info names another function', 'two relocation tables|no direct call', out, 'sum_u64', code,
           changed(sneak, ('I', s + 44, get(u.b, 'I', t + 44))))
    expect(f'{arch}: sh_info names data', 'no direct call', out, 'sum_u64', code, changed(sneak, ('I', s + 44, get(u.b, 'H', u.symbol('sneak') + 6)), ('Q', u.sh[get(u.b, 'H', u.symbol('sneak') + 6)] + 8, 3)))
    # a second table for the same section
    for kind, reason, make in ('RELA', 'two relocation tables', gap), ('REL', 'unknown section type 9', expect):
        e = new()
        size = 24 if kind == 'RELA' else 16
        entry = bytearray(e.b[o:o + size])
        e.add(bytes(entry), s, type=4 if kind == 'RELA' else 9, entry=size)
        make(f'{arch}: a second table, {kind}', reason, out, 'sum_u64', code, fake(e))
        struct.pack_into('<I', entry, 12, kernel)
        e = new()
        e.add(bytes(entry), s, type=4 if kind == 'RELA' else 9, entry=size)
        expect(f'{arch}: a use in a second table, {kind}', reason, out, 'sum_u64', code, fake(e))
    for v in 0, 16, 23, 25, 48:
        gap(f'{arch}: size of an entry', 'another size of its entries', out, 'sum_u64', code, changed(('Q', s + 56, v)))
    expect(f'{arch}: a symbol that does not exist', 'a symbol that does not exist', out, 'sum_u64', code, changed(('I', o + 12, 2 ** 32 - 1)))
    e = new()
    e.add(bytes(4 * (get(e.b, 'Q', e.section('.symtab')[0] + 32) // 24)), e.section('.symtab')[0], type=18, link=e.sh.index(e.section('.symtab')[0]), entry=4)
    expect(f'{arch}: extended section numbers', 'unknown section type 18', out, 'sum_u64', code, fake(e))
    # the same as a use: a function, data, a section that is not loaded, a table of functions that run at the start
    call = more.replace('other', 'sum_u64')
    twice = compiled(arch, CALL + TOTAL + REST + call)
    linked(arch, 'two callers', None, twice, pie, kernels, allowed='total,sneak')
    gap(f'{arch}: a second caller that is not allowed', 'sneak may not call the kernel', linked(arch, 'two callers, one allowed', 'sneak may not call the kernel', twice, pie, kernels).read_bytes(), 'sum_u64', code, [twice])
    gap(f'{arch}: no allowed caller', 'total may not call the kernel', out, 'sum_u64', code, [user], 'sneak,tota,totals,sum_u64')
    turnedname = compiled(arch, CALL + TOTAL + REST + 'unsigned long wrong(const void *, unsigned long) __attribute__((alias("total")));')
    program = linked(arch, 'a caller with two allowed names', None, turnedname, pie, kernels, allowed='total,wrong').read_bytes()
    for names in 'total', 'wrong':
        gap(f'{arch}: a caller with a second name', 'may not call the kernel', program, 'sum_u64', code, [turnedname], names)
    for what, text in (('constant data', 'extern void *const table; void *const table = sum_u64;'),
                       ('a table of functions', '__attribute__((section(".init_array"), used)) static void *table = sum_u64;'),
                       ('the middle', 'void *table = (char *)sum_u64 + 8;'),
                       ('an address in code', 'void *take(void) { return (char *)sum_u64 + 16; }')):
        linked(arch, f'use in {what}', 'no direct call', compiled(arch, CALL + TOTAL + REST + text), pie, kernels)
    note = compiled(arch, CALL + TOTAL + REST + '__asm__(".section .mine,\\"\\",%progbits\\n .quad sum_u64\\n .text");')
    gap(f'{arch}: use in a section that is not loaded', 'in a section that is not loaded',
        linked(arch, 'use in a section that is not loaded, linked', 'in a section that is not loaded', note, pie, kernels).read_bytes(), 'sum_u64', code, [note])
    # a second name for the kernel, in the program and in the object
    alias = compiled(arch, CALL + TOTAL + REST + call.replace('sum_u64', 'second'))
    name = ['-Wl,--defsym=second=sum_u64']
    program = linked(arch, 'a second symbol, linked', 'a second symbol', alias, pie + name, kernels).read_bytes()
    gap(f'{arch}: a second symbol for the kernel', 'a second symbol', program, 'sum_u64', code, [alias])
    inside = linked(arch, 'a second symbol inside, linked', 'a second symbol', alias, pie + [name[0] + '+16'], kernels).read_bytes()
    gap(f'{arch}: a second symbol inside the kernel', 'a second symbol', inside, 'sum_u64', code, [alias])
    linked(arch, 'a second symbol, exported', 'dynamic symbol|a second symbol', alias, ['-pie', '-Wl,-E'] + name, visible)
    e = Elf(out)
    f = e.symbol('other')
    at = get(e.b, 'Q', e.symbol('sum_u64') + 8)
    size = code.stat().st_size
    for v, reason in (at, 'a second symbol'), (at + size - 1, 'a second symbol'), (at + size, None), (at - 1, None):
        for info in 0x12, 0x10, 0x02, 0x00, 0x22, 0x01:
            expect(f'{arch}: a symbol at the kernel', reason, e.put(('Q', f + 8, v), ('B', f + 4, info)), 'sum_u64', code, [user])
    for spelled in 'sum_u64@V1', 'sum_u64@@V1', '__real_sum_u64':
        text = CALL + TOTAL + REST + f'unsigned long second(const void *, unsigned long) __asm__("{spelled}");' + call.replace('sum_u64', 'second')
        gap(f'{arch}: a use as {spelled}', 'a second name for the kernel', out, 'sum_u64', code, [compiled(arch, text)])
    # the object that defines the kernel is no caller; and nothing is left to report
    linked(arch, 'the object of the kernel as a caller', 'its own symbol for the kernel', user, pie, kernels, [helper], callers=[user, kernels])


MANY = '''
int far = 4; static int near = 5; static _Thread_local int own = 6; _Thread_local int other = 7;
extern int absent(int) __attribute__((weak));
__attribute__((noinline)) int f(int x, int *p) { return x + *p; }
unsigned long total(const int *p, unsigned long n) {
  far += near++;
  if (absent) near = absent(3);
  if (p == &far) near = f(near, &far);
  unsigned long r = sum_u64(p, n);
  own++; other += own;
  return r + f(far, &near) * 1.5 + other;
}
'''
TOTAL = 'unsigned long total(const void *p, unsigned long n) { return sum_u64(p, n) + 1; }\n'

for arch, second in ('aarch64', 'compact_u32'), ('x86_64', 'compact_step'):
    d = DIR / arch
    CALL = f'unsigned long sum_u64(const void *, unsigned long); void {second}(void);\n'
    REST = f'unsigned long kept(void) {{ {second}(); return 0; }}\n'
    for prog in 'exec', 'pie', 'libc-lld-exec', 'libc-lld-pie', 'libc-bfd-exec', 'libc-bfd-pie':
        if (d / prog).exists():
            for name in 'sum_u64', second:
                tamper(arch, prog, prog[-4:].strip('-'), name, name == 'sum_u64' and prog == 'pie')
            loader(arch, prog, d / prog, d / f'user-{prog[-4:].strip("-")}.o')
    user, kernels = d / 'user-pie.o', d / 'kernels.o'
    e = Elf(kernels.read_bytes())
    visible, weak = TMP / f'visible-{arch}.o', TMP / f'weak-{arch}.o'
    visible.write_bytes(e.put(*(('B', e.symbol(n) + 5, 0) for n in ('sum_u64', second))))
    weak.write_bytes(e.put(('B', e.symbol('sum_u64') + 4, 0x22), ('B', e.symbol('sum_u64') + 5, 0)))
    pie, no_plt = ['-static-pie'], 'no direct call'
    linked(arch, 'gc-sections, icf', None, user, pie + ['-Wl,--gc-sections', '-Wl,--icf=all'], kernels)
    data = compiled(arch, CALL + TOTAL + REST + 'static int x; void *table[] = {' + '&x,' * 80 + '};')
    e = Elf(linked(arch, 'packed relocations', None, data, pie + ['-Wl,-z,pack-relative-relocs'], kernels).read_bytes())
    _, at, size = e.section('.relr.dyn')
    assert size >= 16 and get(e.b, 'Q', at + 8) % 2 == 1
    addr, args = get(e.b, 'Q', e.symbol('sum_u64') + 8), ('sum_u64', d / 'sum_u64.bin', [data])
    for what, reason, *edits in (
            ('address', 'a relocation touches', ('Q', at, addr)), ('address', 'a relocation touches', ('Q', at, addr - 6)),
            ('bit map', 'a relocation touches', ('Q', at, addr - 24), ('Q', at + 8, 0b1001)),
            ('last bit of the map', 'a relocation touches', ('Q', at, addr - 8 * 63), ('Q', at + 8, 1 << 63 | 1)),
            ('map first', 'starts with a bit map', ('Q', at, 3))):
        expect(f'{arch}: packed relocations, {what}', reason, e.put(*edits), *args)
    for base in '0x10000', '0x700000000000':
        high = linked(arch, f'position-independent at {base}', 'does not start at address 0', user, pie + [f'-Wl,--image-base={base}'], kernels)
        gap(f'{arch}: position-independent at {base}', 'does not start at address 0', high.read_bytes(), 'sum_u64', d / 'sum_u64.bin', [user])
    linked(arch, 'segments that share a page of the file', TWICE, user, pie, kernels, layout=[])
    linked(arch, 'exported', 'dynamic symbol', user, ['-pie', '-Wl,-E'], visible)
    hidden(arch, user, visible)
    linked(arch, 'linked for pages of 4 KiB', 'malformed' if arch == 'aarch64' else None, user, pie + ['-Wl,-z,max-page-size=4096'], kernels)
    linked(arch, 'unknown interpreter', 'unknown interpreter', user, ['-pie', '-Wl,--dynamic-linker=/proc/self/exe'], kernels)
    linked(arch, 'shared library, call through the PLT', 'refused', user, ['-shared', '-Wl,-z,lazy'], visible)
    linked(arch, 'weak kernel', 'weak', user, pie, weak)
    linked(arch, 'stripped', 'no unique symbol table', user, pie + ['-Wl,-s'], kernels)
    linked(arch, 'relocations kept by the linker', 'a relocation touches|does not reach', user, pie + ['-Wl,--emit-relocs'], kernels)
    linked(arch, 'executable stack', 'executable stack', user, pie + ['-Wl,-z,execstack'], kernels)
    linked(arch, 'writable text', 'malformed', user, pie + ['-Wl,-N'], kernels)
    fake = compiled(arch, 'unsigned long sum_u64(void) { return 7; }')
    linked(arch, 'other kernel first', 'another size|not the proved', user, pie + ['-Wl,--allow-multiple-definition'], kernels, [fake])
    # two objects define `total`: the symbol is the first one, but the code of the second one stays in the file and calls the kernel too
    one, twin = (compiled(arch, CALL + TOTAL + REST) for _ in range(2))
    out = linked(arch, 'a calling function twice, one object given', None, one, pie + ['-Wl,--allow-multiple-definition'], kernels, [twin])
    for what, callers in ('two objects', [one, twin]), ('one object twice', [one, one]):
        gap(f'{arch}: a calling function twice, {what} given', 'is there twice', out.read_bytes(), 'sum_u64', d / 'sum_u64.bin', callers)
    # The same two calls in the other order. In the file the call of `other` in the first copy is made to reach the kernel: then each object has a
    # call at the place where it wants one, both in the first copy, and the call in the second copy is seen by nobody.
    two = CALL + 'unsigned long other(const void *, unsigned long);\nunsigned long total(const void *p, unsigned long n) { unsigned long a = %s(p, n); return a + %s(p, n); }\n'
    first, turned = (compiled(arch, two % names + REST) for names in (('sum_u64', 'other'), ('other', 'sum_u64')))
    helper = compiled(arch, 'unsigned long other(const void *p, unsigned long n) { return n; }')
    out = linked(arch, 'two calls in the other order, one object given', None, first, pie + ['-Wl,--allow-multiple-definition'], kernels, [turned, helper])
    e = Elf(out.read_bytes())
    start, kernel = get(e.b, 'Q', e.symbol('total') + 8), get(e.b, 'Q', e.symbol('sum_u64') + 8)
    u = Elf(first.read_bytes())
    index = (u.symbol('other') - u.section('.symtab')[1]) // 24
    at = start + [x for x, _, r in function(u, 'total')[2] if get(u.b, 'I', r + 12) == index][0]
    call = ('i', e.offset(at)[0], kernel - at - 4) if arch == 'x86_64' else ('I', e.offset(at)[0], 0x94000000 | (kernel - at) // 4 % 2 ** 26)
    gap(f'{arch}: a calling function twice, calls in the other order', 'is there twice', e.put(call), 'sum_u64', d / 'sum_u64.bin', [first, turned])
    # Three functions in one section. In the file `total` and `decoy` have exchanged their names, and the jump of `decoy` reaches the kernel too:
    # then the call of `total` is looked for in `decoy`, and the real one is seen by nobody. `anchor` shows that the names have moved.
    other, args = 'unsigned long other(const void *, unsigned long);\n', '(const void *p, unsigned long n)'
    text = ''.join(f'unsigned long {f}{args} {{ return {g}(p, n); }}\n' for f, g in (('total', 'sum_u64'), ('decoy', 'other'), ('anchor', 'sum_u64')))
    three = compiled(arch, CALL + other + text + REST, '-fno-function-sections')
    names = 'total,anchor'
    out = linked(arch, 'three functions in one section', None, three, pie, kernels, [helper], allowed=names)
    e = Elf(out.read_bytes())
    s, t = e.symbol('total'), e.symbol('decoy')
    start, kernel = get(e.b, 'Q', t + 8), get(e.b, 'Q', e.symbol('sum_u64') + 8)
    u = Elf(three.read_bytes())
    at = start + function(u, 'decoy')[2][0][0]
    jump = ('i', e.offset(at)[0], kernel - at - 4) if arch == 'x86_64' else ('I', e.offset(at)[0], 0x14000000 | (kernel - at) // 4 % 2 ** 26)
    gap(f'{arch}: exchanged names in one section', 'its name is at another one',
        e.put(jump, ('I', s, get(e.b, 'I', t)), ('I', t, get(e.b, 'I', s))), 'sum_u64', d / 'sum_u64.bin', [three], names)
    # a second name that the command line of the linker makes; `.symtab` shows it like a mark of AArch64
    dollar = compiled(arch, CALL + TOTAL + REST + 'unsigned long second(const void *, unsigned long) __asm__("$second");\n'
                      'unsigned long sneak(const void *p, unsigned long n) { return second(p, n) + 2; }\n')
    local = TMP / f'local-{arch}.map'
    local.write_text('{ local: *; };')
    out = linked(arch, 'a second name with $', 'starts with $' if arch == 'aarch64' else 'has a second symbol', dollar, pie + ['-Wl,--defsym=$second=sum_u64+0', f'-Wl,--version-script={local}'], kernels)
    if arch == 'aarch64':
        gap(f'{arch}: a second name with $', 'starts with $', out.read_bytes(), 'sum_u64', d / 'sum_u64.bin', [dollar])
    # the same with a definition in the object, which the command line replaces because it is weak
    weakly = compiled(arch, CALL + TOTAL + REST + '__attribute__((weak, noinline)) unsigned long second(const void *p, unsigned long n) __asm__("$second");\n'
                      '__attribute__((weak, noinline)) unsigned long second(const void *p, unsigned long n) { return 0; }\n'
                      'unsigned long sneak(const void *p, unsigned long n) { return second(p, n) + 2; }\n')
    out = linked(arch, 'a weak function with $ replaced', 'starts with $' if arch == 'aarch64' else 'has a second symbol', weakly, pie + ['-Wl,--defsym=$second=sum_u64+0', f'-Wl,--version-script={local}'], kernels)
    if arch == 'aarch64':
        gap(f'{arch}: a weak function with $ replaced', 'starts with $', out.read_bytes(), 'sum_u64', d / 'sum_u64.bin', [weakly])
    linked(arch, 'a name with $ that has nothing to do with the kernel', 'starts with $' if arch == 'aarch64' else None, weakly, pie, kernels)
    # the second `total` does not call the kernel at all
    quiet = compiled(arch, 'unsigned long total(const void *p, unsigned long n) { return n + 1; }')
    out = linked(arch, 'a calling function twice, the other one without a use', 'define a calling function twice', user,
                 pie + ['-Wl,--allow-multiple-definition'], kernels, [quiet], callers=[user, quiet])
    gap(f'{arch}: a calling function twice, the other one without a use', 'define a calling function twice', out.read_bytes(), 'sum_u64', d / 'sum_u64.bin', [user, quiet])
    # the second one has a version, which the linker leaves out: then the name in the file can be the one of either
    versions = TMP / f'versions-{arch}.map'
    versions.write_text('V1 { global: *; };')
    version = compiled(arch, 'unsigned long total_v1(const void *p, unsigned long n) { return n + 1; }\n__asm__(".symver total_v1, total@@V1");')
    flags = pie + ['-Wl,--allow-multiple-definition', f'-Wl,--version-script={versions}']
    out = linked(arch, 'a calling function twice, the other one with a version', 'define a calling function twice', user, flags, kernels, [version], callers=[user, version])
    gap(f'{arch}: a calling function twice, the other one with a version', 'define a calling function twice', out.read_bytes(), 'sum_u64', d / 'sum_u64.bin', [user, version])
    both = compiled(arch, CALL + 'unsigned long total(const void *p, unsigned long n) { return sum_u64(p, n) + 3 * sum_u64(p, n + 1); }\n' + REST)
    linked(arch, 'two calls in one function', None, both, pie, kernels)
    wrap = compiled(arch, 'unsigned long __wrap_sum_u64(void) { return 7; }')
    linked(arch, 'wrapped', 'does not reach', user, pie + ['-Wl,--wrap=sum_u64'], kernels, [wrap])
    linked(arch, 'no call', 'no call', user, pie, kernels, callers=[d / 'main-pie.o'])
    taken = compiled(arch, CALL + TOTAL + REST + 'void *take(void) { return sum_u64; }')
    linked(arch, 'address in code', no_plt, taken, pie, kernels)
    taken = compiled(arch, CALL + TOTAL + REST + 'void *table = sum_u64;')
    linked(arch, 'address in data', no_plt, taken, pie, kernels)
    taken = compiled(arch, CALL + TOTAL + REST, '-fno-plt')
    # clang makes a plain `bl` of it on AArch64
    linked(arch, 'built with -fno-plt', no_plt if arch == 'x86_64' else None, taken, pie, kernels)
    tail = compiled(arch, CALL + TOTAL.replace(' + 1', '') + REST)
    out = linked(arch, 'tail call', None, tail, pie, kernels)
    caller(arch, 'tail call', out, tail, 'total')
    for prog in 'exec', 'pie':
        caller(arch, prog, d / prog, d / f'user-{prog}.o', 'total')
    # a variable and another call, and nothing that a linker rewrites: here each bit of an address must be free
    plain = compiled(arch, CALL + '''static int near = 5; __attribute__((noinline)) static int f(int x) { return x * 3; }
unsigned long total(const void *p, unsigned long n) { near += f(near); return sum_u64(p, n) + near; }\n''' + REST)
    out = linked(arch, 'a variable and another call', None, plain, pie + ['-Wl,--no-relax'], kernels)
    caller(arch, 'a variable and another call', out, plain, 'total')
    # variables, other calls, and what the linkers rewrite: the table of addresses, weak functions, thread-local variables
    many = compiled(arch, CALL + REST + MANY)
    for ld in LINKERS[arch]:
        for how in '-static-pie', '-pie', '-no-pie':
            out = linked(arch, f'rewritten instructions, {ld} {how}', None, many, [how], kernels, ld=ld)
            caller(arch, f'{ld} {how}', out, many, 'total', True)
    # thread-local variables, packed relocations, a name of its own and a run path, of the new and the old kind
    full = compiled(arch, CALL + REST + MANY + 'void *table[] = {' + '&far,' * 80 + '};')
    for tags in 'enable', 'disable':
        what = f'all tags, {tags}-new-dtags'
        out = linked(arch, what, None, full, ['-pie', '-Wl,-z,pack-relative-relocs', '-Wl,-soname=libname.so', '-Wl,-rpath=/opt/lib', '-Wl,-z,now', f'-Wl,--{tags}-new-dtags'], kernels)
        loader(arch, what, out, full)
    static = compiled(arch, CALL + '__attribute__((noinline)) static unsigned long f(const void *p) { return sum_u64(p, 1) + 1; }\n'
                      'unsigned long total(const void *p) { return f(p) + f(p + 8); }\n' + REST)
    linked(arch, 'call in a static function', None, static, pie, kernels, allowed='f')
    objects(arch, second, CALL, REST, pie, kernels, visible)

start_table()
static_pie()

bad = 0
for j in jobs:
    what, good, out = j.result()
    done[what.split(': ')[1], 'accepted' if ' accepted:' in f' {out}' else out.split(': ', 2)[-1][:70]] += 1
    if not good:
        bad += 1
        if bad < 200:
            print('WRONG', what, '|', out)
for (what, out), n in sorted(done.items()):
    print(f'{n:7} {what}: {out}')
# no case may be left out in silence: each line that makes one was reached, and so were the kinds of tags and headers that are named below
for f in ast.parse(Path(__file__).read_text()).body:
    for c in ast.walk(f):
        if isinstance(c, ast.Call) and getattr(c.func, 'id', '') in ('go', 'gap', 'expect', 'linked') and c.lineno not in ran:
            # left out only: a function for which no linker works here, or one case whose symbol or section no linker makes
            if getattr(f, 'name', '') not in absent and getattr(c.args[0], 'value', '') not in absent:
                bad += 1
                print(f'NEVER RUN: the case in line {c.lineno}')
for arch in 'aarch64', 'x86_64':
    names = {j.result()[0].split(': ')[1] for j in jobs if j.result()[0].startswith(arch)}
    for what in [f'{t} missing' for t in ('DT_RELAENT', 'DT_RELRENT')] + ['DF_TEXTREL'] + \
            [f'program header {t} with another place in the file' for t in ['0x7'] + ['0x4', '0x6474e550'] * (arch == 'x86_64')] + \
            [f'{a} {t} {b}' for t in [14, 15, 29] + [1] * (arch == 'x86_64') for a, b in (('name of tag', 'outside the names'), ('tag', 'without a table of names'))]:
        if what not in names:
            bad += 1
            print(f'NEVER RUN: {arch}, {what}')
if not any('DT_PLTREL missing' in j.result()[0] for j in jobs):
    bad += 1
    print('NEVER RUN: DT_PLTREL missing')
print(f'{len(jobs)} checks, {bad} wrong answers')
sys.exit(bad != 0)
