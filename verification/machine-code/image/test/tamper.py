#!/usr/bin/env python3
"""Change linked programs in every way that matters; `image check` must refuse each one, for the right reason.

python3 -I test/tamper.py DIR      DIR as made by test/link.sh; CC can be set.
OLD: an `image` built before the gaps were closed (22a67ea0); then every case made by `gap` must be accepted by it.
Exit code 0: all programs accepted, all changed ones refused with the expected reason."""
import os, struct, subprocess, sys, tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
IMAGE, CC, OLD = HERE / '.lake/build/bin/image', os.environ.get('CC', 'clang'), os.environ.get('OLD')
DIR, TMP = Path(sys.argv[1]).resolve(), Path(tempfile.mkdtemp())
pool, jobs, done = ThreadPoolExecutor(os.cpu_count()), [], Counter()
get = lambda b, f, o: struct.unpack_from('<' + f, b, o)[0]


def check(data, name, code, callers, image=IMAGE):
    fd, path = tempfile.mkstemp(dir=TMP)
    with os.fdopen(fd, 'wb') as f:
        f.write(data)
    r = subprocess.run([image, 'check', path, name, code, *callers], capture_output=True, text=True)
    os.unlink(path)
    return r.returncode, (r.stdout + r.stderr).strip()


def expect(what, reason, data, *args):
    """reason None: must be accepted."""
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
        if tv % align and tv // align == addr // align:
            go('segment on the same page', 'on the pages', ('Q', before + 40, tv - v))
    for p in e.ph:
        kind_ = get(b, 'I', p)
        if kind_ in (4, 6, 7, 0x6474e550, 0x6474e553):
            go('program header', 'another program header' + ('|PT_PHDR is not' if kind_ == 6 else ''), ('Q', p + 16, addr), ('Q', p + 40, 1))
        if kind_ == 0x6474e552:
            for at, n in ((addr, 1), (page, 1), (addr - 1, 2)):
                go('RELRO', 'RELRO', ('Q', p + 16, at), ('Q', p + 40, n))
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
        if t == 30:
            go('DF_TEXTREL', 'DF_TEXTREL', ('Q', o + 8, v | 4))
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
        go('bl becomes b', None, ('I', so, w & 0x7fffffff))
        for v in bad:
            go('call', miss, ('I', so, v))
    else:
        for i in range(32):
            go('call', miss, ('I', so + 1, get(b, 'I', so + 1) ^ 1 << i))
        for v in (0x90, 0xff, 0xe7, 0xc3):
            go('call', miss, ('B', so, v))
    user = e.symbol('total' if name == 'sum_u64' else 'kept')
    go('caller renamed', 'no symbol', ('B', get(b, 'Q', e.section('.strtab')[0] + 24) + get(b, 'I', user), 0x5a))
    go('caller weak', 'weak', ('B', user + 4, 0x22))
    go('caller moved', miss, ('Q', user + 8, get(b, 'Q', user + 8) + 4))
    go('caller size', 'changed its size', ('Q', user + 16, get(b, 'Q', user + 16) + 4))
    # the file
    for o, f, v in ((0, 'B', 0), (4, 'B', 1), (5, 'B', 2), (6, 'B', 0), (7, 'B', 9), (8, 'B', 1), (16, 'H', 1), (16, 'H', 4), (18, 'H', 243),
                    (20, 'I', 2), (48, 'I', 1), (52, 'H', 65), (54, 'H', 57), (56, 'H', 0xffff), (58, 'H', 65), (60, 'H', 0)):
        go('header', 'refused', (f, o, v))
    go('machine', 'refused', ('H', 18, 183 if arch == 'x86_64' else 62))
    for i in range(64):
        expect(f'{tag}: truncated', 'refused', b[:len(b) * i // 64], *args)


def loader(arch, prog, kind):
    """Files that Linux or the dynamic linker would load in another way than the checker believed."""
    d = DIR / arch
    args = 'sum_u64', d / 'sum_u64.bin', [d / f'user-{kind}.o']
    e = Elf((d / prog).read_bytes())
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
    # the dynamic section and the sections
    tag = {t: (o, v) for o, t, v in e.tags()}
    if not tag:
        return
    go('tables of the loader are writable', 'writable|not in the first segment', ('I', loads[0] + 4, 6))
    s, o, n = e.section('.dynsym')
    link, first = get(b, 'I', s + 40), e.sh[0]
    for t in 1, 7, 14, 0x6fffffff, 0:
        go('.dynsym with another type', 'no unique section with the dynamic symbols', ('I', s + 4, t))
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


def start_table():
    """A static program of glibc relocates itself with a table that only two symbols name."""
    d, out = DIR / 'x86_64', TMP / 'static'
    objs = [d / 'main-libc-exec.o', d / 'user-exec.o', d / 'kernels.o']
    for ld, z in ('lld', 'separate-loadable-segments'), ('bfd', 'separate-code'):
        if subprocess.run([CC, '-static', f'-fuse-ld={ld}', f'-Wl,-z,{z}', *objs, '-o', out], capture_output=True).returncode:
            print(f'no static libc for {ld}: not tested')
            continue
        args = 'sum_u64', d / 'sum_u64.bin', [d / 'user-exec.o']
        e = Elf(out.read_bytes())
        expect(f'x86_64 {ld}: static with libc', None, e.b, *args)
        o, _ = e.offset(get(e.b, 'Q', e.symbol('__rela_iplt_start') + 8))
        s = [s for s in e.sh if get(e.b, 'I', s + 4) == 4 and get(e.b, 'Q', s + 24) == o][0]
        kernel = get(e.b, 'Q', e.symbol('sum_u64') + 8)
        gap(f'x86_64 {ld}: relocation at the start, section hidden', 'a relocation touches',
            e.put(('I', s + 4, 1), ('Q', o, kernel)), *args)
        expect(f'x86_64 {ld}: relocation at the start', 'a relocation touches', e.put(('Q', o, kernel)), *args)


SEPARATE = ['-Wl,-z,separate-loadable-segments']


def linked(arch, what, reason, user, flags, kernels, extra=(), name='sum_u64', callers=None, layout=SEPARATE):
    """Real links that must be refused (or accepted)."""
    out = Path(tempfile.mkdtemp(dir=TMP)) / 'a.out'
    d = DIR / arch
    objs = [d / 'main-pie.o', user, *extra, kernels]
    subprocess.run([CC, f'--target={arch}-linux-gnu', '-nostdlib', '-fuse-ld=lld', *layout, *flags, *objs, '-o', out], check=True)
    expect(f'{arch}: {what}', reason, out.read_bytes(), name, d / f'{name}.bin', callers or [user])
    return out


def compiled(arch, text, *flags):
    d = Path(tempfile.mkdtemp(dir=TMP))
    (d / 'a.c').write_text(text)
    subprocess.run([CC, f'--target={arch}-linux-gnu', '-O1', '-fPIC', '-ffreestanding', *flags, '-c', d / 'a.c', '-o', d / 'a.o'], check=True)
    return d / 'a.o'


TOTAL = 'unsigned long total(const void *p, unsigned long n) { return sum_u64(p, n) + 1; }\n'

for arch, second in ('aarch64', 'compact_u32'), ('x86_64', 'compact_step'):
    d = DIR / arch
    CALL = f'unsigned long sum_u64(const void *, unsigned long); void {second}(void);\n'
    REST = f'unsigned long kept(void) {{ {second}(); return 0; }}\n'
    for prog in 'exec', 'pie', 'libc-lld-exec', 'libc-lld-pie', 'libc-bfd-exec', 'libc-bfd-pie':
        if (d / prog).exists():
            for name in 'sum_u64', second:
                tamper(arch, prog, prog[-4:].strip('-'), name, name == 'sum_u64' and prog == 'pie')
            loader(arch, prog, prog[-4:].strip('-'))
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
    linked(arch, 'tail call', None, tail, pie, kernels)
    static = compiled(arch, CALL + '__attribute__((noinline)) static unsigned long f(const void *p) { return sum_u64(p, 1) + 1; }\n'
                      'unsigned long total(const void *p) { return f(p) + f(p + 8); }\n' + REST)
    linked(arch, 'call in a static function', None, static, pie, kernels)

start_table()

bad = 0
for j in jobs:
    what, good, out = j.result()
    done[what.split(': ')[1], 'accepted' if ' accepted:' in f' {out}' else out.split(': ', 2)[-1][:70]] += 1
    if not good:
        bad += 1
        if bad < 40:
            print('WRONG', what, '|', out)
for (what, out), n in sorted(done.items()):
    print(f'{n:7} {what}: {out}')
print(f'{len(jobs)} checks, {bad} wrong answers')
sys.exit(bad != 0)
