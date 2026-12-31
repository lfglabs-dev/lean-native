#!/usr/bin/env python3
"""`arm64-code` on linked programs: python3 -I test/linked.py. Needs clang, ld.lld and qemu-aarch64 (CC and QEMU can be set), and `lake build
arm64-code`. Three codes in one program, not position-independent and position-independent: the program runs right with SVE and without it, and
`check` accepts it. Then `check` must refuse, each time for the reason given here: every byte of the three codes changed, a call that goes
elsewhere, the code of another plan, no caller, a caller that is not allowed, a name without a plan, a file for another processor, and what is no program at all."""
import concurrent.futures, hashlib, json, os, pathlib, struct, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
TOOL = HERE.parent / '.lake/build/bin/arm64-code'
CC, QEMU = os.environ.get('CC', 'clang'), os.environ.get('QEMU', 'qemu-aarch64')
NAMES = ['filter_mod3', 'emit_u32_ATErv3_0_av1_', 'total_u32_u32_0_v']
FUNCTIONS = 'flat,emit,total'  # those of linked_caller.c


def tool(*args):
    r = subprocess.run([TOOL, *args], capture_output=True, text=True, timeout=120)
    return r.returncode, (r.stdout + r.stderr).strip()


def cc(*args, target='aarch64-linux-gnu'):
    subprocess.run([CC, f'--target={target}', '-ffreestanding', '-fno-stack-protector', *args], check=True)


def refuse(what, reason, *args):
    code, text = tool(*args)
    if code != 1 or not text.startswith('refused: ') or reason not in text:
        sys.exit(f'NOT passed: {what}: exit code {code}, {text[:300]}; expected a refusal with "{reason}"')


def place(file, address):
    """The offset in the file of an address, by the program headers."""
    phoff, size, count = struct.unpack_from('<Q', file, 32)[0], *struct.unpack_from('<HH', file, 54)
    for i in range(count):
        kind, _, offset, vaddr, _, filesz = struct.unpack_from('<IIQQQQ', file, phoff + i * size)
        if kind == 1 and vaddr <= address < vaddr + filesz:
            return offset + address - vaddr
    sys.exit('NOT passed: an address outside the file')


def program(dir, kind):
    how, link = (['-fPIE'], ['-static-pie']) if kind == 'pie' else (['-fno-pie'], ['-static'])
    objects = [str(dir / f'{name}-{kind}.o') for name in ('main', 'caller')]
    for name, out in zip(('main', 'caller'), objects):
        cc('-O2', *how, '-c', str(HERE / f'linked_{name}.c'), '-o', out)
    out = str(dir / kind)
    cc('-nostdlib', '-fuse-ld=lld', '-Wl,-z,separate-loadable-segments', *link, *objects, str(dir / 'codes.o'), '-o', out)
    for cpu in ('max', 'max,sve=off'):
        r = subprocess.run([QEMU, '-cpu', cpu, out], timeout=120)
        if r.returncode:
            sys.exit(f'NOT passed: {kind} on CPU {cpu}: exit code {r.returncode}')
    names, (main, caller) = ','.join(NAMES), objects
    code, text = tool('check', out, names, FUNCTIONS, main, caller)
    if code:
        sys.exit(f'NOT passed: {kind}: {text}')
    answer, file = json.loads(text), pathlib.Path(out).read_bytes()
    images = answer['images']
    if answer['checked'] != 'accepted' or answer['executable_sha256'] != hashlib.sha256(file).hexdigest() \
            or [i['name'] for i in images] != NAMES or any(len(i['calls']) != 1 for i in images):
        sys.exit(f'NOT passed: {kind}: a wrong answer: {text}')

    def changed(what, reason, offset, mask, name):
        bad = dir / f'{kind}-{offset}'
        bad.write_bytes(file[:offset] + bytes([file[offset] ^ mask]) + file[offset + 1:])
        refuse(what, reason, 'check', str(bad), name, FUNCTIONS, caller)
        bad.unlink()

    todo = []
    for i in images:
        start = place(file, i['address'])
        if hashlib.sha256(file[start:start + i['size']]).hexdigest() != i['sha256']:
            sys.exit(f'NOT passed: {kind}: {i["name"]} is not at its address')
        todo += [(f'byte {k} of {i["name"]}', 'the bytes are not the proved bytes', start + k, 1 << k % 8, i['name']) for k in range(i['size'])]
        todo.append((f'the call of {i["name"]}', 'a call does not reach the kernel', place(file, i['calls'][0]), 1, i['name']))
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(lambda t: changed(*t), todo))

    refuse('no caller', 'no call of the kernel', 'check', out, names, FUNCTIONS, main)
    refuse('a caller that is not allowed', 'total may not call the kernel', 'check', out, names, 'flat,emit', caller)
    refuse('a name without a plan', 'no plan', 'check', out, names + ',emit_u32_Tv0', FUNCTIONS, caller)
    refuse('an empty name', 'no plan', 'check', out, names + ',', FUNCTIONS, caller)
    refuse('no program', 'not a linked program', 'check', caller, names, FUNCTIONS, caller)
    refuse('an empty file', 'a number is outside the file', 'check', '/dev/null', names, FUNCTIONS, caller)
    return f'{kind}: right on both CPUs, accepted; {len(todo)} changed programs refused'


def main():
    with tempfile.TemporaryDirectory() as tmp:
        dir = pathlib.Path(tmp)
        codes = str(dir / 'codes.o')
        code, text = tool('object', codes, *NAMES)
        if code or text:
            sys.exit(f'NOT passed: no object file: {text}')
        for kind in ('exec', 'pie'):
            print(program(dir, kind), flush=True)

        # One call, and an object file that has the right code, that of another plan under this name, or the right code for x86-64.
        a, b, one = 'emit_u32_ATErv3_0_v', 'emit_u32_ATErv5_0_v', dir / 'one.c'
        one.write_text(f'struct r {{ long a, b; }}; __attribute__((visibility("hidden"))) struct r {a}(void);\n'
                       f'long _start(void) {{ return {a}().a + 1; }}\n')
        data = {}
        for name in (a, b):
            code, text = tool('object', str(dir / 'code.o'), name)
            data[name] = (dir / 'code.o').read_bytes()
            if code or name.encode() not in data[name]:
                sys.exit(f'NOT passed: no object file for {name}: {text}')
        x86 = data[a][:18] + struct.pack('<H', 62) + data[a][20:]
        for what, content, target, reason in (('right', data[a], 'aarch64', None),
                                              ('another plan', data[b].replace(b.encode(), a.encode()), 'aarch64', 'the bytes are not the proved bytes'),
                                              ('another processor', x86, 'x86_64', 'the file is not for AArch64')):
            (dir / 'code.o').write_bytes(content)
            objects = [str(dir / 'one.o'), str(dir / 'code.o')]
            cc('-O1', '-fno-pie', '-c', str(one), '-o', objects[0], target=f'{target}-linux-gnu')
            cc('-nostdlib', '-static', '-fuse-ld=lld', '-Wl,-z,separate-loadable-segments', *objects, '-o', str(dir / 'one'), target=f'{target}-linux-gnu')
            args = ('check', str(dir / 'one'), a, '_start', objects[0])
            if reason:
                refuse(what, reason, *args)
            elif tool(*args)[0]:
                sys.exit(f'NOT passed: {tool(*args)[1]}')
        for args in ((), ('check', 'x', 'y', 'z'), ('object', codes)):
            if tool(*args)[0] != 2:
                sys.exit(f'NOT passed: wrong use {args} is not reported')
        print('another processor, another plan, wrong use: refused')
    print('passed')


main()
