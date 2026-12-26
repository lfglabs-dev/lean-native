"""installed.py: a compiler that `scripts/install_compiler.py` has installed, used where this checkout cannot be seen (an empty file system
is mounted over it; needs `unshare -rm`). With all files a program gets the proved code. With a file missing or changed it gets its
ordinary code, the same output, and the reason in the receipt. Run after `lake build` in the root package and `lake build x86-entry`."""
import json, os, pathlib, shutil, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[5]
SPEC, KERNEL = 'lib/lean/Entry/Spec.olean', 'lib/lean/LeanNative/Transform/Replace/Kernel.olean'
DIVISORS = '''def divisors (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0

def main (args : List String) : IO Unit := do
  let n := (args.headD "10").toNat!
  IO.println s!"{divisors n.toUInt64}"
'''


def flip(path):
    data = bytearray(path.read_bytes())
    data[data.index(b' the ') + 1] ^= 1  # in a comment: the file can still be read
    path.write_bytes(data)


def nothing(path):
    pass


# name: (file, what happens to it, where the image comes from or the start of the reason there is none, the same for the kernel)
CASES = {
    'complete': (SPEC, nothing, 'image', 'kernel'),
    'no_helper': ('bin/x86-entry', pathlib.Path.unlink, 'no program ', 'kernel'),
    'no_spec': (SPEC, pathlib.Path.unlink, 'failed to open file', 'kernel'),
    'other_spec': (SPEC, flip, 'gate: DIGEST Entry.Spec: ', 'kernel'),
    'no_kernel': (KERNEL, pathlib.Path.unlink, 'gate: BASE LeanNative/Transform/Replace/Kernel.olean is in the manifest but not on disk', 'offer: failed to open file'),
    'other_kernel': (KERNEL, flip, 'gate: BASE LeanNative/Transform/Replace/Kernel.olean: manifest says ', 'BASE LeanNative/Transform/Replace/Kernel.olean: manifest says '),
}


def main():
    tmp = pathlib.Path(tempfile.mkdtemp())
    bad = 0
    try:
        sysroot = subprocess.run(['lean', '--print-prefix'], capture_output=True, text=True, check=True).stdout.strip()
        (tmp / 'toolchain').symlink_to(sysroot)  # the toolchain at another place than when the compiler was built
        shutil.copy(HERE / 'Thirds.lean', tmp / 'Thirds.lean')
        (tmp / 'Divisors.lean').write_text(DIVISORS)
        for name, (file, change, image, kernel) in CASES.items():
            prefix = tmp / name
            subprocess.run([sys.executable, '-B', ROOT / 'scripts' / 'install_compiler.py', prefix], check=True, stdout=subprocess.DEVNULL)
            change(prefix / file)
            for source, field, want, args, answer in [('Thirds', 'image', image, '5003', '1667 29185836 5003'), ('Divisors', 'kernel', kernel, '28', '56')]:
                out = tmp / f'{name}-{source}'
                script = 'mount -t tmpfs none "$1" && ! [ -e "$1/lakefile.lean" ] && shift && cd "$1" && shift && exec "$@"'
                p = subprocess.run(['unshare', '-rm', 'sh', '-c', script, 'sh', ROOT, tmp, prefix / 'bin' / 'lean-native', 'build-exe',
                                    '--backend=hybrid', f'{source}.lean', '-o', out, '--backend-receipt', f'{out}.json'],
                                   capture_output=True, text=True, env={**os.environ, 'LEAN_SYSROOT': str(tmp / 'toolchain')})
                if p.returncode != 0:
                    print(f'{name} {source}: FAILED: {(p.stdout + p.stderr)[-600:]}')
                    bad += 1
                    continue
                got = json.loads(pathlib.Path(f'{out}.json').read_text())[field]
                reason = got.get('reason', '')
                if reason == 'every function refused':
                    reason = got['refused'][0]['reason']
                said = subprocess.run([out, args], capture_output=True, text=True).stdout.strip()
                ok = said == answer and (got['path'] == want if want == field else got['path'] == 'ordinary' and reason.startswith(want))
                bad += not ok
                why = got['path'] if got['path'] != 'ordinary' else f'ordinary: {reason}'
                print(f'{name} {source}: {"ok" if ok else "NOT ok"}: {said!r}, {why[:300]}')
    finally:
        shutil.rmtree(tmp)
    print('passed' if not bad else f'NOT passed: {bad}')
    return bool(bad)


sys.exit(main())
