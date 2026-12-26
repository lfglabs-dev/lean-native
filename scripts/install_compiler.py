#!/usr/bin/env python3
"""install_compiler.py PREFIX: puts a built `lean-native` in the new directory PREFIX, for use without this checkout.

    PREFIX/bin/lean-native
    PREFIX/bin/x86-entry                        the search, the gate and the check for proved x86-64 code; the code itself is in it
    PREFIX/lib/lean/LeanNative/.../Kernel.olean the module about which the equations for kernels are
    PREFIX/lib/lean/Entry/Spec.olean            the module about which the equations for `x86-entry` are
    PREFIX/share/lean-native/runtime/*.c

Both programs have the digests of the two modules and of the toolchain's `Init` and `Std` inside, taken when they were compiled. A file
that is missing or has another digest gives the ordinary build, with the reason in its receipt. `x86-entry` is optional; build it with
`lake build x86-entry` in verification/machine-code/x86-64/entry. The Lean toolchain and clang are not copied."""
import pathlib, shutil, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
BUILD = ROOT / '.lake' / 'build'
ENTRY = ROOT / 'verification' / 'machine-code' / 'x86-64' / 'entry' / '.lake' / 'build'
KERNEL = pathlib.Path('lib/lean/LeanNative/Transform/Replace')


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    prefix = pathlib.Path(sys.argv[1])
    files = [(BUILD / 'bin' / 'lean-native', 'bin/lean-native')]
    files += [(f, KERNEL / f.name) for f in sorted((BUILD / KERNEL).glob('Kernel.olean*')) if f.suffix != '.hash']
    if len(files) == 1:
        sys.exit(f'no Kernel.olean in {BUILD / KERNEL}: run `lake build lean-native` first')
    files += [(f, f'share/lean-native/runtime/{f.name}') for f in sorted((ROOT / 'runtime').glob('*.c'))]
    if (ENTRY / 'bin' / 'x86-entry').exists():
        files += [(ENTRY / 'bin' / 'x86-entry', 'bin/x86-entry'), (ENTRY / 'lib/lean/Entry/Spec.olean', 'lib/lean/Entry/Spec.olean')]
    else:
        print('without x86-entry, which is not built: programs get no proved x86-64 code')
    prefix.mkdir(parents=True)  # an error if it is there: files of another version must not stay
    for source, target in files:
        (prefix / target).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source, prefix / target)
        print(prefix / target)


main()
