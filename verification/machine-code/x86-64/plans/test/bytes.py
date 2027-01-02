#!/usr/bin/env python3
"""Prints Plans/ByteCodes.lean, Plans/ByteLanesCodes.lean or Plans/ByteProgram.lean, from the files made by test/bytes.sh: bytes.py DIR codes|lanes|program"""
import sys

# Name of the file, the function, the loop, the theorem that the loop is the function.
CODES = [('crc32', 'crc32', 'crcLoop', 'crc32_is'), ('crc32c', 'crc32c', 'castagnoliLoop', 'crc32c_is'),
         ('hash', 'hashLower', 'hashLoop', 'hash_is'), ('adler', 'adler', 'adlerLoop', 'adler_is')]

# The same with a second kernel in blocks.
LANES = [('crc32Lanes', 'crc32', 'crcLoop', 'crc32_is'), ('crc32cLanes', 'crc32c', 'castagnoliLoop', 'crc32c_is'),
         ('hashLanes', 'hashLower', 'hashLoop', 'hash_is')]


def read(name):
    return open(f'{sys.argv[1]}/{name}', 'rb').read()


def lit(b):
    words = [f'0x{int.from_bytes(b[i:i + 24], "little"):048x}' for i in range(0, len(b), 24)]
    lines = [', '.join(words[i:i + 2]) for i in range(0, len(words), 2)]
    return f'unpack {len(b)} [\n  ' + ',\n  '.join(lines) + ']'


def code(name, f, loop, is_):
    b = read(name + '.bin')
    return f'''
/-- The entry of `{loop}`, as a number: the first byte is the lowest one. -/
def {name}Number : Nat :=
  {int.from_bytes(b, "little"):#x}

/-- **These {len(b)} bytes compute `{f}`.** -/
theorem {name}_computes : ComputesWord {len(b)} {name}Number 3 {f} := computes_found (name := "{name}") {is_} no_fast (by decide +kernel)
'''


def text(name):
    return open(f'{sys.argv[1]}/{name}').read()


def lanes(name, f, loop, is_):
    b = read(name + '.bin')
    return f'''
/-- What the search found for the loop and for the blocks. Only a hint: the checker refuses a wrong one. -/
def {name}Base : X86Lower.Found :=
  {text(name + '.base')}

def {name}Fast : X86Lower.Found :=
  {text(name + '.fast')}

/-- The entry of `{loop}`, as a number: the first byte is the lowest one. -/
def {name}Number : Nat :=
  {int.from_bytes(b, "little"):#x}

/-- **These {len(b)} bytes compute `{f}`.** -/
theorem {name}_computes : ComputesWord {len(b)} {name}Number 3 {f} :=
  computes_digits (name := "{name}") (fast := splitK "{name}" {loop}) {is_} (fun _ => split_right)
    (g := {name}Base) (g' := {name}Fast) (by decide +kernel)
'''


if sys.argv[2] == 'codes':
    print('''import Plans.ByteLoops

/-!
# Bytes that compute the functions of `ByteLoops.lean`

Made by `test/bytes.sh`; every number is what the proved lowering gives. Each theorem is `computes_found`, the class theorem, for one loop. Nothing in the
proofs depends on which function it is: the kernel runs the search and the checker of the entry.
-/

namespace Entry''')
    print(''.join(code(*c) for c in CODES))
    print('end Entry')
elif sys.argv[2] == 'lanes':
    print('''import Plans.ByteLoops
import Plans.ByteSplitProof

/-!
# Bytes with a second kernel in blocks of 64 bytes

Made by `test/bytes.sh`, as `ByteCodes.lean`. The second kernel is what `splitK` gives for the loop, and it is right by `split_right`, for every loop. It
runs if the feature word has AVX512F and AVX512DQ; otherwise the loop byte by byte answers. The search for registers is too deep for the kernel here, so its
result is written down, and the kernel runs the checker alone (`computes_digits`).
-/

namespace Entry''')
    print(''.join(lanes(*c) for c in LANES))
    print('end Entry')
else:
    b = read('hash.bin')
    print(f'''import Plans.Programs
import Plans.ByteCodes

/-!
# A linked program with the entry of a hash

Made by `test/bytes.sh`, as the programs in `Plans/Programs.lean`: the same object with the tail call, and the entry of `hashLoop`.
-/

namespace Entry

def hashProgram : ByteArray := {lit(read('hash'))}

/-- `Image.check` accepts the program: the code is at 0x4000c0, and the one `jmp` at 0x4000b0 goes there. -/
theorem hash_program : Image.check hashProgram tailName (bytesOf {len(b)} hashNumber) [passName] [passObject] = .ok (tailReport {0xc0 + len(b):#x}) := by
  shift_bytes
  exact report_eq (by decide +kernel)

end Entry''')
