#!/usr/bin/env python3
"""Prints Plans/Programs.lean, from the files made by test/programs.sh: programs.py DIR"""
import sys


def read(name):
    return open(f'{sys.argv[1]}/{name}', 'rb').read()


def lit(b):
    words = [f'0x{int.from_bytes(b[i:i + 24], "little"):048x}' for i in range(0, len(b), 24)]
    lines = [', '.join(words[i:i + 2]) for i in range(0, len(words), 2)]
    return f'unpack {len(b)} [\n  ' + ',\n  '.join(lines) + ']'


def program(name, what, code):
    return f'''/-- The program with {what}. -/
def {name}Program : ByteArray := {lit(read(name))}

/-- {what[0].upper()}{what[1:]}, as a number: the first byte is the lowest one. -/
def {name}Number : Nat :=
  {int.from_bytes(code, "little"):#x}

def {name}Report : Image.Report := tailReport {0xc0 + len(code):#x}

/-- `Image.check` accepts the program: the code is at 0x4000c0, and the one `jmp` at 0x4000b0 goes there. -/
theorem {name}_program : Image.check {name}Program tailName (bytesOf {len(code)} {name}Number) [passName] [passObject] = .ok {name}Report := by
  unfold Image.check
  simp only [same_eq]
  exact report_eq (by decide +kernel)
'''


print(f'''import Entry.Example
import Plans.Computes

/-!
# Two linked programs with a tail call

Made by `test/programs.sh`: `test/tail.c` compiled by clang, and a code as `Image.object` writes it, linked by lld. In the first program the code is the
entry of `filterPlan`; in the second one it is `refuse` of `Entry/Stub.lean`, which answers 0 to every call. The kernel of Lean runs the
checker of the final file on these bytes.
-/

namespace Entry

/-- The name of the code, `entry`. -/
def tailName : ByteArray := ⟨#[{', '.join(str(c) for c in b'entry')}]⟩

/-- The function with the tail call, `pass`. -/
def passName : ByteArray := ⟨#[{', '.join(str(c) for c in b'pass')}]⟩

/-- What the checker says of both: one segment, which ends at `stop` in the file. -/
def tailReport (stop : Nat) : Image.Report where
  view := {{ machine := .x86_64, fixed := true, loads := [⟨1, 5, 0, 0x400000, stop, stop, 0x1000⟩], relro := [], writes := [] }}
  addr := 0x4000c0
  calls := [⟨0x4000b0, passName⟩]

def passObject : ByteArray := {lit(read('c.o'))}

{program('filter', 'the entry of `filterPlan`', read('filter.bin'))}
{program('refusal', 'the code that always refuses', read('refusal.bin'))}
/-- The number is the code that the checker of the entry accepts (`entry_accepted`). -/
theorem filter_code : bytesOf 518 filterNumber = entryCode :=
  ByteArray.ext (Array.toList_inj.1 (by decide +kernel))

end Entry''')
