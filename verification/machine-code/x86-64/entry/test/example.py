#!/usr/bin/env python3
"""Prints Entry/Example.lean, from files made by test/example.sh: example.py PROGRAM CALLER.o CODE"""
import sys


def lit(b):
    words = [f'0x{int.from_bytes(b[i:i + 24], "little"):048x}' for i in range(0, len(b), 24)]
    lines = [', '.join(words[i:i + 2]) for i in range(0, len(words), 2)]
    return f'unpack {len(b)} [\n  ' + ',\n  '.join(lines) + ']'


program, caller, code = (open(p, 'rb').read() for p in sys.argv[1:4])
end = 0xd0 + len(code)  # the one segment: headers, caller, entry
print(f'''import Entry.User
import Image.Bytes

/-!
# A linked program

Made by `test/example.sh`: `test/caller.c` compiled by clang, the entry of `filterPlan` as `Image.object` writes it, linked by
lld. Here the kernel of Lean runs the two checkers on these bytes. Nothing in the proofs depends on where the bytes come from.
-/

namespace Entry

open X86 X86Lower

/-- `n` bytes from little-endian numbers of 24 bytes. -/
def unpack (n : Nat) (l : List Nat) : ByteArray :=
  ⟨((l.flatMap fun v => (List.range 24).map fun i => UInt8.ofNat (v >>> (8 * i))).take n).toArray⟩

def program : ByteArray := {lit(program)}

def callerObject : ByteArray := {lit(caller)}

def entryCode : ByteArray := {lit(code)}

/-- The bytes of `filter_mod3`. -/
def entryName : ByteArray := ⟨#[{', '.join(str(c) for c in b'filter_mod3')}]⟩

/-- The function with the call, `kept`. -/
def callerName : ByteArray := ⟨#[107, 101, 112, 116]⟩

def report : Image.Report where
  view := {{ machine := .x86_64, fixed := true, loads := [⟨1, 5, 0, 0x400000, {end:#x}, {end:#x}, 0x1000⟩], relro := [], writes := [] }}
  addr := 0x4000d0
  calls := [⟨0x4000b8, callerName⟩]

/-- The checker of the entry accepts the bytes. -/
theorem entry_accepted : check filterPlan (search filterBase true) (search filterFast true) (Installed.bits entryCode) = true := by
  decide +kernel

deriving instance DecidableEq for Image.View, Image.Report

theorem report_eq {{x : Image.Read Image.Report}} {{r : Image.Report}}
    (h : (match x with | .ok y => decide (y = r) | .error _ => false) = true) : x = .ok r := by
  cases x with
  | error => cases h
  | ok y => exact congrArg _ (of_decide_eq_true h)

/-- `Image.check` accepts the program: the entry is at 0x4000d0, and the one call at 0x4000b8 goes there. -/
theorem program_accepted : Image.check program entryName entryCode [callerName] [callerObject] = .ok report := by
  shift_bytes
  exact report_eq (by decide +kernel)

end Entry''')
