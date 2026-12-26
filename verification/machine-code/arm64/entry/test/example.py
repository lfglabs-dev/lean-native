#!/usr/bin/env python3
"""Prints Entry/Example.lean, from files made by test/example.sh: example.py PROGRAM CALLER.o CODE [other | boxed | objects]
With boxed: Entry/BoxedExample.lean, the same caller with the entry of `boxed3Plan`. With objects: Entry/ObjectExample.lean, with
the code for two array objects."""
import sys


def lit(b):
    words = [f'0x{int.from_bytes(b[i:i + 24], "little"):048x}' for i in range(0, len(b), 24)]
    lines = [', '.join(words[i:i + 2]) for i in range(0, len(words), 2)]
    return f'unpack {len(b)} [\n  ' + ',\n  '.join(lines) + ']'


other = sys.argv[4:] == ['other']
program, caller, code = (open(p, 'rb').read() for p in sys.argv[1:4])
end = 0xd0 + len(code)  # the one segment: headers, caller, entry
if sys.argv[4:] == ['boxed']:
    print(f'''import Entry.Boxed
import Entry.Example
import Entry.Load

/-!
# A linked program with the filter that writes a Lean array

Made by `test/example.sh DIR Entry/BoxedExample.lean boxed`: the caller of `Entry/Example.lean`, linked with the entry of
`boxed3Plan`. The kernel of Lean runs the two checkers on these bytes.
-/

namespace Entry.Boxed3

open ArmLower

def program : ByteArray := {lit(program)}

def entryCode : ByteArray := {lit(code)}

/-- The program is one segment at 0x400000, of so many bytes. -/
def loadSize : Nat := {end:#x}

def report : Image.Report := ⟨viewOf loadSize, 0x4000d0, [site]⟩

/-- The checker of the entry accepts the bytes. -/
theorem entry_accepted :
    check boxed3Plan (search boxed3Plan.base 2 true) (search (compactSveK "filter_mod3_boxed" by3) 2 true)
      (Installed.bits entryCode) = true := by
  decide +kernel

theorem entry_fits : Fits (boxedTask by3) (Installed.bits entryCode) := boxed_fits entry_accepted

/-- `Image.check` accepts the program: the entry is at 0x4000d0, and the one call at 0x4000bc goes there. -/
theorem program_accepted : Image.check program entryName entryCode [callerObject] = .ok report := by
  unfold Image.check
  simp only [same_eq]
  exact report_eq (by decide +kernel)

end Entry.Boxed3''')
    sys.exit()
if sys.argv[4:] == ['objects']:
    print(f'''import Entry.SlotUser
import Entry.Example
import Entry.Load

/-!
# A linked program with the filter from one Lean array object to another

Made by `test/example.sh DIR Entry/ObjectExample.lean objects`: the caller of `Entry/Example.lean`, linked with the code that
`arm64-entry` offers for `objectPlan`. The kernel of Lean runs the two checkers on these bytes.
-/

namespace Entry.Objects

open ArmLower

def program : ByteArray := {lit(program)}

def entryCode : ByteArray := {lit(code)}

/-- The program is one segment at 0x400000, of so many bytes. -/
def loadSize : Nat := {end:#x}

def report : Image.Report := ⟨viewOf loadSize, 0x4000d0, [site]⟩

/-- The checker of the entry accepts the bytes. -/
theorem entry_accepted :
    checkMoved objectMoves (check objectPlan (search objectPlan.base 2 true) (search (slotSveK "filter_mod3" by3) 2 true))
      (Installed.bits entryCode) = true := by
  decide +kernel

/-- `Image.check` accepts the program: the entry is at 0x4000d0, and the one call at 0x4000bc goes there. -/
theorem program_accepted : Image.check program entryName entryCode [callerObject] = .ok report := by
  unfold Image.check
  simp only [same_eq]
  exact report_eq (by decide +kernel)

end Entry.Objects''')
    sys.exit()
print(f'''import Entry.{'Other' if other else 'Rule'}
import Entry.FilterProof
import Entry.User

/-!
# A linked program

Made by `test/example.sh`: `test/caller.c` compiled by clang, the entry of `filterPlan` as `Image.object` writes it, linked by
lld. Here the kernel of Lean runs the two checkers on these bytes. Nothing in the proofs depends on where the bytes come from.
-/

namespace Entry

open ArmLower

/-- `n` bytes from little-endian numbers of 24 bytes. -/
def unpack (n : Nat) (l : List Nat) : ByteArray :=
  ⟨((l.flatMap fun v => (List.range 24).map fun i => UInt8.ofNat (v >>> (8 * i))).take n).toArray⟩

def program : ByteArray := {lit(program)}

def callerObject : ByteArray := {lit(caller)}

def entryCode : ByteArray := {lit(code)}

/-- The bytes of `filter_mod3`. -/
def entryName : ByteArray := ⟨#[{', '.join(str(c) for c in b'filter_mod3')}]⟩

/-- The program is one segment at 0x400000, of so many bytes. -/
def loadSize : Nat := {end:#x}

/-- The address of the call. -/
def site : Nat := 0x4000bc

def report : Image.Report where
  view := {{ machine := .aarch64, fixed := true, loads := [⟨1, 5, 0, 0x400000, loadSize, loadSize, 0x10000⟩], relro := [], writes := [] }}
  addr := 0x4000d0
  sites := [site]

/-- The checker of the entry accepts the bytes. -/
theorem entry_accepted : {"checkOther" if other else "check"} filterPlan (search filterPlan.base) (search filterSve) (Installed.bits entryCode) = true := by
  decide +kernel

theorem entry_fits : Fits filterPlan.task (Installed.bits entryCode) := {"other_fits" if other else "check_fits (r := filterRule)"} entry_accepted

deriving instance DecidableEq for Image.View, Image.Report

theorem report_eq {{x : Image.Read Image.Report}} {{r : Image.Report}}
    (h : (match x with | .ok y => decide (y = r) | .error _ => false) = true) : x = .ok r := by
  cases x with
  | error => cases h
  | ok y => exact congrArg _ (of_decide_eq_true h)

/-- `Image.sameBytes` as one walk over two lists: the kernel needs far less memory for it. -/
theorem same_eq (f code : ByteArray) (o : Nat) :
    Image.sameBytes f o code = decide ((f.data.toList.drop o).take code.size = code.data.toList) := by
  have at_eq (g : ByteArray) (i : Nat) : Image.byteAt g i = g.data.toList[i]? := by
    unfold Image.byteAt
    split
    · next h => rw [List.getElem?_eq_getElem (by simpa using h)]; rfl
    · next h => rw [List.getElem?_eq_none (by simpa using h)]
  have size : code.data.toList.length = code.size := rfl
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [Image.sameBytes, List.all_eq_true, List.mem_range, decide_eq_true_iff, at_eq]
  constructor
  · intro h
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take]
    split
    · next hi => rw [List.getElem?_drop, h i hi]
    · next hi => rw [List.getElem?_eq_none (by omega)]
  · intro h i hi
    rw [← h, List.getElem?_take, ite_eq_left hi, List.getElem?_drop]

/-- `Image.check` accepts the program: the entry is at 0x4000d0, and the one call at 0x4000bc goes there. -/
theorem program_accepted : Image.check program entryName entryCode [callerObject] = .ok report := by
  unfold Image.check
  simp only [same_eq]
  exact report_eq (by decide +kernel)

end Entry''')
