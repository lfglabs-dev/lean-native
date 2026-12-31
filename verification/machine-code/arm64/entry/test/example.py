#!/usr/bin/env python3
"""Prints Entry/Example.lean, from files made by test/example.sh: example.py PROGRAM CALLER.o CODE [other]"""
import sys


def lit(b):
    words = [f'0x{int.from_bytes(b[i:i + 24], "little"):048x}' for i in range(0, len(b), 24)]
    lines = [', '.join(words[i:i + 2]) for i in range(0, len(words), 2)]
    return f'unpack {len(b)} [\n  ' + ',\n  '.join(lines) + ']'


other = sys.argv[4:] == ['other']
program, caller, code = (open(p, 'rb').read() for p in sys.argv[1:4])
end = 0xd0 + len(code)  # the one segment: headers, caller, entry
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

/-- The function with the call, `kept`. -/
def callerName : ByteArray := ⟨#[107, 101, 112, 116]⟩

/-- The program is one segment at 0x400000, of so many bytes. -/
def loadSize : Nat := {end:#x}

/-- The address of the call. -/
def site : Nat := 0x4000bc

def report : Image.Report where
  view := {{ machine := .aarch64, fixed := true, loads := [⟨1, 5, 0, 0x400000, loadSize, loadSize, 0x10000⟩], relro := [], writes := [] }}
  addr := 0x4000d0
  calls := [⟨site, callerName⟩]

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

/-- The bytes as one number: the first byte is the lowest one. -/
def number (f : ByteArray) : Nat := f.data.toList.foldr (fun b n => n * 256 + b.toNat) 0

/-- One byte from the number. For `f.get! i` the kernel of Lean walks over `i` bytes of the list, each time; the number it makes once,
and then a byte is one shift. -/
theorem get_eq (f : ByteArray) (i : Nat) : f.get! i = UInt8.ofNat (number f >>> (8 * i)) := by
  have walk (l : List UInt8) (i : Nat) :
      l[i]?.getD 0 = UInt8.ofNat (l.foldr (fun b n => n * 256 + b.toNat) 0 >>> (8 * i)) := by
    induction l generalizing i with
    | nil => simp
    | cons b l ih =>
      cases i with
      | zero => simp [UInt8.ofNat_add, UInt8.ofNat_mul]
      | succ i =>
        have : (l.foldr (fun b n => n * 256 + b.toNat) 0 * 256 + b.toNat) >>> 8 = l.foldr (fun b n => n * 256 + b.toNat) 0 := by
          have := b.toNat_lt
          rw [Nat.shiftRight_eq_div_pow]
          omega
        rw [List.getElem?_cons_succ, ih, List.foldr_cons, show 8 * (i + 1) = 8 + 8 * i by omega, Nat.shiftRight_add, this]
  rw [number, ← walk]
  show f.data[i]! = _
  rw [getElem!_def, Array.getElem?_toList]
  cases f.data[i]? <;> rfl

theorem byteAt_eq (f : ByteArray) (i : Nat) :
    Image.byteAt f i = if i < f.size then some (UInt8.ofNat (number f >>> (8 * i))) else none := by
  unfold Image.byteAt
  split
  · next h => rw [← get_eq]; exact congrArg some (getElem!_pos f.data i h).symm
  · rfl

/-- `Image.check` accepts the program: the entry is at 0x4000d0, and the one call at 0x4000bc goes there. -/
theorem program_accepted : Image.check program entryName entryCode [callerName] [callerObject] = .ok report := by
  -- The parts of the checker that read bytes. Without one of them the kernel has more work, and the proof says the same.
  delta Image.check Image.view Image.header Image.segment Image.section' Image.num Image.symtab Image.symbols Image.function Image.named
    Image.sameBytes Image.startWrites Image.startPlaces Image.startSymbols Image.names Image.callSites Image.callerAt Image.uses
    Image.usesIn Image.useAt Image.relocs Image.detour Image.goodSite Image.Caller.byte Image.definers
  simp only [get_eq, byteAt_eq]
  exact report_eq (by decide +kernel)

end Entry''')
