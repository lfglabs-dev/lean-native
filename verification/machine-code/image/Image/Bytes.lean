import Image.Check

/-!
# Bytes from one number

Only for proofs that compute `check` on a concrete file in the kernel of Lean; the checker and the theorems about it do not use this file.
For `f.get! i` the kernel walks over `i` bytes of the list, each time. The number of the whole file it makes once, and then a byte is
one shift.
-/

namespace Image.Bytes

/-- The bytes as one number: the first byte is the lowest one. -/
def number (f : ByteArray) : Nat := f.data.toList.foldr (fun b n => n * 256 + b.toNat) 0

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
    byteAt f i = if i < f.size then some (UInt8.ofNat (number f >>> (8 * i))) else none := by
  unfold byteAt
  split
  · next h => rw [← get_eq]; exact congrArg some (getElem!_pos f.data i h).symm
  · rfl

/-- In a goal about `check` or `uses`: opens the definitions listed here and makes the byte reads in them shifts. Reads in a definition
that is not in the list, such as `cstring`, stay as they are: the kernel has more work there, and the proof says the same. -/
macro "shift_bytes" : tactic => `(tactic| (
  delta check view header segment section' num symtab symbols function named sameBytes startWrites startPlaces startSymbols names
    callSites callerAt uses usesIn useAt relocs detour goodSite Caller.byte definers
  simp only [get_eq, byteAt_eq]))

/-- Every name in the list exists: if one is renamed, the build stops here and not in the packages that use the tactic. -/
example : (check ⟨#[]⟩ ⟨#[]⟩ ⟨#[]⟩ [] []).isOk = false := by
  shift_bytes
  decide +kernel

end Image.Bytes
