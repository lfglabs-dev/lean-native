import Image.Elf

/-!
# What the loader does

`Loaded` is the trusted definition: what Linux and the dynamic linker make of the `PT_LOAD` segments. It says as little as
possible. Nothing is claimed about writable segments, about a page that two segments share, about addresses that a
relocation writes, or about a file that `view` refuses.

One page of the file can be mapped at two addresses, if two segments use parts of it. Linux maps each segment with
`MAP_PRIVATE`: both addresses may then show the same physical page, also when one of them is writable, until the first
store there gives this address its own copy. So the bytes at the other address never change, but "no physical byte is
visible at two addresses" is false for such a file. `Loaded.shared` says when it can happen.

The clauses are meant for files that `view` accepts; it refuses the files known to break them, such as a program that is its
own interpreter (mapped twice), a segment that is only executable (readable on x86-64), and tables of the dynamic linker that
a relocation could change.
-/

namespace Image

/-- What the definition needs to know of a file. -/
structure View where
  machine : Machine
  /-- The load address is fixed. -/
  fixed : Bool
  /-- The `PT_LOAD` segments. -/
  loads : List Seg
  /-- Where the dynamic linker changes permissions after the start: address and size. -/
  relro : List (Nat × Nat)
  /-- Where relocations are applied when the program starts, or were applied by the linker: address and size. -/
  writes : List (Nat × Nat)

/-- The user part of the address space after the start: bytes, permissions and physical place by address. -/
structure Memory where
  byte : Nat → UInt8
  r : Nat → Bool
  w : Nat → Bool
  x : Nat → Bool
  /-- The physical byte that an address shows. -/
  phys : Nat → Nat

def down (P a : Nat) : Nat := a / P * P
def up (P a : Nat) : Nat := (a + (P - 1)) / P * P

/-- `a` lies on a page of size `P` that holds a part of the `n` bytes at `v`. -/
def OnPage (P v n a : Nat) : Prop := down P v ≤ a ∧ a < up P (v + n)

/-- `a` belongs to the file part of segment `i` and nothing else changes it. -/
structure Quiet (P : Nat) (v : View) (i : Nat) (s : Seg) (a : Nat) : Prop where
  seg : v.loads[i]? = some s
  inside : s.vaddr ≤ a ∧ a < s.vaddr + s.filesz
  readonly : s.w = false
  alone : ∀ j t, j ≠ i → v.loads[j]? = some t → ¬ OnPage P t.vaddr t.memsz a
  relro : ∀ q ∈ v.relro, ¬ OnPage P q.1 q.2 a
  writes : ∀ q ∈ v.writes, ¬ (q.1 ≤ a ∧ a < q.1 + q.2)

/-- The pages that map segment `t` show the place `o` of the file at address `c`. Whole pages are mapped, so `o` can lie
before or after the segment. -/
def Shows (P : Nat) (t : Seg) (o c : Nat) : Prop := OnPage P t.off t.filesz o ∧ c + t.off = t.vaddr + o

/-- **The loader.** `m` is the memory of a program made from the file `f`, loaded at `b` with pages of size `P`. -/
structure Loaded (P : Nat) (f : ByteArray) (v : View) (b : Nat) (m : Memory) : Prop where
  page : ∃ k, 12 ≤ k ∧ P = 2 ^ k
  /-- The file is made for this page size. -/
  aligned : ∀ s ∈ v.loads, P ∣ s.align
  base : P ∣ b
  fixed : v.fixed = true → b = 0
  fits : ∀ s ∈ v.loads, b + s.vaddr + s.memsz ≤ 2 ^ 64
  bytes : ∀ i s a, Quiet P v i s a → byteAt f (s.off + (a - s.vaddr)) = some (m.byte (b + a))
  perms : ∀ i s a, Quiet P v i s a → m.r (b + a) = s.r ∧ m.w (b + a) = s.w ∧ m.x (b + a) = s.x
  /-- A second address shows the same physical byte only if a segment maps this place of the file there. -/
  shared : ∀ i s a c, Quiet P v i s a → m.phys c = m.phys (b + a) →
    c = b + a ∨ ∃ t ∈ v.loads, ∃ c', c = b + c' ∧ Shows P t (s.off + (a - s.vaddr)) c'

end Image
