import Entry.User
import ArmLower.Witness

/-!
# A program of one segment in memory

What the witnesses need of a linked program: its bytes at their address, the CPU at the call, and `Image.Loaded`.
-/

namespace Entry

open Arm64 AsmCore Feas ArmLower
open LeanNative.Loop hiding St

/-- The segment of the program at its address. -/
def segmentOf (program : ByteArray) (loadSize : Nat) : Region := ⟨0x400000, .rx, (program.data.toList.take loadSize).map (·.toBitVec)⟩

/-- The CPU at the call instruction, with the memory `rs`. -/
def startAt (site : Nat) (rs : List Region) (args : List Nat) : St where
  regs := ⟨fun r => BitVec.ofNat 64 (args.getD r.toNat 7)⟩
  sp := 0x8000#64
  pc := BitVec.ofNat 64 site
  os := ()
  mem := memory rs

/-- The same memory, as the loader's definition speaks about it. Each address has its own physical byte. -/
def imageOf (m : Mem) : Image.Memory where
  byte a := ⟨m.read8 (BitVec.ofNat 64 a)⟩
  r a := (m.perm (BitVec.ofNat 64 a)).r
  w a := (m.perm (BitVec.ofNat 64 a)).w
  x a := (m.perm (BitVec.ofNat 64 a)).x
  phys a := a

theorem agree_imageOf (m : Mem) : Installed.Agree (imageOf m) m := fun _ _ => ⟨rfl, rfl, rfl⟩

/-- The view of a program of one segment. -/
def viewOf (loadSize : Nat) : Image.View where
  machine := .aarch64
  fixed := true
  loads := [⟨1, 5, 0, 0x400000, loadSize, loadSize, 0x10000⟩]
  relro := []
  writes := []

variable {program : ByteArray} {loadSize : Nat}

theorem cell_program (size_program : loadSize ≤ program.data.toList.length ∧ loadSize < 2 ^ 32) (rs : List Region) {i : Nat} (h : i < loadSize) :
    ∃ b, program.data.toList[i]? = some b ∧
      (memory (segmentOf program loadSize :: rs)).cells (BitVec.ofNat 64 (0x400000 + i)) = some (some (Perm.rx, ()), b.toBitVec) := by
  have hl : i < program.data.toList.length := Nat.lt_of_lt_of_le h size_program.1
  refine ⟨_, List.getElem?_eq_getElem hl, ?_⟩
  have := size_program.2
  have e : (BitVec.ofNat 64 (0x400000 + i)).toNat = 0x400000 + i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have : (segmentOf program loadSize).cell (BitVec.ofNat 64 (0x400000 + i)) = some (some (Perm.rx, ()), (program.data.toList[i]).toBitVec) := by
    simp only [Region.cell, segmentOf, e]
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_take, ite_eq_left h,
      List.getElem?_eq_getElem hl]
    rfl
  simp only [memory, List.findSome?_cons, this]

/-- The program is loaded as `Image.Loaded` says, whatever else is in memory. -/
theorem loaded_of (size_program : loadSize ≤ program.data.toList.length ∧ loadSize < 2 ^ 32) (rs : List Region) :
    Image.Loaded 4096 program (viewOf loadSize) 0 (imageOf (memory (segmentOf program loadSize :: rs))) := by
  have key : ∀ i s a, Image.Quiet 4096 (viewOf loadSize) i s a →
      s = ⟨1, 5, 0, 0x400000, loadSize, loadSize, 0x10000⟩ ∧ ∃ k, k < loadSize ∧ a = 0x400000 + k := by
    intro i s a q
    have hs : s = ⟨1, 5, 0, 0x400000, loadSize, loadSize, 0x10000⟩ := by
      have := List.mem_of_getElem? q.seg
      simpa [viewOf] using this
    subst hs
    have := q.inside
    exact ⟨rfl, a - 0x400000, by simp only at this; omega, by simp only at this; omega⟩
  refine ⟨⟨12, by decide, by decide⟩, ?_, ⟨0, rfl⟩, fun _ => rfl, ?_, ?_, ?_, fun _ _ _ _ _ h => .inl h⟩
  · intro s h
    cases List.mem_singleton.1 h
    exact ⟨16, rfl⟩
  · intro s h
    cases List.mem_singleton.1 h
    have := size_program.2
    simp only
    omega
  · intro i s a q
    obtain ⟨rfl, k, hk, rfl⟩ := key i s a q
    obtain ⟨b, hb, hc⟩ := cell_program size_program rs hk
    obtain ⟨hl, hb⟩ := List.getElem?_eq_some_iff.1 hb
    have hr : (memory (segmentOf program loadSize :: rs)).read8 (BitVec.ofNat 64 (0 + (0x400000 + k))) = b.toBitVec := by
      rw [Nat.zero_add]; unfold Mem.read8; rw [hc]
    show Image.byteAt program (0 + (0x400000 + k - 0x400000)) = some ⟨(memory (segmentOf program loadSize :: rs)).read8 _⟩
    rw [hr, Nat.zero_add, Nat.add_sub_cancel_left, Image.byteAt, dite_eq_left (show k < program.size from hl), ← hb]
    rfl
  · intro i s a q
    obtain ⟨rfl, k, hk, rfl⟩ := key i s a q
    obtain ⟨b, -, hc⟩ := cell_program size_program rs hk
    have hp : (memory (segmentOf program loadSize :: rs)).perm (BitVec.ofNat 64 (0 + (0x400000 + k))) = Perm.rx := by
      rw [Nat.zero_add]; unfold Mem.perm; rw [hc]
    simp only [imageOf, hp]
    exact ⟨show true = Nat.testBit 5 2 by decide, show false = Nat.testBit 5 1 by decide, show true = Nat.testBit 5 0 by decide⟩

end Entry
