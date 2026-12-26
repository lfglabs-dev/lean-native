import Entry.Example
import ArmLower.Witness

/-!
# The hypotheses can be met

`multiplesOf3_correct` is used on concrete calls: the program of `Example.lean`, loaded at its address, with the CPU at the call
instruction in `kept`. Every hypothesis is proved, for a CPU with SVE, for one without it, and for an array that the guard
refuses.
-/

namespace Entry

open Arm64 AsmCore Feas ArmLower
open LeanNative.Loop hiding St
open LeanNative.Loop.Mach (rdN)

/-- The segment of the program at its address. -/
def segment : Region := ⟨0x400000, .rx, (program.data.toList.take loadSize).map (·.toBitVec)⟩

/-- The CPU at the call instruction, with the program in memory. -/
def atCall (rs : List Region) (args : List Nat) : St where
  regs := ⟨fun r => BitVec.ofNat 64 (args.getD r.toNat 7)⟩
  sp := 0x8000#64
  pc := BitVec.ofNat 64 site
  os := ()
  mem := memory (segment :: rs)

/-- The same memory, as the loader's definition speaks about it. Each address has its own physical byte. -/
def imageOf (m : Mem) : Image.Memory where
  byte a := ⟨m.read8 (BitVec.ofNat 64 a)⟩
  r a := (m.perm (BitVec.ofNat 64 a)).r
  w a := (m.perm (BitVec.ofNat 64 a)).w
  x a := (m.perm (BitVec.ofNat 64 a)).x
  phys a := a

theorem agree_imageOf (m : Mem) : Installed.Agree (imageOf m) m := fun _ _ => ⟨rfl, rfl, rfl⟩

theorem size_program : loadSize ≤ program.data.toList.length ∧ loadSize < 2 ^ 32 := by decide +kernel

theorem cell_program (rs : List Region) {i : Nat} (h : i < loadSize) :
    ∃ b, program.data.toList[i]? = some b ∧
      (memory (segment :: rs)).cells (BitVec.ofNat 64 (0x400000 + i)) = some (some (Perm.rx, ()), b.toBitVec) := by
  have hl : i < program.data.toList.length := Nat.lt_of_lt_of_le h size_program.1
  refine ⟨_, List.getElem?_eq_getElem hl, ?_⟩
  have := size_program.2
  have e : (BitVec.ofNat 64 (0x400000 + i)).toNat = 0x400000 + i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have : segment.cell (BitVec.ofNat 64 (0x400000 + i)) = some (some (Perm.rx, ()), (program.data.toList[i]).toBitVec) := by
    simp only [Region.cell, segment, e]
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_take, ite_eq_left h,
      List.getElem?_eq_getElem hl]
    rfl
  simp only [memory, List.findSome?_cons, this]

/-- The program is loaded as `Image.Loaded` says, whatever else is in memory. -/
theorem loaded (rs : List Region) : Image.Loaded 4096 program report.view 0 (imageOf (memory (segment :: rs))) := by
  have key : ∀ i s a, Image.Quiet 4096 report.view i s a →
      s = ⟨1, 5, 0, 0x400000, loadSize, loadSize, 0x10000⟩ ∧ ∃ k, k < loadSize ∧ a = 0x400000 + k := by
    intro i s a q
    have hs : s = ⟨1, 5, 0, 0x400000, loadSize, loadSize, 0x10000⟩ := by
      have := List.mem_of_getElem? q.seg
      simpa [report] using this
    subst hs
    have := q.inside
    exact ⟨rfl, a - 0x400000, by simp only at this; omega, by simp only at this; omega⟩
  refine ⟨⟨12, by decide, by decide⟩, by decide, ⟨0, rfl⟩, fun _ => rfl, by decide, ?_, ?_, fun _ _ _ _ _ h => .inl h⟩
  · intro i s a q
    obtain ⟨rfl, k, hk, rfl⟩ := key i s a q
    obtain ⟨b, hb, hc⟩ := cell_program rs hk
    obtain ⟨hl, hb⟩ := List.getElem?_eq_some_iff.1 hb
    have hr : (memory (segment :: rs)).read8 (BitVec.ofNat 64 (0 + (0x400000 + k))) = b.toBitVec := by
      rw [Nat.zero_add]; unfold Mem.read8; rw [hc]
    show Image.byteAt program (0 + (0x400000 + k - 0x400000)) = some ⟨(memory (segment :: rs)).read8 _⟩
    rw [hr, Nat.zero_add, Nat.add_sub_cancel_left, Image.byteAt, dite_eq_left (show k < program.size from hl), ← hb]
    rfl
  · intro i s a q
    obtain ⟨rfl, k, hk, rfl⟩ := key i s a q
    obtain ⟨b, -, hc⟩ := cell_program rs hk
    have hp : (memory (segment :: rs)).perm (BitVec.ofNat 64 (0 + (0x400000 + k))) = Perm.rx := by
      rw [Nat.zero_add]; unfold Mem.perm; rw [hc]
    simp only [imageOf, hp]
    exact ⟨rfl, rfl, rfl⟩

/-- The theorem for this program: only the array and the registers are left to say. -/
theorem from_call (prog : CpuProgram) {cpu : Cpu} {xs : Array UInt32} {rs : List Region} {args : List Nat}
    (h : ArrayCall cpu xs (atCall rs args)) : ∃ call : Bool, Reaches cpu prog (fun u => Answer xs (atCall rs args) u ∧
      Returned filterPlan.task [.bytes (flat xs)] (atCall rs args) 
        (if call then (atCall rs args).pc + 4#64 else (atCall rs args).regs.regs 30#5) u) (atCall rs args) :=
  multiplesOf3_correct entry_fits program_accepted rfl (loaded rs) prog (site := site) (.head _) rfl
    (agree_imageOf _) h

/-! ## The array 3, 5, 6, 7, 9 -/

def five : Array UInt32 := #[3, 5, 6, 7, 9]

theorem kept_five : multiplesOf3 five = #[3, 6, 9] := by decide +kernel

/-- The elements at 0x10000, read-only, and a buffer of 28 bytes at 0x20000 with other contents. -/
def data : List Region := [⟨0x10000, .ro, (flat five).data.toList.map (·.toBitVec)⟩, ⟨0x20000, .rw, List.replicate 28 0xcc⟩]

def fiveCall (word : Nat) : St := atCall data [0x10000, 20, 0x20000, 28, word]

theorem five_before {cpu : Cpu} {word : Nat} (h : FeatureWordTrue cpu (BitVec.ofNat 64 word)) :
    ArrayCall cpu five (fiveCall word) where
  running := rfl
  size := by show (20#64).toNat = 4 * five.size; decide
  feature := h
  elements _ := by
    show ∀ i (h : i < five.size),
      rdN (memory (segment :: data)).read8 (0x10000#64 + BitVec.ofNat 64 (4 * i)) 4 = five[i].toNat
    decide +kernel
  readable _ i hi := by
    have hp : ∀ i, i < 20 → ((memory (segment :: data)).perm (0x10000#64 + BitVec.ofNat 64 i)).r = true := by decide +kernel
    refine ⟨hp i hi, fun ⟨j, hj, e⟩ => ?_⟩
    have := congrArg BitVec.toNat (show 0x10000#64 + BitVec.ofNat 64 i = 0x20000#64 + BitVec.ofNat 64 j from e)
    have : i < 20 := hi
    have : j < 28 := hj
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
    omega
  buffer _ := by
    have h : ∀ i, i < 28 → let p := (memory (segment :: data)).perm (0x20000#64 + BitVec.ofNat 64 i)
        p.r = true ∧ p.w = true ∧ p.x = false := by decide +kernel
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi

/-- 3, 6 and 9 are in the buffer, the count 3 is after the place for five elements, and the status is 1. -/
def Good (u : St) : Prop :=
  u.status = .Running ∧ u.regs.regs 1#5 = 1 ∧ u.regs.regs 0#5 = 0x20000#64 ∧ rdN u.mem.read8 0x20000#64 4 = 3 ∧
    rdN u.mem.read8 0x20004#64 4 = 6 ∧ rdN u.mem.read8 0x20008#64 4 = 9 ∧ rdN u.mem.read8 0x20014#64 8 = 3

theorem five_good (prog : CpuProgram) {cpu : Cpu} {word : Nat} (h : FeatureWordTrue cpu (BitVec.ofNat 64 word)) :
    Reaches cpu prog Good (fiveCall word) := by
  obtain ⟨_, r⟩ := from_call prog (five_before h)
  refine r.mono fun u ⟨a, ret⟩ => ?_
  rw [Answer, ite_eq_left (by decide), kept_five] at a
  obtain ⟨a1, a0, n, e, -⟩ := a
  exact ⟨ret.running, a1, a0, e 0 (by decide), e 1 (by decide), e 2 (by decide), n⟩

/-- On a CPU with SVE and its bit in the feature word: the SVE version. -/
theorem five_sve (prog : CpuProgram) : Reaches ⟨true⟩ prog Good (fiveCall 0x400000) := five_good prog fun _ => rfl

/-- On a CPU without SVE: the base version. -/
theorem five_base (prog : CpuProgram) : Reaches ⟨false⟩ prog Good (fiveCall 0) := five_good prog fun h => absurd rfl h

/-! ## An array that is too large -/

/-- `n` zeros. -/
def zeros (n : Nat) : Array UInt32 := Array.replicate n 0

theorem size_zeros (n : Nat) : (zeros n).size = n := Array.size_replicate

/-- No pointers are given, and the size in bytes is that of `n` elements. -/
def largeCall (n : Nat) : St := atCall [] [0, 4 * n, 0, 0, 0]

theorem refused {n : Nat} (h : 2 ^ 60 ≤ n) (h4 : 4 * n < 2 ^ 64) (prog : CpuProgram) (cpu : Cpu) : Reaches cpu prog
    (fun u => u.regs.regs 1#5 = 0 ∧ u.regs.regs 0#5 = 0 ∧ ∀ a, u.mem.cells a = (memory [segment]).cells a)
    (largeCall n) := by
  have big : ¬ (zeros n).size < 2 ^ 60 := by rw [size_zeros]; omega
  have size : (BitVec.ofNat 64 (4 * n)).toNat = 4 * (zeros n).size := by
    rw [size_zeros, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4]
  obtain ⟨_, r⟩ := from_call (cpu := cpu) (xs := zeros n) (rs := []) (args := [0, 4 * n, 0, 0, 0]) prog
    ⟨rfl, size, fun h => absurd (show 0#64 &&& sveBit = 0 from rfl) h, fun h => absurd h big, fun h => absurd h big,
      fun h => absurd h big⟩
  refine r.mono fun u hu => ?_
  have a := hu.1
  rw [Answer, ite_eq_right big] at a
  exact a

/-- 2^60 zeros, with pointers to nothing: the answer is status 0, and memory is as before. -/
theorem large_refused (prog : CpuProgram) (cpu : Cpu) : Reaches cpu prog
    (fun u => u.regs.regs 1#5 = 0 ∧ u.regs.regs 0#5 = 0 ∧ ∀ a, u.mem.cells a = (memory [segment]).cells a)
    (largeCall (2 ^ 60)) := refused (Nat.le_refl _) (by decide) prog cpu

end Entry
