import Entry.ObjectExample

/-!
# The hypotheses of `program_correct` can be met

The program of `ObjectExample.lean`, loaded at its address, with the CPU at the call instruction, the array 3, 5, 6, 7, 9 as a
Lean object and a second object: on a CPU with SVE, on one without it, and for a size that the guard refuses.
-/

namespace Entry.Objects

open Arm64 AsmCore Feas ArmLower
open LeanNative.Loop hiding St
open LeanNative.Loop.Mach (rdN)

def segment : Region := segmentOf program loadSize

def atCall (rs : List Region) (args : List Nat) : St := startAt site (segment :: rs) args

theorem size_program : loadSize ≤ program.data.toList.length ∧ loadSize < 2 ^ 32 := by decide +kernel

/-- A function of a program, written in its own way, and the equation about it. -/
def ofUser (xs : Array UInt32) : Array UInt32 := xs.filter fun x => x % 3 = 0

theorem ofUser_eq : ofUser = multiplesOf3 := rfl

theorem from_call (prog : CpuProgram) {cpu : Cpu} {xs : Array UInt32} {rs : List Region} {args : List Nat}
    (h : ObjectCall cpu xs (atCall rs args)) :
    ∃ ret, Reaches cpu prog (ObjectAnswer xs (ofUser xs) (atCall rs args) ret) (atCall rs args) :=
  have ⟨_, r⟩ := program_correct ofUser_eq entry_accepted program_accepted rfl (loaded_of size_program rs) prog (site := site)
    (.head _) rfl (agree_imageOf _) h
  ⟨_, r⟩

/-! ## The array 3, 5, 6, 7, 9 -/

def five : Array UInt32 := #[3, 5, 6, 7, 9]

theorem kept_five : ofUser five = #[3, 6, 9] := by decide +kernel

/-- An object at 0x10000, read-only: 24 bytes that the code does not read, and the slots. A second one at 0x20000, 64 bytes with
other contents. -/
def data : List Region :=
  [⟨0x10000, .ro, List.replicate 24 0xaa ++ (slotBytes five).data.toList.map (·.toBitVec)⟩, ⟨0x20000, .rw, List.replicate 64 0xcc⟩]

def fiveCall (word : Nat) : St := atCall data [0x10000, 40, 0x20000, 40, word]

theorem five_before {cpu : Cpu} {word : Nat} (h : FeatureWordTrue cpu (BitVec.ofNat 64 word)) :
    ObjectCall cpu five (fiveCall word) where
  running := rfl
  size := by show (40#64).toNat = 8 * five.size; decide
  feature := h
  slots _ := by
    show ∀ i (h : i < five.size),
      rdN (memory (segment :: data)).read8 (0x10000#64 + BitVec.ofNat 64 (24 + 8 * i)) 8 = 2 * five[i].toNat + 1
    decide +kernel
  readable _ i hi := by
    have hp : ∀ i, i < 40 → ((memory (segment :: data)).perm (0x10000#64 + BitVec.ofNat 64 (24 + i))).r = true := by decide +kernel
    refine ⟨hp i hi, fun ⟨j, hj, e⟩ => ?_⟩
    have := congrArg BitVec.toNat (show 0x10000#64 + BitVec.ofNat 64 (24 + i) = 0x20000#64 + BitVec.ofNat 64 (8 + j) from e)
    have : i < 40 := hi
    have : j < 56 := hj
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
    omega
  buffer _ := by
    have h : ∀ i, i < 56 → let p := (memory (segment :: data)).perm (0x20000#64 + BitVec.ofNat 64 (8 + i))
        p.r = true ∧ p.w = true ∧ p.x = false := by decide +kernel
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi

/-- The size 3, the capacity 5, and 3, 6 and 9 as Lean holds them: 7, 13 and 19. The status is 1. -/
def Good (u : St) : Prop :=
  u.regs.regs 1#5 = 1 ∧ u.regs.regs 0#5 = 0x20008#64 ∧ rdN u.mem.read8 0x20008#64 8 = 3 ∧ rdN u.mem.read8 0x20010#64 8 = 5 ∧
    rdN u.mem.read8 0x20018#64 8 = 7 ∧ rdN u.mem.read8 0x20020#64 8 = 13 ∧ rdN u.mem.read8 0x20028#64 8 = 19

theorem five_good (prog : CpuProgram) {cpu : Cpu} {word : Nat} (h : FeatureWordTrue cpu (BitVec.ofNat 64 word)) :
    Reaches cpu prog Good (fiveCall word) := by
  obtain ⟨_, r⟩ := from_call prog (five_before h)
  refine r.mono fun u a => ?_
  rw [kept_five] at a
  have b := a.result (by decide)
  exact ⟨a.status, a.pointer, b.size, b.capacity, b.slots 0 (by decide), b.slots 1 (by decide), b.slots 2 (by decide)⟩

/-- On a CPU with SVE and its bit in the feature word: the SVE version. -/
theorem five_sve (prog : CpuProgram) : Reaches ⟨true⟩ prog Good (fiveCall 0x400000) := five_good prog fun _ => rfl

/-- On a CPU without SVE: the base version. -/
theorem five_base (prog : CpuProgram) : Reaches ⟨false⟩ prog Good (fiveCall 0) := five_good prog fun h => absurd rfl h

/-! ## An array that is too large -/

/-- 2^57 zeros, with pointers to nothing: the answer is status 0, and memory is as before. -/
theorem large_refused (prog : CpuProgram) (cpu : Cpu) : Reaches cpu prog
    (fun u => u.regs.regs 1#5 = 0 ∧ u.regs.regs 0#5 = 0 ∧ ∀ a, u.mem.cells a = (memory [segment]).cells a)
    (atCall [] [0, 8 * 2 ^ 57, 0, 0, 0]) := by
  have large : ∀ n, 2 ^ 57 ≤ n → 8 * n < 2 ^ 64 → Reaches cpu prog
      (fun u => u.regs.regs 1#5 = 0 ∧ u.regs.regs 0#5 = 0 ∧ ∀ a, u.mem.cells a = (memory [segment]).cells a)
      (atCall [] [0, 8 * n, 0, 0, 0]) := by
    intro n h h8
    have zeros : (Array.replicate n (0 : UInt32)).size = n := Array.size_replicate
    have big : ¬ (Array.replicate n (0 : UInt32)).size < 2 ^ 57 := by rw [zeros]; omega
    have size : (BitVec.ofNat 64 (8 * n)).toNat = 8 * (Array.replicate n (0 : UInt32)).size := by
      rw [zeros, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8]
    obtain ⟨_, r⟩ := from_call (cpu := cpu) (xs := .replicate n 0) (rs := []) (args := [0, 8 * n, 0, 0, 0]) prog
      ⟨rfl, size, fun h => absurd (show 0#64 &&& sveBit = 0 from rfl) h, fun h => absurd h big, fun h => absurd h big,
        fun h => absurd h big⟩
    exact r.mono fun u a => ⟨a.status.trans (ite_eq_right big), a.pointer.trans (ite_eq_right big),
      fun x => (a.memory x).2 fun h => big h.1⟩
  exact large _ (Nat.le_refl _) (by decide)

end Entry.Objects
