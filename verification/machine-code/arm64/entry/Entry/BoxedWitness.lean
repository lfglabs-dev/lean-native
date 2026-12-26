import Entry.BoxedExample

/-!
# The hypotheses of `boxed_correct` can be met

The program of `BoxedExample.lean`, loaded at its address, with the CPU at the call instruction and the array 3, 5, 6, 7, 9:
on a CPU with SVE, on one without it, and for a size that the guard refuses.
-/

namespace Entry.Boxed3

open Arm64 AsmCore Feas ArmLower
open LeanNative.Loop hiding St
open LeanNative.Loop.Mach (rdN)

def segment : Region := segmentOf program loadSize

def atCall (rs : List Region) (args : List Nat) : St := startAt site (segment :: rs) args

theorem size_program : loadSize ≤ program.data.toList.length ∧ loadSize < 2 ^ 32 := by decide +kernel

theorem from_call (prog : CpuProgram) {cpu : Cpu} {xs : Array UInt32} {rs : List Region} {args : List Nat}
    (h : BoxedCall cpu xs (atCall rs args)) :
    Reaches cpu prog (BoxedAnswer xs (multiplesOf3 xs) (atCall rs args)) (atCall rs args) ∧
      Reaches cpu prog (fun u => u.status = .Running) (atCall rs args) := by
  obtain ⟨_, r⟩ := boxed_correct by3_good entry_fits program_accepted rfl (loaded_of size_program rs) prog (site := site)
    (.head _) rfl (agree_imageOf _) h
  exact ⟨r.mono fun _ hu => by3_filter xs ▸ hu.1, r.mono fun _ hu => hu.2.running⟩

/-! ## The array 3, 5, 6, 7, 9 -/

def five : Array UInt32 := #[3, 5, 6, 7, 9]

theorem kept_five : multiplesOf3 five = #[3, 6, 9] := by decide +kernel

/-- The elements at 0x10000, read-only, and a buffer of 56 bytes at 0x20000 with other contents. -/
def data : List Region := [⟨0x10000, .ro, (flat five).data.toList.map (·.toBitVec)⟩, ⟨0x20000, .rw, List.replicate 56 0xcc⟩]

def fiveCall (word : Nat) : St := atCall data [0x10000, 20, 0x20000, 56, word]

theorem five_before {cpu : Cpu} {word : Nat} (h : FeatureWordTrue cpu (BitVec.ofNat 64 word)) :
    BoxedCall cpu five (fiveCall word) where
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
    have : j < 56 := hj
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
    omega
  buffer _ := by
    have h : ∀ i, i < 56 → let p := (memory (segment :: data)).perm (0x20000#64 + BitVec.ofNat 64 i)
        p.r = true ∧ p.w = true ∧ p.x = false := by decide +kernel
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi

/-- The size 3, the capacity 5, and 3, 6 and 9 as Lean holds them: 7, 13 and 19. The status is 1. -/
def Good (u : St) : Prop :=
  u.regs.regs 1#5 = 1 ∧ u.regs.regs 0#5 = 0x20000#64 ∧ rdN u.mem.read8 0x20000#64 8 = 3 ∧ rdN u.mem.read8 0x20008#64 8 = 5 ∧
    rdN u.mem.read8 0x20010#64 8 = 7 ∧ rdN u.mem.read8 0x20018#64 8 = 13 ∧ rdN u.mem.read8 0x20020#64 8 = 19

theorem five_good (prog : CpuProgram) {cpu : Cpu} {word : Nat} (h : FeatureWordTrue cpu (BitVec.ofNat 64 word)) :
    Reaches cpu prog Good (fiveCall word) := by
  refine (from_call prog (five_before h)).1.mono fun u a => ?_
  rw [BoxedAnswer, ite_eq_left (by decide), kept_five] at a
  obtain ⟨a1, a0, n, c, e, -⟩ := a
  exact ⟨a1, a0, n, c, e 0 (by decide), e 1 (by decide), e 2 (by decide)⟩

/-- On a CPU with SVE and its bit in the feature word: the SVE version. -/
theorem five_sve (prog : CpuProgram) : Reaches ⟨true⟩ prog Good (fiveCall 0x400000) := five_good prog fun _ => rfl

/-- On a CPU without SVE: the base version. -/
theorem five_base (prog : CpuProgram) : Reaches ⟨false⟩ prog Good (fiveCall 0) := five_good prog fun h => absurd rfl h

/-! ## An array that is too large -/

/-- No pointers are given, and the size in bytes is that of `n` elements. -/
def largeCall (n : Nat) : St := atCall [] [0, 4 * n, 0, 0, 0]

theorem refused {n : Nat} (h : 2 ^ 58 ≤ n) (h4 : 4 * n < 2 ^ 64) (prog : CpuProgram) (cpu : Cpu) : Reaches cpu prog
    (fun u => u.regs.regs 1#5 = 0 ∧ u.regs.regs 0#5 = 0 ∧ ∀ a, u.mem.cells a = (memory [segment]).cells a)
    (largeCall n) := by
  have zeros : (Array.replicate n (0 : UInt32)).size = n := Array.size_replicate
  have big : ¬ (Array.replicate n (0 : UInt32)).size < 2 ^ 58 := by rw [zeros]; omega
  have size : (BitVec.ofNat 64 (4 * n)).toNat = 4 * (Array.replicate n (0 : UInt32)).size := by
    rw [zeros, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4]
  have r := (from_call (cpu := cpu) (xs := .replicate n 0) (rs := []) (args := [0, 4 * n, 0, 0, 0]) prog
    ⟨rfl, size, fun h => absurd (show 0#64 &&& sveBit = 0 from rfl) h, fun h => absurd h big, fun h => absurd h big,
      fun h => absurd h big⟩).1
  refine r.mono fun u a => ?_
  rw [BoxedAnswer, ite_eq_right big] at a
  exact a

/-- 2^58 zeros, with pointers to nothing: the answer is status 0, and memory is as before. -/
theorem large_refused (prog : CpuProgram) (cpu : Cpu) : Reaches cpu prog
    (fun u => u.regs.regs 1#5 = 0 ∧ u.regs.regs 0#5 = 0 ∧ ∀ a, u.mem.cells a = (memory [segment]).cells a)
    (largeCall (2 ^ 58)) := refused (Nat.le_refl _) (by decide) prog cpu

end Entry.Boxed3
