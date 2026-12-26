import ArmLower.Own
import LeanNative.Roadmap.Loop.WrapCompactPacked

/-!
# The machine code of a filter whose result stays packed

As `filter_bytes`, for the programs of `CompactPacked.lean`: the buffer gets size, capacity and bytes of
`pack (result p a)`, the packed form of the filtered array.
-/

namespace ArmLower

open Arm64 AsmCore Feas LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St
open LeanNative.Loop.Compact (Pred FiltersP result imageP)

/-- **What the bytes of a packed filter do**, for each input below `2 ^ 60` bytes, on each content of the buffer. -/
theorem packed_bytes {p : Pred} {k : K} (hk : FiltersP p k) {bytes : List (BitVec 8)} (h : compileOn k = some bytes)
    (prog : CpuProgram) {a : ByteArray} (ha : a.size < 2 ^ 60) {s : St} (hs : Before k [.bytes a] bytes s) :
    StepReaches prog (fun u => AfterOn k [.bytes a] s u ∧ ∀ i, i < 16 + 4 * (result p a).size →
      u.mem.read8 (outPtr k s + BitVec.ofNat 64 i) = (getB (imageP (result p a) (a.size / 4)) i).toBitVec) s := by
  have hz : (k.outSize [.bytes a]).toNat = 16 + 4 * (a.size / 4) := by
    have e : k.outSize [.bytes a] = 16#64 + BitVec.ofNat 64 a.size / 4#64 * 4#64 := by
      unfold K.outSize
      rw [hk.size, hk.params]
      rfl
    rw [e, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv]
    have n : (BitVec.ofNat 64 a.size).toNat = a.size :=
      (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (show a.size < 2 ^ 64 by omega))
    rw [n, show (16#64).toNat = 16 from rfl, show (4#64).toNat = 4 from rfl]
    omega
  have hb := (size_bytesAt s.mem.read8 (outPtr k s) (k.outSize [.bytes a]).toNat).trans hz
  obtain ⟨r1, _, r3⟩ := hk.run a (present k [.bytes a] s) ha hb
  refine (compileOn_correct h prog r1 hs).mono fun u hu => ⟨hu, fun i hi => ?_⟩
  have hle : (result p a).size ≤ a.size / 4 := by
    rw [LeanNative.Loop.Compact.result_size]; exact LeanNative.Loop.Compact.kept_le p a _
  rw [← r3 i hi]
  refine hu.result.2 i ?_
  rw [K.denoteOn_size]
  exact Nat.lt_of_lt_of_eq (by omega) hb.symm

end ArmLower

#print axioms ArmLower.packed_bytes
