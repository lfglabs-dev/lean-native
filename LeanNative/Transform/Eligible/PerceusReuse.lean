import LeanNative.Transform.PerceusReuse
import LeanNative.Transform.Eligible.Scan

/-! # `perceus-reuse` changes only the counting operations of these shapes. -/

namespace LeanNative.Transform.Eligible.PerceusReuse
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.PerceusReuse

def shape : Code → Bool
  | .rcInc x n k => n == 0 || (match k with | .rcInc y _ _ => x == y | _ => false) ||
      (cancelReadOnlyBorrow? x n k).isSome
  | .rcDec x n k => n == 0 || (match k with | .alloc _ _ os _ _ => n == 1 && !os.contains x | _ => false)
  | _ => false

def eligible (d : Decl) : Bool := hit shape d.body

mutual
theorem perceusAlt_same (ov : List VarId) : ∀ a, hitAlt shape a = false → perceusAlt ov a = a
  | .ctorAlt _ _ _ b, h | .litAlt _ b, h => by
    simp only [hitAlt] at h
    simp only [perceusAlt, perceusCode_same _ b h]
theorem perceusAltList_same (ov : List VarId) : ∀ as, hitAlts shape as = false → perceusAltList ov as = as
  | [], _ => by simp only [perceusAltList]
  | a :: as, h => by
    simp only [hitAlts, Bool.or_eq_false_iff] at h
    simp only [perceusAltList, perceusAlt_same ov a h.1, perceusAltList_same ov as h.2]
theorem perceusOpt_same (ov : List VarId) : ∀ o, hitOpt shape o = false → perceusOpt ov o = o
  | none, _ => by simp only [perceusOpt]
  | some b, h => by simp only [perceusOpt, perceusCode_same ov b (by simpa only [hitOpt] using h)]
theorem perceusCode_same (ov : List VarId) : ∀ c, hit shape c = false → perceusCode ov c = c
  | .letLit _ _ _ k, h | .letOp _ _ _ _ k, h | .alloc _ _ _ _ k, h | .reuse _ _ _ _ _ k, h
  | .call _ _ _ _ k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [perceusCode, perceusCode_same _ k h.2]
  | .rcInc x n k, h => by
    simp only [hit, Bool.or_eq_false_iff, shape, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, hk⟩ := h
    simp only [perceusCode, perceusCode_same _ k hk, h0, h2]
    split
    · contradiction
    · split
      · simp only at h1
        simp only [h1]
        rfl
      · rfl
  | .rcDec x n k, h => by
    simp only [hit, Bool.or_eq_false_iff, shape] at h
    obtain ⟨⟨h0, h1⟩, hk⟩ := h
    simp only [perceusCode, perceusCode_same _ k hk, h0]
    split
    · contradiction
    · split
      · simp only [Bool.and_eq_false_iff] at h1
        rcases h1 with h1 | h1 <;> simp [h1] <;> intros <;> simp_all
      · rfl
  | .cases _ as df, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [perceusCode, perceusAltList_same _ as h.2.1, perceusOpt_same _ df h.2.2]
  | .jp _ _ b k, h | .guard _ b k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [perceusCode, perceusCode_same _ b h.2.1, perceusCode_same _ k h.2.2]
  | .jmp .., _ | .ret _, _ | .unreachable, _ => by simp only [perceusCode]
end

/-- Skipping loses no rewrite. -/
theorem complete (d : Decl) (h : eligible d = false) : runDecl d = d := by
  simp only [runDecl, perceusCode_same _ d.body h]

end LeanNative.Transform.Eligible.PerceusReuse
