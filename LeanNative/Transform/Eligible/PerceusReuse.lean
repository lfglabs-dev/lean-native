import LeanNative.Transform.PerceusReuse
import LeanNative.Transform.Eligible.Scan

/-! # `perceus-reuse` changes only the counting operations of these shapes. -/

namespace LeanNative.Transform.Eligible.PerceusReuse
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.PerceusReuse
open LeanNative.Transform.SinkBoxDrop (Boxes lookupHint? sinkDrop? sinkAnyDrop? sinkAny_none_implies_sinkDrop_none
  canReuseBox_implies_any sinkCode sinkAlts sinkOpt)

/-- A release with a valid constructor allocation in reach covers both the move of the release and the reuse after it. -/
def shape : Code → Bool
  | .rcInc x n k => n == 0 || (match k with | .rcInc y _ _ => x == y | _ => false) ||
      (cancelReadOnlyBorrow? x n k).isSome
  | .rcDec x n k => n == 0 || n == 1 && (sinkAnyDrop? x k).isSome
  | _ => false

def eligible (d : Decl) : Bool := hit shape d.body

mutual
theorem sinkCode_same (bs : Boxes) : ∀ c, hit shape c = false → sinkCode bs c = c
  | .letLit _ _ _ k, h | .letOp _ _ _ _ k, h | .alloc _ _ _ _ k, h | .reuse _ _ _ _ _ k, h
  | .rcInc _ _ k, h | .call _ _ _ _ k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [sinkCode, sinkCode_same _ k h.2]
  | .rcDec x n k, h => by
    simp only [hit, Bool.or_eq_false_iff, shape, Bool.and_eq_false_iff, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at h
    obtain ⟨⟨_, h1⟩, hk⟩ := h
    simp only [sinkCode, sinkCode_same _ k hk]
    split
    next c =>
      rcases h1 with h1 | h1
      · rw [c] at h1; contradiction
      · cases lookupHint? bs x with
        | none => rfl
        | some ch =>
          dsimp only
          rw [sinkAny_none_implies_sinkDrop_none ch x k h1]
          rfl
    · rfl
  | .cases _ as df, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [sinkCode, sinkAlts_same _ as h.2.1, sinkOpt_same _ df h.2.2]
  | .jp _ _ b k, h | .guard _ b k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [sinkCode, sinkCode_same _ b h.2.1, sinkCode_same _ k h.2.2]
  | .jmp .., _ | .ret _, _ | .unreachable, _ => by simp only [sinkCode]
theorem sinkAlts_same (bs : Boxes) : ∀ as, hitAlts shape as = false → sinkAlts bs as = as
  | [], _ => by simp only [sinkAlts]
  | .litAlt _ b :: as, h | .ctorAlt _ _ _ b :: as, h => by
    simp only [hitAlts, hitAlt, Bool.or_eq_false_iff] at h
    simp only [sinkAlts, sinkCode_same _ b h.1, sinkAlts_same bs as h.2]
theorem sinkOpt_same (bs : Boxes) : ∀ o, hitOpt shape o = false → sinkOpt bs o = o
  | none, _ => by simp only [sinkOpt]
  | some b, h => by simp only [sinkOpt, sinkCode_same bs b (by simpa only [hitOpt] using h)]
end

mutual
theorem perceusAlt_same (ov : Boxes) : ∀ a, hitAlt shape a = false → perceusAlt ov a = a
  | .ctorAlt _ _ _ b, h | .litAlt _ b, h => by
    simp only [hitAlt] at h
    simp only [perceusAlt, perceusCode_same _ b h]
theorem perceusAltList_same (ov : Boxes) : ∀ as, hitAlts shape as = false → perceusAltList ov as = as
  | [], _ => by simp only [perceusAltList]
  | a :: as, h => by
    simp only [hitAlts, Bool.or_eq_false_iff] at h
    simp only [perceusAltList, perceusAlt_same ov a h.1, perceusAltList_same ov as h.2]
theorem perceusOpt_same (ov : Boxes) : ∀ o, hitOpt shape o = false → perceusOpt ov o = o
  | none, _ => by simp only [perceusOpt]
  | some b, h => by simp only [perceusOpt, perceusCode_same ov b (by simpa only [hitOpt] using h)]
theorem perceusCode_same (ov : Boxes) : ∀ c, hit shape c = false → perceusCode ov c = c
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
    simp only [hit, Bool.or_eq_false_iff, shape, Bool.and_eq_false_iff, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at h
    obtain ⟨⟨h0, h1⟩, hk⟩ := h
    simp only [perceusCode, perceusCode_same _ k hk, h0]
    split
    · contradiction
    · split
      · split
        next c =>
          simp only [Bool.and_eq_true] at c
          rcases h1 with h1 | h1
          · rw [c.1.1] at h1; contradiction
          · simp [SinkBoxDrop.sinkAnyDrop?_eqs.2.2.1, canReuseBox_implies_any c.2] at h1
        · rfl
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
theorem complete (d : Decl) (h : eligible d = false) : runDecl (SinkBoxDrop.runDecl d) = d := by
  simp only [SinkBoxDrop.runDecl, sinkCode_same _ d.body h, runDecl, perceusCode_same _ d.body h]

theorem runModule_eq (m : Module) :
    runModule m = { m with decls := m.decls.map fun d => runDecl (SinkBoxDrop.runDecl d) } := by
  simp only [runModule, fuseModule, SinkBoxDrop.runModule, List.map_map, Function.comp_def]

end LeanNative.Transform.Eligible.PerceusReuse
