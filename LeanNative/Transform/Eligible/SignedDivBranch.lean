import LeanNative.Transform.SignedDivBranch
import LeanNative.Transform.Eligible.Scan

/-! # `signed-div-branch` changes nothing in a body without a signed division. -/

namespace LeanNative.Transform.Eligible.SignedDivBranch
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.SignedDivBranch

def shape : Code → Bool
  | .letOp _ _ (.srem _) [_, _] _ | .letOp _ _ (.sdiv _) [_, _] _ => true
  | _ => false

def eligible (d : Decl) : Bool := hit shape d.body

theorem letOp_same (j : JoinPointId) (y : VarId) (nz : List VarId) (d : VarId) (t : LNIRType) (op : PrimOp)
    (args : List VarId) (k : Code) (h : shape (.letOp d t op args k) = false) :
    letOp j y nz d t op args k = .letOp d t op args k := by
  unfold letOp
  split
  · simp [shape] at h
  · simp [shape] at h
  · rfl

variable (j : JoinPointId) (y : VarId)

mutual
theorem go_same (nz : List VarId) : ∀ c, hit shape c = false → go j y nz c = c
  | .letOp d t op args k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [go, go_same _ k h.2, letOp_same j y nz d t op args k h.1]
  | .letLit _ _ _ k, h | .alloc _ _ _ _ k, h | .reuse _ _ _ _ _ k, h | .rcInc _ _ k, h | .rcDec _ _ k, h
  | .call _ _ _ _ k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [go, go_same _ k h.2]
  | .cases _ as df, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [go, goAlts_same nz as h.2.1, goOpt_same nz df h.2.2]
  | .jp _ _ b k, h | .guard _ b k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [go, go_same nz b h.2.1, go_same nz k h.2.2]
  | .jmp .., _ | .ret _, _ | .unreachable, _ => by simp only [go]
theorem goAlts_same (nz : List VarId) : ∀ as, hitAlts shape as = false → goAlts j y nz as = as
  | [], _ => by simp only [goAlts]
  | .litAlt _ b :: as, h | .ctorAlt _ _ _ b :: as, h => by
    simp only [hitAlts, hitAlt, Bool.or_eq_false_iff] at h
    simp only [goAlts, go_same nz b h.1, goAlts_same nz as h.2]
theorem goOpt_same (nz : List VarId) : ∀ o, hitOpt shape o = false → goOpt j y nz o = o
  | none, _ => by simp only [goOpt]
  | some b, h => by simp only [goOpt, go_same nz b (by simpa only [hitOpt] using h)]
end

/-- Skipping loses no rewrite. -/
theorem complete (d : Decl) (h : eligible d = false) : runDecl d = d := by
  simp only [runDecl, go_same _ _ _ d.body h]

end LeanNative.Transform.Eligible.SignedDivBranch
