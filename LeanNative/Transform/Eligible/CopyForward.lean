import LeanNative.Transform.CopyForward
import LeanNative.Transform.Eligible.Scan

/-! # `copy-forward` changes nothing in a body without a one-operand `copy`. -/

namespace LeanNative.Transform.Eligible.CopyForward
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.CopyForward

def shape : Code → Bool
  | .letOp _ _ .copy [_] _ => true
  | _ => false

def eligible (d : Decl) : Bool := hit shape d.body

theorem candidate_none (ts : Types) (d : VarId) (t : LNIRType) (op : PrimOp) (args : List VarId) (k : Code)
    (h : shape (.letOp d t op args k) = false) : candidate ts d t k op args = none := by
  rw [candidate_eq]
  split
  · simp [shape] at h
  · rfl

theorem renameVars_id : ∀ c : GuardCond, c.renameVars id = c
  | .conj a b => by simp [GuardCond.renameVars, renameVars_id a, renameVars_id b]
  | .constBool _ | .varTrue _ | .wordEq .. | .wordUlt .. | .nonZero .. | .hasTag .. | .isUniqueObj _
  | .ptrDisjoint .. => by simp [GuardCond.renameVars]

mutual
theorem forward_id (ts : Types) : ∀ c, hit shape c = false → forward ts id c = c
  | .letOp d t op args k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [forward, candidate_none ts d t op args k h.1, List.map_id, forward_id _ k h.2]
  | .letLit _ _ _ k, h | .rcInc _ _ k, h | .rcDec _ _ k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [forward, id_eq, forward_id _ k h.2]
  | .alloc _ _ _ _ k, h | .reuse _ _ _ _ _ k, h | .call _ _ _ _ k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [forward, id_eq, List.map_id, List.map_id', forward_id _ k h.2]
  | .cases _ as df, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [forward, id_eq, forwardAlts_id ts as h.2.1, forwardOpt_id ts df h.2.2]
  | .jp _ _ b k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [forward, forward_id _ b h.2.1, forward_id _ k h.2.2]
  | .guard _ b k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [forward, renameVars_id, forward_id _ b h.2.1, forward_id _ k h.2.2]
  | .jmp .., _ | .ret _, _ | .unreachable, _ => by simp only [forward, id_eq, List.map_id]
theorem forwardAlts_id (ts : Types) : ∀ as, hitAlts shape as = false → forwardAlts ts id as = as
  | [], _ => by simp only [forwardAlts]
  | .litAlt _ b :: as, h | .ctorAlt _ _ _ b :: as, h => by
    simp only [hitAlts, hitAlt, Bool.or_eq_false_iff] at h
    simp only [forwardAlts, forward_id _ b h.1, forwardAlts_id ts as h.2]
theorem forwardOpt_id (ts : Types) : ∀ o, hitOpt shape o = false → forwardOpt ts id o = o
  | none, _ => by simp only [forwardOpt]
  | some b, h => by simp only [forwardOpt, forward_id ts b (by simpa only [hitOpt] using h)]
end

/-- Skipping loses no rewrite. -/
theorem complete (d : Decl) (h : eligible d = false) : runDecl d = d := by
  simp only [runDecl, forward_id _ d.body h]

end LeanNative.Transform.Eligible.CopyForward
