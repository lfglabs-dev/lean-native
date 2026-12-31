import LeanNative.Transform.KWayLoopReassoc

/-! # `kway-loop-reassoc` changes nothing unless `d.body` contains at least one `.jp` join point. -/

namespace LeanNative.Transform.Eligible.KWayLoopReassoc
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.KWayLoopReassoc

def eligible (d : Decl) : Bool :=
  isArrayFoldCandDecl d || hasJp d.body

mutual

private theorem walkAlt_noJp (nv : VarId) (nj : JoinPointId) :
    ∀ (a : Alt Code), hasJpAlt a = false → walkAlt nv nj a = (a, nv, nj, [])
  | .ctorAlt t ob sb b, h => by
    simp only [hasJpAlt] at h
    unfold walkAlt
    rw [walkCode_noJp false nv nj b h]
  | .litAlt l b, h => by
    simp only [hasJpAlt] at h
    unfold walkAlt
    rw [walkCode_noJp false nv nj b h]

private theorem walkAlts_noJp (nv : VarId) (nj : JoinPointId) :
    ∀ (as : List (Alt Code)), hasJpAlts as = false → walkAlts nv nj as = (as, nv, nj, [])
  | [], _ => rfl
  | a :: rest, h => by
    simp only [hasJpAlts, Bool.or_eq_false_iff] at h
    unfold walkAlts
    rw [walkAlt_noJp nv nj a h.1]; dsimp only
    rw [walkAlts_noJp nv nj rest h.2]; rfl

private theorem walkOpt_noJp (nv : VarId) (nj : JoinPointId) :
    ∀ (o : Option Code), hasJpOpt o = false → walkOpt nv nj o = (o, nv, nj, [])
  | none, _ => rfl
  | some c, h => by
    simp only [hasJpOpt] at h
    unfold walkOpt
    rw [walkCode_noJp false nv nj c h]

private theorem walkCode_noJp (isTop : Bool) (nv : VarId) (nj : JoinPointId) :
    ∀ (c : Code), hasJp c = false → walkCode isTop nv nj c = (c, nv, nj, [])
  | .jp .., h => by simp [hasJp] at h
  | .letLit dst ty lit k, h => by
    simp only [hasJp] at h; unfold walkCode; rw [walkCode_noJp false nv nj k h]
  | .letOp dst ty op args k, h => by
    simp only [hasJp] at h; unfold walkCode; rw [walkCode_noJp false nv nj k h]
  | .alloc dst tag objs scs k, h => by
    simp only [hasJp] at h; unfold walkCode; rw [walkCode_noJp false nv nj k h]
  | .reuse dst slot tag objs scs k, h => by
    simp only [hasJp] at h; unfold walkCode; rw [walkCode_noJp false nv nj k h]
  | .rcInc src n k, h => by
    simp only [hasJp] at h; unfold walkCode; rw [walkCode_noJp false nv nj k h]
  | .rcDec src n k, h => by
    simp only [hasJp] at h; unfold walkCode; rw [walkCode_noJp false nv nj k h]
  | .call dst ty fn args k, h => by
    simp only [hasJp] at h; unfold walkCode; rw [walkCode_noJp false nv nj k h]
  | .cases scrut alts def?, h => by
    simp only [hasJp, Bool.or_eq_false_iff] at h
    unfold walkCode
    rw [walkAlts_noJp nv nj alts h.1]; dsimp only
    rw [walkOpt_noJp nv nj def? h.2]; rfl
  | .guard cond f r, h => by
    simp only [hasJp, Bool.or_eq_false_iff] at h
    unfold walkCode
    rw [walkCode_noJp false nv nj f h.1]; dsimp only
    rw [walkCode_noJp false nv nj r h.2]; rfl
  | .jmp .., _ | .ret _, _ | .unreachable, _ => rfl

end

/-- Skipping loses no rewrite. -/
theorem complete (d : Decl) (h : eligible d = false) : runDecl d = d := by
  rcases d with ⟨nm, ps, rt, body, rec⟩
  simp only [eligible, Bool.or_eq_false_iff] at h
  unfold runDecl specializeDeclFull
  simp only [h.1, Bool.false_eq_true, ↓reduceIte]
  rw [walkCode_noJp true _ _ body h.2]

end LeanNative.Transform.Eligible.KWayLoopReassoc
