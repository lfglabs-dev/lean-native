import LeanNative.Transform.SelectConvert
import LeanNative.Transform.Eligible.Scan

/-! # `select-convert` changes nothing in a body without `cases` or `guard`. -/

namespace LeanNative.Transform.Eligible.SelectConvert
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.SelectConvert

def shape : Code → Bool
  | .cases .. | .guard .. => true
  | _ => false

def eligible (d : Decl) : Bool := hit shape d.body

mutual
theorem convertAlt_same (t : TyEnv) (n : VarId) : ∀ a, hitAlt shape a = false → convertAlt t n a = (a, n)
  | .ctorAlt _ _ _ b, h | .litAlt _ b, h => by
    simp only [hitAlt] at h
    simp only [convertAlt, convertCode_same _ n b h]
theorem convertAltList_same (t : TyEnv) (n : VarId) :
    ∀ as, hitAlts shape as = false → convertAltList t n as = (as, n)
  | [], _ => by simp only [convertAltList]
  | a :: as, h => by
    simp only [hitAlts, Bool.or_eq_false_iff] at h
    simp only [convertAltList, convertAlt_same t n a h.1, convertAltList_same t n as h.2]
theorem convertOpt_same (t : TyEnv) (n : VarId) : ∀ o, hitOpt shape o = false → convertOpt t n o = (o, n)
  | none, _ => by simp only [convertOpt]
  | some b, h => by simp only [convertOpt, convertCode_same t n b (by simpa only [hitOpt] using h)]
theorem convertCode_same (t : TyEnv) (n : VarId) : ∀ c, hit shape c = false → convertCode t n c = (c, n)
  | .letLit _ _ lit k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    cases lit <;> simp only [convertCode, convertCode_same _ n k h.2]
  | .letOp _ _ _ _ k, h | .alloc _ _ _ _ k, h | .reuse _ _ _ _ _ k, h | .rcInc _ _ k, h
  | .rcDec _ _ k, h | .call _ _ _ _ k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [convertCode, convertCode_same _ n k h.2]
  | .cases _ _ _, h => by simp only [hit, shape, Bool.true_or, reduceCtorEq] at h
  | .jp _ _ b k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [convertCode, convertCode_same _ n b h.2.1, convertCode_same _ n k h.2.2]
  | .guard _ _ _, h => by simp only [hit, shape, Bool.true_or, reduceCtorEq] at h
  | .jmp .., _ | .ret _, _ | .unreachable, _ => by simp only [convertCode]
end

/-- Skipping loses no rewrite. -/
theorem complete (d : Decl) (h : eligible d = false) : runDecl d = d := by
  simp only [runDecl, convertCode_same _ _ d.body h]

end LeanNative.Transform.Eligible.SelectConvert
