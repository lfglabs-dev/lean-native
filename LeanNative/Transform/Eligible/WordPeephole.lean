import LeanNative.Transform.WordPeephole
import LeanNative.Transform.Eligible.Scan

/-! # `word-peephole` changes nothing in a body without an operation that has a rule. -/

namespace LeanNative.Transform.Eligible.WordPeephole
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.WordPeephole

def shape : Code → Bool
  | .letOp _ _ op _ _ =>
    match op with
    | .add _ | .sub _ | .mul _ | .udiv _ | .urem _ | .band _ | .bor _ | .bxor _ | .shl _ | .lshr _
    | .not _ | .neg _ | .select _ | .eq _ | .ne _ => true
    | _ => false
  | _ => false

def eligible (d : Decl) : Bool := hit shape d.body

theorem rewriteOp_same (w : WordEnv) (d : VarId) (t : LNIRType) (op : PrimOp) (args : List VarId) (k : Code)
    (h : shape (.letOp d t op args k) = false) : rewriteOp w op args = .op op args := by
  cases op <;> simp only [shape, reduceCtorEq] at h <;> simp only [rewriteOp]

mutual
theorem peepholeAlt_same (w : WordEnv) (n : Nat) : ∀ a, hitAlt shape a = false → peepholeAlt w n a = (a, n)
  | .ctorAlt _ _ _ b, h | .litAlt _ b, h => by
    simp only [hitAlt] at h
    simp only [peepholeAlt, peepholeCode_same _ n b h]
theorem peepholeAltList_same (w : WordEnv) (n : Nat) :
    ∀ as, hitAlts shape as = false → peepholeAltList w n as = (as, n)
  | [], _ => by simp only [peepholeAltList]
  | a :: as, h => by
    simp only [hitAlts, Bool.or_eq_false_iff] at h
    simp only [peepholeAltList, peepholeAlt_same w n a h.1, peepholeAltList_same w n as h.2]
theorem peepholeOpt_same (w : WordEnv) (n : Nat) : ∀ o, hitOpt shape o = false → peepholeOpt w n o = (o, n)
  | none, _ => by simp only [peepholeOpt]
  | some b, h => by simp only [peepholeOpt, peepholeCode_same w n b (by simpa only [hitOpt] using h)]
theorem peepholeCode_same (w : WordEnv) (n : Nat) : ∀ c, hit shape c = false → peepholeCode w n c = (c, n)
  | .letOp d t op args k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [peepholeCode, rewriteOp_same w d t op args k h.1, peepholeCode_same _ n k h.2]
  | .letLit _ _ _ k, h | .alloc _ _ _ _ k, h | .reuse _ _ _ _ _ k, h | .rcInc _ _ k, h | .rcDec _ _ k, h
  | .call _ _ _ _ k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [peepholeCode, peepholeCode_same _ n k h.2]
  | .cases _ as df, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [peepholeCode, peepholeAltList_same w n as h.2.1, peepholeOpt_same w n df h.2.2]
  | .jp _ _ b k, h | .guard _ b k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [peepholeCode, peepholeCode_same _ n b h.2.1, peepholeCode_same _ n k h.2.2]
  | .jmp .., _ | .ret _, _ | .unreachable, _ => by simp only [peepholeCode]
end

/-- Skipping loses no rewrite. -/
theorem complete (d : Decl) (h : eligible d = false) : runDecl d = d := by
  simp only [runDecl, peepholeCode_same _ _ d.body h]

end LeanNative.Transform.Eligible.WordPeephole
