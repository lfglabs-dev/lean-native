import LeanNative.Transform.BitpackArray
import LeanNative.Transform.Eligible.Scan

/-!
# Eligibility Test for `bitpack-array` (`LeanNative.Transform.Eligible.BitpackArray`)

A declaration can only be changed by `BitpackArray` if `shimsClear m.decls` holds and its body
contains at least one `lean_native_rt_mk_array` call.
-/

namespace LeanNative.Transform.Eligible.BitpackArray

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform.BitpackArray

def isMkArray : Code → Bool
  | .call _ _ fn _ _ => fn == "lean_native_rt_mk_array"
  | _ => false

def eligible (m : Module) (d : Decl) : Bool :=
  shimsClear m.decls && hit isMkArray d.body

mutual
theorem rewriteAlt_noMk (u : PackOuterEnv) (fresh : VarId) :
    ∀ a : Alt Code, hitAlt isMkArray a = false → rewriteAlt u fresh a = (a, fresh)
  | .ctorAlt tag ob sb body, h => by
    simp only [hitAlt] at h
    dsimp only [rewriteAlt]
    rw [rewrite_noMk _ fresh body h]
  | .litAlt lit body, h => by
    simp only [hitAlt] at h
    dsimp only [rewriteAlt]
    rw [rewrite_noMk u fresh body h]

theorem rewriteAlts_noMk (u : PackOuterEnv) (fresh : VarId) :
    ∀ alts : List (Alt Code), hitAlts isMkArray alts = false → rewriteAlts u fresh alts = (alts, fresh)
  | [], _ => rfl
  | a :: rest, h => by
    simp only [hitAlts, Bool.or_eq_false_iff] at h
    dsimp only [rewriteAlts]
    rw [rewriteAlt_noMk u fresh a h.1, rewriteAlts_noMk u fresh rest h.2]

theorem rewriteOpt_noMk (u : PackOuterEnv) (fresh : VarId) :
    ∀ opt : Option Code, hitOpt isMkArray opt = false → rewriteOpt u fresh opt = (opt, fresh)
  | none, _ => rfl
  | some c, h => by
    simp only [hitOpt] at h
    dsimp only [rewriteOpt]
    rw [rewrite_noMk u fresh c h]

theorem rewrite_noMk (u : PackOuterEnv) (fresh : VarId) :
    ∀ c : Code, hit isMkArray c = false → rewrite u fresh c = (c, fresh)
  | .letLit d ty lit k, h => by
    simp only [hit, isMkArray, Bool.false_or] at h
    dsimp only [rewrite]
    rw [rewrite_noMk _ fresh k h]
  | .letOp d ty op args k, h => by
    simp only [hit, isMkArray, Bool.false_or] at h
    dsimp only [rewrite]
    rw [rewrite_noMk _ fresh k h]
  | .alloc d tag objs scs k, h => by
    simp only [hit, isMkArray, Bool.false_or] at h
    dsimp only [rewrite]
    rw [rewrite_noMk _ fresh k h]
  | .reuse d slot tag objs scs k, h => by
    simp only [hit, isMkArray, Bool.false_or] at h
    dsimp only [rewrite]
    rw [rewrite_noMk _ fresh k h]
  | .rcInc src cnt k, h => by
    simp only [hit, isMkArray, Bool.false_or] at h
    dsimp only [rewrite]
    rw [rewrite_noMk u fresh k h]
  | .rcDec src cnt k, h => by
    simp only [hit, isMkArray, Bool.false_or] at h
    dsimp only [rewrite]
    rw [rewrite_noMk u fresh k h]
  | .call dst ty fn args k, h => by
    simp only [hit, isMkArray, Bool.or_eq_false_iff] at h
    dsimp only [rewrite]
    rw [h.1, rewrite_noMk _ fresh k h.2]
    rfl
  | .cases scrut alts def?, h => by
    simp only [hit, isMkArray, Bool.false_or, Bool.or_eq_false_iff] at h
    dsimp only [rewrite]
    rw [rewriteAlts_noMk u fresh alts h.1, rewriteOpt_noMk u fresh def? h.2]
  | .jp j params body k, h => by
    simp only [hit, isMkArray, Bool.false_or, Bool.or_eq_false_iff] at h
    dsimp only [rewrite]
    rw [rewrite_noMk _ fresh body h.1, rewrite_noMk u fresh k h.2]
  | .jmp _ _, _ => rfl
  | .guard cond fast slow, h => by
    simp only [hit, isMkArray, Bool.false_or, Bool.or_eq_false_iff] at h
    dsimp only [rewrite]
    rw [rewrite_noMk u fresh fast h.1, rewrite_noMk u fresh slow h.2]
  | .ret _, _ => rfl
  | .unreachable, _ => rfl
end

theorem complete (m : Module) (d : Decl) (h : eligible m d = false) :
    runDecl (shimsClear m.decls) d = d := by
  unfold eligible at h
  unfold runDecl
  cases hC : shimsClear m.decls
  · rfl
  · rw [hC, Bool.true_and] at h
    cases d
    simp [rewrite_noMk {} _ _ h]

end LeanNative.Transform.Eligible.BitpackArray
