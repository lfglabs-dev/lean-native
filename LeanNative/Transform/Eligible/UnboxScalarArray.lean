import LeanNative.Transform.UnboxScalarArray
import LeanNative.Transform.Eligible.Scan

/-!
# Eligibility Test for `unbox-scalar-array` (`LeanNative.Transform.Eligible.UnboxScalarArray`)

A declaration can only be changed by `UnboxScalarArray` if `shimsClear m.decls` holds and its body
contains at least one call to an array symbol in `UnboxScalarArray.arraySyms`.
-/

namespace LeanNative.Transform.Eligible.UnboxScalarArray

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform.UnboxScalarArray

def isArrayCall : Code → Bool
  | .call _ _ fn _ _ => arraySyms.contains fn
  | _ => false

def eligible (m : Module) (d : Decl) : Bool :=
  shimsClear m.decls && hit isArrayCall d.body

/-- An `ArrEnv` with no tracked arrays and no forwarded immediates. -/
structure Quiet (u : ArrEnv) : Prop where
  noArrays : u.arrays = []
  noFwd    : u.forwardedImms = []

theorem Quiet.erase {u : ArrEnv} (q : Quiet u) (x : VarId) : Quiet (u.erase x) where
  noArrays := by simp [ArrEnv.erase, q.noArrays]
  noFwd := by simp [ArrEnv.erase, q.noFwd]

theorem Quiet.clearArrays {u : ArrEnv} (q : Quiet u) : Quiet u.clearArrays where
  noArrays := rfl
  noFwd := q.noFwd

theorem Quiet.demoteExclusive {u : ArrEnv} (q : Quiet u) : Quiet u.demoteExclusive where
  noArrays := by simp [ArrEnv.demoteExclusive, q.noArrays]
  noFwd := q.noFwd

theorem Quiet.stepLit {u : ArrEnv} (q : Quiet u) (dst : VarId) (ty : LNIRType) (lit : Lit) :
    Quiet (UnboxScalarArray.stepLit u dst ty lit) := by
  unfold UnboxScalarArray.stepLit
  have qe := q.erase dst
  cases ty <;> cases lit <;> exact ⟨qe.noArrays, qe.noFwd⟩

theorem Quiet.stepOp {u : ArrEnv} (q : Quiet u) (dst : VarId) (ty : LNIRType)
    (op : PrimOp) (args : List VarId) :
    Quiet (UnboxScalarArray.stepOp u dst ty op args) := by
  unfold UnboxScalarArray.stepOp
  have qe := q.erase dst
  cases ty with
  | obj =>
    cases op <;> try exact qe
    cases args with
    | nil => exact qe
    | cons src rest =>
      cases rest with
      | nil =>
        simp only []
        split <;> exact ⟨qe.noArrays, qe.noFwd⟩
      | cons _ _ => exact qe
  | _ => exact qe

theorem Quiet.eraseVars {u : ArrEnv} (q : Quiet u) :
    ∀ xs : List VarId, Quiet (xs.foldl ArrEnv.erase u)
  | [] => q
  | x :: xs => (q.erase x).eraseVars xs

theorem Quiet.eraseParams {u : ArrEnv} (q : Quiet u) :
    ∀ ps : List Param, Quiet (ps.foldl (fun acc p => acc.erase p.id) u)
  | [] => q
  | p :: ps => (q.erase p.id).eraseParams ps

mutual
theorem rewriteAlt_quiet {u : ArrEnv} (q : Quiet u) :
    ∀ a : Alt Code, hitAlt isArrayCall a = false → rewriteAlt u a = a
  | .ctorAlt tag ob sb body, h => by
    simp only [hitAlt] at h
    dsimp only [rewriteAlt]
    rw [rewrite_quiet (q.eraseVars (ob ++ sb.map Prod.fst)) body h]
  | .litAlt lit body, h => by
    simp only [hitAlt] at h
    simp [rewriteAlt, rewrite_quiet q body h]

theorem rewriteAlts_quiet {u : ArrEnv} (q : Quiet u) :
    ∀ alts : List (Alt Code), hitAlts isArrayCall alts = false → rewriteAlts u alts = alts
  | [], _ => rfl
  | a :: rest, h => by
    simp only [hitAlts, Bool.or_eq_false_iff] at h
    simp [rewriteAlts, rewriteAlt_quiet q a h.1, rewriteAlts_quiet q rest h.2]

theorem rewriteOpt_quiet {u : ArrEnv} (q : Quiet u) :
    ∀ opt : Option Code, hitOpt isArrayCall opt = false → rewriteOpt u opt = opt
  | none, _ => rfl
  | some c, h => by
    simp only [hitOpt] at h
    simp [rewriteOpt, rewrite_quiet q c h]

theorem rewrite_quiet {u : ArrEnv} (q : Quiet u) :
    ∀ c : Code, hit isArrayCall c = false → rewrite u c = c
  | .letLit dst ty lit k, h => by
    simp only [hit, isArrayCall, Bool.false_or] at h
    simp [rewrite, rewrite_quiet (q.stepLit dst ty lit) k h]
  | .letOp dst ty op args k, h => by
    simp only [hit, isArrayCall, Bool.false_or] at h
    simp [rewrite, rewrite_quiet (q.stepOp dst ty op args) k h]
  | .alloc dst tag objs scs k, h => by
    simp only [hit, isArrayCall, Bool.false_or] at h
    simp [rewrite, rewrite_quiet (q.erase dst) k h]
  | .reuse dst slot tag objs scs k, h => by
    simp only [hit, isArrayCall, Bool.false_or] at h
    simp [rewrite, rewrite_quiet (q.erase dst).clearArrays k h]
  | .rcInc src n k, h => by
    simp only [hit, isArrayCall, Bool.false_or] at h
    simp [rewrite, q.noFwd, rewrite_quiet q.demoteExclusive k h]
  | .rcDec src n k, h => by
    simp only [hit, isArrayCall, Bool.false_or] at h
    simp [rewrite, q.noFwd, rewrite_quiet q.clearArrays k h]
  | .call dst ty fn args k, h => by
    simp only [hit, isArrayCall, Bool.or_eq_false_iff] at h
    obtain ⟨hNot, hk⟩ := h
    have hNe : ∀ s ∈ arraySyms, (fn == s) = false := fun s hs => by
      cases hEq : fn == s
      · rfl
      · have hMem : arraySyms.contains fn = true :=
          List.contains_iff_mem.mpr ((beq_iff_eq.mp hEq) ▸ hs)
        rw [hMem] at hNot
        cases hNot
    have h1 : (fn == "lean_native_rt_array_fget_borrowed") = false :=
      hNe _ (by simp [arraySyms])
    have h2 : (fn == "lean_native_rt_array_fget") = false :=
      hNe _ (by simp [arraySyms])
    have h3 : (fn == "lean_native_rt_array_size") = false :=
      hNe _ (by simp [arraySyms])
    have h4 : (fn == "lean_native_rt_array_get_size") = false :=
      hNe _ (by simp [arraySyms])
    have h5 : (fn == "lean_native_rt_mk_empty_array_with_capacity") = false :=
      hNe _ (by simp [arraySyms])
    have h6 : (fn == "lean_native_rt_mk_array") = false :=
      hNe _ (by simp [arraySyms])
    have h7 : (fn == "lean_native_rt_array_push") = false :=
      hNe _ (by simp [arraySyms])
    have h8 : (fn == "lean_native_rt_array_fset") = false :=
      hNe _ (by simp [arraySyms])
    simp [rewrite, classifyCall, h1, h2, h3, h4, h5, h6, h7, h8,
      rewrite_quiet (q.erase dst).clearArrays k hk]
  | .cases scrut alts def?, h => by
    simp only [hit, isArrayCall, Bool.false_or, Bool.or_eq_false_iff] at h
    simp [rewrite, rewriteAlts_quiet q alts h.1, rewriteOpt_quiet q def? h.2]
  | .jp j params body k, h => by
    simp only [hit, isArrayCall, Bool.false_or, Bool.or_eq_false_iff] at h
    simp [rewrite, rewrite_quiet (q.eraseParams params).clearArrays body h.1,
      rewrite_quiet q k h.2]
  | .jmp _ _, _ => rfl
  | .guard cond fast slow, h => by
    simp only [hit, isArrayCall, Bool.false_or, Bool.or_eq_false_iff] at h
    simp [rewrite, rewrite_quiet q fast h.1, rewrite_quiet q slow h.2]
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
    have hq : Quiet {} := ⟨rfl, rfl⟩
    cases d
    simp [rewrite_quiet hq _ h]

end LeanNative.Transform.Eligible.UnboxScalarArray
