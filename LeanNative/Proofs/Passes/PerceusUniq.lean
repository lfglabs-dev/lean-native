import LeanNative.Proofs.Passes.PerceusFrag

/-!
# The unique-slot fragment for Perceus reuse fusion (`LeanNative.Proofs.Passes.PerceusUniq`)

Three proven counterexamples bound what a sound fusion fragment may allow:

* #99 (`perceus_not_passSound_liveExt`): `slot` is read after the fused `rcDec`;
* #100 (`perceus_not_passSound_slotUnread`): a second parameter aliases `slot`;
* `perceus_not_passSound_anyOracle`: a heap cell stores `slot`, for **every** oracle.

`LocalUnique m` is the decidable fragment that excludes all three. A fused site
`rcDec slot 1 (alloc dst tag objs scalars k)` is accepted only if

1. `slot` was bound by an `alloc` earlier in the same straight-line block, and between that
   `alloc` and the `rcDec` it is never copied, stored, passed, inc'd, dec'd or rebound; it may be
   read by primitive operations other than `copy` (`projObj`, `ctorTag`, `isShared`, …), which
   never return the cell itself. The checker threads the set `U` of such variables: `alloc x` adds
   `x`, every instruction removes the variables it may alias or rebind, and block boundaries
   (`call`, `cases`, `jp`, `guard`, `reuse`) reset `U` to `[]`;
2. the `alloc` is literally the next instruction, `slot ∉ objs`, `slot ∉ scalars`, `dst ≠ slot`;
3. `k` never mentions `slot` (`fusedOK`); `k` is then checked with `U = [dst]`.

At such a site the freed cell is referenced by nothing but `slot`. Every module whose sites do not
fuse is in the fragment (`fusionFree_localUnique`), and the fragment contains fused sites
(`uniqModule_localUnique`, `uniqModule_not_fusionFree`).
-/

namespace LeanNative.Proofs.Passes.PerceusUniq

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform.PerceusReuse
open LeanNative.Transform.SinkBoxDrop (forget noteOp noteAlloc isBox)
open LeanNative.Proofs.Passes.PerceusFrag

/-- Remove the variables an instruction mentions from the unique set. -/
def drop (U : List VarId) (p : VarId → Bool) : List VarId := U.filter (fun x => !p x)

/-- The local conditions at a fused site `rcDec slot 1 k`. -/
def fusedOK (U : List VarId) (slot : VarId) : Code → Bool
  | .alloc dst _ objs scs k0 =>
    U.contains slot && !objs.contains slot && !scs.any (·.1 == slot) && dst != slot &&
      !k0.usesVar slot
  | _ => false

mutual

def luAlt (ov : List VarId) : Alt Code → Bool
  | .ctorAlt _ ob sb body =>
    let ov1 := ob.foldl forget ov
    let ov2 := sb.foldl (fun acc p => forget acc p.1) ov1
    luCode ov2 [] body
  | .litAlt _ body => luCode ov [] body

def luAltList (ov : List VarId) : List (Alt Code) → Bool
  | [] => true
  | a :: rest => luAlt ov a && luAltList ov rest

def luOpt (ov : List VarId) : Option Code → Bool
  | none => true
  | some d => luCode ov [] d

/-- The unique-slot check, with the pass's own `boxes` threading `ov` and the set `U` of
    variables that hold a cell referenced by nothing else. -/
def luCode (ov U : List VarId) : Code → Bool
  | .letLit dst _ _ k => luCode (forget ov dst) (drop U (· == dst)) k
  | .letOp dst _ op args k =>
    luCode (noteOp ov dst op args) (drop U (fun x => (op == .copy && args.contains x) || x == dst)) k
  | .alloc dst _ objs scs k =>
    luCode (noteAlloc ov dst objs scs)
      (dst :: drop U (fun x => objs.contains x || scs.any (·.1 == x) || x == dst)) k
  | .reuse dst _ _ objs scs k => luCode (noteAlloc ov dst objs scs) [] k
  | .rcInc src _ k => luCode ov (drop U (· == src)) k
  | .rcDec slot n k =>
    if fuses ov slot n (perceusCode ov k) then fusedOK U slot k && luCode ov [] k
    else luCode ov (drop U (· == slot)) k
  | .call dst _ _ _ k => luCode (forget ov dst) [] k
  | .cases _ alts default? => luAltList ov alts && luOpt ov default?
  | .jp _ params body k =>
    luCode (params.foldl (fun acc p => forget acc p.id) ov) [] body && luCode ov [] k
  | .jmp _ _ => true
  | .guard _ fast ref => luCode ov [] fast && luCode ov [] ref
  | .ret _ => true
  | .unreachable => true

end

/-- **The unique-slot fragment.** -/
def LocalUnique (m : Module) : Prop := ∀ d ∈ m.decls, luCode [] [] d.body = true

instance : DecidablePred LocalUnique := fun m =>
  inferInstanceAs (Decidable (∀ d ∈ m.decls, _ = true))

/-! ## The three counterexamples are outside the fragment

The bodies below are, verbatim, `PerceusReuseReject.reuseCode` (#99),
`PerceusAliasReject.aliasCode` (#100) and
`PerceusHeapAliasReject.heapAliasCode` (no parameters). `PerceusUniqReject` restates these for
the modules once both stacks are on `main`. -/

theorem luCode_rejects_liveRead :
    luCode [] [] (.letOp 9 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.rcDec 0 1 (.alloc 1 0 [] [(9, .i64)] (.call 2 .obj "live" [0] (.ret 2))))) = false := by
  decide

theorem luCode_rejects_paramAlias :
    luCode [] [] (.letOp 9 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.rcDec 0 1 (.alloc 2 0 [] [(9, .i64)] (.call 3 .obj "live" [1] (.ret 3))))) = false := by
  decide

theorem luCode_rejects_heapAlias :
    luCode [] [] (.letLit 9 (.scalar .i64) (.word .i64 7) (.alloc 0 0 [] [(9, .i64)]
      (.alloc 1 1 [0] [] (.rcDec 0 1 (.alloc 2 0 [] [(9, .i64)] (.ret 1)))))) =
      false := by
  decide

/-! ## The fragment is not vacuous -/

/-- `f () := x1 := 7; alloc x0 := ctor0 [] [x1]; dec x0; alloc x2 := ctor1 [] [x1]; ret x2`. -/
def uniqDecl : Decl :=
  { name := "f", params := [], retTy := .obj,
    body := .letLit 1 (.scalar .i64) (.word .i64 7) (.alloc 0 0 [] [(1, .i64)]
      (.rcDec 0 1 (.alloc 2 1 [] [(1, .i64)] (.ret 2)))) }

def uniqModule : Module := { moduleName := "uniq", decls := [uniqDecl] }

theorem uniqModule_localUnique : LocalUnique uniqModule := by decide

theorem uniqModule_not_fusionFree : ¬ FusionFree uniqModule := by decide

/-- The pass does fuse the site. -/
theorem uniqModule_fuses : (runDecl uniqDecl).body =
    .letLit 1 (.scalar .i64) (.word .i64 7)
      (.alloc 0 0 [] [(1, .i64)] (.reuse 2 0 1 [] [(1, .i64)] (.ret 2))) := rfl

/-! ## `FusionFree` code is in the fragment -/

mutual
theorem noFuse_luAlt : ∀ (ov : List VarId) (a : Alt Code),
    siteAlt noFuseSite ov a = true → luAlt ov a = true
  | ov, .ctorAlt _ ob sb body, h => by
    simp only [siteAlt, luAlt] at h ⊢; exact noFuse_luCode _ [] body h
  | ov, .litAlt _ body, h => by
    simp only [siteAlt, luAlt] at h ⊢; exact noFuse_luCode _ [] body h

theorem noFuse_luAltList : ∀ (ov : List VarId) (as : List (Alt Code)),
    siteAltList noFuseSite ov as = true → luAltList ov as = true
  | _, [], _ => rfl
  | ov, a :: rest, h => by
    simp only [siteAltList, luAltList, Bool.and_eq_true] at h ⊢
    exact ⟨noFuse_luAlt ov a h.1, noFuse_luAltList ov rest h.2⟩

theorem noFuse_luOpt : ∀ (ov : List VarId) (o : Option Code),
    siteOpt noFuseSite ov o = true → luOpt ov o = true
  | _, none, _ => rfl
  | ov, some d, h => by simp only [siteOpt, luOpt] at h ⊢; exact noFuse_luCode ov [] d h

theorem noFuse_luCode : ∀ (ov U : List VarId) (c : Code),
    siteCode noFuseSite ov c = true → luCode ov U c = true
  | ov, U, .letLit dst ty _ k, h => by
    simp only [siteCode, luCode] at h ⊢; exact noFuse_luCode _ _ k h
  | ov, U, .letOp dst ty _ _ k, h => by
    simp only [siteCode, luCode] at h ⊢; exact noFuse_luCode _ _ k h
  | ov, U, .alloc dst _ _ _ k, h => by
    simp only [siteCode, luCode] at h ⊢; exact noFuse_luCode _ _ k h
  | ov, U, .reuse dst _ _ _ _ k, h => by
    simp only [siteCode, luCode] at h ⊢; exact noFuse_luCode _ _ k h
  | ov, U, .rcInc _ _ k, h => by
    simp only [siteCode, luCode] at h ⊢; exact noFuse_luCode _ _ k h
  | ov, U, .rcDec slot n k, h => by
    simp only [siteCode, Bool.and_eq_true] at h
    have hnf : fuses ov slot n (perceusCode ov k) = false := by
      have h2 := h.2
      simp only [noFuseSite, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
      rcases h2 with h2 | h2
      · subst h2
        generalize perceusCode ov k = k'
        cases k' <;> simp [fuses]
      · exact h2
    simp only [luCode, hnf, Bool.false_eq_true, ↓reduceIte]
    exact noFuse_luCode _ _ k h.1
  | ov, U, .call dst ty _ _ k, h => by
    simp only [siteCode, luCode] at h ⊢; exact noFuse_luCode _ _ k h
  | ov, U, .cases _ alts d, h => by
    simp only [siteCode, luCode, Bool.and_eq_true] at h ⊢
    exact ⟨noFuse_luAltList ov alts h.1, noFuse_luOpt ov d h.2⟩
  | ov, U, .jp _ ps body k, h => by
    simp only [siteCode, luCode, Bool.and_eq_true] at h ⊢
    exact ⟨noFuse_luCode _ [] body h.1, noFuse_luCode ov [] k h.2⟩
  | _, _, .jmp _ _, _ => by simp [luCode]
  | ov, U, .guard _ f r, h => by
    simp only [siteCode, luCode, Bool.and_eq_true] at h ⊢
    exact ⟨noFuse_luCode ov [] f h.1, noFuse_luCode ov [] r h.2⟩
  | _, _, .ret _, _ => by simp [luCode]
  | _, _, .unreachable, _ => by simp [luCode]
end

theorem fusionFree_localUnique {m : Module} (h : FusionFree m) : LocalUnique m :=
  fun d hd => noFuse_luCode _ [] _ (h d hd)

end LeanNative.Proofs.Passes.PerceusUniq
