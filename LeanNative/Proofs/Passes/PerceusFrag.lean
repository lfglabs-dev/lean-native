import LeanNative.Transform.PerceusReuse

/-!
# Decidable fragments for Perceus reuse fusion (`LeanNative.Proofs.Passes.PerceusFrag`)

`PerceusReuse.perceusCode` fuses `rcDec slot 1 (alloc dst tag objs scalars k)` into
`reuse dst slot tag objs scalars k` when `fuses boxes slot n k'` holds for the transformed
continuation `k'`. Two decidable module predicates follow the pass's own `boxes` threading:

* `SlotUnread m`: at every fused site the code after the fused `rcDec` (the `alloc` and its
  continuation) never mentions `slot` (`Code.usesVar slot k' = false`).
* `FusionFree m`: no site fuses.

`PerceusAliasReject` proves `SlotUnread` is **not** enough for soundness (another variable can
alias `slot`). `PerceusPass` proves module refinement on `FusionFree` modules.
-/

namespace LeanNative.Proofs.Passes.PerceusFrag

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform.PerceusReuse
open LeanNative.Transform.SinkBoxDrop (forget noteOp noteAlloc isBox)

theorem isBox_objs {objs : List VarId} {scs : List (VarId × ScalarTy)} (h : isBox objs scs = true) :
    objs = [] := by
  unfold isBox at h; split at h
  · rfl
  · cases h

theorem isBlank_objs {slot : VarId} {objs : List VarId} {scs : List (VarId × ScalarTy)}
    (h : isBlank slot objs scs = true) : slot ∉ objs := by
  unfold isBlank at h; split at h
  · cases h
  · simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true, beq_iff_eq] at h
    rintro (_ | ⟨_, hm⟩)
    · exact h.1.2 rfl
    · exact h.1.2 (h.2 _ hm).symm

/-- A fused allocation does not store the slot. -/
theorem fuse_objs {b : Bool} {slot : VarId} {objs : List VarId} {scs : List (VarId × ScalarTy)}
    (h : (b && isBox objs scs || isBlank slot objs scs) = true) : slot ∉ objs := by
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · rw [isBox_objs h.2]; exact List.not_mem_nil
  · exact isBlank_objs h

/-- Does the site `rcDec slot n` before the transformed continuation `k'` fuse? -/
def fuses (boxes : List VarId) (slot : VarId) (n : Nat) : Code → Bool
  | .alloc _ _ objs scs _ => n == 1 && (boxes.contains slot && isBox objs scs || isBlank slot objs scs)
  | _ => false

mutual

/-- Every fused site satisfies `site` (alternatives). -/
def siteAlt (site : List VarId → VarId → Nat → Code → Bool) (boxes : List VarId) :
    Alt Code → Bool
  | .ctorAlt _ ob sb body =>
    let ov1 := ob.foldl forget boxes
    let ov2 := sb.foldl (fun acc p => forget acc p.1) ov1
    siteCode site ov2 body
  | .litAlt _ body => siteCode site boxes body

def siteAltList (site : List VarId → VarId → Nat → Code → Bool) (boxes : List VarId) :
    List (Alt Code) → Bool
  | [] => true
  | a :: rest => siteAlt site boxes a && siteAltList site boxes rest

def siteOpt (site : List VarId → VarId → Nat → Code → Bool) (boxes : List VarId) :
    Option Code → Bool
  | none => true
  | some d => siteCode site boxes d

/-- Every `rcDec` site satisfies `site boxes slot n (perceusCode boxes k)`, with the
    pass's own `boxes` threading. -/
def siteCode (site : List VarId → VarId → Nat → Code → Bool) (boxes : List VarId) :
    Code → Bool
  | .letLit dst _ _ k => siteCode site (forget boxes dst) k
  | .letOp dst _ op args k => siteCode site (noteOp boxes dst op args) k
  | .alloc dst _ objs scs k => siteCode site (noteAlloc boxes dst objs scs) k
  | .reuse dst _ _ objs scs k => siteCode site (noteAlloc boxes dst objs scs) k
  | .rcInc _ _ k => siteCode site boxes k
  | .rcDec slot n k => siteCode site boxes k && site boxes slot n (perceusCode boxes k)
  | .call dst _ _ _ k => siteCode site (forget boxes dst) k
  | .cases _ alts default? => siteAltList site boxes alts && siteOpt site boxes default?
  | .jp _ params body k =>
    siteCode site (params.foldl (fun acc p => forget acc p.id) boxes) body &&
      siteCode site boxes k
  | .jmp _ _ => true
  | .guard _ fast ref => siteCode site boxes fast && siteCode site boxes ref
  | .ret _ => true
  | .unreachable => true

end

/-- Site check of `SlotUnread`: a fused site's code after the `rcDec` never mentions `slot`. -/
def unreadSite (boxes : List VarId) (slot : VarId) (n : Nat) (k' : Code) : Bool :=
  n == 0 || !fuses boxes slot n k' || !k'.usesVar slot

/-- Site check of `FusionFree`: the site does not fuse. -/
def noFuseSite (boxes : List VarId) (slot : VarId) (n : Nat) (k' : Code) : Bool :=
  n == 0 || !fuses boxes slot n k'

/-- **The requested fragment**: after every fused `rcDec`, the code never mentions `slot`. -/
def SlotUnread (m : Module) : Prop := ∀ d ∈ m.decls, siteCode unreadSite [] d.body = true

/-- **The sound fragment**: no `rcDec`+`alloc` site fuses. -/
def FusionFree (m : Module) : Prop := ∀ d ∈ m.decls, siteCode noFuseSite [] d.body = true

instance : DecidablePred SlotUnread := fun m =>
  inferInstanceAs (Decidable (∀ d ∈ m.decls, _ = true))

instance : DecidablePred FusionFree := fun m =>
  inferInstanceAs (Decidable (∀ d ∈ m.decls, _ = true))

/-- `FusionFree` is the stronger predicate. -/
theorem noFuse_unread : ∀ ov slot n k', noFuseSite ov slot n k' = true → unreadSite ov slot n k' = true := by
  intro ov slot n k' h
  simp only [noFuseSite, unreadSite, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)

theorem runDecl_body (d : Decl) : (runDecl d).body = perceusCode [] d.body := rfl

/-- On a non-fusing site, the pass keeps the `rcDec` (or drops it when `n = 0`). -/
theorem perceusCode_rcDec_noFuse {ov : List VarId} {slot : VarId} {n : Nat} {k : Code}
    (h : noFuseSite ov slot n (perceusCode ov k) = true) :
    perceusCode ov (.rcDec slot n k) =
      if n == 0 then perceusCode ov k else .rcDec slot n (perceusCode ov k) := by
  simp only [noFuseSite, Bool.or_eq_true, Bool.not_eq_true'] at h
  by_cases hn : n = 0
  · subst hn; simp [perceusCode]
  · have hn' : (n == 0) = false := by simpa using hn
    rcases h with h | h
    · simp [hn'] at h
    · simp only [perceusCode, hn', Bool.false_eq_true, ↓reduceIte]
      generalize perceusCode ov k = k' at h ⊢
      cases k' with
      | alloc dst tag objs scalars kRest =>
        simp only [fuses] at h
        simp only [h, Bool.false_eq_true, ↓reduceIte]
      | _ => rfl

end LeanNative.Proofs.Passes.PerceusFrag
