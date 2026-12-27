import LeanNative.Transform.InlineGuard
import LeanNative.Transform.Eligible.Scan

/-!
# `inline-cases`

Whether a call is inlined depends on the other declarations. A complete test that sees the declaration alone cannot refuse
`user` below, although nothing is inlined there if the module has no `leaf` (`needs_module`). It can refuse others, such as
those that only return. The test here also gets the declarations of the module.

The stage is `InlineGuard.runModule`: a module whose result fails the check stays as it is. The test does not look at the
check, so in such a module it may accept declarations that stay.
-/

namespace LeanNative.Transform.Eligible.InlineCases
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.InlineCases

mutual
/-- The variables that a `cases` inspects, in front of `acc`. A wrong list makes the test accept too much. -/
def inspected (acc : List VarId) : Code → List VarId
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k
  | .call _ _ _ _ k => inspected acc k
  | .cases x as df => inspectedOpt (inspectedAlts (x :: acc) as) df
  | .jp _ _ a b | .guard _ a b => inspected (inspected acc a) b
  | .jmp .. | .ret _ | .unreachable => acc
def inspectedAlts (acc : List VarId) : List (Alt Code) → List VarId
  | [] => acc
  | .ctorAlt _ _ _ b :: as | .litAlt _ b :: as => inspectedAlts (inspected acc b) as
def inspectedOpt (acc : List VarId) : Option Code → List VarId
  | none => acc
  | some b => inspected acc b
end

/-- A callee that the pass would take, or a binding with a known value among the inspected variables `seen`. -/
def shape (callee : String → Nat → LNIRType → Bool) (seen : List VarId) : Code → Bool
  | .call _ t f args _ => callee f args.length t
  | .letLit d .. | .letOp d _ .copy _ _ | .alloc d .. | .reuse d .. => seen.contains d
  | .cases x .. => !seen.contains x
  | _ => false

def callee (ds : List Decl) (self f : String) (n : Nat) (t : LNIRType) : Bool :=
  ds.any fun c => c.name == f && c.name != self && !c.recursive && c.params.length == n && c.retTy == t

def eligible (ds : List Decl) (d : Decl) : Bool :=
  hit (shape (callee ds d.name) (inspected [] d.body)) d.body

/-! ## Inlining -/

/-- No declaration of `ds` can be inlined where `can` says no. -/
def Refuses (can : String → Nat → LNIRType → Bool) (ds : List Decl) : Prop :=
  ∀ f n t, can f n t = false →
    ds.find? (fun d => d.name == f && !d.recursive && d.params.length == n && d.retTy == t) = none

section
variable {rec : List Decl → Nat → Nat → Code → Code × Nat × Nat} {ds : List Decl}
  {can : String → Nat → LNIRType → Bool} {seen : List VarId}

mutual
theorem inlineAlt_same (no : Refuses can ds) (nv nj : Nat) : ∀ a, hitAlt (shape can seen) a = false →
    inlineAltRound rec ds nv nj a = (a, nv, nj)
  | .ctorAlt _ _ _ b, h | .litAlt _ b, h => by
    simp only [hitAlt] at h
    simp only [inlineAltRound, inline_same no nv nj b h]
theorem inlineAltList_same (no : Refuses can ds) (nv nj : Nat) : ∀ as, hitAlts (shape can seen) as = false →
    inlineAltListRound rec ds nv nj as = (as, nv, nj)
  | [], _ => by simp only [inlineAltListRound]
  | a :: as, h => by
    simp only [hitAlts, Bool.or_eq_false_iff] at h
    simp only [inlineAltListRound, inlineAlt_same no nv nj a h.1, inlineAltList_same no nv nj as h.2]
theorem inlineOpt_same (no : Refuses can ds) (nv nj : Nat) : ∀ o, hitOpt (shape can seen) o = false →
    inlineOptRound rec ds nv nj o = (o, nv, nj)
  | none, _ => by simp only [inlineOptRound]
  | some b, h => by simp only [inlineOptRound, inline_same no nv nj b (by simpa only [hitOpt] using h)]
theorem inline_same (no : Refuses can ds) (nv nj : Nat) : ∀ c, hit (shape can seen) c = false →
    inlineCodeRound rec ds nv nj c = (c, nv, nj)
  | .call _ t f args k, h => by
    simp only [hit, shape, Bool.or_eq_false_iff] at h
    simp only [inlineCodeRound, inline_same no nv nj k h.2, no f args.length t h.1]
  | .letLit _ _ _ k, h | .letOp _ _ _ _ k, h | .alloc _ _ _ _ k, h | .reuse _ _ _ _ _ k, h
  | .rcInc _ _ k, h | .rcDec _ _ k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [inlineCodeRound, inline_same no nv nj k h.2]
  | .cases _ as df, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [inlineCodeRound, inlineAltList_same no nv nj as h.2.1, inlineOpt_same no nv nj df h.2.2]
  | .jp _ _ b k, h | .guard _ b k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [inlineCodeRound, inline_same no nv nj b h.2.1, inline_same no nv nj k h.2.2]
  | .jmp .., _ | .ret _, _ | .unreachable, _ => by simp only [inlineCodeRound]
end
end

/-! ## Folding of `cases` -/

/-- No inspected variable has a known value. -/
def Quiet (seen : List VarId) (e : KnownEnv) : Prop := ∀ b ∈ e, seen.contains b.1 = false

variable {seen : List VarId} {can : String → Nat → LNIRType → Bool} {e : KnownEnv}

theorem Quiet.filter (q : Quiet seen e) (p) : Quiet seen (e.filter p) := fun b h => q b (List.mem_filter.mp h).1

theorem Quiet.eraseAll {α : Type} (f : α → VarId) :
    ∀ (xs : List α) {e}, Quiet seen e → Quiet seen (xs.foldl (fun e x => eraseKnown e (f x)) e)
  | [], _, q => q
  | _ :: xs, _, q => Quiet.eraseAll f xs (q.filter _)

theorem Quiet.eraseVars (q : Quiet seen e) (xs : List VarId) : Quiet seen (xs.foldl eraseKnown e) :=
  Quiet.eraseAll id xs q

theorem Quiet.bind (q : Quiet seen e) {d : VarId} (h : seen.contains d = false) (b : KnownBinding) :
    Quiet seen (bindKnown e d b) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact q.filter _ x hx

theorem Quiet.ctor (q : Quiet seen e) {d : VarId} (h : seen.contains d = false) (tag : Nat) (os : List VarId)
    (ss : List (VarId × ScalarTy)) : Quiet seen (bindKnownCtorSafe e d tag os ss) := by
  simp only [bindKnownCtorSafe]
  split
  · exact q.filter _
  · exact q.bind h _

theorem Quiet.unknown (q : Quiet seen e) {x : VarId} (h : seen.contains x = true) : lookupKnown? e x = none := by
  simp only [lookupKnown?, Option.map_eq_none_iff]
  refine List.find?_eq_none.mpr fun b hb he => ?_
  have := q b hb
  rw [beq_iff_eq.mp he, h] at this
  contradiction

mutual
theorem foldAlt_same {e} (q : Quiet seen e) : ∀ a, hitAlt (shape can seen) a = false → foldCasesAlt e a = a
  | .ctorAlt _ os ss b, h => by
    simp only [hitAlt] at h
    simp only [foldCasesAlt, fold_same (q.eraseVars (os ++ ss.map Prod.fst)) b h]
  | .litAlt _ b, h => by
    simp only [hitAlt] at h
    simp only [foldCasesAlt, fold_same q b h]
theorem foldAltList_same {e} (q : Quiet seen e) :
    ∀ as, hitAlts (shape can seen) as = false → foldCasesAltList e as = as
  | [], _ => by simp only [foldCasesAltList]
  | a :: as, h => by
    simp only [hitAlts, Bool.or_eq_false_iff] at h
    simp only [foldCasesAltList, foldAlt_same q a h.1, foldAltList_same q as h.2]
theorem foldOpt_same {e} (q : Quiet seen e) :
    ∀ o, hitOpt (shape can seen) o = false → foldCasesOpt e o = o
  | none, _ => by simp only [foldCasesOpt]
  | some b, h => by simp only [foldCasesOpt, fold_same q b (by simpa only [hitOpt] using h)]
theorem fold_same {e} (q : Quiet seen e) : ∀ c, hit (shape can seen) c = false → foldCasesCode e c = c
  | .letOp d t op args k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    have ih : ∀ {e}, Quiet seen e → foldCasesCode e k = k := fun q => fold_same q k h.2
    unfold foldCasesCode
    split
    all_goals first | contradiction | skip
    next heq =>
      cases heq
      have hd := h.1
      simp only [shape] at hd
      refine congrArg (Code.letOp _ _ _ _) (ih ?_)
      split
      · exact q
      · split
        · exact q.bind hd _
        · exact q.filter _
    next heq => cases heq; exact congrArg (Code.letOp _ _ _ _) (ih (q.filter _))
  | .letLit d _ l k, h => by
    simp only [hit, shape, Bool.or_eq_false_iff] at h
    simp only [foldCasesCode, fold_same (q.bind h.1 (.lit l)) k h.2]
  | .alloc d tag os ss k, h => by
    simp only [hit, shape, Bool.or_eq_false_iff] at h
    simp only [foldCasesCode, fold_same (q.ctor h.1 tag os ss) k h.2]
  | .reuse d slot tag os ss k, h => by
    simp only [hit, shape, Bool.or_eq_false_iff] at h
    simp only [foldCasesCode, clearCtorFacts, eraseKnown, fold_same (((q.filter _).filter _).ctor h.1 tag os ss) k h.2]
  | .rcInc _ _ k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [foldCasesCode, fold_same q k h.2]
  | .rcDec x n k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    have : Quiet seen (if n == 0 then e else clearCtorFacts (eraseKnown e x)) := by
      split
      · exact q
      · exact (q.filter _).filter _
    simp only [foldCasesCode, fold_same this k h.2]
  | .call d _ _ args k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    have : Quiet seen (clearCtorFacts ((d :: args).foldl eraseKnown e)) :=
      (q.eraseVars (d :: args)).filter _
    simp only [foldCasesCode, fold_same this k h.2]
  | .cases x as df, h => by
    simp only [hit, shape, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    simp only [foldCasesCode, foldAltList_same q as h.2.1, foldOpt_same q df h.2.2, q.unknown h.1]
  | .jp _ ps b k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [foldCasesCode, fold_same ((Quiet.eraseAll Param.id ps q).filter _) b h.2.1, fold_same q k h.2.2]
  | .guard _ b k, h => by
    simp only [hit, Bool.or_eq_false_iff] at h
    simp only [foldCasesCode, fold_same q b h.2.1, fold_same q k h.2.2]
  | .jmp .., _ | .ret _, _ | .unreachable, _ => by simp only [foldCasesCode]
end

theorem callee_refuses (ds : List Decl) (self : String) :
    Refuses (callee ds self) (ds.filter fun c => c.name != self && !c.recursive) := by
  intro f n t h
  refine List.find?_eq_none.mpr fun c hc hq => ?_
  obtain ⟨hc, hs⟩ := List.mem_filter.mp hc
  have := List.any_eq_false.mp h c hc
  simp only [Bool.and_eq_true] at hq hs this
  exact this ⟨⟨⟨⟨hq.1.1.1, hs.1⟩, hs.2⟩, hq.1.2⟩, hq.2⟩

/-- What the stage makes of a declaration of `m`. -/
def guardedDecl (m : Module) (d : Decl) : Decl :=
  if InlineGuard.inlineForwardOK m then runDecl m.decls 3 d else d

theorem runModule_eq (m : Module) : InlineGuard.runModule m = { m with decls := m.decls.map (guardedDecl m) } := by
  show { m with decls := if InlineGuard.inlineForwardOK m then _ else m.decls } = _
  unfold guardedDecl
  cases InlineGuard.inlineForwardOK m
  · simp
  · simp [InlineGuard.foldModule, InlineGuard.inlineModule, InlineGuard.foldDecl, InlineGuard.inlineDecl, runDecl,
      Function.comp_def]

/-- Skipping loses no rewrite. -/
theorem complete (m : Module) (d : Decl) (h : eligible m.decls d = false) : guardedDecl m d = d := by
  simp only [guardedDecl, runDecl, inlineCode, inline_same (callee_refuses m.decls d.name) _ _ d.body h,
    fold_same (e := []) (fun _ h => nomatch h) d.body h, ite_self]

/-! ## Why the test needs the module -/

def leaf : Decl := { name := "g", params := [], retTy := .unit, body := .letLit 0 .unit .unit (.ret 0) }
def user : Decl := { name := "f", params := [], retTy := .unit, body := .call 0 .unit "g" [] (.ret 0) }
def only (ds : List Decl) : Module := { moduleName := "m", decls := ds }

def calls : Code → Bool
  | .call .. => true
  | _ => false

/-- The pass leaves `user` alone in a module without `leaf`, but every complete test of the declaration alone
must accept it. This is about `user` only: it does not say that no such test is useful (`alone`). -/
theorem needs_module : guardedDecl (only [user]) user = user ∧
    ∀ test : Decl → Bool, (∀ m d, test d = false → guardedDecl m d = d) → test user = true := by
  refine ⟨complete _ _ (by decide), fun test h => ?_⟩
  cases ht : test user with
  | true => rfl
  | false =>
    have same := congrArg (calls ·.body) (h (only [leaf, user]) user ht)
    exact absurd same (by decide)

/-- A complete test of the declaration alone that refuses something: a body that only returns. -/
def alone (d : Decl) : Bool := !(d.body matches .ret _)

theorem alone_complete (m : Module) (d : Decl) (h : alone d = false) : guardedDecl m d = d := by
  obtain ⟨x, hx⟩ : ∃ x, d.body = .ret x := by
    unfold alone at h; split at h <;> simp_all
  cases d; subst hx; exact ite_self _

example : alone { user with body := .ret 0 } = false ∧ alone user = true := by decide

end LeanNative.Transform.Eligible.InlineCases
