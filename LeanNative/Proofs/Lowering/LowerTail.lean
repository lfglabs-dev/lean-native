import LeanNative.Backend.LLVMLower

/-!
# Self tail calls carry the `musttail` mark

`lowerDeclToFn` is `lowerDeclToFnRaw` followed by `markFn`. The mark changes no result of our semantics (`execBlockBy_markFn`), so
the simulation theorems carry over. `lowerDeclToFn_musttail` says which calls carry it: a call of the function itself, last in its
block, whose result the block returns, and no other call.

Our semantics has no stack. That a `musttail` call reuses the frame of its caller is the documented guarantee of LLVM, not a theorem
of this file.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower

theorem lowerDeclToFn_inv {L E d fuel fn e} (h : lowerDeclToFn L d fuel E = some (fn, e)) :
    ∃ g, lowerDeclToFnRaw L d fuel E = some (g, e) ∧ markFn g = fn := by
  simp only [lowerDeclToFn, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨g, _⟩, h, h1, rfl⟩ := h
  exact ⟨g, h, h1⟩

theorem execInstrsBy_markLast (R) (self : GlobalSym) (t : Terminator) : ∀ (is : List LLVMInstr) (st : ExecState),
    execInstrsBy R st (markLast self t is) = execInstrsBy R st is
  | [], _ => rfl
  | [i], st => by cases i <;> rfl
  | i :: j :: is, st => by
    have ih := execInstrsBy_markLast R self t (j :: is)
    have hs : stepInstrBy R st (setMust false i) = stepInstrBy R st i := by cases i <;> rfl
    simp only [markLast, execInstrsBy, hs]
    split
    · rfl
    · exact ih _

theorem findBlock_markFn (fn : LLVMFn) (l : BlockLabel) :
    findBlock (markFn fn) l = (findBlock fn l).map (markBlock fn.name) := by
  simp only [findBlock, markFn, List.find?_map]; rfl

/-- The mark does not change how a block runs. -/
theorem execBlockBy_markFn (R) (fn : LLVMFn) : ∀ k st b,
    execBlockBy R (markFn fn) k st (markBlock fn.name b) = execBlockBy R fn k st b := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro st b
    have hj (msg : String) (st' : ExecState) (l : BlockLabel) :
        (match findBlock (markFn fn) l with
          | none => CalleeRes.ub msg
          | some next => execBlockBy R (markFn fn) k st' next) =
        (match findBlock fn l with
          | none => CalleeRes.ub msg
          | some next => execBlockBy R fn k st' next) := by
      rw [findBlock_markFn]
      cases findBlock fn l with
      | none => rfl
      | some n => exact ih _ n
    rw [execBlockBy, execBlockBy]
    simp only [markBlock, execInstrsBy_markLast]
    cases execInstrsBy R (commitPhis st (evalPhis st st.prevBlock b.phis)) b.body with
    | inl o => cases o <;> rfl
    | inr st' =>
      cases b.term with
      | ret r => cases r <;> rfl
      | unreachable => rfl
      | br l | brNoUnroll l => exact hj _ _ l
      | condBr c l r => dsimp only; split <;> first | rfl | exact hj _ _ _
      | switch w o l cs =>
        dsimp only; split
        · rfl
        · split
          · exact hj _ _ _
          · rfl
        · rfl

/-- Is this instruction a `musttail` call? -/
def isMust : LLVMInstr → Bool
  | .call _ _ _ _ _ _ _ must => must
  | _ => false

/-- **Exactly the self calls in tail position are `musttail` calls**, in every function that the lowering emits. -/
theorem lowerDeclToFn_musttail {L E d fuel fn e} (h : lowerDeclToFn L d fuel E = some (fn, e))
    {b : LLVMBlock} (hb : b ∈ fn.blocks) {pre post : List LLVMInstr} {i : LLVMInstr} (hi : b.body = pre ++ i :: post) :
    isMust i = (post.isEmpty && isSelfTail fn.name b.term i) := by
  obtain ⟨g, -, rfl⟩ := lowerDeclToFn_inv h
  obtain ⟨b0, -, rfl⟩ := List.mem_map.1 hb
  simp only [markBlock, markFn] at hi ⊢
  have key : ∀ (is pre : List LLVMInstr), markLast g.name b0.term is = pre ++ i :: post →
      isMust i = (post.isEmpty && isSelfTail g.name b0.term i) := by
    intro is
    induction is with
    | nil => intro pre h; simp [markLast] at h
    | cons x xs ih =>
      intro pre h
      cases xs with
      | nil =>
        cases pre with
        | cons _ _ => simp [markLast] at h
        | nil =>
          simp only [markLast, List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          cases x <;> simp [setMust, isMust, isSelfTail]
          rename_i dst _ _ _ cc _ _ _
          cases dst <;> cases cc <;> rfl
      | cons y ys =>
        have hne : markLast g.name b0.term (y :: ys) ≠ [] := by cases ys <;> simp [markLast]
        cases pre with
        | cons _ p => exact ih p (List.cons.inj h).2
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj h
          have : (markLast g.name b0.term (y :: ys)).isEmpty = false := by simpa using hne
          rw [this]; cases x <;> rfl
  exact key _ _ hi

end LeanNative.Proofs.Lowering.LowerSim
