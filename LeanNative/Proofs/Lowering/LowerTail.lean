import LeanNative.Backend.ExtAttrs

/-!
# Self tail calls carry the `musttail` mark

`lowerDeclToFn` is `lowerDeclToFnRaw` followed by `markFn`. The mark changes no result of our semantics (`execBlockBy_markFn`), so
the simulation theorems carry over. `lowerDeclToFn_musttail` says which calls carry it: a call of the function itself, last in its
block, whose result the block returns, and no other call.

Our semantics has no stack. That a recursive cycle of `musttail` calls does not cause unbounded stack growth is the documented
guarantee of LLVM, not a theorem of this file.
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower

theorem lowerDeclToFn_inv {L E d fuel fn e} (h : lowerDeclToFn L d fuel E = some (fn, e)) :
    ∃ g, lowerDeclToFnRaw L d fuel E = some (g, e) ∧ markFn g = fn := by
  simp only [lowerDeclToFn, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨g, _⟩, h, h1, rfl⟩ := h
  exact ⟨g, h, h1⟩

theorem execInstrsBy_markLast (R) (f : LLVMFn) (t : Terminator) : ∀ (is : List LLVMInstr) (st : ExecState),
    execInstrsBy R st (markLast f t is) = execInstrsBy R st is
  | [], _ => rfl
  | [i], st => by cases i <;> rfl
  | i :: j :: is, st => by
    have ih := execInstrsBy_markLast R f t (j :: is)
    have hs : stepInstrBy R st (setMust false i) = stepInstrBy R st i := by cases i <;> rfl
    simp only [markLast, execInstrsBy, hs]
    split
    · rfl
    · exact ih _

theorem findBlock_markFn (fn : LLVMFn) (l : BlockLabel) :
    findBlock (markFn fn) l = (findBlock fn l).map (markBlock fn) := by
  simp only [findBlock, markFn, List.find?_map]; rfl

theorem markFn_blocks {f : LLVMFn} {b : LLVMBlock} {bs : List LLVMBlock} (h : f.blocks = b :: bs) :
    (markFn f).blocks = markBlock f b :: bs.map (markBlock f) := by
  simp [markFn, h]

/-- The mark does not change how a block runs. -/
theorem execBlockBy_markFn (R) (fn : LLVMFn) : ∀ k st b,
    execBlockBy R (markFn fn) k st (markBlock fn b) = execBlockBy R fn k st b := by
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
    isMust i = (post.isEmpty && isSelfTail fn b.term i) := by
  obtain ⟨g, -, rfl⟩ := lowerDeclToFn_inv h
  obtain ⟨b0, -, rfl⟩ := List.mem_map.1 hb
  simp only [markBlock, markFn] at hi ⊢
  have key : ∀ (is pre : List LLVMInstr), markLast g b0.term is = pre ++ i :: post →
      isMust i = (post.isEmpty && isSelfTail g b0.term i) := by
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
        have hne : markLast g b0.term (y :: ys) ≠ [] := by cases ys <;> simp [markLast]
        cases pre with
        | cons _ p => exact ih p (List.cons.inj h).2
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj h
          have : (markLast g b0.term (y :: ys)).isEmpty = false := by simpa using hne
          rw [this]; cases x <;> rfl
  exact key _ _ hi

open LeanNative.Backend.ExtAttrs in
/-- **The ABI attributes of a marked call equal those of the function**, also after `annotateExtAttrs`, which writes `zeroext` on both
sides. LLVM demands this for `musttail`. -/
theorem selfTail_attrs {fn : LLVMFn} {t : Terminator} {d ty callee args cc ra aa must}
    (h : isSelfTail fn t (.call d ty callee args cc ra aa must) = true) (hn : isIntrinsicCallee fn.name = false) :
    ∃ ra' aa', annotateCallInstr (.call d ty callee args cc ra aa must) = .call d ty callee args cc ra' aa' must ∧
      (annotateFn fn).retExtAttr = ra' ∧
      ∀ i : Nat, (aa'[i]?).join = ((annotateFn fn).params[i]?).bind (·.attrs.head?) := by
  cases d with
  | none => simp [isSelfTail] at h
  | some d =>
  cases cc <;> simp only [isSelfTail, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, List.isEmpty_iff,
    List.all_eq_true, Bool.false_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, -⟩, rfl⟩, ha⟩, rfl⟩, hr⟩, rfl⟩, hp⟩, -⟩ := h
  refine ⟨_, _, by simp only [annotateCallInstr, hn, Bool.false_eq_true, ite_false]; rfl, ?_, fun i => ?_⟩
  · cases hx : PP.extAttrOfTy fn.retTy <;> simp [annotateFn, hr, hx, keepExtAttr]
  · have hm : ∀ l : List (LLVMType × Operand), mergeArgAttrs l [] = l.map fun a => PP.extAttrOfTy a.1 := by
      intro l; cases l <;> simp [mergeArgAttrs]
      rename_i l; induction l <;> simp [mergeArgAttrs, *]
    have hv : ((annotateFn fn).params[i]?).bind (·.attrs.head?) = ((args.map (·.1))[i]?).bind PP.extAttrOfTy := by
      rw [ha]
      simp only [annotateFn, List.getElem?_map]
      cases hi : fn.params[i]? with
      | none => rfl
      | some p => simp [hp p (List.mem_of_getElem? hi)]
    have hj : ((args.map fun a => PP.extAttrOfTy a.1)[i]?).join = ((args.map (·.1))[i]?).bind PP.extAttrOfTy := by
      simp only [List.getElem?_map]; cases args[i]? <;> rfl
    rw [hv, ← hj]
    simp only [callArgExtAttrs, hm]
    split
    · rename_i hall
      simp only [List.all_eq_true, Option.isNone_iff_eq_none] at hall
      cases hi : (args.map fun a => PP.extAttrOfTy a.1)[i]? with
      | none => rfl
      | some x => simp [hall x (List.mem_of_getElem? hi)]
    · rfl

end LeanNative.Proofs.Lowering.LowerSim
