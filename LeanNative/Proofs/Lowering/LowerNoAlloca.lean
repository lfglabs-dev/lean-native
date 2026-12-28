import LeanNative.Proofs.Lowering.LowerTail

/-!
# The lowering emits no `alloca`

LLVM's `musttail` demands that the callee uses no stack slot of its caller. The code that we emit has none (`lowerDeclToFn_no_alloca`).
-/

namespace LeanNative.Proofs.Lowering.LowerSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower

/-- The instruction reserves a stack slot. -/
def isAlloca : LLVMInstr → Bool
  | .alloca .. => true
  | _ => false

/-- `P` holds of the result, if there is one. -/
private def Post {α : Type _} (x : Option α) (P : α → Prop) : Prop := ∀ a, x = some a → P a

private theorem Post.none {α : Type _} {P : α → Prop} : Post none P := fun _ h => nomatch h
private theorem Post.some {α : Type _} {P : α → Prop} {a : α} (h : P a) : Post (some a) P := fun _ e => by cases e; exact h
private theorem Post.bind {α β : Type _} {x : Option α} {f : α → Option β} {P : α → Prop} {Q : β → Prop}
    (hx : Post x P) (hf : ∀ a, P a → Post (f a) Q) : Post (x >>= f) Q := by
  intro b h
  cases x with
  | none => cases h
  | some a => exact hf a (hx a rfl) b h
private theorem Post.any {α : Type _} {x : Option α} : Post x fun _ => True := fun _ _ => trivial

private theorem Post.forIn {α β : Type} {I : β → Prop} {f : α → β → Option (ForInStep β)}
    (hf : ∀ a b, I b → Post (f a b) fun s => I s.value) : ∀ (l : List α) (b : β), I b → Post (forIn l b f) I
  | [], b, hb => by simpa using Post.some hb
  | a :: l, b, hb => by
    rw [List.forIn_cons]
    refine (hf a b hb).bind fun s hs => ?_
    cases s with
    | done b => exact Post.some hs
    | yield b => exact Post.forIn hf l b hs

private theorem Post.mapM {α β : Type} {P : β → Prop} {f : α → Option β} : ∀ {l : List α},
    (∀ a ∈ l, Post (f a) P) → Post (l.mapM f) fun r => ∀ b ∈ r, P b
  | [], _ => by simpa using Post.some (P := fun r : List β => ∀ b ∈ r, P b) (a := []) nofun
  | a :: l, h => by
    rw [List.mapM_cons]
    refine (h a List.mem_cons_self).bind fun b hb => ?_
    refine (Post.mapM fun a ha => h a (List.mem_cons_of_mem _ ha)).bind fun bs hbs => Post.some ?_
    exact fun c hc => (List.mem_cons.1 hc).elim (fun e => e ▸ hb) (hbs c)

private def Clean (is : List LLVMInstr) : Prop := ∀ i ∈ is, isAlloca i = false
private def CleanSt (st : LowerState) : Prop := ∀ b ∈ st.blocks, Clean b.body

private theorem Clean.append {a b} (ha : Clean a) (hb : Clean b) : Clean (a ++ b) :=
  fun i h => (List.mem_append.1 h).elim (ha i) (hb i)
private theorem Clean.nil : Clean [] := fun _ h => nomatch h
private theorem Clean.one {i} (h : isAlloca i = false) : Clean [i] := fun _ hi => by cases List.mem_singleton.1 hi; exact h
private theorem Clean.rep {n i} (h : isAlloca i = false) : Clean (List.replicate n i) :=
  fun _ hi => by rw [List.eq_of_mem_replicate hi]; exact h
private theorem CleanSt.add {st : LowerState} {b : LLVMBlock} (h : CleanSt st) (hb : Clean b.body) : CleanSt (st.addBlock b) := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact h c hc
  · cases List.mem_singleton.1 hc; exact hb

private theorem emitRtCall_clean {st d ty sym args} :
    Post (emitRtCall st d ty sym args) fun r => isAlloca r.1 = false ∧ r.2.blocks = st.blocks := by
  unfold emitRtCall
  split
  · refine Post.some ⟨rfl, ?_⟩
    simp only [LowerState.needExtern]; split <;> rfl
  · exact Post.none

/-- One step through a lowering function: enter a bind, a branch or a result. -/
local macro "lstep" : tactic => `(tactic| first
  | exact Post.none
  | refine Post.bind emitRtCall_clean fun ⟨_, _⟩ ⟨_, _⟩ => ?_
  | refine Post.bind Post.any fun _ _ => ?_
  | dsimp only [LowerState.freshTmp, LowerState.freshVarReg, LowerState.freshBlk]
  | split)

private theorem safeDivRem_clean (st : LowerState) (sg rem : Bool) (s : ScalarTy) (l r : Operand) {q}
    (h : emitSafeDivRem st sg rem s l r = q) : Clean q.2.1 ∧ q.2.2.blocks = st.blocks := by
  subst h; cases s <;> cases sg <;> cases rem <;>
    simp [emitSafeDivRem, emitWideDivRem, divWideOf?, intWidthOfScalar, Clean, isAlloca, LowerState.freshTmp]

private theorem safeShift_clean (st : LowerState) (k : PrimOp) (s : ScalarTy) (l r : Operand) {q}
    (h : emitSafeShift st k s l r = q) : Clean q.2.1 ∧ q.2.2.blocks = st.blocks := by
  subst h
  refine ⟨?_, rfl⟩
  simp only [emitSafeShift, Clean, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨rfl, ?_⟩
  split <;> rfl

private theorem cmp_clean {st p s t l r} :
    Post (emitCmpToTy st p s t l r) fun x => Clean x.2.1 ∧ x.2.2.blocks = st.blocks := by
  unfold emitCmpToTy
  split
  · exact Post.some ⟨Clean.one rfl, rfl⟩
  · exact Post.none

private theorem lowerPrimOp_clean {st d ty op args} :
    Post (lowerPrimOp st d ty op args) fun x => Clean x.1 ∧ x.2.blocks = st.blocks := by
  unfold lowerPrimOp
  split
  all_goals
    repeat' first
      | (refine Post.bind cmp_clean fun ⟨_, _, _⟩ ⟨_, _⟩ => ?_)
      | lstep
      | (refine Post.some ⟨?_, ?_⟩)
  all_goals first
    | (generalize h : emitSafeDivRem _ _ _ _ _ _ = q; first | exact (safeDivRem_clean _ _ _ _ _ _ h).1 | exact (safeDivRem_clean _ _ _ _ _ _ h).2)
    | (generalize h : emitSafeShift _ _ _ _ _ = q; first | exact (safeShift_clean _ _ _ _ _ h).1 | exact (safeShift_clean _ _ _ _ _ h).2)
    | assumption
    | (simp_all [Clean, isAlloca, LowerState.bindVar, LowerState.needExtern]; done)
    | (simp only [LowerState.needExtern]; split <;> rfl)

private theorem lowerGuardCond_clean : ∀ (g : GuardCond) (st : LowerState),
    Post (lowerGuardCond st g) fun x => Clean x.2.1 ∧ x.2.2.blocks = st.blocks
  | .conj g1 g2, st => by
    unfold lowerGuardCond
    refine (lowerGuardCond_clean g1 st).bind fun ⟨_, _, s1⟩ ⟨h1, e1⟩ => ?_
    refine (lowerGuardCond_clean g2 s1).bind fun ⟨_, _, _⟩ ⟨h2, e2⟩ => ?_
    exact Post.some ⟨(h1.append h2).append (Clean.one rfl), e2.trans e1⟩
  | .constBool _, _ | .varTrue _, _ | .wordEq .., _ | .wordUlt .., _ | .nonZero .., _ | .hasTag .., _ | .isUniqueObj _, _
  | .ptrDisjoint .., _ => by
    unfold lowerGuardCond
    repeat' first
      | lstep
      | (refine Post.some ⟨?_, ?_⟩)
    all_goals simp_all [Clean, isAlloca]

private theorem ctorInit_clean {st slot d tag objs scs} :
    Post (emitCtorInitSeq st slot d tag objs scs) fun x => Clean x.1 ∧ x.2.blocks = st.blocks := by
  unfold emitCtorInitSeq
  split
  · exact Post.none
  split
  · exact Post.none
  refine Post.bind Post.any fun _ _ => ?_
  refine Post.bind Post.any fun _ _ => ?_
  dsimp only
  split
  all_goals
    refine Post.bind emitRtCall_clean fun ⟨_, _⟩ ⟨hi, hb⟩ => ?_
    refine Post.bind (Post.forIn (I := fun r => Clean r.2 ∧ r.1.blocks = st.blocks) ?_ _ _ ⟨Clean.one hi, hb⟩) ?_
    · rintro _ ⟨_, _⟩ ⟨hc, hs⟩
      exact Post.bind emitRtCall_clean fun ⟨_, _⟩ ⟨h, e⟩ => Post.some ⟨hc.append (Clean.one h), e.trans hs⟩
    · rintro ⟨_, _⟩ ⟨hc, hs⟩
      refine Post.bind (Post.forIn (I := fun r => Clean r.2.1 ∧ r.1.blocks = st.blocks) ?_ _ _ ⟨hc, hs⟩) ?_
      · rintro _ ⟨_, _, _⟩ ⟨hc, hs⟩
        exact Post.bind emitRtCall_clean fun ⟨_, _⟩ ⟨h, e⟩ => Post.some ⟨hc.append (Clean.one h), e.trans hs⟩
      · exact fun _ h => Post.some h

private theorem CleanSt.of {s t : LowerState} (h : CleanSt s) (e : t.blocks = s.blocks) : CleanSt t := by
  unfold CleanSt; rw [e]; exact h

private theorem CleanSt.push {s t : LowerState} {b : LLVMBlock} (h : CleanSt s) (hb : Clean b.body)
    (e : t.blocks = s.blocks ++ [b]) : CleanSt t := (h.add hb).of e

private theorem registerJP_clean {st : LowerState} {id ps body} :
    Post (st.registerJP id ps body) fun r => r.blocks = st.blocks := by
  unfold LowerState.registerJP
  split
  · exact Post.none
  · exact Post.some rfl

private theorem recordJump_clean {st : LowerState} {id lbl args} :
    Post (st.recordJump id lbl args) fun r => r.2.blocks = st.blocks := by
  unfold LowerState.recordJump
  refine Post.bind Post.any fun _ _ => Post.bind Post.any fun _ _ => ?_
  split
  · exact Post.none
  · exact Post.bind Post.any fun _ _ => Post.some rfl

private theorem lowerCodeCFG_clean (rt : LLVMType) : ∀ (fuel : Nat) (lbl : BlockLabel) (phis : List PhiNode)
    (acc : List LLVMInstr) (st : LowerState) (c : Code), CleanSt st → Clean acc →
    Post (lowerCodeCFG rt fuel lbl phis acc st c) CleanSt := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel IH =>
  intro lbl phis acc st c hs ha
  rcases fuel with _ | n
  · rw [lowerCodeCFG]; exact Post.none
  have ih := IH n (Nat.lt_succ_self n)
  rw [lowerCodeCFG.eq_def]
  cases c <;> dsimp only
  case ret =>
    refine Post.bind Post.any fun _ _ => ?_
    try dsimp only
    split
    · exact Post.none
    · exact Post.some (hs.add ha)
  case unreachable => exact Post.some (hs.add ha)
  case letLit lit k =>
    cases lit <;> dsimp only <;> split
    all_goals first
      | exact Post.none
      | exact ih _ _ _ _ _ hs ha
      | exact Post.bind emitRtCall_clean fun ⟨_, _⟩ ⟨h, e⟩ => ih _ _ _ _ _ (hs.of e) (ha.append (Clean.one h))
  case letOp =>
    exact Post.bind lowerPrimOp_clean fun ⟨_, _⟩ ⟨h, e⟩ => ih _ _ _ _ _ (hs.of e) (ha.append h)
  case alloc =>
    exact Post.bind ctorInit_clean fun ⟨_, _⟩ ⟨h, e⟩ => ih _ _ _ _ _ (hs.of e) (ha.append h)
  case reuse =>
    refine Post.bind Post.any fun _ _ => ?_
    try dsimp only
    split
    · exact Post.none
    · exact Post.bind ctorInit_clean fun ⟨_, _⟩ ⟨h, e⟩ => ih _ _ _ _ _ (hs.of e) (ha.append h)
  case rcInc | rcDec =>
    refine Post.bind Post.any fun _ _ => ?_
    try dsimp only
    split
    · split
      · exact ih _ _ _ _ _ hs ha
      · exact Post.bind emitRtCall_clean fun ⟨_, _⟩ ⟨h, e⟩ => ih _ _ _ _ _ (hs.of e) (ha.append (Clean.rep h))
    · exact ih _ _ _ _ _ hs ha
    · exact ih _ _ _ _ _ hs ha
  case call =>
    refine Post.bind Post.any fun _ _ => ?_
    try dsimp only
    split
    · exact Post.bind emitRtCall_clean fun ⟨_, _⟩ ⟨h, e⟩ => ih _ _ _ _ _ (hs.of e) (ha.append (Clean.one h))
    · have next {i s} (h : isAlloca i = false) (e : s.blocks = st.blocks) (l p k) :
          Post (lowerCodeCFG rt n l p (acc ++ [i]) s k) CleanSt := ih _ _ _ _ _ (hs.of e) (ha.append (Clean.one h))
      repeat' split
      · exact Post.bind emitRtCall_clean fun ⟨_, _⟩ ⟨h, e⟩ => next h (by exact e) _ _ _
      all_goals first
        | exact Post.none
        | exact next rfl rfl _ _ _
        | (refine next rfl ?_ _ _ _; simp only [LowerState.needExtern]; split <;> rfl)
        | (refine Post.bind (P := fun _ => False) Post.none fun _ h => h.elim)
        | (refine Post.bind (Post.some (P := fun r => isAlloca r.1 = false ∧ r.2.blocks = st.blocks) ⟨rfl, ?_⟩)
            fun ⟨_, _⟩ ⟨h, e⟩ => next h (by exact e) _ _ _
           first | rfl | (simp only [LowerState.needExtern]; split <;> rfl))
  case guard g fast fall =>
    refine Post.bind (lowerGuardCond_clean g st) fun ⟨_, _, _⟩ ⟨h, e⟩ => ?_
    refine Post.bind (ih _ _ _ _ _ (CleanSt.add (hs.of e) (ha.append h)) Clean.nil) fun _ h5 => ?_
    exact ih _ _ _ _ _ h5 Clean.nil
  case jp => exact Post.bind registerJP_clean fun _ e => ih _ _ _ _ _ (hs.of e) ha
  case jmp => exact Post.bind recordJump_clean fun ⟨_, _⟩ e => Post.some ((hs.of e).add ha)
  case cases alts d =>
    refine Post.bind Post.any fun ⟨sty, sop⟩ _ => ?_
    cases sty with
    | unit => exact Post.none
    | scalar s =>
      have key : ∀ (rem : Nat), rem ≤ n → ∀ (as : List (Alt Code)) (l : BlockLabel) (ph : List PhiNode) (is : List LLVMInstr)
          (cs : LowerState), CleanSt cs → Clean is →
          Post (lowerCodeCFG.emitScalarAlts rt d sop st.varTys st.varOps st.activeJps s (intWidthOfScalar s) rem l ph is cs as)
            CleanSt := by
        intro rem
        induction rem with
        | zero => intro _ as l ph is cs _ _; rw [lowerCodeCFG.emitScalarAlts]; exact Post.none
        | succ rf ihr =>
          intro hr as l ph is cs hcs his
          have ih' := IH rf (by omega)
          have ihr := ihr (by omega)
          rw [lowerCodeCFG.emitScalarAlts.eq_def]
          cases as with
          | nil =>
            dsimp only
            cases d with
            | none => exact Post.some (hcs.add his)
            | some c => exact ih' _ _ _ _ _ hcs his
          | cons a more =>
            dsimp only
            repeat' split
            all_goals
              refine Post.bind Post.any fun _ _ => ?_
              exact Post.bind (ih' _ _ _ _ _ (hcs.push (his.append (Clean.one rfl)) rfl) Clean.nil)
                fun _ h => ihr _ _ _ _ _ h Clean.nil
      exact key n (Nat.le_refl n) _ _ _ _ _ hs ha
    | obj =>
      refine Post.bind emitRtCall_clean fun ⟨_, _⟩ ⟨h1, e1⟩ => ?_
      refine Post.bind emitRtCall_clean fun ⟨_, _⟩ ⟨h2, e2⟩ => ?_
      have key : ∀ (r1 r2 r3 : RegName) (rem : Nat), rem ≤ n → ∀ (as : List (Alt Code)) (l : BlockLabel) (ph : List PhiNode)
          (is : List LLVMInstr) (cs : LowerState), CleanSt cs → Clean is →
          Post (lowerCodeCFG.emitObjAlts rt d sop st.varTys st.varOps st.activeJps r1 r2 r3 rem l ph is cs as) CleanSt := by
        intro r1 r2 r3 rem
        induction rem with
        | zero => intro _ as l ph is cs _ _; rw [lowerCodeCFG.emitObjAlts]; exact Post.none
        | succ rf ihr =>
          intro hr as l ph is cs hcs his
          have ih' := IH rf (by omega)
          have ihr := ihr (by omega)
          rw [lowerCodeCFG.emitObjAlts.eq_def]
          cases as with
          | nil =>
            dsimp only
            cases d with
            | none => exact Post.some (hcs.add his)
            | some c => exact ih' _ _ _ _ _ hcs his
          | cons a more =>
            have two {i j} (hi : isAlloca i = false) (hj : isAlloca j = false) : Clean [i, j] :=
              (Clean.one hi).append (Clean.one hj)
            dsimp only
            split
            · split
              · exact Post.none
              · refine Post.bind (ih' _ _ _ _ _ (hcs.push (his.append (two rfl rfl)) rfl) Clean.nil)
                  fun _ h => ihr _ _ _ _ _ h Clean.nil
            · exact Post.none
            · split
              · exact Post.none
              split
              · refine Post.bind (ih' _ _ _ _ _ (hcs.push (his.append (Clean.one rfl)) rfl) Clean.nil)
                  fun _ h => ihr _ _ _ _ _ h Clean.nil
              · refine Post.bind emitRtCall_clean fun ⟨_, s10⟩ ⟨h, e⟩ => ?_
                have h10 : CleanSt s10 := CleanSt.of (hcs.push (his.append (two rfl rfl)) rfl) e
                refine Post.bind (Post.forIn (I := fun r => CleanSt r.1 ∧ Clean r.2) ?_ _ _
                  ⟨CleanSt.push (h10.push (t := LowerState.addBlock _ _) (two h rfl) rfl) Clean.nil rfl, Clean.nil⟩) ?_
                · rintro _ ⟨_, _⟩ ⟨hs, hc⟩
                  exact Post.bind emitRtCall_clean fun ⟨_, _⟩ ⟨h, e⟩ => Post.some ⟨hs.of e, hc.append (Clean.one h)⟩
                · rintro ⟨_, _⟩ ⟨hs, hc⟩
                  refine Post.bind (Post.forIn (I := fun r => CleanSt r.1 ∧ Clean r.2.1) ?_ _ _ ⟨hs, hc⟩) ?_
                  · rintro _ ⟨_, _, _⟩ ⟨hs, hc⟩
                    refine Post.bind Post.any fun _ _ => ?_
                    exact Post.bind emitRtCall_clean fun ⟨_, _⟩ ⟨h, e⟩ => Post.some ⟨hs.of e, hc.append (Clean.one h)⟩
                  · rintro ⟨_, _, _⟩ ⟨hs, hc⟩
                    exact Post.bind (ih' _ _ _ _ _ hs hc) fun _ h => ihr _ _ _ _ _ h Clean.nil
      refine key _ _ _ n (Nat.le_refl n) _ _ _ _ _ (hs.of (e2.trans e1)) (ha.append ?_)
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> first | rfl | assumption

private theorem drain_clean (rt : LLVMType) : ∀ (b f : Nat) (st : LowerState), CleanSt st →
    Post (drainDeferredJPs rt b f st) CleanSt
  | 0, _, _, _ => by rw [drainDeferredJPs]; exact Post.none
  | b + 1, f, st, hs => by
    rw [drainDeferredJPs]
    split
    · exact Post.some hs
    · refine Post.bind (Post.forIn (I := CleanSt) ?_ _ _ hs) fun _ h => ?_
      · exact fun _ _ h => Post.some h
      exact Post.bind (lowerCodeCFG_clean _ _ _ _ _ _ _ h Clean.nil) fun _ h => drain_clean rt b f _ h

/-- **No function that the lowering emits has an `alloca`**, so a `musttail` call hands over no stack slot of ours. -/
theorem lowerDeclToFn_no_alloca {L E d fuel fn e} (h : lowerDeclToFn L d fuel E = some (fn, e))
    {b : LLVMBlock} (hb : b ∈ fn.blocks) {i : LLVMInstr} (hi : i ∈ b.body) : isAlloca i = false := by
  obtain ⟨g, hg, rfl⟩ := lowerDeclToFn_inv h
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
  have hm : ∀ is : List LLVMInstr, Clean is → Clean (markLast g b0.term is) := by
    have hs {m i} (h : isAlloca i = false) : isAlloca (setMust m i) = false := by cases i <;> first | rfl | exact h
    intro is hc
    induction is with
    | nil => exact hc
    | cons x xs ih =>
      have ih := ih fun i hi => hc i (List.mem_cons_of_mem _ hi)
      cases xs with
      | nil => exact Clean.one (hs (hc _ (List.mem_singleton.2 rfl)))
      | cons y ys => exact (Clean.one (hs (hc _ List.mem_cons_self))).append ih
  refine hm _ ?_ i hi
  suffices Post (lowerDeclToFnRaw L d fuel E) fun r => ∀ b ∈ r.1.blocks, Clean b.body from this _ hg b0 hb0
  unfold lowerDeclToFnRaw
  split
  · exact Post.none
  refine Post.bind (Post.forIn (I := fun r => CleanSt r.1) ?_ _ _ fun _ h => nomatch h) fun _ h => ?_
  · exact fun _ _ h => Post.some h
  refine Post.bind (lowerCodeCFG_clean _ _ _ _ _ _ _ h Clean.nil) fun _ h => ?_
  refine Post.bind (drain_clean _ _ _ _ h) fun s2 h => ?_
  refine Post.bind (P := fun bs => ∀ b ∈ bs, Clean b.body) ?_ fun bs h => Post.some ?_
  · unfold attachJPPhis
    refine Post.mapM (P := fun b : LLVMBlock => Clean b.body) fun b hb => ?_
    split
    · exact Post.some (h b hb)
    split
    · exact Post.none
    · exact Post.some (h b hb)
  · rw [applyLatchMarks_eq_map]
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    simp only [markOne]
    repeat' split
    all_goals exact h c hc

end LeanNative.Proofs.Lowering.LowerSim
