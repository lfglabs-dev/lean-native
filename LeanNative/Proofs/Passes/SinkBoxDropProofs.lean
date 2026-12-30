import LeanNative.Transform.SinkBoxDrop
import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Proofs.Passes.PerceusCancel

/-!
# Moving the drop of a known constructor cell preserves every result (`LeanNative.Proofs.Passes.SinkBoxDropProofs`)

`sinkDrop?` moves `rcDec x 1` over literals and primitives. A decrement only removes cells or
lowers their counts (`heapRcDec_cellSub`), so a primitive that succeeds after it gives the same
value before it, unless it reads a count (`evalPrimOp_cellSub`). The moved code reaches the same
heap at the allocation, so `sinkBoxDrop_passSound` keeps the postcondition itself, for every oracle
and every admission. The layout hints (`CellHint`) are not used here: they only choose which drops move.
-/

namespace LeanNative.Proofs.Passes.SinkBoxDropProofs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform.SinkBoxDrop LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

/-! ## A decrement only removes cells or lowers counts -/

/-- Every cell of `h'` is a cell of `h`, up to its count. -/
def CellSub (h h' : Heap) : Prop :=
  ∀ a o', h'.lookup? a = some o' → ∃ o, h.lookup? a = some o ∧
    o'.tag = o.tag ∧ o'.objs = o.objs ∧ o'.scalars = o.scalars

theorem cellSub_refl (h : Heap) : CellSub h h := fun _ o hl => ⟨o, hl, rfl, rfl, rfl⟩

theorem cellSub_trans {h1 h2 h3 : Heap} (h12 : CellSub h1 h2) (h23 : CellSub h2 h3) :
    CellSub h1 h3 := by
  intro a o3 hl
  obtain ⟨o2, hl2, t2, b2, s2⟩ := h23 a o3 hl
  obtain ⟨o1, hl1, t1, b1, s1⟩ := h12 a o2 hl2
  exact ⟨o1, hl1, t2.trans t1, b2.trans b1, s2.trans s1⟩

theorem cellSub_write {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) (r : Nat) :
    CellSub h (h.writeCell a { o with rc := r }) := by
  intro c o' hl'
  by_cases e : a = c
  · subst e
    simp only [Heap.writeCell, Heap.lookup?, List.find?_cons, beq_self_eq_true] at hl'
    split at hl'
    · cases hl'; exact ⟨o, hl, rfl, rfl, rfl⟩
    · cases hl'
  · rw [lookup_writeCell_ne _ _ e] at hl'; exact ⟨o', hl', rfl, rfl, rfl⟩

theorem cellSub_erase (h : Heap) (a : Addr) : CellSub h (h.eraseCell a) := by
  intro c o' hl'
  by_cases e : a = c
  · subst e; rw [lookup_eraseCell_self] at hl'; cases hl'
  · rw [lookup_eraseCell_ne _ e] at hl'; exact ⟨o', hl', rfl, rfl, rfl⟩

theorem heapRcDecList_cellSub_of (f : Nat)
    (hA : ∀ {h h' : Heap} {v : Val} {n : Nat}, heapRcDecAux f h v n = some h' → CellSub h h') :
    ∀ {vs : List Val} {h h' : Heap}, heapRcDecList f h vs = some h' → CellSub h h'
  | [], h, h', hL => by
    simp only [heapRcDecList, Option.some.injEq] at hL; subst hL; exact cellSub_refl h
  | v :: vs, h, h', hL => by
    simp only [heapRcDecList] at hL
    cases h1 : heapRcDecAux f h v 1 with
    | none => simp [h1] at hL
    | some h1' =>
      simp only [h1, Option.bind_eq_bind, Option.bind_some] at hL
      exact cellSub_trans (hA h1) (heapRcDecList_cellSub_of f hA hL)

theorem heapRcDecAux_cellSub : ∀ (f : Nat) {h h' : Heap} {v : Val} {n : Nat},
    heapRcDecAux f h v n = some h' → CellSub h h'
  | f, h, h', v, 0, hD => by
    simp only [heapRcDecAux] at hD
    split at hD
    · cases hD; exact cellSub_refl h
    · cases hD
  | f, h, h', .word _ _, k + 1, hD => by
    simp only [heapRcDecAux, Option.some.injEq] at hD; subst hD; exact cellSub_refl h
  | f, h, h', .imm _, k + 1, hD => by
    simp only [heapRcDecAux, Option.some.injEq] at hD; subst hD; exact cellSub_refl h
  | f, h, h', .unit, k + 1, hD => by
    simp only [heapRcDecAux, Option.some.injEq] at hD; subst hD; exact cellSub_refl h
  | f, h, h', .ptr a, k + 1, hD => by
    simp only [heapRcDecAux] at hD
    cases hl : h.lookup? a with
    | none => simp [hl] at hD
    | some o =>
      simp only [hl, Option.bind_eq_bind, Option.bind_some] at hD
      by_cases hp : o.pers = true
      · rw [if_pos hp] at hD; cases hD; exact cellSub_refl h
      rw [if_neg hp] at hD
      by_cases h1 : o.rc < k + 1
      · simp [h1] at hD
      · by_cases h2 : k + 1 < o.rc
        · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hD
          subst hD; exact cellSub_write hl _
        · simp only [h1, h2, ↓reduceIte] at hD
          cases f with
          | zero => simp at hD
          | succ f' =>
            simp only at hD
            exact cellSub_trans (cellSub_erase h a)
              (heapRcDecList_cellSub_of f' (heapRcDecAux_cellSub f') hD)

theorem heapRcDec_cellSub {h h' : Heap} {v : Val} {n : Nat} (hD : heapRcDec h v n = some h') :
    CellSub h h' := heapRcDecAux_cellSub _ hD

/-- A primitive that succeeds in the smaller heap gives the same value in the larger one. -/
theorem evalPrimOp_cellSub {op : PrimOp} (hne : op ≠ .isShared) {h h' : Heap} (hC : CellSub h h')
    {args : List Val} {v : Val} (he : evalPrimOp op args h' = some v) :
    evalPrimOp op args h = some v := by
  by_cases hp : NoPtr args
  · rw [evalPrimOp_noPtr_indep op args h h' hp]; exact he
  · match args with
    | [] => exact absurd (fun _ h => absurd h List.not_mem_nil) hp
    | _ :: _ :: _ => exact absurd (evalPrimOp_long_noPtr he (by simp)) hp
    | [.word _ _] => exact absurd (fun _ h => by simp at h) hp
    | [.imm _] => exact absurd (fun _ h => by simp at h) hp
    | [.unit] => exact absurd (fun _ h => by simp at h) hp
    | [.ptr a] =>
      cases hl' : h'.lookup? a with
      | none => cases op <;> simp [evalPrimOp, valWellFormed, Heap.isLive, hl'] at he
      | some o' =>
        obtain ⟨⟨r, t, os, ss⟩, hl, ht, ho, hs⟩ := hC a o' hl'
        obtain ⟨r', t', os', ss'⟩ := o'
        dsimp only at ht ho hs
        subst ht ho hs
        cases op <;> first
          | exact absurd rfl hne
          | (simp only [evalPrimOp, valWellFormed, Heap.isLive, hl', hl] at he ⊢; exact he)

/-! ## The moved drop -/

/-- From the heap before the decrement, the moved code reaches everything the original reaches. -/
theorem sink_sim {prog : ProgEnv} {js : JPEnv} {h₀ : CellHint} {x : VarId} {v : Val} {Q : Val → Heap → Prop} :
    ∀ {c c' : Code} {e : VarEnv} {h h' : Heap}, sinkDrop? h₀ x c = some c' → e.lookup? x = some v →
      heapRcDec h v 1 = some h' → OmniEval prog e js h' c Q → OmniEval prog e js h c' Q
  | .letLit d t l k, c', e, h, h', hs, hl, hD, he => by
    simp only [sinkDrop?_eqs] at hs
    split at hs
    · cases hs
    · rename_i hd
      obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.1 hs
      cases he with
      | letLit he =>
        have hx : x ≠ d := fun e => hd (by simp [e])
        exact .letLit (sink_sim hk (by rw [lookup_bind]; simpa [hx] using hl) hD he)
  | .letOp d t op args k, c', e, h, h', hs, hl, hD, he => by
    simp only [sinkDrop?_eqs] at hs
    split at hs
    · cases hs
    · rename_i hd
      simp only [Bool.or_eq_true, not_or] at hd
      obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.1 hs
      cases he with
      | letOp ha hv he =>
        have hx : x ≠ d := fun e => hd.1 (by simp [e])
        refine .letOp ha (evalPrimOp_cellSub (fun e => hd.2 (by subst e; rfl))
          (heapRcDec_cellSub hD) hv) (sink_sim hk (by rw [lookup_bind]; simpa [hx] using hl) hD he)
  | .alloc d tag objs scs k, c', e, h, h', hs, hl, hD, he => by
    simp only [sinkDrop?_eqs] at hs
    split at hs
    · cases hs; exact .rcDec hl hD he
    · cases hs
  | .reuse _ _ _ _ _ _, _, _, _, _, hs, _, _, _ | .rcInc _ _ _, _, _, _, _, hs, _, _, _
  | .rcDec _ _ _, _, _, _, _, hs, _, _, _ | .call _ _ _ _ _, _, _, _, _, hs, _, _, _
  | .cases _ _ _, _, _, _, _, hs, _, _, _ | .jp _ _ _ _, _, _, _, _, hs, _, _, _
  | .jmp _ _, _, _, _, _, hs, _, _, _ | .guard _ _ _, _, _, _, _, hs, _, _, _
  | .ret _, _, _, _, _, hs, _, _, _ | .unreachable, _, _, _, _, hs, _, _, _ => by
    simp [sinkDrop?_eqs] at hs

/-! ## The whole program -/

mutual
def Entry : JPEntry → JPEntry → Prop
  | .mk i ps e js b, .mk i' ps' o ks b' =>
    i = i' ∧ ps = ps' ∧ e = o ∧ Stack js ks ∧ ∃ bs, b' = sinkCode bs b
def Stack : JPEnv → JPEnv → Prop
  | [], [] => True
  | r :: rs, s :: ss => Entry r s ∧ Stack rs ss
  | _, _ => False
end

theorem sameId {r s : JPEntry} (a : Entry r s) : r.id = s.id := by
  cases r; cases s; exact a.1

theorem filterStack (i : JoinPointId) : ∀ {js ks : JPEnv}, Stack js ks →
    Stack (js.filter (·.id != i)) (ks.filter (·.id != i))
  | [], [], _ => trivial
  | r :: rs, s :: ss, a => by
    simp only [List.filter_cons, sameId (show Entry r s from a.1)]
    split
    · exact ⟨a.1, filterStack i a.2⟩
    · exact filterStack i a.2
  | [], _ :: _, a | _ :: _, [], a => a.elim

theorem findStack (i : JoinPointId) : ∀ {js ks : JPEnv} {r : JPEntry}, Stack js ks →
    js.find? (·.id == i) = some r → ∃ s, ks.find? (·.id == i) = some s ∧ Entry r s
  | [], _, _, _, h => by cases h
  | r :: rs, s :: ss, _, a, h => by
    rw [List.find?_cons] at h
    rw [List.find?_cons, ← sameId (show Entry r s from a.1)]
    split at h
    · cases h; exact ⟨_, rfl, a.1⟩
    · exact findStack i a.2 h
  | _ :: _, [], _, a, _ => a.elim

theorem findDecl (m : Module) (fn : String) :
    (runModule m).decls.find? (·.name == fn) = (m.decls.find? (·.name == fn)).map runDecl := by
  unfold runModule
  rw [List.find?_map]; rfl

theorem branchSim {v : Val} {h : Heap} {e e' : VarEnv} {as : List (Alt Code)} {df : Option Code}
    {b : Code} (bs : Boxes) (hm : matchCases v h e as df = some (e', b)) :
    ∃ bs', matchCases v h e (sinkAlts bs as) (sinkOpt bs df) = some (e', sinkCode bs' b) := by
  induction as with
  | nil => cases df <;> cases hm; exact ⟨bs, rfl⟩
  | cons alt as ih =>
    cases alt with
    | litAlt l body =>
      simp only [sinkAlts, matchCases] at hm ⊢
      split at hm
      · rename_i hit
        rw [ite_eq_left hit]
        cases hm
        exact ⟨bs, rfl⟩
      · rename_i miss; rw [ite_eq_right miss]; exact ih hm
    | ctorAlt t os ss body =>
      cases v <;> simp only [sinkAlts, matchCases] at hm ⊢
      all_goals repeat' first | split at hm | contradiction
      all_goals simp_all only [↓reduceIte, reduceCtorEq, Option.some.injEq, Prod.mk.injEq]
      all_goals first | exact ih hm | skip
      all_goals obtain ⟨rfl, rfl⟩ := hm; exact ⟨_, trivial, rfl⟩

variable {ext : ExtOracle} {m : Module} {e : VarEnv} {js : JPEnv} {h : Heap} {Q : Val → Heap → Prop}

theorem code_sim {c : Code} (he : OmniEval (progOf ext m) e js h c Q) :
    ∀ bs ks, Stack js ks → OmniEval (progOf ext (runModule m)) e ks h (sinkCode bs c) Q := by
  induction he <;> intro bs ks j <;> rw [sinkCode]
  case ret hx hw hq => exact .ret hx hw hq
  case letLit ih => exact .letLit (ih _ _ j)
  case letOp ha hv _ ih => exact .letOp ha hv (ih _ _ j)
  case alloc ha hs hh _ ih => exact .alloc ha hs hh (ih _ _ j)
  case reuse hx ha hs hh _ ih => exact .reuse hx ha hs hh (ih _ _ j)
  case rcInc hx hh _ ih => exact .rcInc hx hh (ih _ _ j)
  case rcDec hx hh _ ih =>
    dsimp only
    split
    · rename_i hc
      obtain rfl : _ = 1 := by simpa using hc
      cases lookupHint? bs _ with
      | none => exact .rcDec hx hh (ih _ _ j)
      | some h₀ =>
        dsimp only
        cases hs : sinkDrop? h₀ _ (sinkCode bs _) with
        | none => exact .rcDec hx hh (ih _ _ j)
        | some c' => dsimp only [Option.getD]; exact sink_sim hs hx hh (ih _ _ j)
    · exact .rcDec hx hh (ih _ _ j)
  case callInternal ha hd hp _ _ ib ik =>
    refine .callInternal (d := runDecl _) ha ((findDecl m _).trans
      (congrArg (Option.map runDecl) hd)) hp (ib _ [] trivial) ?_
    exact fun v h q => ik v h q _ _ j
  case callExtern ha hd hx _ ik =>
    refine .callExtern ha ((findDecl m _).trans (congrArg (Option.map runDecl) hd)) hx ?_
    exact fun v h q => ik v h q _ _ j
  case cases hx hm _ ih =>
    obtain ⟨_, hm'⟩ := branchSim bs hm
    exact .cases hx hm' (ih _ _ j)
  case jp ih => exact .jp (ih _ _ ⟨⟨rfl, rfl, rfl, j, _, rfl⟩, filterStack _ j⟩)
  case jmp ha hj hp _ ih =>
    obtain ⟨⟨i, ps, cap, cj, body⟩, hf, hr⟩ := findStack _ j hj
    have entry := hr
    simp only [Entry] at hr
    obtain ⟨rfl, rfl, rfl, jc, us, rfl⟩ := hr
    exact .jmp ha hf hp (ih us _ ⟨entry, filterStack _ jc⟩)
  case guardTrue hg _ ih => exact .guardTrue hg (ih _ _ j)
  case guardFalse hg _ ih => exact .guardFalse hg (ih _ _ j)

/-- **Moving drops of known constructor cells is sound** for every oracle, admission and module. -/
theorem sinkBoxDrop_passSound (ext : ExtOracle) (Adm : DeclAdmitted) :
    PassSound ext Adm (fun _ => True) runModule := by
  intro m _
  refine ⟨trivial, fun fn d hd => ⟨runDecl d, by rw [findDecl, hd]; rfl, rfl, ?_⟩⟩
  intro roots env h Q _ _ he
  exact code_sim he _ [] trivial

/-! ## Planted fault: moving the drop over a reference-count test -/

/-- `x9 := 7; x0 := box x9; inc x0;` then the drop of `x0` before (`false`) or after (`true`)
    `x1 := isShared x0`. -/
def sharedModule (late : Bool) : Module :=
  { moduleName := "shared", decls := [{
      name := "f", params := [], retTy := .scalar .i8
      body := .letLit 9 (.scalar .i64) (.word .i64 7) <| .alloc 0 0 [] [(9, .i64)] <| .rcInc 0 1 <|
        if late then .letOp 1 (.scalar .i8) .isShared [0] (.rcDec 0 1 (.ret 1))
        else .rcDec 0 1 (.letOp 1 (.scalar .i8) .isShared [0] (.ret 1)) }] }

/-- The pass does not make this move. -/
theorem sharedModule_unchanged : runModule (sharedModule false) = sharedModule false := rfl

/-- The move changes the answer from 0 to 1, for every oracle. -/
theorem sink_over_isShared_not_modRefines (ext : ExtOracle) :
    ¬ ModRefines ext (fun _ _ _ _ _ => True) (sharedModule false) (sharedModule true) := by
  intro hM
  obtain ⟨d', hd', -, hRef⟩ := hM "f" _ rfl
  cases hd'
  let q : Val → Heap → Prop := fun v h => denote h v = some (.word .i8 0)
  have hq : ObsClosed [] q := by
    intro v1 h1 v2 h2 he hq
    have := congrArg Prod.fst he
    simp only [observe] at this
    show denote h2 v2 = _
    rw [← this]; exact hq
  have hE : OmniEval (progOf ext (sharedModule false)) [] [] {} ((sharedModule false).decls.head!).body q := by
    refine .letLit (.alloc rfl rfl rfl (.rcInc rfl rfl (.rcDec rfl
      (by simp [heapRcDec, heapRcDecAux, Heap.lookup?, Heap.writeCell]; rfl) (.letOp rfl rfl ?_))))
    exact .ret rfl rfl (by simp [q, denote, denoteAux]; rfl)
  have hO := hRef [] [] {} q trivial hq hE
  cases hO with
  | letLit hO => cases hO with
    | alloc a b c hO => cases a; cases b; cases c; cases hO with
      | rcInc a b hO => cases a; cases b; cases hO with
        | letOp a b hO => cases a; cases b; cases hO with
          | rcDec a b hO => cases hO with
            | ret a _ hv =>
              cases a
              simp [q, denote, denoteAux] at hv
              exact absurd hv (by decide)

end LeanNative.Proofs.Passes.SinkBoxDropProofs
