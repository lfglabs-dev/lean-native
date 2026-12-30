import LeanNative.Proofs.Passes.UnboxSimAlloc

/-!
# UnboxScalarTuple: an increment and its later drop cancel (`LeanNative.Proofs.Passes.UnboxSettle`)

When a tuple goes away, the increment of a projected field and the drop of the same field are
left. `drop_pair`: the code without both runs from the heap in which the count was never raised
(`Owed`). `incStep_sound` and `settle_sound` carry this to the two functions of the pass, with
postcondition `Lift n₀ (idBelow h.nextAddr) Q`: the heaps differ only in the order of the cells.
`settle_uses`: the same variables stay in use.
-/

namespace LeanNative.Proofs.Passes.UnboxSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.UnboxScalarTuple
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.UnboxElim
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

/-! ## Variables in use -/

mutual
/-- A use that the bounded search finds is a use. -/
theorem seek_uses {x : VarId} : ∀ (c : Code) (w : Nat), (seek x w c).1 = true → c.usesVar x = true
  | .letLit d _ _ k, w, h => by
    have := @seek_uses x k (w - 1)
    simp only [seek_eqs] at h; simp only [Code.usesVar]; grind
  | .letOp d _ _ args k, w, h | .call d _ _ args k, w, h => by
    have := @seek_uses x k (w - 1 - (args.take w).length)
    have := @contains_of_take x w args
    simp only [seek_eqs] at h; simp only [Code.usesVar]; grind
  | .alloc d _ os ss k, w, h | .reuse d _ _ os ss k, w, h => by
    have := @seek_uses x k (w - 1 - (os.take w).length - (ss.take w).length)
    have := @contains_of_take x w os
    have := @any_of_take x w ss
    simp only [seek_eqs] at h; simp only [Code.usesVar]; grind
  | .rcInc _ _ k, w, h | .rcDec _ _ k, w, h => by
    have := @seek_uses x k (w - 1)
    simp only [seek_eqs] at h; simp only [Code.usesVar]; grind
  | .cases _ as df, w, h => by
    have h1 := @seekAlts_uses x as (w - 1)
    have h2 := @seekOpt_uses x df (seekAlts x (w - 1) as).2
    simp only [seek_eqs] at h
    cases df <;> simp only [Code.usesVar] at h2 ⊢ <;> grind
  | .jp _ ps b k, w, h => by
    have := @seek_uses x b (w - 1 - ps.length)
    have := @seek_uses x k
    simp only [seek_eqs] at h; simp only [Code.usesVar]; grind
  | .jmp _ args, w, h => contains_of_take h
  | .guard c f r, w, h => by
    have := @seekCond_uses x c (w - 1)
    have := @seek_uses x f
    have := @seek_uses x r
    simp only [seek_eqs] at h; simp only [Code.usesVar]; grind
  | .ret _, w, h => by simp only [seek_eqs] at h; simp only [Code.usesVar]; grind
  | .unreachable, _, h => by simp [seek_eqs] at h
theorem seekAlts_uses {x : VarId} : ∀ (as : List (Alt Code)) (w : Nat), (seekAlts x w as).1 = true →
    Code.usesVarAltList x as = true
  | [], _, h => by simp [seekAlts_eqs] at h
  | .litAlt _ b :: as, w, h => by
    have := @seek_uses x b (w - 1)
    have := @seekAlts_uses x as
    simp only [seekAlts_eqs] at h; simp only [Code.usesVarAltList, Code.usesVarAlt]; grind
  | .ctorAlt _ os ss b :: as, w, h => by
    have := @seek_uses x b (w - 1 - os.length - ss.length)
    have := @seekAlts_uses x as
    simp only [seekAlts_eqs] at h; simp only [Code.usesVarAltList, Code.usesVarAlt]; grind
theorem seekOpt_uses {x : VarId} : ∀ (df : Option Code) (w : Nat), (seekOpt x w df).1 = true →
    (match df with | some d => d.usesVar x | none => false) = true
  | none, _, h => by simp [seekAlts_eqs] at h
  | some b, w, h => seek_uses b w h
end

/-- What `dropPair?` deletes. The proofs below use only this relation, never the bounds of the search. -/
def Pair (x : VarId) : Code → Code → Prop
  | .rcDec y n k, c' => y = x ∧ n = 1 ∧ k.usesVar x = true ∧ c' = k
  | .letLit d t l k, c' => d ≠ x ∧ ∃ k', Pair x k k' ∧ c' = .letLit d t l k'
  | .letOp d t op args k, c' => d ≠ x ∧ (op == .isShared) = false ∧ ∃ k', Pair x k k' ∧ c' = .letOp d t op args k'
  | .rcInc y n k, c' => ∃ k', Pair x k k' ∧ c' = .rcInc y n k'
  | _, _ => False

/-- Induction along the steps that the search passes. -/
@[elab_as_elim]
theorem Pair.ind {x : VarId} {P : ∀ c c', Pair x c c' → Prop}
    (here : ∀ {k} (h : k.usesVar x = true), P (.rcDec x 1 k) k (by simpa [Pair] using h))
    (letLit : ∀ {d t l k k'} (h : d ≠ x) (p : Pair x k k'), P k k' p →
      P (.letLit d t l k) (.letLit d t l k') (by simpa [Pair] using ⟨h, p⟩))
    (letOp : ∀ {d t op args k k'} (h : d ≠ x) (hs : (op == .isShared) = false) (p : Pair x k k'), P k k' p →
      P (.letOp d t op args k) (.letOp d t op args k') (by simpa [Pair] using ⟨h, by simpa using hs, p⟩))
    (rcInc : ∀ {y n k k'} (p : Pair x k k'), P k k' p →
      P (.rcInc y n k) (.rcInc y n k') (by simpa [Pair] using p)) :
    ∀ {c c' : Code} (p : Pair x c c'), P c c' p
  | .rcDec _ _ _, _, p => by
    have q := p; simp only [Pair] at q; obtain ⟨rfl, rfl, h, rfl⟩ := q; exact here h
  | .letLit _ _ _ _, _, p => by
    have q := p; simp only [Pair] at q; obtain ⟨h, _, q, rfl⟩ := q
    exact letLit h q (Pair.ind here letLit letOp rcInc q)
  | .letOp _ _ _ _ _, _, p => by
    have q := p; simp only [Pair] at q; obtain ⟨h, hs, _, q, rfl⟩ := q
    exact letOp h hs q (Pair.ind here letLit letOp rcInc q)
  | .rcInc _ _ _, _, p => by
    have q := p; simp only [Pair] at q; obtain ⟨_, q, rfl⟩ := q
    exact rcInc q (Pair.ind here letLit letOp rcInc q)
  | .ret _, _, p | .unreachable, _, p | .jmp _ _, _, p | .alloc .., _, p | .reuse .., _, p | .call .., _, p
  | .cases .., _, p | .jp .., _, p | .guard .., _, p => by simp [Pair] at p

theorem dropPair_pair {x : VarId} : ∀ (c : Code) (w : Nat) {c' : Code}, (dropPair? x w c).1 = some c' → Pair x c c'
  | .rcDec z n k, w+1, c', e => by
    simp only [pair_eqs] at e
    split at e
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      dsimp only at e
      split at e
      · rename_i u; cases e; simpa only [Pair, true_and, and_true] using seek_uses _ _ u
      · cases e
    · cases e
  | .letLit d _ _ k, w+1, c', e => by
    simp only [pair_eqs] at e
    split at e
    · cases e
    · rename_i h
      obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp e
      simp only [Pair]; exact ⟨by simpa using h, k', dropPair_pair k w hk, rfl⟩
  | .letOp d _ _ _ k, w+1, c', e => by
    simp only [pair_eqs] at e
    split at e
    · cases e
    · rename_i h
      obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp e
      simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at h
      simp only [Pair]; exact ⟨h.1, h.2, k', dropPair_pair k w hk, rfl⟩
  | .rcInc z n k, w+1, c', e => by
    simp only [pair_eqs] at e
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp e
    simp only [Pair]; exact ⟨k', dropPair_pair k w hk, rfl⟩
  | .rcDec .., 0, _, e | .letLit .., 0, _, e | .letOp .., 0, _, e | .rcInc .., 0, _, e => by simp [pair_eqs] at e
  | .ret _, w, _, e | .unreachable, w, _, e | .jmp _ _, w, _, e | .alloc .., w, _, e | .reuse .., w, _, e
  | .call .., w, _, e | .cases .., w, _, e | .jp .., w, _, e | .guard .., w, _, e => by
    cases w <;> simp [pair_eqs] at e

theorem Pair.uses {x : VarId} {c c' : Code} (p : Pair x c c') :
    c'.usesVar x = true ∧ ∀ y, c'.usesVar y = (Code.rcInc x 1 c).usesVar y := by
  have : c'.usesVar x = true ∧ ∀ y, c'.usesVar y = c.usesVar y := by
    induction p using Pair.ind with
    | here h =>
      refine ⟨h, fun y => ?_⟩
      by_cases hy : x = y
      · subst hy; simp [Code.usesVar, h]
      · simp [Code.usesVar, hy]
    | letLit h _ ih => exact ⟨by simp [Code.usesVar, h, ih.1], fun y => by simp only [Code.usesVar, ih.2]⟩
    | letOp h _ _ ih => exact ⟨by simp [Code.usesVar, h, ih.1], fun y => by simp only [Code.usesVar, ih.2]⟩
    | rcInc _ ih => exact ⟨by simp [Code.usesVar, ih.1], fun y => by simp only [Code.usesVar, ih.2]⟩
  refine ⟨this.1, fun y => ?_⟩
  by_cases hy : x = y
  · subst hy; simp [Code.usesVar, this.1]
  · simp [Code.usesVar, hy, this.2]

theorem settle_uses : ∀ (w : Nat) (c : Code) (y : VarId), (settle w c).1.usesVar y = c.usesVar y
  | w+1, .rcInc x n k, y => by
    have inner : (Code.rcInc x n (settle w k).1).usesVar y = (Code.rcInc x n k).usesVar y := by
      simp only [Code.usesVar, settle_uses w k]
    simp only [settle_eq]
    split
    · split
      · rename_i k' e
        rw [settle_uses w k', (dropPair_pair _ _ e).uses.2, ← inner]; simp only [Code.usesVar]
      · exact inner
    · exact inner
  | 0, _, _ => by simp [settle]
  | _+1, .ret _, _ | _+1, .unreachable, _ | _+1, .jmp _ _, _ | _+1, .alloc .., _ | _+1, .reuse .., _
  | _+1, .rcDec .., _ | _+1, .letLit .., _ | _+1, .letOp .., _ | _+1, .call .., _ | _+1, .cases .., _
  | _+1, .jp .., _ | _+1, .guard .., _ => by simp only [settle]

theorem incStep_uses (x : VarId) (n : Nat) (k : Code) (y : VarId) :
    (incStep x n k).1.usesVar y = (Code.rcInc x n k).usesVar y := by
  simp only [incStep_eq]
  split
  · split
    · rename_i k' e
      rw [settle_uses, (dropPair_pair _ _ e).uses.2]; simp only [Code.usesVar]
    · rfl
  · rfl

/-! ## The heap in which the count was never raised -/

/-- `h1` is `h2` with one more reference to `v`. A cell marked persistent counts none. -/
def Owed (v : Val) (h1 h2 : Heap) : Prop :=
  match v with
  | .ptr a => h1.nextAddr = h2.nextAddr ∧ (∀ b, b ≠ a → h1.lookup? b = h2.lookup? b) ∧
      (∃ o, h2.lookup? a = some o ∧ h1.lookup? a = some { o with rc := o.rc + if o.pers then 0 else 1 }) ∧
      CellsPos h1 ∧ KeysNodup h1
  | _ => h1 = h2

theorem owed_op {v : Val} {h1 h2 : Heap} (O : Owed v h1 h2) {op : PrimOp} {args : List Val} {r : Val}
    (hop : (op == .isShared) = false) (he : evalPrimOp op args h1 = some r) :
    evalPrimOp op args h2 = some r := by
  cases v with
  | ptr a =>
    obtain ⟨-, hne, ⟨o, h2a, h1a⟩, -⟩ := O
    by_cases hp : NoPtr args
    · rwa [evalPrimOp_noPtr_indep op args h2 h1 hp]
    · match args, he with
      | [], _ => exact absurd (fun _ h => absurd h List.not_mem_nil) hp
      | _ :: _ :: _, he => exact absurd (evalPrimOp_long_noPtr he (by simp)) hp
      | [.word _ _], _ | [.imm _], _ | [.unit], _ => exact absurd (fun _ h => by simp at h) hp
      | [.ptr b], he =>
        by_cases hb : b = a
        · subst hb
          cases op
          case isShared => exact absurd hop (by decide)
          all_goals simp only [evalPrimOp, valWellFormed, Heap.isLive, h1a, h2a] at he ⊢
          all_goals exact he
        · rwa [← evalPrimOp_ptr_lookup op (hne b hb)]
  | word _ _ | imm _ | unit => exact (show h1 = h2 from O) ▸ he

theorem owed_inc {v w : Val} {h1 h2 h1' : Heap} (O : Owed v h1 h2) {n : Nat}
    (hi : heapRcInc h1 w n = some h1') : ∃ h2', heapRcInc h2 w n = some h2' ∧ Owed v h1' h2' := by
  cases v with
  | ptr a =>
    obtain ⟨hn, hne, ⟨o, h2a, h1a⟩, hp, hk⟩ := O
    unfold heapRcInc at hi ⊢
    by_cases h0 : (n == 0) = true
    · simp only [h0, ↓reduceIte] at hi ⊢
      split at hi
      · rename_i hw
        cases hi
        refine ⟨h2, ?_, hn, hne, ⟨o, h2a, h1a⟩, hp, hk⟩
        have : valWellFormed h2 w = true := by
          cases w with
          | ptr b =>
            by_cases hb : b = a
            · subst hb; simp [valWellFormed, Heap.isLive, h2a]
            · simpa [valWellFormed, Heap.isLive, hne b hb] using hw
          | word _ _ | imm _ | unit => rfl
        simp [this]
      · cases hi
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hi ⊢
      have h0' : n ≠ 0 := fun e => h0 (by simp [e])
      cases w with
      | ptr b =>
        dsimp only at hi ⊢
        by_cases hb : b = a
        · subst hb
          have hle := Heap.lookup?_minRc h2a
          simp only [h1a, h2a] at hi ⊢
          by_cases hpo : o.pers = true
          · rw [if_pos hpo] at hi ⊢
            cases hi; exact ⟨h2, rfl, hn, hne, ⟨o, h2a, h1a⟩, hp, hk⟩
          rw [if_neg hpo] at hi ⊢
          cases hi
          have hr : (o.rc + if o.pers then 0 else 1) = o.rc + 1 := by rw [if_neg hpo]
          refine ⟨_, rfl, hn, fun c hc => ?_, ⟨{ o with rc := o.rc + n }, ?_, ?_⟩, ?_, ?_⟩
          · rw [lookup_writeCell_ne _ _ (Ne.symm hc), lookup_writeCell_ne _ _ (Ne.symm hc)]; exact hne c hc
          · exact lookup_writeCell_self _ _ _ (Nat.le_trans (m := o.rc) hle (Nat.le_add_right _ _))
          · rw [lookup_writeCell_self _ _ _ (by exact Nat.le_trans (m := o.rc) hle (by show o.rc ≤ (o.rc + if o.pers then 0 else 1) + n; omega))]
            simp only [Option.some.injEq, HeapObj.mk.injEq, and_self, and_true]; omega
          · exact cellsPos_writeCell hp b (Nat.le_trans (m := o.rc) hle (by show o.rc ≤ (o.rc + if o.pers then 0 else 1) + n; omega))
          · exact keysNodup_writeCell hk b _
        · rw [← hne b hb]
          split at hi
          · cases hi
          · rename_i ob hob
            have hle := Heap.lookup?_minRc hob
            by_cases hpo : ob.pers = true
            · rw [if_pos hpo] at hi
              cases hi; exact ⟨h2, by simp only [hpo, ↓reduceIte], hn, hne, ⟨o, h2a, h1a⟩, hp, hk⟩
            rw [if_neg hpo] at hi
            cases hi
            simp only [if_neg hpo, Option.some.injEq, exists_eq_left']
            refine ⟨hn, fun c hc => ?_, ⟨o, ?_, ?_⟩, ?_, ?_⟩
            · by_cases hcb : b = c
              · subst hcb
                rw [lookup_writeCell_self _ _ _ (by exact Nat.le_trans (m := ob.rc) hle (Nat.le_add_right _ _)),
                  lookup_writeCell_self _ _ _ (by exact Nat.le_trans (m := ob.rc) hle (Nat.le_add_right _ _))]
              · rw [lookup_writeCell_ne _ _ hcb, lookup_writeCell_ne _ _ hcb]; exact hne c hc
            · rw [lookup_writeCell_ne _ _ hb]; exact h2a
            · rw [lookup_writeCell_ne _ _ hb]; exact h1a
            · exact cellsPos_writeCell hp b (Nat.le_trans (m := ob.rc) hle (Nat.le_add_right _ _))
            · exact keysNodup_writeCell hk b _
      | word _ _ | imm _ | unit => cases hi; exact ⟨h2, rfl, hn, hne, ⟨o, h2a, h1a⟩, hp, hk⟩
  | word _ _ | imm _ | unit =>
    have e : h1 = h2 := O
    subst e; exact ⟨h1', hi, rfl⟩

theorem owed_of_inc {v : Val} {h h1 : Heap} (hp : CellsPos h) (hk : KeysNodup h)
    (hi : heapRcInc h v 1 = some h1) : Owed v h1 h := by
  cases v with
  | ptr a =>
    simp only [heapRcInc, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hi
    split at hi
    · cases hi
    · rename_i o ho
      have hle := Heap.lookup?_minRc ho
      by_cases hpo : o.pers = true
      · rw [if_pos hpo] at hi; cases hi
        exact ⟨rfl, fun _ _ => rfl, ⟨o, ho, by rw [if_pos hpo]; exact ho⟩, hp, hk⟩
      rw [if_neg hpo] at hi; cases hi
      refine ⟨rfl, fun b hb => lookup_writeCell_ne _ _ (Ne.symm hb), ⟨o, ho, ?_⟩, ?_, ?_⟩
      · rw [if_neg hpo]
        exact lookup_writeCell_self _ _ _ (Nat.le_trans (m := o.rc) hle (Nat.le_add_right _ _))
      · exact cellsPos_writeCell hp a (Nat.le_trans (m := o.rc) hle (Nat.le_add_right _ _))
      · exact keysNodup_writeCell hk a _
  | word _ _ | imm _ | unit => simpa [heapRcInc, Owed, eq_comm] using hi

theorem heapRel_lookup_congr {n₀ : Nat} {ρ : AMap} {h h' hO : Heap} (H : HeapRel n₀ ρ h hO)
    (hl : ∀ b, h'.lookup? b = h.lookup? b) (hn : h'.nextAddr = h.nextAddr) (hp : CellsPos h')
    (hk : KeysNodup h') : HeapRel n₀ ρ h' hO := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -, a10, -, a12⟩ := H
  refine ⟨a1, a2, hn ▸ a3, a4, fun a b h => hn ▸ a5 a b h, fun a h => a6 a ?_, a7,
    fun a b h => hl a ▸ a8 a b h, hp, a10, hk, a12⟩
  simpa only [Heap.isLive, hl] using h

/-- Dropping the owed reference gives back the heap without it. -/
theorem owed_dec {n₀ : Nat} {ρ : AMap} {v : Val} {h1 h2 h' : Heap} (O : Owed v h1 h2)
    (H : HeapRel n₀ ρ h2 h2) (hd : heapRcDec h1 v 1 = some h') : HeapRel n₀ ρ h' h2 := by
  cases v with
  | ptr a =>
    obtain ⟨hn, hne, ⟨o, h2a, h1a⟩, hp, hk⟩ := O
    have ho : 1 ≤ o.rc := lookup_rc_pos h2a
    unfold heapRcDec at hd
    rw [show (1 : Nat) = 0 + 1 from rfl, heapRcDecAux.eq_def] at hd
    simp only [h1a, Option.bind_eq_bind, Option.bind_some] at hd
    by_cases hpo : o.pers = true
    · rw [if_pos hpo] at hd; cases hd
      refine heapRel_lookup_congr H (fun b => ?_) hn hp hk
      by_cases hb : b = a
      · subst hb; rw [h1a, h2a, if_pos hpo]; rfl
      · exact hne b hb
    rw [if_neg hpo, if_neg hpo, ite_eq_right (by omega), ite_eq_left (by omega)] at hd
    cases hd
    have hle : o.minRc ≤ o.rc + 1 - (0 + 1) := Heap.lookup?_minRc h2a
    refine heapRel_lookup_congr H (fun b => ?_) hn (cellsPos_writeCell hp a hle)
      (keysNodup_writeCell hk a _)
    by_cases hb : a = b
    · subst hb
      rw [lookup_writeCell_self _ _ _ (by exact hle), h2a]
      simp
    · rw [lookup_writeCell_ne _ _ hb]; exact hne b (Ne.symm hb)
  | word _ _ | imm _ | unit =>
    have e : h1 = h2 := O
    subst e
    unfold heapRcDec at hd
    simp only [heapRcDecAux, Option.some.injEq] at hd
    exact hd ▸ H

/-! ## Soundness -/

theorem drop_pair {n₀ : Nat} {prog : ProgEnv} (hX : ExtRename n₀ prog) {N : Nat} {x : VarId} {v : Val}
    {c c' : Code} (p : Pair x c c') : ∀ {env : VarEnv} {js : JPEnv} {h1 h2 : Heap}
      {Q : Val → Heap → Prop} {D : List VarId}, OmniEval prog env js h1 c Q →
      env.lookup? x = some v → Owed v h1 h2 → HeapRel n₀ (idBelow N) h2 h2 →
      EnvRel (idBelow N) D env env → (∀ y ∈ D, c.usesVar y = false) → RJpsRel (idBelow N) js js →
      OmniEval prog env js h2 c' (Lift n₀ (idBelow N) Q) := by
  induction p using Pair.ind with
  | here _ =>
    intro env js h1 h2 Q D hE hx O H hEnv hU hJ
    cases hE with
    | rcDec hl hd hk =>
      rw [hx] at hl; cases hl
      exact omniEval_rename hX hk (owed_dec O H hd) hEnv (fun y hy => by
        have := hU y hy; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2) hJ
  | @letLit d _ l _ _ h _ ih =>
    intro env js h1 h2 Q D hE hx O H hEnv hU hJ
    cases hE with
    | letLit hk2 =>
      refine .letLit (ih hk2 (by rw [lookup_bind]; simp [Ne.symm h, hx]) O H
        (envRel_bind d (valRel_refl_nonptr (evalLit_ne_ptr l)) hEnv) ?_ hJ)
      exact dst_filter (pre := fun _ => false) (fun y hy => by
        have := hU y hy; simp only [Code.usesVar] at this; simpa using this)
  | @letOp d _ op args _ _ h hs _ ih =>
    intro env js h1 h2 Q D hE hx O H hEnv hU hJ
    cases hE with
    | letOp hm he hk2 =>
      have he2 := owed_op O hs he
      obtain ⟨ws, hm', hvs⟩ := mapM_rel hEnv (notDead_of_args hU) hm
      rw [valsRel_id_eq hvs] at hvs
      obtain ⟨w, hw, hvw⟩ := evalPrimOp_rel H hvs he2
      rw [he2] at hw; cases hw
      refine .letOp hm he2 (ih hk2 (by rw [lookup_bind]; simp [Ne.symm h, hx]) O H
        (envRel_bind d hvw hEnv) ?_ hJ)
      exact dst_filter (pre := fun y => args.contains y) (fun y hy => by
        have := hU y hy; simpa only [Code.usesVar] using this)
  | @rcInc z _ _ _ _ ih =>
    intro env js h1 h2 Q D hE hx O H hEnv hU hJ
    cases hE with
    | rcInc hl hi hk2 =>
      obtain ⟨h2', hi2, O'⟩ := owed_inc O hi
      have hz : z ∉ D := fun hD => by have := hU z hD; simp [Code.usesVar] at this
      obtain ⟨w, hlw, hvw⟩ := envRel_lookup hEnv hz hl
      rw [valRel_id_eq hvw] at hvw
      obtain ⟨h2'', hi3, H'⟩ := heapRcInc_rel H hvw hi2
      rw [hi2] at hi3; cases hi3
      exact .rcInc hl hi2 (ih hk2 hx O' H' hEnv (fun y hy => by
        have := hU y hy; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2) hJ)

/-- An increment and the code behind it, against that code without the balancing drop. -/
theorem inc_pair {n₀ : Nat} {prog : ProgEnv} (hX : ExtRename n₀ prog) {N : Nat} {x : VarId}
    {k k' : Code} (p : Pair x k k') {env : VarEnv} {js : JPEnv} {h : Heap} {Q : Val → Heap → Prop}
    {D : List VarId} (hE : OmniEval prog env js h (.rcInc x 1 k) Q) (H : HeapRel n₀ (idBelow N) h h)
    (hEnv : EnvRel (idBelow N) D env env) (hU : ∀ y ∈ D, (Code.rcInc x 1 k).usesVar y = false)
    (hJ : RJpsRel (idBelow N) js js) : OmniEval prog env js h k' (Lift n₀ (idBelow N) Q) := by
  cases hE with
  | rcInc hl hi hk =>
    exact drop_pair hX p hk hl (owed_of_inc H.posR H.nodupR hi) H hEnv (fun y hy => by
      have := hU y hy; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2) hJ

theorem idBelow_idem {N : Nat} : ∀ a b, idBelow N a = some b → idBelow N b = some b := fun a b h => by
  obtain ⟨rfl, h2⟩ := idBelow_some h; exact idBelow_of_lt h2

theorem settle_sound {n₀ : Nat} {prog : ProgEnv} (hX : ExtRename n₀ prog) {N : Nat} :
    ∀ (w : Nat) (c : Code) {env : VarEnv} {js : JPEnv} {h : Heap} {Q : Val → Heap → Prop} {D : List VarId},
      OmniEval prog env js h c Q → HeapRel n₀ (idBelow N) h h → EnvRel (idBelow N) D env env →
      (∀ y ∈ D, c.usesVar y = false) → RJpsRel (idBelow N) js js →
      OmniEval prog env js h (settle w c).1 (Lift n₀ (idBelow N) Q)
  | w+1, .rcInc x n k, env, js, h, Q, D, hE, H, hEnv, hU, hJ => by
    cases hE with
    | rcInc hl hi hk =>
      have hx : x ∉ D := fun hD => by have := hU x hD; simp [Code.usesVar] at this
      obtain ⟨u, hlu, hvu⟩ := envRel_lookup hEnv hx hl
      rw [valRel_id_eq hvu] at hvu
      obtain ⟨h', hi', H'⟩ := heapRcInc_rel H hvu hi
      rw [hi] at hi'; cases hi'
      have inner := OmniEval.rcInc hl hi (settle_sound hX w k hk H' hEnv (fun y hy => by
        have := hU y hy; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2) hJ)
      have hU' : ∀ y ∈ D, (Code.rcInc x n (settle w k).1).usesVar y = false := fun y hy => by
        have := hU y hy; simpa only [Code.usesVar, settle_uses] using this
      simp only [settle_eq]
      split
      · rename_i one
        simp only [beq_iff_eq] at one
        subst one
        split
        · rename_i k' e
          have p := dropPair_pair _ _ e
          exact OmniEval.mono (settle_sound hX w k' (inc_pair hX p inner H hEnv hU' hJ) H hEnv
            (fun y hy => (p.uses.2 y).trans (hU' y hy)) hJ)
            (fun _ _ hq => lift_comp idBelow_idem (lift_comp idBelow_idem hq))
        · exact inner
      · exact inner
  | 0, c, _, _, _, _, _, hE, H, hEnv, hU, hJ => by
    simp only [settle]; exact omniEval_rename hX hE H hEnv hU hJ
  | _+1, .ret _, _, _, _, _, _, hE, H, hEnv, hU, hJ | _+1, .unreachable, _, _, _, _, _, hE, H, hEnv, hU, hJ
  | _+1, .jmp _ _, _, _, _, _, _, hE, H, hEnv, hU, hJ | _+1, .alloc .., _, _, _, _, _, hE, H, hEnv, hU, hJ
  | _+1, .reuse .., _, _, _, _, _, hE, H, hEnv, hU, hJ | _+1, .call .., _, _, _, _, _, hE, H, hEnv, hU, hJ
  | _+1, .cases .., _, _, _, _, _, hE, H, hEnv, hU, hJ | _+1, .jp .., _, _, _, _, _, hE, H, hEnv, hU, hJ
  | _+1, .guard .., _, _, _, _, _, hE, H, hEnv, hU, hJ | _+1, .rcDec .., _, _, _, _, _, hE, H, hEnv, hU, hJ
  | _+1, .letLit .., _, _, _, _, _, hE, H, hEnv, hU, hJ | _+1, .letOp .., _, _, _, _, _, hE, H, hEnv, hU, hJ => by
    simp only [settle]; exact omniEval_rename hX hE H hEnv hU hJ

theorem incStep_sound {n₀ : Nat} {prog : ProgEnv} (hX : ExtRename n₀ prog) {N : Nat} {x : VarId}
    {n : Nat} {k : Code} {env : VarEnv} {js : JPEnv} {h : Heap} {Q : Val → Heap → Prop} {D : List VarId}
    (hE : OmniEval prog env js h (.rcInc x n k) Q) (H : HeapRel n₀ (idBelow N) h h)
    (hEnv : EnvRel (idBelow N) D env env) (hU : ∀ y ∈ D, (Code.rcInc x n k).usesVar y = false)
    (hJ : RJpsRel (idBelow N) js js) :
    OmniEval prog env js h (incStep x n k).1 (Lift n₀ (idBelow N) Q) := by
  simp only [incStep_eq]
  split
  · rename_i one
    simp only [beq_iff_eq] at one
    subst one
    split
    · rename_i k' e
      have p := dropPair_pair _ _ e
      exact OmniEval.mono (settle_sound hX _ k' (inc_pair hX p hE H hEnv hU hJ) H hEnv
        (fun y hy => (p.uses.2 y).trans (hU y hy)) hJ) (fun _ _ hq => lift_comp idBelow_idem hq)
    · exact omniEval_rename hX hE H hEnv hU hJ
  · exact omniEval_rename hX hE H hEnv hU hJ

end LeanNative.Proofs.Passes.UnboxSim
