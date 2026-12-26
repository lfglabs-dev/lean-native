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

theorem dropPair_uses {x : VarId} : ∀ (c : Code) {c' : Code}, dropPair? x c = some c' →
    c'.usesVar x = true ∧ ∀ y, c'.usesVar y = c.usesVar y
  | .rcDec z n k, c', e => by
    simp only [dropPair?] at e
    split at e
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      cases e
      refine ⟨h.2, fun y => ?_⟩
      by_cases hy : z = y
      · subst hy; simp [Code.usesVar, h.1.1, h.2]
      · simp [Code.usesVar, hy]
    · cases e
  | .letLit d _ _ k, c', e => by
    simp only [dropPair?] at e
    split at e
    · cases e
    · rename_i h
      obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨h1, h2⟩ := dropPair_uses k hk
      simp only [beq_iff_eq] at h
      exact ⟨by simp [Code.usesVar, h, h1], fun y => by simp only [Code.usesVar, h2]⟩
  | .letOp d _ _ _ k, c', e => by
    simp only [dropPair?] at e
    split at e
    · cases e
    · rename_i h
      obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨h1, h2⟩ := dropPair_uses k hk
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
      exact ⟨by simp [Code.usesVar, h.1, h1], fun y => by simp only [Code.usesVar, h2]⟩
  | .rcInc z n k, c', e => by
    simp only [dropPair?] at e
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨h1, h2⟩ := dropPair_uses k hk
    exact ⟨by simp [Code.usesVar, h1], fun y => by simp only [Code.usesVar, h2]⟩
  | .ret _, _, e | .unreachable, _, e | .jmp _ _, _, e | .alloc .., _, e | .reuse .., _, e
  | .call .., _, e | .cases .., _, e | .jp .., _, e | .guard .., _, e => by simp [dropPair?] at e

theorem incStep_uses (x : VarId) (n : Nat) (k : Code) (y : VarId) :
    (incStep x n k).usesVar y = (Code.rcInc x n k).usesVar y := by
  unfold incStep
  split
  · cases e : dropPair? x k with
    | none => rfl
    | some k' =>
      obtain ⟨h1, h2⟩ := dropPair_uses k e
      by_cases hy : x = y
      · subst hy; simp [Code.usesVar, h1]
      · simp [Code.usesVar, h2, hy]
  · rfl

theorem settle_uses : ∀ (c : Code) (y : VarId), (settle c).usesVar y = c.usesVar y
  | .rcInc x n k, y => by
    simp only [settle, incStep_uses, Code.usesVar, settle_uses k]
  | .ret _, _ | .unreachable, _ | .jmp _ _, _ | .alloc .., _ | .reuse .., _ | .rcDec .., _
  | .letLit .., _ | .letOp .., _ | .call .., _ | .cases .., _ | .jp .., _ | .guard .., _ => rfl

/-! ## The heap in which the count was never raised -/

/-- `h1` is `h2` with one more reference to `v`. -/
def Owed (v : Val) (h1 h2 : Heap) : Prop :=
  match v with
  | .ptr a => h1.nextAddr = h2.nextAddr ∧ (∀ b, b ≠ a → h1.lookup? b = h2.lookup? b) ∧
      (∃ o, h2.lookup? a = some o ∧ h1.lookup? a = some { o with rc := o.rc + 1 }) ∧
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
          simp only [h1a, h2a, Option.some.injEq] at hi ⊢
          subst hi
          refine ⟨_, rfl, hn, fun c hc => ?_, ⟨{ o with rc := o.rc + n }, ?_, ?_⟩, ?_, ?_⟩
          · rw [lookup_writeCell_ne _ _ (Ne.symm hc), lookup_writeCell_ne _ _ (Ne.symm hc)]; exact hne c hc
          · exact lookup_writeCell_self _ _ _ (by dsimp only; omega)
          · rw [lookup_writeCell_self _ _ _ (by dsimp only; omega)]
            simp only [Option.some.injEq, HeapObj.mk.injEq, and_self, and_true]; omega
          · exact cellsPos_writeCell hp b (by dsimp only; omega)
          · exact keysNodup_writeCell hk b _
        · rw [← hne b hb]
          split at hi
          · cases hi
          · rename_i ob hob
            cases hi
            simp only [Option.some.injEq, exists_eq_left']
            refine ⟨hn, fun c hc => ?_, ⟨o, ?_, ?_⟩, ?_, ?_⟩
            · by_cases hcb : b = c
              · subst hcb
                rw [lookup_writeCell_self _ _ _ (by dsimp only; omega),
                  lookup_writeCell_self _ _ _ (by dsimp only; omega)]
              · rw [lookup_writeCell_ne _ _ hcb, lookup_writeCell_ne _ _ hcb]; exact hne c hc
            · rw [lookup_writeCell_ne _ _ hb]; exact h2a
            · rw [lookup_writeCell_ne _ _ hb]; exact h1a
            · exact cellsPos_writeCell hp b (by dsimp only; omega)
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
      cases hi
      refine ⟨rfl, fun b hb => lookup_writeCell_ne _ _ (Ne.symm hb), ⟨o, ho, ?_⟩, ?_, ?_⟩
      · exact lookup_writeCell_self _ _ _ (by dsimp only; omega)
      · exact cellsPos_writeCell hp a (by dsimp only; omega)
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
    rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hd
    cases hd
    refine heapRel_lookup_congr H (fun b => ?_) hn (cellsPos_writeCell hp a (by dsimp only; omega))
      (keysNodup_writeCell hk a _)
    by_cases hb : a = b
    · subst hb
      rw [lookup_writeCell_self _ _ _ (by dsimp only; omega), h2a]
      simp
    · rw [lookup_writeCell_ne _ _ hb]; exact hne b (Ne.symm hb)
  | word _ _ | imm _ | unit =>
    have e : h1 = h2 := O
    subst e
    unfold heapRcDec at hd
    simp only [heapRcDecAux, Option.some.injEq] at hd
    exact hd ▸ H

/-! ## Soundness -/

theorem drop_pair {n₀ : Nat} {prog : ProgEnv} (hX : ExtRename n₀ prog) {N : Nat} {x : VarId} {v : Val} :
    ∀ (c : Code) {c' : Code} {env : VarEnv} {js : JPEnv} {h1 h2 : Heap} {Q : Val → Heap → Prop}
      {D : List VarId}, dropPair? x c = some c' → OmniEval prog env js h1 c Q →
      env.lookup? x = some v → Owed v h1 h2 → HeapRel n₀ (idBelow N) h2 h2 →
      EnvRel (idBelow N) D env env → (∀ y ∈ D, c.usesVar y = false) → RJpsRel (idBelow N) js js →
      OmniEval prog env js h2 c' (Lift n₀ (idBelow N) Q)
  | .rcDec z n k, c', env, js, h1, h2, Q, D, e, hE, hx, O, H, hEnv, hU, hJ => by
    simp only [dropPair?] at e
    split at e
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      cases e
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h
      cases hE with
      | rcDec hl hd hk =>
        rw [hx] at hl; cases hl
        exact omniEval_rename hX hk (owed_dec O H hd) hEnv (fun y hy => by
          have := hU y hy; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2) hJ
    · cases e
  | .letLit d _ l k, c', env, js, h1, h2, Q, D, e, hE, hx, O, H, hEnv, hU, hJ => by
    simp only [dropPair?] at e
    split at e
    · cases e
    · rename_i h
      obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp e
      simp only [beq_iff_eq] at h
      cases hE with
      | letLit hk2 =>
        refine .letLit (drop_pair hX k hk hk2 (by rw [lookup_bind]; simp [Ne.symm h, hx]) O H
          (envRel_bind d (valRel_refl_nonptr (evalLit_ne_ptr l)) hEnv) ?_ hJ)
        exact dst_filter (pre := fun _ => false) (fun y hy => by
          have := hU y hy; simp only [Code.usesVar] at this; simpa using this)
  | .letOp d _ op args k, c', env, js, h1, h2, Q, D, e, hE, hx, O, H, hEnv, hU, hJ => by
    simp only [dropPair?] at e
    split at e
    · cases e
    · rename_i h
      obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp e
      simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at h
      cases hE with
      | letOp hm he hk2 =>
        have he2 := owed_op O h.2 he
        obtain ⟨ws, hm', hvs⟩ := mapM_rel hEnv (notDead_of_args hU) hm
        rw [valsRel_id_eq hvs] at hvs
        obtain ⟨w, hw, hvw⟩ := evalPrimOp_rel H hvs he2
        rw [he2] at hw; cases hw
        refine .letOp hm he2 (drop_pair hX k hk hk2 (by rw [lookup_bind]; simp [Ne.symm h.1, hx]) O H
          (envRel_bind d hvw hEnv) ?_ hJ)
        exact dst_filter (pre := fun y => args.contains y) (fun y hy => by
          have := hU y hy; simpa only [Code.usesVar] using this)
  | .rcInc z n k, c', env, js, h1, h2, Q, D, e, hE, hx, O, H, hEnv, hU, hJ => by
    simp only [dropPair?] at e
    obtain ⟨k', hk, rfl⟩ := Option.map_eq_some_iff.mp e
    cases hE with
    | rcInc hl hi hk2 =>
      obtain ⟨h2', hi2, O'⟩ := owed_inc O hi
      have hz : z ∉ D := fun hD => by have := hU z hD; simp [Code.usesVar] at this
      obtain ⟨w, hlw, hvw⟩ := envRel_lookup hEnv hz hl
      rw [valRel_id_eq hvw] at hvw
      obtain ⟨h2'', hi3, H'⟩ := heapRcInc_rel H hvw hi2
      rw [hi2] at hi3; cases hi3
      exact .rcInc hl hi2 (drop_pair hX k hk hk2 hx O' H' hEnv (fun y hy => by
        have := hU y hy; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2) hJ)
  | .ret _, _, _, _, _, _, _, _, e, _, _, _, _, _, _, _ | .unreachable, _, _, _, _, _, _, _, e, _, _, _, _, _, _, _
  | .jmp _ _, _, _, _, _, _, _, _, e, _, _, _, _, _, _, _ | .alloc .., _, _, _, _, _, _, _, e, _, _, _, _, _, _, _
  | .reuse .., _, _, _, _, _, _, _, e, _, _, _, _, _, _, _ | .call .., _, _, _, _, _, _, _, e, _, _, _, _, _, _, _
  | .cases .., _, _, _, _, _, _, _, e, _, _, _, _, _, _, _ | .jp .., _, _, _, _, _, _, _, e, _, _, _, _, _, _, _
  | .guard .., _, _, _, _, _, _, _, e, _, _, _, _, _, _, _ => by simp [dropPair?] at e

theorem incStep_sound {n₀ : Nat} {prog : ProgEnv} (hX : ExtRename n₀ prog) {N : Nat} {x : VarId}
    {n : Nat} {k : Code} {env : VarEnv} {js : JPEnv} {h : Heap} {Q : Val → Heap → Prop} {D : List VarId}
    (hE : OmniEval prog env js h (.rcInc x n k) Q) (H : HeapRel n₀ (idBelow N) h h)
    (hEnv : EnvRel (idBelow N) D env env) (hU : ∀ y ∈ D, (Code.rcInc x n k).usesVar y = false)
    (hJ : RJpsRel (idBelow N) js js) : OmniEval prog env js h (incStep x n k) (Lift n₀ (idBelow N) Q) := by
  unfold incStep
  split
  · rename_i hn
    simp only [beq_iff_eq] at hn
    subst hn
    cases e : dropPair? x k with
    | none => exact omniEval_rename hX hE H hEnv hU hJ
    | some k' =>
      cases hE with
      | rcInc hl hi hk =>
        exact drop_pair hX k e hk hl (owed_of_inc H.posR H.nodupR hi) H hEnv (fun y hy => by
          have := hU y hy; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2) hJ
  · exact omniEval_rename hX hE H hEnv hU hJ

theorem idBelow_idem {N : Nat} : ∀ a b, idBelow N a = some b → idBelow N b = some b := fun a b h => by
  obtain ⟨rfl, h2⟩ := idBelow_some h; exact idBelow_of_lt h2

theorem settle_sound {n₀ : Nat} {prog : ProgEnv} (hX : ExtRename n₀ prog) {N : Nat} :
    ∀ (c : Code) {env : VarEnv} {js : JPEnv} {h : Heap} {Q : Val → Heap → Prop} {D : List VarId},
      OmniEval prog env js h c Q → HeapRel n₀ (idBelow N) h h → EnvRel (idBelow N) D env env →
      (∀ y ∈ D, c.usesVar y = false) → RJpsRel (idBelow N) js js →
      OmniEval prog env js h (settle c) (Lift n₀ (idBelow N) Q)
  | .rcInc x n k, env, js, h, Q, D, hE, H, hEnv, hU, hJ => by
    cases hE with
    | rcInc hl hi hk =>
      have hx : x ∉ D := fun hD => by have := hU x hD; simp [Code.usesVar] at this
      obtain ⟨w, hlw, hvw⟩ := envRel_lookup hEnv hx hl
      rw [valRel_id_eq hvw] at hvw
      obtain ⟨h', hi', H'⟩ := heapRcInc_rel H hvw hi
      rw [hi] at hi'; cases hi'
      have hk' := settle_sound hX k hk H' hEnv (fun y hy => by
        have := hU y hy; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2) hJ
      exact OmniEval.mono (incStep_sound hX (.rcInc hl hi hk') H hEnv (fun y hy => by
        have := hU y hy; simpa only [Code.usesVar, settle_uses] using this) hJ)
        (fun _ _ hq => lift_comp idBelow_idem hq)
  | .ret _, _, _, _, _, _, hE, H, hEnv, hU, hJ | .unreachable, _, _, _, _, _, hE, H, hEnv, hU, hJ
  | .jmp _ _, _, _, _, _, _, hE, H, hEnv, hU, hJ | .alloc .., _, _, _, _, _, hE, H, hEnv, hU, hJ
  | .reuse .., _, _, _, _, _, hE, H, hEnv, hU, hJ | .call .., _, _, _, _, _, hE, H, hEnv, hU, hJ
  | .cases .., _, _, _, _, _, hE, H, hEnv, hU, hJ | .jp .., _, _, _, _, _, hE, H, hEnv, hU, hJ
  | .guard .., _, _, _, _, _, hE, H, hEnv, hU, hJ | .rcDec .., _, _, _, _, _, hE, H, hEnv, hU, hJ
  | .letLit .., _, _, _, _, _, hE, H, hEnv, hU, hJ | .letOp .., _, _, _, _, _, hE, H, hEnv, hU, hJ =>
    omniEval_rename hX hE H hEnv hU hJ

end LeanNative.Proofs.Passes.UnboxSim
