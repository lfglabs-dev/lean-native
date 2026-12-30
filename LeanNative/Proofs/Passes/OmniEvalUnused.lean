import LeanNative.Proofs.Passes.OmniEvalRename

/-!
# Equal-Heap Dead-Variable Elimination for `OmniEval` (`LeanNative.Proofs.Passes.OmniEvalUnused`)

Proves that `OmniEval prog env1 jps1 h c Q` is preserved under dropping or altering bindings of
any variable list `D : List VarId` with `∀ x ∈ D, c.usesVar x = false`, on the **same heap `h`**
and **for every arbitrary `ExtOracle` `prog.extCall`** (requiring zero `ExtRename`, `CellsPos`, or
`KeysNodup` hypotheses, by instantiating `HeapRename`'s environment/pattern congruences at the
identity map `ρ := some`).

Rule-of-Two consumers in `RangeSpec`:
1. `omniEval_drop_bind_unused`: justifies eliding dead `lean_native_rt_box` calls in
   `RangeSpec.finish` when `!k.usesVar d`.
2. `omniEval_drop_list_unused`: justifies omitting dead `.obj` loop parameters (`L.dropped`) from
   `RangeSpec.loopOf` / `jumpLoop` when `L.dropped.all (!J.usesVar ·)`.
-/

namespace LeanNative.Proofs.Passes.OmniEvalUnused

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)
open LeanNative.Proofs.Passes.HeapRename

/-- `env1` and `env2` agree on every variable outside the dead set `D`. -/
def EnvEqExcept (D : List VarId) (env1 env2 : VarEnv) : Prop :=
  ∀ x, x ∉ D → env1.lookup? x = env2.lookup? x

theorem valRel_some_iff {v w : Val} : ValRel some v w ↔ w = v := by
  cases v with
  | ptr a =>
    simp only [ValRel]
    constructor
    · rintro ⟨b, hb, rfl⟩; cases hb; rfl
    · rintro rfl; exact ⟨a, rfl, rfl⟩
  | word _ _ | imm _ | unit => simp [ValRel]

theorem valRel_some_refl (v : Val) : ValRel some v v := valRel_some_iff.mpr rfl

theorem valsRel_some_refl : ∀ vs : List Val, ValsRel some vs vs
  | [] => trivial
  | v :: vs => ⟨valRel_some_refl v, valsRel_some_refl vs⟩

theorem optValRel_some_iff {o1 o2 : Option Val} : OptValRel some o1 o2 ↔ o1 = o2 := by
  cases o1 <;> cases o2 <;> simp [OptValRel, valRel_some_iff, eq_comm]

theorem envRel_some_iff {D : List VarId} {e1 e2 : VarEnv} :
    EnvRel some D e1 e2 ↔ EnvEqExcept D e1 e2 := by
  simp only [EnvRel, EnvEqExcept, optValRel_some_iff]

theorem lookRel_some (h : Heap) : LookRel some h h := by
  intro a b o hab hl
  cases hab
  exact ⟨o, hl, rfl, rfl, rfl, valsRel_some_refl o.objs, rfl⟩

theorem envEqExcept_mono {D1 D2 : List VarId} {e1 e2 : VarEnv}
    (hsub : ∀ x ∈ D1, x ∈ D2) (h : EnvEqExcept D1 e1 e2) : EnvEqExcept D2 e1 e2 :=
  fun x hx => h x fun hm => hx (hsub x hm)

theorem envEqExcept_bind {D : List VarId} {e1 e2 : VarEnv} (dst : VarId) (v : Val)
    (h : EnvEqExcept D e1 e2) : EnvEqExcept (D.filter (· != dst)) (e1.bind dst v) (e2.bind dst v) :=
  envRel_some_iff.mp (envRel_bind dst (valRel_some_refl v) (envRel_some_iff.mpr h))

theorem envEqExcept_bind_left (d : VarId) (v : Val) (o : VarEnv) :
    EnvEqExcept [d] (o.bind d v) o := by
  intro y hy
  have hne : y ≠ d := fun he => hy (by simp [he])
  rw [lookup_bind, ite_eq_right hne]

theorem envEqExcept_mapM {D : List VarId} {e1 e2 : VarEnv} (h : EnvEqExcept D e1 e2) :
    ∀ {xs : List VarId} {vs : List Val}, (∀ x ∈ xs, x ∉ D) →
      xs.mapM e1.lookup? = some vs → xs.mapM e2.lookup? = some vs
  | [], _, _, hm => hm
  | x :: xs, vs, hx, hm => by
    obtain ⟨v, vs', hv, hr, rfl⟩ := mapM_cons_some hm
    have hv' : e2.lookup? x = some v := (h x (hx x List.mem_cons_self)).symm.trans hv
    have hr' := envEqExcept_mapM h (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hr
    simp [List.mapM_cons, hv', hr']

theorem envEqExcept_scalars {D : List VarId} {e1 e2 : VarEnv} (h : EnvEqExcept D e1 e2)
    {scs : List (VarId × ScalarTy)} {sp : List (ScalarTy × BitVec 64)}
    (hx : ∀ p ∈ scs, p.1 ∉ D)
    (hs : scs.mapM (scRead e1) = some sp) : scs.mapM (scRead e2) = some sp :=
  scalars_rel (envRel_some_iff.mpr h) hx hs

theorem envEqExcept_bindParamList {ps : List Param} {vs : List Val} {D : List VarId}
    {e1 e2 e1' : VarEnv} (hE : EnvEqExcept D e1 e2) (hb : bindParamList ps vs e1 = some e1') :
    ∃ e2', bindParamList ps vs e2 = some e2' ∧
      EnvEqExcept (D.filter fun x => !(ps.map (·.id)).contains x) e1' e2' := by
  obtain ⟨e2', hb', hrel⟩ := bindParamList_rel (valsRel_some_refl vs) (envRel_some_iff.mpr hE) hb
  exact ⟨e2', hb', envRel_some_iff.mp hrel⟩

theorem envEqExcept_evalGuard {D : List VarId} {e1 e2 : VarEnv} (hE : EnvEqExcept D e1 e2)
    (h : Heap) :
    ∀ (g : GuardCond), (∀ x ∈ g.readVars, x ∉ D) → evalGuard g e1 h = evalGuard g e2 h
  | .constBool _, _ => rfl
  | .varTrue x, hrv => by
    have := hE x (hrv x (by simp [GuardCond.readVars]))
    simp [evalGuard, this]
  | .wordEq _ x y, hrv => by
    have hx := hE x (hrv x (by simp [GuardCond.readVars]))
    have hy := hE y (hrv y (by simp [GuardCond.readVars]))
    simp [evalGuard, hx, hy]
  | .wordUlt _ x y, hrv => by
    have hx := hE x (hrv x (by simp [GuardCond.readVars]))
    have hy := hE y (hrv y (by simp [GuardCond.readVars]))
    simp [evalGuard, hx, hy]
  | .hasTag x _, hrv => by
    have := hE x (hrv x (by simp [GuardCond.readVars]))
    simp [evalGuard, this]
  | .isUniqueObj x, hrv => by
    have := hE x (hrv x (by simp [GuardCond.readVars]))
    simp [evalGuard, this]
  | .nonZero _ x, hrv => by
    have := hE x (hrv x (by simp [GuardCond.readVars]))
    simp [evalGuard, this]
  | .ptrDisjoint x y, hrv => by
    have hx := hE x (hrv x (by simp [GuardCond.readVars]))
    have hy := hE y (hrv y (by simp [GuardCond.readVars]))
    simp [evalGuard, hx, hy]
  | .conj g1 g2, hrv => by
    have h1 := envEqExcept_evalGuard hE h g1 fun x hx =>
      hrv x (by simp [GuardCond.readVars, hx])
    have h2 := envEqExcept_evalGuard hE h g2 fun x hx =>
      hrv x (by simp [GuardCond.readVars, hx])
    simp [evalGuard, h1, h2]

theorem envEqExcept_matchCases {D : List VarId} {e1 e2 e1' : VarEnv} (hE : EnvEqExcept D e1 e2)
    (v : Val) (h : Heap) (df : Option Code) (alts : List (Alt Code)) {br : Code}
    (hm : matchCases v h e1 alts df = some (e1', br)) :
    ∃ e2', matchCases v h e2 alts df = some (e2', br) ∧
      ((∃ a ∈ alts, br = altBody a ∧
          EnvEqExcept (D.filter fun x => !(altBinders a).contains x) e1' e2') ∨
        (df = some br ∧ EnvEqExcept D e1' e2')) := by
  obtain ⟨e2', br', hm', hor⟩ := matchCases_look (lookRel_some h) (envRel_some_iff.mpr hE)
    (valRel_some_refl v) (fun a a' => a' = a ∧ a ∈ alts) (fun c c' => c' = c ∧ df = some c)
    (altsRel_of_mem alts fun a ha => ⟨rfl, ha⟩) (fun c hc => ⟨c, hc, rfl, hc⟩) hm
  rcases hor with ⟨a, a', -, ⟨hEq, hmem⟩, hbr1, hbr2, hEa, -⟩ | ⟨⟨hEq, hdf⟩, hEd, -⟩
  · subst hEq; rw [hbr1, ← hbr2]; exact ⟨e2', hm', .inl ⟨a', hmem, hbr2, envRel_some_iff.mp hEa⟩⟩
  · subst hEq; exact ⟨e2', hm', .inr ⟨hdf, envRel_some_iff.mp hEd⟩⟩

theorem rjpsRel_some_refl : ∀ ks : List JPEntry, RJpsRel some ks ks
  | [] => trivial
  | .mk _ _ cap cj _ :: ks =>
    ⟨⟨rfl, rfl, rfl, rjpsRel_some_refl cj, [], envRel_some_iff.mpr fun _ _ => rfl, by simp⟩,
      rjpsRel_some_refl ks⟩

/-- **Equal-heap dead-variable elimination for `OmniEval`** (requires zero oracle renaming premises). -/
theorem omniEval_drop_unused {prog : ProgEnv} {env1 : VarEnv} {jps1 : JPEnv} {h : Heap}
    {c : Code} {Q : Val → Heap → Prop} (hEv : OmniEval prog env1 jps1 h c Q) :
    ∀ {D : List VarId} {env2 : VarEnv} {jps2 : JPEnv},
      EnvEqExcept D env1 env2 → (∀ x ∈ D, c.usesVar x = false) →
      RJpsRel some jps1 jps2 → OmniEval prog env2 jps2 h c Q := by
  induction hEv with
  | @ret env jps h x v Q hl hw hq =>
    intro D env2 jps2 hE hU _
    have hx : x ∉ D := fun hm => by have := hU x hm; simp [Code.usesVar] at this
    exact .ret ((hE x hx).symm.trans hl) hw hq
  | @letLit env jps h dst ty lit k Q _ ih =>
    intro D env2 jps2 hE hU hJ
    refine .letLit (ih (envEqExcept_bind dst (evalLit lit) hE) (fun x hx => ?_) hJ)
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this (fun e => h2 e.symm)
  | @letOp env jps h dst ty op args argVals v k Q hm he _ ih =>
    intro D env2 jps2 hE hU hJ
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    refine .letOp (envEqExcept_mapM hE hargs hm) he (ih (envEqExcept_bind dst v hE) (fun x hx => ?_) hJ)
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this.2 (fun e => h2 e.symm)
  | @alloc env jps h h' dst tag objs scalars objVals scPairs v k Q hm hs ha _ ih =>
    intro D env2 jps2 hE hU hJ
    have hobjs : ∀ y ∈ objs, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    have hscs : ∀ p ∈ scalars, p.1 ∉ D := fun p hp hD => by
      have := hU p.1 hD
      simp only [Code.usesVar, Bool.or_eq_false_iff, List.any_eq_false] at this
      exact this.1.2 p hp (by simp)
    refine .alloc (envEqExcept_mapM hE hobjs hm) (envEqExcept_scalars hE hscs hs) ha
      (ih (envEqExcept_bind dst v hE) (fun x hx => ?_) hJ)
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this.2 (fun e => h2 e.symm)
  | @reuse env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q hsl hm hs ha _ ih =>
    intro D env2 jps2 hE hU hJ
    have hslot : slot ∉ D := fun hD => by have := hU slot hD; simp [Code.usesVar] at this
    have hobjs : ∀ y ∈ objs, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    have hscs : ∀ p ∈ scalars, p.1 ∉ D := fun p hp hD => by
      have := hU p.1 hD
      simp only [Code.usesVar, Bool.or_eq_false_iff, List.any_eq_false] at this
      exact this.1.2 p hp (by simp)
    refine .reuse ((hE slot hslot).symm.trans hsl) (envEqExcept_mapM hE hobjs hm)
      (envEqExcept_scalars hE hscs hs) ha (ih (envEqExcept_bind dst v hE) (fun x hx => ?_) hJ)
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this.2 (fun e => h2 e.symm)
  | @rcInc env jps h h' src v n k Q hl hi _ ih =>
    intro D env2 jps2 hE hU hJ
    have hsrc : src ∉ D := fun hD => by have := hU src hD; simp [Code.usesVar] at this
    exact .rcInc ((hE src hsrc).symm.trans hl) hi (ih hE (fun x hx => by
      have := hU x hx; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2) hJ)
  | @rcDec env jps h h' src v n k Q hl hi _ ih =>
    intro D env2 jps2 hE hU hJ
    have hsrc : src ∉ D := fun hD => by have := hU src hD; simp [Code.usesVar] at this
    exact .rcDec ((hE src hsrc).symm.trans hl) hi (ih hE (fun x hx => by
      have := hU x hx; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2) hJ)
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hm hf hb hc _ _ ihk =>
    intro D env2 jps2 hE hU hJ
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    refine .callInternal (envEqExcept_mapM hE hargs hm) hf hb hc fun v hMid hq =>
      ihk v hMid hq (envEqExcept_bind dst v hE) (fun x hx => ?_) hJ
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this.2 (fun e => h2 e.symm)
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hm hf hx _ ihk =>
    intro D env2 jps2 hE hU hJ
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    refine .callExtern (envEqExcept_mapM hE hargs hm) hf hx fun v hMid hq =>
      ihk v hMid hq (envEqExcept_bind dst v hE) (fun x hx => ?_) hJ
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have := hU x h1
    simp only [bne_iff_ne, ne_eq] at h2
    simp [Code.usesVar] at this
    exact this.2 (fun e => h2 e.symm)
  | @cases env jps h scrut scrutVal alts default? env' branch Q hl hmc _ ih =>
    intro D env2 jps2 hE hU hJ
    have hsc : scrut ∉ D := fun hD => by
      have := hU scrut hD; unfold Code.usesVar at this; simp at this
    obtain ⟨env2', hmc', hor⟩ := envEqExcept_matchCases hE scrutVal h default? alts hmc
    rcases hor with ⟨a, hmem, rfl, hEa⟩ | ⟨hd, hEd⟩
    · refine .cases ((hE scrut hsc).symm.trans hl) hmc' (ih hEa (fun x hx => ?_) hJ)
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
      have := hU x h1
      unfold Code.usesVar at this
      simp only [Bool.or_eq_false_iff] at this
      exact usesVarAlt_body (usesVarAltList_mem this.1.2 hmem) h2
    · refine .cases ((hE scrut hsc).symm.trans hl) hmc' (ih hEd (fun x hx => ?_) hJ)
      have := hU x hx
      unfold Code.usesVar at this
      simp only [Bool.or_eq_false_iff, hd] at this
      exact this.2
  | @jp env jps h id params body k Q _ ih =>
    intro D env2 jps2 hE hU hJ
    refine .jp (ih hE (fun x hx => by
      have := hU x hx; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2)
      ⟨⟨rfl, rfl, rfl, hJ, D, envRel_some_iff.mpr hE, fun x hx hn => ?_⟩, rjpsRel_filter id hJ⟩)
    have := hU x hx
    have hn' : params.any (·.id == x) = false := by
      simpa [List.contains_map] using hn
    simp only [Code.usesVar, hn', Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff] at this
    exact this.1
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hm hf hb _ ih =>
    intro D env2 jps2 hE hU hJ
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    obtain ⟨⟨i', ps', cap2, cj2, b2⟩, hf', hrel⟩ := rjpsRel_find id hJ hf
    simp only [RJPRel] at hrel
    obtain ⟨rfl, rfl, rfl, hJc, Dc, hEc, hUc⟩ := hrel
    obtain ⟨env2', hb', hE'⟩ := envEqExcept_bindParamList (envRel_some_iff.mp hEc) hb
    refine .jmp (envEqExcept_mapM hE hargs hm) hf' hb' (ih hE' (fun x hx => ?_)
      ⟨⟨rfl, rfl, rfl, hJc, Dc, hEc, hUc⟩, rjpsRel_filter id hJc⟩)
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    exact hUc x h1 h2
  | @guardTrue env jps h cond fast refFallback Q hg _ ih =>
    intro D env2 jps2 hE hU hJ
    have hrv : ∀ x ∈ cond.readVars, x ∉ D := fun x hx hD => by
      have := hU x hD; simp [Code.usesVar, hx] at this
    refine .guardTrue ((envEqExcept_evalGuard hE h cond hrv).symm.trans hg) (ih hE (fun x hx => ?_) hJ)
    have := hU x hx
    simp only [Code.usesVar, Bool.or_eq_false_iff] at this
    exact this.1.2
  | @guardFalse env jps h cond fast refFallback Q hg _ ih =>
    intro D env2 jps2 hE hU hJ
    have hrv : ∀ x ∈ cond.readVars, x ∉ D := fun x hx hD => by
      have := hU x hD; simp [Code.usesVar, hx] at this
    refine .guardFalse ((envEqExcept_evalGuard hE h cond hrv).symm.trans hg) (ih hE (fun x hx => ?_) hJ)
    have := hU x hx
    simp only [Code.usesVar, Bool.or_eq_false_iff] at this
    exact this.2

/-- Single-binding dead-variable drop (`RangeSpec.finish` consumer). -/
theorem omniEval_drop_bind_unused {prog : ProgEnv} {o : VarEnv} {ks : JPEnv} {h : Heap}
    {d : VarId} {v : Val} {c : Code} {Q : Val → Heap → Prop}
    (hu : c.usesVar d = false) (hEv : OmniEval prog (o.bind d v) ks h c Q) :
    OmniEval prog o ks h c Q :=
  omniEval_drop_unused hEv (envEqExcept_bind_left d v o)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hu) (rjpsRel_some_refl ks)

/-- Multi-binding dead-variable drop (`RangeSpec.loopOf` / `jumpLoop` consumer). -/
theorem omniEval_drop_list_unused {prog : ProgEnv} {D : List VarId} {o1 o2 : VarEnv} {ks : JPEnv}
    {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hE : EnvEqExcept D o1 o2) (hu : ∀ x ∈ D, c.usesVar x = false)
    (hEv : OmniEval prog o1 ks h c Q) :
    OmniEval prog o2 ks h c Q :=
  omniEval_drop_unused hEv hE hu (rjpsRel_some_refl ks)

/-- **Two-sided `FALSE_GOAL` regression**: dropping `c.usesVar d = false` is unsound when `c`
    reads `d` (`c = .ret 0` evaluates in `VarEnv.bind [] 0 (.imm 7)` but gets stuck in `[]`). -/
theorem omniEval_drop_used_false :
    ¬ (∀ (prog : ProgEnv) (o : VarEnv) (d : VarId) (v : Val) (h : Heap) (c : Code)
        (Q : Val → Heap → Prop),
        OmniEval prog (o.bind d v) [] h c Q → OmniEval prog o [] h c Q) := by
  intro hall
  have h1 : OmniEval {} (VarEnv.bind [] 0 (.imm 7)) [] {} (.ret 0) (fun v _ => v = .imm 7) :=
    .ret rfl rfl rfl
  have h2 := hall {} [] 0 (.imm 7) {} (.ret 0) (fun v _ => v = .imm 7) h1
  cases h2 with
  | ret hl => simp [VarEnv.lookup?] at hl

end LeanNative.Proofs.Passes.OmniEvalUnused
