import LeanNative.Proofs.Passes.UnboxElim
import LeanNative.Proofs.Passes.HeapRcFuel

/-!
# UnboxScalarTuple: soundness of dead-tuple elimination (`LeanNative.Proofs.Passes.UnboxElimSound`)

`elim_sound` (Lemma E): under the address-insensitive oracle hypothesis `ExtRename`, if `k'`
runs from `h1` = `h` + ghost tuple cell `g` with `t ↦ ptr g`, and
`eliminateDeadTupleDrop? t objs k' = some kE`, then `kE` runs from `h` with postcondition
`Lift n₀ (idBelow g) P`. The address-sensitive oracle of `UnboxDeadTupleReject` shows the
hypothesis cannot be dropped.
-/

namespace LeanNative.Proofs.Passes.UnboxElim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.UnboxScalarTuple
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

theorem usesVar_foldr_rcDec {x : VarId} {k : Code} :
    ∀ (objs : List VarId), (objs.foldr (fun oi acc => Code.rcDec oi 1 acc) k).usesVar x = false →
      k.usesVar x = false
  | [], h => h
  | o :: os, h => by
    simp only [List.foldr_cons, Code.usesVar, Bool.or_eq_false_iff] at h
    exact usesVar_foldr_rcDec os h.2

theorem mapM_bind_notin {env : VarEnv} {x : VarId} {v : Val} :
    ∀ {xs : List VarId}, xs.contains x = false → xs.mapM (env.bind x v).lookup? = xs.mapM env.lookup?
  | [], _ => rfl
  | y :: ys, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    have hyx : ¬ y = x := fun e => h.1 e.symm
    simp only [List.mapM_cons, lookup_bind, hyx, ↓reduceIte,
      mapM_bind_notin (xs := ys) (by simpa using h.2)]

theorem filter_cons_ne {t x : VarId} (h : x ≠ t) (D : List VarId) :
    (t :: D).filter (· != x) = t :: D.filter (· != x) := by
  simp [Ne.symm h]

theorem idBelow_bound (N : Nat) : ∀ a b, idBelow N a = some b → b < N := fun _ _ h => by
  obtain ⟨rfl, h2⟩ := idBelow_some h; exact h2

/-- The explicit drops of `kE` reproduce the reference's single `heapRcDecList`. -/
theorem foldr_rcDec_eval {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {kRest : Code}
    {P : Val → Heap → Prop} : ∀ (objs : List VarId) {vals : List Val} {h h' : Heap} (f : Nat),
    objs.mapM env.lookup? = some vals → heapRcDecList f h vals = some h' →
    OmniEval prog env jps h' kRest P →
    OmniEval prog env jps h (objs.foldr (fun oi acc => Code.rcDec oi 1 acc) kRest) P
  | [], vals, h, h', f, hm, hL, hk => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    simp only [heapRcDecList, Option.some.injEq] at hL
    subst hL; exact hk
  | o :: os, vals, h, h', f, hm, hL, hk => by
    obtain ⟨v, vs, hv, hvs, rfl⟩ := mapM_cons_some hm
    simp only [heapRcDecList] at hL
    cases e1 : heapRcDecAux f h v 1 with
    | none => simp [e1] at hL
    | some h1 =>
      simp only [e1, Option.bind_eq_bind, Option.bind_some] at hL
      exact .rcDec hv (heapRcDec_of_aux e1) (foldr_rcDec_eval os f hvs hL hk)

/-- **Generalized Lemma E (`GhostHoleRel`).** Dead-tuple elimination across pure operations,
    reference-count adjustments, and independent heap allocations is sound under `ExtRename`. -/
theorem elim_sound_aux {n₀ : Nat} {prog : ProgEnv} (hX : ExtRename n₀ prog) (t : VarId)
    (objs : List VarId) {g : Addr} {cell : HeapObj} (hrc : cell.rc = 1) :
    ∀ (k' : Code) {kE : Code} {σ : AMap} {env1 envO : VarEnv} {jps1 jpsO : JPEnv} {h1 h : Heap}
      {P : Val → Heap → Prop} {D₀ : List VarId},
      eliminateDeadTupleDrop? t objs k' = some kE → OmniEval prog env1 jps1 h1 k' P →
      AExt (idBelow g) σ → GhostHoleRel n₀ σ g cell h1 h →
      EnvRel σ (t :: D₀) env1 envO → (∀ x ∈ D₀, kE.usesVar x = false) →
      env1.lookup? t = some (.ptr g) →
      (∃ ws, objs.mapM envO.lookup? = some ws ∧ ValsRel σ cell.objs ws) →
      RJpsRel σ jps1 jpsO →
      OmniEval prog envO jpsO h kE (Lift n₀ (idBelow g) P)
  | .rcDec src n kRest, kE, σ, env1, envO, jps1, jpsO, h1, h, P, D₀, hE, hEv, hext0, G, hEnv, hU,
      ht, hobjsRel, hJ => by
    simp only [eliminateDeadTupleDrop?] at hE
    by_cases c1 : (src == t && n == 1 && !kRest.usesVar t) = true
    · simp only [c1, ↓reduceIte] at hE
      cases hE
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at c1
      obtain ⟨⟨rfl, rfl⟩, hkt⟩ := c1
      cases hEv with
      | rcDec hl hd hk =>
        rw [ht] at hl; cases hl
        obtain ⟨ws, hobjs, hvals⟩ := hobjsRel
        unfold heapRcDec at hd
        have hpos : 0 < h1.cells.length := by
          have := List.length_pos_of_mem (mem_keys_of_lookup G.2.2.1)
          simpa using this
        obtain ⟨f', hf'⟩ : ∃ f', h1.cells.length = f' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
        rw [hf'] at hd
        simp only [heapRcDecAux, G.2.2.1, Option.bind_eq_bind, Option.bind_some, hrc,
          Heap.lookup?_one G.2.2.1 hrc, Bool.false_eq_true, Nat.lt_irrefl, ↓reduceIte] at hd
        obtain ⟨h2', hl2, H2⟩ := heapRcDecList_rel f' G.1 hvals hd
        have hRen := omniEval_rename hX hk H2 hEnv (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hkt
          · exact usesVar_foldr_rcDec objs (hU x hx)) hJ
        exact OmniEval.mono (foldr_rcDec_eval objs f' hobjs hl2 hRen)
          (fun _ _ hq => lift_mono hext0 hq)
    · simp only [c1, Bool.false_eq_true, ↓reduceIte] at hE
      by_cases c2 : (src != t && !objs.contains src) = true
      · simp only [c2, ↓reduceIte] at hE
        cases hk : eliminateDeadTupleDrop? t objs kRest with
        | none => rw [hk] at hE; cases hE
        | some kE' =>
          rw [hk] at hE
          simp only [Option.map_some, Option.some.injEq] at hE
          subst hE
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at c2
          cases hEv with
          | rcDec hl hd hkr =>
            have hsrc : src ∉ t :: D₀ := by
              intro hm
              rcases List.mem_cons.mp hm with e | hm
              · exact c2.1 e
              · have := hU src hm; simp [Code.usesVar] at this
            obtain ⟨w, hlw, hvw⟩ := envRel_lookup hEnv hsrc hl
            unfold heapRcDec at hd
            obtain ⟨h', ha', G'⟩ := heapRcDecAux_of ghostHole_rcStable _ G hvw hd
            have hd' := heapRcDec_of_aux ha'
            exact .rcDec hlw hd' (elim_sound_aux hX t objs hrc kRest hk hkr hext0 G' hEnv
              (fun x hx => by
                have := hU x hx
                simp only [Code.usesVar, Bool.or_eq_false_iff] at this
                exact this.2) ht hobjsRel hJ)
      · simp only [c2, Bool.false_eq_true, ↓reduceIte] at hE; cases hE
  | .letLit dst ty lit k, kE, σ, env1, envO, jps1, jpsO, h1, h, P, D₀, hE, hEv, hext0, G, hEnv, hU,
      ht, hobjsRel, hJ => by
    simp only [eliminateDeadTupleDrop?] at hE
    by_cases c : (dst == t || objs.contains dst) = true
    · simp only [c, ↓reduceIte] at hE; cases hE
    · simp only [c, Bool.false_eq_true, ↓reduceIte] at hE
      cases hk : eliminateDeadTupleDrop? t objs k with
      | none => rw [hk] at hE; cases hE
      | some kE' =>
        rw [hk] at hE
        simp only [Option.map_some, Option.some.injEq] at hE
        subst hE
        simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at c
        cases hEv with
        | letLit hk2 =>
          have hEnv' := envRel_bind dst (valRel_refl_nonptr (evalLit_ne_ptr lit)) hEnv
          rw [filter_cons_ne c.1] at hEnv'
          obtain ⟨ws, hobjs, hvals⟩ := hobjsRel
          refine .letLit (elim_sound_aux hX t objs hrc k hk hk2 hext0 G hEnv' (fun x hx => ?_) ?_
            ⟨ws, by rw [mapM_bind_notin c.2]; exact hobjs, hvals⟩ hJ)
          · obtain ⟨h1x, h2x⟩ := List.mem_filter.mp hx
            have := hU x h1x
            simp only [bne_iff_ne, ne_eq] at h2x
            simp [Code.usesVar] at this
            exact this (fun e => h2x e.symm)
          · rw [lookup_bind]; simp [Ne.symm c.1, ht]
  | .letOp dst ty op args k, kE, σ, env1, envO, jps1, jpsO, h1, h, P, D₀, hE, hEv, hext0, G, hEnv,
      hU, ht, hobjsRel, hJ => by
    simp only [eliminateDeadTupleDrop?] at hE
    by_cases c : (dst == t || objs.contains dst || args.contains t || op == .isShared) = true
    · simp only [c, ↓reduceIte] at hE; cases hE
    · simp only [c, Bool.false_eq_true, ↓reduceIte] at hE
      cases hk : eliminateDeadTupleDrop? t objs k with
      | none => rw [hk] at hE; cases hE
      | some kE' =>
        rw [hk] at hE
        simp only [Option.map_some, Option.some.injEq] at hE
        subst hE
        simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at c
        cases hEv with
        | letOp hm he hk2 =>
          have hargs : ∀ y ∈ args, y ∉ t :: D₀ := fun y hy hm' => by
            rcases List.mem_cons.mp hm' with rfl | hm'
            · have := c.1.2; simp [hy] at this
            · have := hU y hm'; simp [Code.usesVar, hy] at this
          obtain ⟨wsArgs, hm', hvs⟩ := mapM_rel hEnv hargs hm
          obtain ⟨w, he', hvw⟩ := evalPrimOp_look (ghostHole_look G) hvs he
          have hEnv' := envRel_bind dst hvw hEnv
          rw [filter_cons_ne c.1.1.1] at hEnv'
          obtain ⟨ws, hobjs, hvals⟩ := hobjsRel
          refine .letOp hm' he' (elim_sound_aux hX t objs hrc k hk hk2 hext0 G hEnv'
            (fun x hx => ?_) ?_ ⟨ws, by rw [mapM_bind_notin c.1.1.2]; exact hobjs, hvals⟩ hJ)
          · obtain ⟨h1x, h2x⟩ := List.mem_filter.mp hx
            have := hU x h1x
            simp only [bne_iff_ne, ne_eq] at h2x
            simp [Code.usesVar] at this
            exact this.2 (fun e => h2x e.symm)
          · rw [lookup_bind]; simp [Ne.symm c.1.1.1, ht]
  | .rcInc src n k, kE, σ, env1, envO, jps1, jpsO, h1, h, P, D₀, hE, hEv, hext0, G, hEnv, hU, ht,
      hobjsRel, hJ => by
    simp only [eliminateDeadTupleDrop?] at hE
    by_cases c : (src == t) = true
    · simp only [c, ↓reduceIte] at hE; cases hE
    · simp only [c, Bool.false_eq_true, ↓reduceIte] at hE
      obtain ⟨kE', hk, rfl⟩ := Option.map_eq_some_iff.mp hE
      cases hEv with
      | rcInc hl hi hkr =>
        have hsrc : src ∉ t :: D₀ := by
          intro hm
          rcases List.mem_cons.mp hm with e | hm
          · exact c (by simp [e])
          · have := hU src hm; simp [Code.usesVar] at this
        obtain ⟨w, hlw, hvw⟩ := envRel_lookup hEnv hsrc hl
        obtain ⟨h', hi', G'⟩ := heapRcInc_of ghostHole_rcStable G hvw hi
        exact .rcInc hlw hi' (elim_sound_aux hX t objs hrc k hk hkr hext0 G' hEnv (fun x hx => by
          have := hU x hx
          simp only [Code.usesVar, Bool.or_eq_false_iff] at this
          exact this.2) ht hobjsRel hJ)
  | .alloc dst2 tag2 objs2 scs2 k, kE, σ, env1, envO, jps1, jpsO, h1, h, P, D₀, hE, hEv, hext0, G,
      hEnv, hU, ht, hobjsRel, hJ => by
    simp only [eliminateDeadTupleDrop?] at hE
    by_cases c : (dst2 == t || objs.contains dst2 || objs2.contains t || scs2.any (·.1 == t)) = true
    · simp only [c, ↓reduceIte] at hE; cases hE
    · simp only [c, Bool.false_eq_true, ↓reduceIte] at hE
      cases hk : eliminateDeadTupleDrop? t objs k with
      | none => rw [hk] at hE; cases hE
      | some kE' =>
        rw [hk] at hE
        simp only [Option.map_some, Option.some.injEq] at hE
        subst hE
        simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at c
        cases hEv with
        | alloc hm2 hs2 ha2 hk2 =>
          have hobjs2 : ∀ y ∈ objs2, y ∉ t :: D₀ := fun y hy hm' => by
            rcases List.mem_cons.mp hm' with rfl | hm'
            · have := c.1.2; simp [hy] at this
            · have := hU y hm'; simp [Code.usesVar, hy] at this
          have hscs2 : ∀ p ∈ scs2, p.1 ∉ t :: D₀ := fun p hp hm' => by
            rcases List.mem_cons.mp hm' with e | hm'
            · have := List.any_eq_false.mp c.2 p hp; simp [e] at this
            · have := hU p.1 hm'
              simp only [Code.usesVar, Bool.or_eq_false_iff, List.any_eq_false] at this
              exact this.1.2 p hp (by simp)
          obtain ⟨ws2, hm2', hvs2⟩ := mapM_rel hEnv hobjs2 hm2
          have hs2' := scalars_rel hEnv hscs2 hs2
          obtain ⟨σ', w2, h', ha2', hext, hv2, G'⟩ := ghostHole_alloc G hvs2 ha2
          have hEnv' := envRel_bind dst2 hv2 (envRel_mono hext (fun _ hm => hm) hEnv)
          rw [filter_cons_ne c.1.1.1] at hEnv'
          obtain ⟨ws, hobjs, hvals⟩ := hobjsRel
          refine .alloc hm2' hs2' ha2' (elim_sound_aux hX t objs hrc k hk hk2
            (aext_trans hext0 hext) G' hEnv' (fun x hx => ?_) ?_
            ⟨ws, by rw [mapM_bind_notin c.1.1.2]; exact hobjs, valsRel_mono hext hvals⟩
            (rjpsRel_mono hext hJ))
          · obtain ⟨h1x, h2x⟩ := List.mem_filter.mp hx
            have := hU x h1x
            simp only [bne_iff_ne, ne_eq] at h2x
            simp [Code.usesVar] at this
            exact this.2 (fun e => h2x e.symm)
          · rw [lookup_bind]; simp [Ne.symm c.1.1.1, ht]
  | .ret _, _, _, _, _, _, _, _, _, _, _, hE, _, _, _, _, _, _, _, _ => by
    simp [eliminateDeadTupleDrop?] at hE
  | .reuse _ _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, hE, _, _, _, _, _, _, _, _ => by
    simp [eliminateDeadTupleDrop?] at hE
  | .call _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, hE, _, _, _, _, _, _, _, _ => by
    simp [eliminateDeadTupleDrop?] at hE
  | .cases _ _ _, _, _, _, _, _, _, _, _, _, _, hE, _, _, _, _, _, _, _, _ => by
    simp [eliminateDeadTupleDrop?] at hE
  | .jp _ _ _ _, _, _, _, _, _, _, _, _, _, _, hE, _, _, _, _, _, _, _, _ => by
    simp [eliminateDeadTupleDrop?] at hE
  | .jmp _ _, _, _, _, _, _, _, _, _, _, _, hE, _, _, _, _, _, _, _, _ => by
    simp [eliminateDeadTupleDrop?] at hE
  | .guard _ _ _, _, _, _, _, _, _, _, _, _, _, hE, _, _, _, _, _, _, _, _ => by
    simp [eliminateDeadTupleDrop?] at hE
  | .unreachable, _, _, _, _, _, _, _, _, _, _, hE, _, _, _, _, _, _, _, _ => by
    simp [eliminateDeadTupleDrop?] at hE

/-- **Lemma E.** Dead-tuple elimination is sound under `ExtRename`. -/
theorem elim_sound {n₀ : Nat} {prog : ProgEnv} (hX : ExtRename n₀ prog) (t : VarId)
    (objs : List VarId) {g : Addr} {cell : HeapObj} (hrc : cell.rc = 1)
    (k' : Code) {kE : Code} {env1 envO : VarEnv} {jps1 jpsO : JPEnv} {h1 h : Heap}
    {P : Val → Heap → Prop} {D₀ : List VarId}
    (hE : eliminateDeadTupleDrop? t objs k' = some kE) (hEv : OmniEval prog env1 jps1 h1 k' P)
    (G : GhostRel g cell h1 h) (S : HeapRel n₀ (idBelow g) h h)
    (hEnv : EnvRel (idBelow g) (t :: D₀) env1 envO) (hU : ∀ x ∈ D₀, kE.usesVar x = false)
    (ht : env1.lookup? t = some (.ptr g)) (hobjs : objs.mapM envO.lookup? = some cell.objs)
    (hvals : ValsRel (idBelow g) cell.objs cell.objs) (hJ : RJpsRel (idBelow g) jps1 jpsO) :
    OmniEval prog envO jpsO h kE (Lift n₀ (idBelow g) P) :=
  elim_sound_aux hX t objs hrc k' hE hEv (aext_refl _) (ghostHole_init G S) hEnv hU ht
    ⟨cell.objs, hobjs, hvals⟩ hJ

end LeanNative.Proofs.Passes.UnboxElim
