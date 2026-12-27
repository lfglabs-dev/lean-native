import LeanNative.Proofs.Passes.DropTokenSim
import LeanNative.Proofs.Passes.PerceusPass

/-!
# `DropToken` refines (`LeanNative.Proofs.Passes.DropTokenProofs`)

`dropToken_modRefines`: the module after `DropToken` refines the module before it, for every module, on admitted
configurations (`perceusAdm`). Nothing is assumed about the plan, only that `check` accepted it.
-/

namespace LeanNative.Proofs.Passes.DropTokenSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.DropToken
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.BlankCells
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.PerceusSim
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-! ## External functions -/

def NoRef (G : List Addr) (v : Val) : Prop := ∀ a, v = .ptr a → a ∉ G

/-- No cell refers to `G`. -/
def HeapNoRef (G : List Addr) (h : Heap) : Prop := ∀ a o, h.lookup? a = some o → ∀ v ∈ o.objs, NoRef G v

/-- **Frame of the external functions.** A run without the blank cells `G`, which neither the arguments nor the heap refer
to, is also a run with them: they stay as they are, and nothing refers to them afterwards. In C: a function cannot find
a cell to which it got no reference. -/
def ExtFrame (prog : ProgEnv) : Prop :=
  ∀ (fn : String) (args : List Val) (G : List Addr) (h : Heap) (Q : Val → Heap → Prop),
    (∀ g ∈ G, g < h.nextAddr ∧ ∃ o, h.lookup? g = some o ∧ Blank o) → (∀ v ∈ args, NoRef G v) →
    HeapNoRef G (strip G h) → prog.extCall fn args (strip G h) Q →
    prog.extCall fn args h fun v h' =>
      Q v (strip G h') ∧ Keep G h h' ∧ h.nextAddr ≤ h'.nextAddr ∧ NoRef G v ∧ HeapNoRef G (strip G h')

theorem noRef_of_valRel {ρ : AMap} {G : List Addr} (ho : Off ρ G) {v w : Val} (hv : ValRel ρ v w) : NoRef G w := by
  rintro a rfl
  rcases valRel_cases hv with ⟨a', b, -, e, hab⟩ | ⟨e, hn⟩
  · cases e; exact ho _ _ hab
  · exact absurd e.symm (hn a)

theorem noRef_of_valsRel {ρ : AMap} {G : List Addr} (ho : Off ρ G) : ∀ {vs ws : List Val}, ValsRel ρ vs ws →
    ∀ w ∈ ws, NoRef G w
  | [], [], _, _, hw => by simp at hw
  | _ :: _, _ :: _, h, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact noRef_of_valRel ho h.1
    · exact noRef_of_valsRel ho h.2 w hw
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

theorem heapNoRef_of_rel {n₀ : Nat} {ρ : AMap} {G : List Addr} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO)
    (ho : Off ρ G) : HeapNoRef G hO := by
  intro b o hl
  obtain ⟨a, hab⟩ := H.liveO b (by simp [Heap.isLive, hl])
  have hc := H.corr a b hab
  rw [hl] at hc
  revert hc
  cases hR.lookup? a <;> intro hc
  · exact hc.elim
  · exact noRef_of_valsRel ho hc.2.2.2

/-- `ρ` without the addresses that go to `G`. -/
def prune (G : List Addr) (ρ : AMap) : AMap := fun a => (ρ a).filter fun b => !G.contains b

theorem prune_some {G : List Addr} {ρ : AMap} {a b : Addr} : prune G ρ a = some b ↔ ρ a = some b ∧ b ∉ G := by
  simp [prune, Option.filter_eq_some_iff]

theorem valRel_prune {G : List Addr} {ρ : AMap} {v w : Val} (h : ValRel ρ v w) (hw : NoRef G w) :
    ValRel (prune G ρ) v w := by
  cases v with
  | ptr a => obtain ⟨b, hab, rfl⟩ := h; exact ⟨b, prune_some.mpr ⟨hab, hw b rfl⟩, rfl⟩
  | _ => exact h

theorem valsRel_prune {G : List Addr} {ρ : AMap} : ∀ {vs ws : List Val}, ValsRel ρ vs ws → (∀ w ∈ ws, NoRef G w) →
    ValsRel (prune G ρ) vs ws
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, hw =>
    ⟨valRel_prune h.1 (hw _ List.mem_cons_self), valsRel_prune h.2 fun w hm => hw w (List.mem_cons_of_mem _ hm)⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem heapRel_prune {n₀ : Nat} {ρ : AMap} {G : List Addr} {hR hO : Heap} (H : HeapRel n₀ ρ hR (strip G hO))
    (hn : HeapNoRef G (strip G hO)) : HeapRel n₀ (prune G ρ) hR (strip G hO) := by
  have hof : ∀ {a b}, prune G ρ a = some b → ρ a = some b := fun h => (prune_some.mp h).1
  refine ⟨fun a1 a2 b h1 h2 => H.inj a1 a2 b (hof h1) (hof h2), fun a b h => H.fixes a b (hof h), H.n0R, H.n0O,
    fun a b h => H.bound a b (hof h), fun a hl => ?_, fun b hl => ?_, fun a b h => ?_, H.posR, H.posO, H.nodupR, H.nodupO⟩
  · obtain ⟨b, hb⟩ := H.liveR a hl
    refine ⟨b, prune_some.mpr ⟨hb, fun hm => ?_⟩⟩
    have := H.isLive_eq hb
    rw [hl, Heap.isLive, lookup_strip_mem hO hm] at this; cases this
  · obtain ⟨a, ha⟩ := H.liveO b hl
    refine ⟨a, prune_some.mpr ⟨ha, fun hm => ?_⟩⟩
    rw [Heap.isLive, lookup_strip_mem hO hm] at hl; cases hl
  · have hc := H.corr a b (hof h)
    revert hc
    cases h1 : hR.lookup? a <;> cases h2 : (strip G hO).lookup? b <;> intro hc
    · trivial
    · exact hc.elim
    · exact hc.elim
    · exact ⟨hc.1, hc.2.1, hc.2.2.1, valsRel_prune hc.2.2.2 (hn b _ h2)⟩

/-- The result of an external call, as `ExtRename` and `ExtFrame` give it. -/
theorem liftG_of_frame {n₀ : Nat} {ρ : AMap} {G : List Addr} {hO h' : Heap} (hG : GOk n₀ ρ G hO)
    {Q : Val → Heap → Prop} {w : Val} (hL : Lift n₀ ρ Q w (strip G h')) (hk : Keep G hO h')
    (hn : hO.nextAddr ≤ h'.nextAddr) (hv : NoRef G w) (hh : HeapNoRef G (strip G h')) : LiftG n₀ ρ G Q w h' := by
  obtain ⟨ρ', hext, v, hR, hq, hvw, H⟩ := hL
  exact ⟨prune G ρ', fun a b hab => prune_some.mpr ⟨hext a b hab, hG.2.1 a b hab⟩, v, hR, hq, valRel_prune hvw hv,
    heapRel_prune H hh, gOk_step hG hk hn fun a b hab => (prune_some.mp hab).2⟩

/-! ## Alternatives and parameters -/

theorem foldl_bind_lookup {x : VarId} : ∀ (l : List (VarId × Val)) (env : VarEnv), (∀ p ∈ l, p.1 ≠ x) →
    (l.foldl (fun e (y, v) => e.bind y v) env).lookup? x = env.lookup? x
  | [], _, _ => rfl
  | (y, v) :: l, env, h => by
    rw [List.foldl_cons, foldl_bind_lookup l _ fun p hp => h p (List.mem_cons_of_mem _ hp), lookup_bind,
      ite_eq_right (Ne.symm (h _ List.mem_cons_self))]

theorem matchCases_same {nv : Nat} {s : Val} {h : Heap} {env env' : VarEnv} {d : Option Code} {b : Code} :
    ∀ {as : List (Alt Code)}, (∀ a ∈ as, ∀ x ∈ altBinders a, x < nv) → matchCases s h env as d = some (env', b) →
      SameNew nv env env'
  | [], _, hm => by
    simp only [matchCases, Option.map_eq_some_iff, Prod.mk.injEq] at hm
    obtain ⟨_, -, rfl, -⟩ := hm; exact fun _ _ => rfl
  | .litAlt l b' :: as, hb, hm => by
    simp only [matchCases] at hm
    split at hm
    · cases hm; exact fun _ _ => rfl
    · exact matchCases_same (fun a ha => hb a (List.mem_cons_of_mem _ ha)) hm
  | .ctorAlt t os ss b' :: as, hb, hm => by
    have hr := fun a ha => hb a (List.mem_cons_of_mem _ ha)
    cases s with
    | word _ _ => simp [matchCases] at hm
    | unit => simp [matchCases] at hm
    | imm n =>
      simp only [matchCases] at hm
      split at hm
      · cases hm; exact fun _ _ => rfl
      · exact matchCases_same hr hm
    | ptr a =>
      simp only [matchCases] at hm
      split at hm
      · cases hm
      · split at hm
        · split at hm
          · cases hm; exact fun _ _ => rfl
          · split at hm
            · simp only [Option.some.injEq, Prod.mk.injEq] at hm
              obtain ⟨rfl, -⟩ := hm
              have hb0 : ∀ x ∈ os ++ ss.map Prod.fst, x < nv := hb _ List.mem_cons_self
              intro x hx
              rw [foldl_bind_lookup, foldl_bind_lookup]
              · rintro ⟨y, v⟩ hp e
                have := hb0 y (List.mem_append_left _ (List.of_mem_zip hp).1)
                exact Nat.not_lt.mpr hx (show x < nv from e ▸ this)
              · rintro ⟨y, v⟩ hp e
                have := hb0 y (List.mem_append_right _ (List.of_mem_zip hp).1)
                exact Nat.not_lt.mpr hx (show x < nv from e ▸ this)
            · cases hm
        · exact matchCases_same hr hm

theorem bindParams_same {nv : Nat} : ∀ {ps : List Param} {vs : List Val} {env env' : VarEnv},
    ps.all (·.id < nv) = true → bindParamList ps vs env = some env' → SameNew nv env env'
  | [], [], _, _, _, h => by simp [bindParamList] at h; subst h; exact fun _ _ => rfl
  | p :: ps, v :: vs, env, env', hp, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [bindParamList] at h
    exact fun x hx => (bindParams_same hp.2 h x hx).trans (sameNew_bind env hp.1 v x hx)
  | [], _ :: _, _, _, _, h => by simp [bindParamList] at h
  | _ :: _, [], _, _, _, h => by simp [bindParamList] at h

theorem bindParams_append : ∀ {ps qs : List Param} {vs us : List Val} {env e1 : VarEnv},
    bindParamList ps vs env = some e1 → bindParamList (ps ++ qs) (vs ++ us) env = bindParamList qs us e1
  | [], _, [], _, _, _, h => by simp [bindParamList] at h; subst h; rfl
  | p :: ps, _, v :: vs, _, _, _, h => by
    simp only [bindParamList, List.cons_append] at h ⊢; exact bindParams_append h
  | [], _, _ :: _, _, _, _, h => by simp [bindParamList] at h
  | _ :: _, _, [], _, _, _, h => by simp [bindParamList] at h

/-- Binding new, distinct parameters: other variables keep their values, and the parameters hold the arguments. -/
theorem bindParams_new : ∀ {qs : List Param} {us : List Val} (env : VarEnv), qs.length = us.length →
    (qs.map (·.id)).Nodup → ∃ env', bindParamList qs us env = some env' ∧
      (∀ x, x ∉ qs.map (·.id) → env'.lookup? x = env.lookup? x) ∧
      (qs.map (·.id)).map env'.lookup? = us.map some
  | [], [], env, _, _ => ⟨env, rfl, fun _ _ => rfl, rfl⟩
  | q :: qs, u :: us, env, hl, hn => by
    obtain ⟨hq, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨env', h1, h2, h3⟩ := bindParams_new (env.bind q.id u) (by simpa using hl) hn
    refine ⟨env', h1, fun x hx => ?_, ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hx
      rw [h2 x hx.2, lookup_bind, ite_eq_right hx.1]
    · simp only [List.map_cons, h3, List.cons.injEq, and_true]
      rw [h2 _ hq, lookup_bind, ite_eq_left rfl]
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

theorem er_params {nv : Nat} {ρ : AMap} {eR eO eR' : VarEnv} (h : ER nv ρ eR eO) {ps : List Param} {vs ws : List Val}
    (hv : ValsRel ρ vs ws) (hb : bindParamList ps vs eR = some eR') :
    ∃ eO', bindParamList ps ws eO = some eO' ∧ ER nv ρ eR' eO' := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨eO', h1, h2⟩ := bindParamList_rel hv h hb
  exact ⟨eO', h1, _, fun x hx => hD x (List.mem_filter.mp hx).1, h2⟩

theorem read_length {env : VarEnv} : ∀ {xs : List VarId} {vs : List Val}, xs.mapM env.lookup? = some vs →
    xs.length = vs.length
  | [], vs, h => by simp at h; subst h; rfl
  | x :: xs, vs, h => by
    obtain ⟨v, vs', -, h2, rfl⟩ := mapM_cons_some h
    rw [List.length_cons, List.length_cons, read_length h2]

/-- The cells among some values. -/
def cellsOf (us : List Val) : List Addr := us.filterMap fun | .ptr a => some a | _ => none

theorem held_of_values {env : VarEnv} : ∀ {ws : List VarId} {us : List Val}, ws.map env.lookup? = us.map some →
    held env ws = cellsOf us
  | [], [], _ => rfl
  | w :: ws, u :: us, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have := held_of_values h.2
    simp only [held, cellsOf, List.filterMap_cons, h.1] at this ⊢
    cases u <;> simp [this]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The arguments for the new parameters can be read, and they hold the cells of `ws`. -/
theorem gives_values {nv : Nat} {env : VarEnv} {zs ws : List VarId} (hZ : Zs nv env zs) (hW : Ws nv env ws)
    {ts : List VarId} (h : gives zs ws ts = true) :
    ∃ us, ts.mapM env.lookup? = some us ∧ (∀ u ∈ us, (∃ n, u = .imm n) ∨ ∃ a, u = .ptr a) ∧
      (cellsOf us).Perm (held env ws) := by
  have hp : (ts.filter fun t => !zs.contains t).Perm ws := List.isPerm_iff.mp h
  have key : ∀ ts : List VarId, (∀ t ∈ ts, t ∉ zs → t ∈ ws) → ∃ us, ts.mapM env.lookup? = some us ∧
      (∀ u ∈ us, (∃ n, u = .imm n) ∨ ∃ a, u = .ptr a) ∧ cellsOf us = held env (ts.filter fun t => !zs.contains t) := by
    intro ts
    induction ts with
    | nil => exact fun _ => ⟨[], rfl, by simp, rfl⟩
    | cons t ts ih =>
      intro ht
      obtain ⟨us, h1, h2, h3⟩ := ih fun x hx => ht x (List.mem_cons_of_mem _ hx)
      by_cases hz : t ∈ zs
      · refine ⟨.imm 0 :: us, by simp [List.mapM_cons, (hZ t hz).2, h1], ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact .inl ⟨0, rfl⟩
          · exact h2 u hu
        · rw [List.filter_cons_of_neg (by simpa using hz), ← h3]; rfl
      · rw [List.filter_cons_of_pos (by simpa using hz)]
        rcases (hW t (ht t List.mem_cons_self hz)).2 with ⟨n, hl⟩ | ⟨a, hl⟩
        · refine ⟨.imm n :: us, by simp [List.mapM_cons, hl, h1], ?_, ?_⟩
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact .inl ⟨n, rfl⟩
            · exact h2 u hu
          · simp only [held, cellsOf, List.filterMap_cons, hl] at h3 ⊢; exact h3
        · refine ⟨.ptr a :: us, by simp [List.mapM_cons, hl, h1], ?_, ?_⟩
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact .inr ⟨a, rfl⟩
            · exact h2 u hu
          · simp only [held, cellsOf, List.filterMap_cons, hl] at h3 ⊢; rw [h3]
  obtain ⟨us, h1, h2, h3⟩ := key ts fun t ht hz => hp.mem_iff.mp (List.mem_filter.mpr ⟨ht, by simpa using hz⟩)
  exact ⟨us, h1, h2, h3 ▸ hp.filterMap _⟩

/-! ## What `check` accepts -/

theorem altsRel_of_check {nv : Nat} {zs ws : List VarId} {js : Joins} : ∀ {new old : List (Alt Code)},
    checkAlts nv zs ws js old new = true →
      AltsRel (fun a a' => check nv zs ws js (altBody a) (altBody a') = true) old new ∧
        ∀ a ∈ new, ∀ x ∈ altBinders a, x < nv
  | [], [], _ => ⟨trivial, by simp⟩
  | .litAlt l b :: as, .litAlt l' b' :: as', h => by
    simp only [checkAlts, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := altsRel_of_check h.2
    refine ⟨⟨h.1.1.symm, h.1.2, h1⟩, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [altBinders]
    · exact h2 a ha
  | .ctorAlt t os ss b :: as, .ctorAlt t' os' ss' b' :: as', h => by
    simp only [checkAlts, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ho⟩, hs⟩, hb⟩, hr⟩ := h
    obtain ⟨h1, h2⟩ := altsRel_of_check hr
    refine ⟨⟨⟨rfl, rfl, rfl⟩, hb, h1⟩, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · simpa using List.all_eq_true.mp ho x hx
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        simpa using List.all_eq_true.mp hs p hp
    · exact h2 a ha
  | [], _ :: _, h => by simp [checkAlts] at h
  | .litAlt _ _ :: _, [], h => by simp [checkAlts] at h
  | .ctorAlt _ _ _ _ :: _, [], h => by simp [checkAlts] at h
  | .litAlt _ _ :: _, .ctorAlt _ _ _ _ :: _, h => by simp [checkAlts] at h
  | .ctorAlt _ _ _ _ :: _, .litAlt _ _ :: _, h => by simp [checkAlts] at h

theorem opt_of_check {nv : Nat} {zs ws : List VarId} {js : Joins} {old new : Option Code}
    (h : checkOpt nv zs ws js old new = true) (c : Code) (hc : old = some c) :
    ∃ c', new = some c' ∧ check nv zs ws js c c' = true := by
  subst hc
  cases new with
  | none => simp [checkOpt] at h
  | some c' => exact ⟨c', rfl, by simpa [checkOpt] using h⟩

/-! ## The simulation -/

theorem kjps_cons {nv : Nat} {ρ : AMap} {j : JoinPointId × Nat} {js : Joins} {a b : JPEntry} {r s : List JPEntry}
    (h : KJP nv ρ j a b) (hr : KJPs nv ρ js r s) : KJPs nv ρ (j :: js) (a :: r) (b :: s) := by
  simp only [KJPs]; exact ⟨h, hr⟩

theorem inv_ret {nv : Nat} {zs ws : List VarId} {js : Joins} {cO : Code} {x : VarId}
    (hc : check nv zs ws js (.ret x) cO = true) (hs : settled nv cO = true) : cO = .ret x ∧ x < nv ∧ ws = [] := by
  cases cO
  case ret =>
    simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at hc
    obtain ⟨⟨hx, rfl⟩, rfl⟩ := hc
    exact ⟨rfl, hx, rfl⟩
  all_goals first
    | (simp [check] at hc; done)
    | (simp only [settled, decide_eq_true_eq] at hs; simp [check, Nat.not_le.mpr hs] at hc; done)
    | (unfold check at hc; split at hc <;> simp at hc; done)

theorem inv_letLit {nv : Nat} {zs ws : List VarId} {js : Joins} {cO : Code} {d : VarId} {t : LNIRType} {l : Lit} {k : Code}
    (hc : check nv zs ws js (.letLit d t l k) cO = true) (hs : settled nv cO = true) : ∃ k', cO = .letLit d t l k' ∧ d < nv ∧ check nv zs ws js k k' = true := by
  cases cO
  case letLit =>
    simp only [check, settled, decide_eq_true_eq] at hc hs
    rw [ite_eq_right (Nat.not_le.mpr hs)] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hc⟩ := hc
    exact ⟨_, rfl, hs, hc⟩
  all_goals first
    | (simp [check] at hc; done)
    | (simp only [settled, decide_eq_true_eq] at hs; simp [check, Nat.not_le.mpr hs] at hc; done)
    | (unfold check at hc; split at hc <;> simp at hc; done)

theorem inv_letOp {nv : Nat} {zs ws : List VarId} {js : Joins} {cO : Code} {d : VarId} {t : LNIRType} {op : PrimOp} {args : List VarId} {k : Code}
    (hc : check nv zs ws js (.letOp d t op args k) cO = true) (hs : settled nv cO = true) : ∃ k', cO = .letOp d t op args k' ∧ d < nv ∧ args.all (· < nv) = true ∧ check nv zs ws js k k' = true := by
  cases cO
  case letOp =>
    simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨hd, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ha⟩, hc⟩ := hc
    exact ⟨_, rfl, hd, ha, hc⟩
  all_goals first
    | (simp [check] at hc; done)
    | (simp only [settled, decide_eq_true_eq] at hs; simp [check, Nat.not_le.mpr hs] at hc; done)
    | (unfold check at hc; split at hc <;> simp at hc; done)

theorem inv_alloc {nv : Nat} {zs ws : List VarId} {js : Joins} {cO : Code} {d : VarId} {t : Nat} {os : List VarId} {ss : List (VarId × ScalarTy)} {k : Code}
    (hc : check nv zs ws js (.alloc d t os ss k) cO = true) (hs : settled nv cO = true) : 
    d < nv ∧ os.all (· < nv) = true ∧ ss.all (·.1 < nv) = true ∧ ∃ k', (cO = .alloc d t os ss k' ∧ check nv zs ws js k k' = true) ∨
      ∃ s ∈ ws, cO = .reuse d s t os ss k' ∧ check nv zs (ws.erase s) js k k' = true := by
  cases cO
  case alloc =>
    simp only [check, settled, decide_eq_true_eq] at hc hs
    rw [ite_eq_right (Nat.not_le.mpr hs)] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ho⟩, hss⟩, hc⟩ := hc
    exact ⟨hs, ho, hss, _, .inl ⟨rfl, hc⟩⟩
  case reuse =>
    simp only [check] at hc
    split at hc
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ho⟩, hss⟩, hsw⟩, hc⟩ := hc
      exact ⟨hd, ho, hss, _, .inr ⟨_, hsw, rfl, hc⟩⟩
    · cases hc
  all_goals first
    | (simp [check] at hc; done)
    | (simp only [settled, decide_eq_true_eq] at hs; simp [check, Nat.not_le.mpr hs] at hc; done)
    | (unfold check at hc; split at hc <;> simp at hc; done)

theorem inv_reuse {nv : Nat} {zs ws : List VarId} {js : Joins} {cO : Code} {d s : VarId} {t : Nat} {os : List VarId} {ss : List (VarId × ScalarTy)} {k : Code}
    (hc : check nv zs ws js (.reuse d s t os ss k) cO = true) (hs : settled nv cO = true) : 
    d < nv ∧ s < nv ∧ os.all (· < nv) = true ∧ ss.all (·.1 < nv) = true ∧
      ∃ k', cO = .reuse d s t os ss k' ∧ check nv zs ws js k k' = true := by
  cases cO
  case reuse =>
    simp only [check] at hc
    split at hc
    · cases hc
    · rename_i hs'
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ho⟩, hss⟩, hc⟩ := hc
      exact ⟨hd, Nat.lt_of_not_le hs', ho, hss, _, rfl, hc⟩
  all_goals first
    | (simp [check] at hc; done)
    | (simp only [settled, decide_eq_true_eq] at hs; simp [check, Nat.not_le.mpr hs] at hc; done)
    | (unfold check at hc; split at hc <;> simp at hc; done)

theorem inv_rcInc {nv : Nat} {zs ws : List VarId} {js : Joins} {cO : Code} {x : VarId} {n : Nat} {k : Code}
    (hc : check nv zs ws js (.rcInc x n k) cO = true) (hs : settled nv cO = true) : ∃ k', cO = .rcInc x n k' ∧ x < nv ∧ check nv zs ws js k k' = true := by
  cases cO
  case rcInc =>
    simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hx, rfl⟩, rfl⟩, hc⟩ := hc
    exact ⟨_, rfl, hx, hc⟩
  all_goals first
    | (simp [check] at hc; done)
    | (simp only [settled, decide_eq_true_eq] at hs; simp [check, Nat.not_le.mpr hs] at hc; done)
    | (unfold check at hc; split at hc <;> simp at hc; done)

theorem inv_rcDec {nv : Nat} {zs ws : List VarId} {js : Joins} {cO : Code} {x : VarId} {n : Nat} {k : Code}
    (hc : check nv zs ws js (.rcDec x n k) cO = true) (hs : settled nv cO = true) : ∃ k', cO = .rcDec x n k' ∧ x < nv ∧ check nv zs ws js k k' = true := by
  cases cO
  case rcDec =>
    simp only [check, settled, decide_eq_true_eq] at hc hs
    rw [ite_eq_right (Nat.not_le.mpr hs)] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨rfl, rfl⟩, hc⟩ := hc
    exact ⟨_, rfl, hs, hc⟩
  all_goals first
    | (simp [check] at hc; done)
    | (simp only [settled, decide_eq_true_eq] at hs; simp [check, Nat.not_le.mpr hs] at hc; done)
    | (unfold check at hc; split at hc <;> simp at hc; done)

theorem inv_call {nv : Nat} {zs ws : List VarId} {js : Joins} {cO : Code} {d : VarId} {t : LNIRType} {f : String} {args : List VarId} {k : Code}
    (hc : check nv zs ws js (.call d t f args k) cO = true) (hs : settled nv cO = true) : ∃ k', cO = .call d t f args k' ∧ d < nv ∧ args.all (· < nv) = true ∧ check nv zs ws js k k' = true := by
  cases cO
  case call =>
    simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨hd, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ha⟩, hc⟩ := hc
    exact ⟨_, rfl, hd, ha, hc⟩
  all_goals first
    | (simp [check] at hc; done)
    | (simp only [settled, decide_eq_true_eq] at hs; simp [check, Nat.not_le.mpr hs] at hc; done)
    | (unfold check at hc; split at hc <;> simp at hc; done)

theorem inv_cases {nv : Nat} {zs ws : List VarId} {js : Joins} {cO : Code} {x : VarId} {as : List (Alt Code)} {df : Option Code}
    (hc : check nv zs ws js (.cases x as df) cO = true) (hs : settled nv cO = true) : 
    ∃ as' df', cO = .cases x as' df' ∧ x < nv ∧ checkAlts nv zs ws js as as' = true ∧ checkOpt nv zs ws js df df' = true := by
  cases cO
  case cases =>
    simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hx, rfl⟩, has⟩, hdf⟩ := hc
    exact ⟨_, _, rfl, hx, has, hdf⟩
  all_goals first
    | (simp [check] at hc; done)
    | (simp only [settled, decide_eq_true_eq] at hs; simp [check, Nat.not_le.mpr hs] at hc; done)
    | (unfold check at hc; split at hc <;> simp at hc; done)

theorem inv_jp {nv : Nat} {zs ws : List VarId} {js : Joins} {cO : Code} {j : JoinPointId} {ps : List Param} {b k : Code}
    (hc : check nv zs ws js (.jp j ps b k) cO = true) (hs : settled nv cO = true) : 
    ∃ qs b' k', cO = .jp j (ps ++ qs) b' k' ∧ ps.all (·.id < nv) = true ∧ (∀ q ∈ qs.map (·.id), nv ≤ q ∧ q ∉ zs) ∧
      (qs.map (·.id)).Nodup ∧ check nv zs (qs.map (·.id)) ((j, qs.length) :: js.filter (·.1 != j)) b b' = true ∧
      check nv zs ws ((j, qs.length) :: js.filter (·.1 != j)) k k' = true := by
  cases cO
  case jp i ps' b' k' =>
    simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, htk⟩, hp⟩, hq1⟩, hq2⟩, hnd⟩, hcb⟩, hck⟩ := hc
    rw [List.length_map] at hcb hck
    refine ⟨ps'.drop ps.length, b', k', ?_, hp, fun q hq => ⟨?_, ?_⟩, hnd, hcb, hck⟩
    · conv => lhs; rw [← List.take_append_drop ps.length ps', htk]
    · simpa using List.all_eq_true.mp hq1 q hq
    · simpa using List.all_eq_true.mp hq2 q hq
  all_goals first
    | (simp [check] at hc; done)
    | (simp only [settled, decide_eq_true_eq] at hs; simp [check, Nat.not_le.mpr hs] at hc; done)
    | (unfold check at hc; split at hc <;> simp at hc; done)

theorem inv_jmp {nv : Nat} {zs ws : List VarId} {js : Joins} {cO : Code} {j : JoinPointId} {args : List VarId}
    (hc : check nv zs ws js (.jmp j args) cO = true) (hs : settled nv cO = true) : 
    ∃ ts, cO = .jmp j (args ++ ts) ∧ args.all (· < nv) = true ∧ ts.length = ((js.find? (·.1 == j)).map (·.2)).getD 0 ∧
      gives zs ws ts = true := by
  cases cO
  case jmp i args' =>
    simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨rfl, htk⟩, ha⟩, hlen⟩, hgv⟩ := hc
    exact ⟨args'.drop args.length, by conv => { lhs; rw [← List.take_append_drop args.length args', htk] }, ha, hlen, hgv⟩
  all_goals first
    | (simp [check] at hc; done)
    | (simp only [settled, decide_eq_true_eq] at hs; simp [check, Nat.not_le.mpr hs] at hc; done)
    | (unfold check at hc; split at hc <;> simp at hc; done)

theorem inv_guard {nv : Nat} {zs ws : List VarId} {js : Joins} {cO : Code} {c : GuardCond} {f r : Code}
    (hc : check nv zs ws js (.guard c f r) cO = true) (hs : settled nv cO = true) : 
    ∃ f' r', cO = .guard c f' r' ∧ c.readVars.all (· < nv) = true ∧ check nv zs ws js f f' = true ∧ check nv zs ws js r r' = true := by
  cases cO
  case guard =>
    simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨rfl, hv⟩, h1⟩, h2⟩ := hc
    exact ⟨_, _, rfl, hv, h1, h2⟩
  all_goals first
    | (simp [check] at hc; done)
    | (simp only [settled, decide_eq_true_eq] at hs; simp [check, Nat.not_le.mpr hs] at hc; done)
    | (unfold check at hc; split at hc <;> simp at hc; done)

theorem check_sim {n₀ : Nat} {progR progO : ProgEnv} (hx : progO.extCall = progR.extCall)
    (hX : ExtRename n₀ progR) (hF : ExtFrame progR)
    (hdecl : ∀ fn d, progR.decls.find? (·.name == fn) = some d → ∃ d' nv, progO.decls.find? (·.name == fn) = some d' ∧
      d'.params = d.params ∧ d.params.all (·.id < nv) = true ∧ check nv [] [] [] d.body d'.body = true)
    (hnone : ∀ fn, progR.decls.find? (·.name == fn) = none → progO.decls.find? (·.name == fn) = none)
    {envR : VarEnv} {jpsR : JPEnv} {hR : Heap} {c : Code} {Q : Val → Heap → Prop} (hEv : OmniEval progR envR jpsR hR c Q) :
    ∀ {nv : Nat} {ρ : AMap} {F : List Addr} {zs ws : List VarId} {js : Joins} {envO : VarEnv} {jpsO : JPEnv} {hO : Heap}
      {cO : Code}, Inv n₀ nv ρ F zs ws js envR envO jpsR jpsO hR hO → check nv zs ws js c cO = true →
      OmniEval progO envO jpsO hO cO (LiftG n₀ ρ F Q) := by
  induction hEv with
  | @ret env jps h x v Q hl hw hq =>
    intro nv ρ F zs ws js envO jpsO hO cO I hc
    obtain ⟨zs, ws, envO, hO, cO, I, hc, hs, back⟩ := peel (prog := progO) cO I hc
    refine back _ ?_
    obtain ⟨rfl, hx, rfl⟩ := inv_ret hc hs
    obtain ⟨H, hG, hE, -, -, -⟩ := I
    obtain ⟨w, hlw, hv⟩ := er_lookup hE hx hl
    exact .ret hlw (wf_of_strip ((valWellFormed_rel H hv).trans hw)) ⟨ρ, aext_refl ρ, v, h, hq, hv, H, hG⟩
  | @letLit env jps h dst ty lit k Q _ ih =>
    intro nv ρ F zs ws js envO jpsO hO cO I hc
    obtain ⟨zs, ws, envO, hO, cO, I, hc, hs, back⟩ := peel (prog := progO) cO I hc
    refine back _ ?_
    obtain ⟨k', rfl, hs, hc⟩ := inv_letLit hc hs
    exact .letLit (ih (inv_bind I (aext_refl ρ) hs (valRel_refl_nonptr (evalLit_ne_ptr lit)) (fun _ h => h) I.1 I.2.1) hc)
  | @letOp env jps h dst ty op args argVals v k Q hm he _ ih =>
    intro nv ρ F zs ws js envO jpsO hO cO I hc
    obtain ⟨zs, ws, envO, hO, cO, I, hc, hs, back⟩ := peel (prog := progO) cO I hc
    refine back _ ?_
    obtain ⟨k', rfl, hd, ha, hc⟩ := inv_letOp hc hs
    obtain ⟨ws', hm', hvs⟩ := er_mapM I.2.2.1 ha hm
    obtain ⟨w, he', hv⟩ := evalPrimOp_rel I.1 hvs he
    exact .letOp hm' (evalPrimOp_strip he') (ih (inv_bind I (aext_refl ρ) hd hv (fun _ h => h) I.1 I.2.1) hc)
  | @alloc env jps h h' dst tag objs scalars objVals scPairs v k Q hm hsc ha _ ih =>
    intro nv ρ F zs ws js envO jpsO hO cO I hc
    obtain ⟨zs, ws, envO, hO, cO, I, hc, hs, back⟩ := peel (prog := progO) cO I hc
    refine back _ ?_
    obtain ⟨hd, ho, hss, k', (⟨rfl, hck⟩ | ⟨s, hsw, rfl, hck⟩)⟩ := inv_alloc hc hs
    · obtain ⟨ws', hm', hvs⟩ := er_mapM I.2.2.1 ho hm
      obtain ⟨ρ', w, hO', ha', hext, hv, H', G'⟩ := alloc_step I.1 I.2.1 hvs ha
      exact .alloc hm' (er_scalars I.2.2.1 hss hsc) ha'
        (OmniEval.mono (ih (inv_bind I hext hd hv (fun _ h => h) H' G') hck) fun _ _ hq => liftG_mono hext hq)
    · obtain ⟨ws', hm', hvs⟩ := er_mapM I.2.2.1 ho hm
      have hsub : ∀ w ∈ ws.erase s, w ∈ ws := fun w hw => List.mem_of_mem_erase hw
      rcases inv_take I hsw with ⟨⟨m, hl⟩, H, hG⟩ | ⟨g, hl, H, hG⟩
      · obtain ⟨ρ', w, hO', ha', hext, hv, H', G'⟩ := alloc_step H hG hvs ha
        exact .reuse hl hm' (er_scalars I.2.2.1 hss hsc) ha'
          (OmniEval.mono (ih (inv_bind I hext hd hv hsub H' G') hck) fun _ _ hq => liftG_mono hext hq)
      · obtain ⟨ρ', w, hO', ha', hext, hv, H', G'⟩ := reuse_blank H hG hvs ha
        exact .reuse hl hm' (er_scalars I.2.2.1 hss hsc) ha'
          (OmniEval.mono (ih (inv_bind I hext hd hv hsub H' G') hck) fun _ _ hq => liftG_mono hext hq)
  | @reuse env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q hsl hm hsc ha _ ih =>
    intro nv ρ F zs ws js envO jpsO hO cO I hc
    obtain ⟨zs, ws, envO, hO, cO, I, hc, hs, back⟩ := peel (prog := progO) cO I hc
    refine back _ ?_
    obtain ⟨hd, hs', ho, hss, k', rfl, hck⟩ := inv_reuse hc hs
    obtain ⟨ws', hm', hvs⟩ := er_mapM I.2.2.1 ho hm
    obtain ⟨sw, hsl', hsv⟩ := er_lookup I.2.2.1 hs' hsl
    obtain ⟨ρ', w, hO', ha', hext, hv, H', G'⟩ := reuse_step I.1 I.2.1 hsv hvs ha
    exact .reuse hsl' hm' (er_scalars I.2.2.1 hss hsc) ha'
      (OmniEval.mono (ih (inv_bind I hext hd hv (fun _ h => h) H' G') hck) fun _ _ hq => liftG_mono hext hq)
  | @rcInc env jps h h' src v n k Q hl hi _ ih =>
    intro nv ρ F zs ws js envO jpsO hO cO I hc
    obtain ⟨zs, ws, envO, hO, cO, I, hc, hs, back⟩ := peel (prog := progO) cO I hc
    refine back _ ?_
    obtain ⟨k', rfl, hx, hc⟩ := inv_rcInc hc hs
    obtain ⟨w, hl', hv⟩ := er_lookup I.2.2.1 hx hl
    obtain ⟨hO', hi', H', G'⟩ := rcInc_step I.1 I.2.1 hv hi
    exact .rcInc hl' hi' (ih (inv_heap I (fun _ h => h) H' G') hc)
  | @rcDec env jps h h' src v n k Q hl hi _ ih =>
    intro nv ρ F zs ws js envO jpsO hO cO I hc
    obtain ⟨zs, ws, envO, hO, cO, I, hc, hs, back⟩ := peel (prog := progO) cO I hc
    refine back _ ?_
    obtain ⟨k', rfl, hs, hc⟩ := inv_rcDec hc hs
    obtain ⟨w, hl', hv⟩ := er_lookup I.2.2.1 hs hl
    obtain ⟨hO', hi', H', G'⟩ := rcDec_step I.1 I.2.1 hv hi
    exact .rcDec hl' hi' (ih (inv_heap I (fun _ h => h) H' G') hc)
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hm hf hb _ _ ihb ihk =>
    intro nv ρ F zs ws js envO jpsO hO cO I hc
    obtain ⟨zs, ws, envO, hO, cO, I, hc, hs, back⟩ := peel (prog := progO) cO I hc
    refine back _ ?_
    obtain ⟨k', rfl, hd, ha, hc⟩ := inv_call hc hs
    obtain ⟨ws', hm', hvs⟩ := er_mapM I.2.2.1 ha hm
    obtain ⟨d', nv', hf', hpar, hp, hcb⟩ := hdecl _ _ hf
    obtain ⟨cE, hb', hE'⟩ := er_params (nv := nv') ⟨[], by simp, envRel_nil ρ⟩ hvs hb
    have I' : Inv n₀ nv' ρ (held envO ws ++ F) [] [] [] calleeEnv cE [] [] h hO :=
      ⟨I.1, I.2.1, hE', by simp [Zs], by simp [Ws], by simp [KJPs]⟩
    refine .callInternal hm' hf' (hpar ▸ hb') (ihb I' hcb) ?_
    intro w hMid ⟨ρ', hext, v, hR', hq, hv, H', G'⟩
    exact OmniEval.mono (ihk v hR' hq (inv_bind I hext hd hv (fun _ h => h) H' G') hc) fun _ _ hq => liftG_mono hext hq
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hm hf hxc _ ihk =>
    intro nv ρ F zs ws js envO jpsO hO cO I hc
    obtain ⟨zs, ws, envO, hO, cO, I, hc, hs, back⟩ := peel (prog := progO) cO I hc
    refine back _ ?_
    obtain ⟨k', rfl, hd, ha, hc⟩ := inv_call hc hs
    obtain ⟨ws', hm', hvs⟩ := er_mapM I.2.2.1 ha hm
    have hcall := hF _ ws' (held envO ws ++ F) hO _ (fun g hg => (I.2.1.2.2 g hg).2) (noRef_of_valsRel I.2.1.2.1 hvs)
      (heapNoRef_of_rel I.1 I.2.1.2.1) (hX _ argVals ws' h _ ρ Qmid hxc I.1 hvs)
    refine .callExtern hm' (hnone _ hf) (hx ▸ hcall) ?_
    intro w hMid ⟨hL, hk, hn, hnv, hnh⟩
    obtain ⟨ρ', hext, v, hR', hq, hv, H', G'⟩ := liftG_of_frame I.2.1 hL hk hn hnv hnh
    exact OmniEval.mono (ihk v hR' hq (inv_bind I hext hd hv (fun _ h => h) H' G') hc) fun _ _ hq => liftG_mono hext hq
  | @cases env jps h scrut scrutVal alts default? env' branch Q hl hmc _ ih =>
    intro nv ρ F zs ws js envO jpsO hO cO I hc
    obtain ⟨zs, ws, envO, hO, cO, I, hc, hs, back⟩ := peel (prog := progO) cO I hc
    refine back _ ?_
    obtain ⟨as', df', rfl, hx, has, hdf⟩ := inv_cases hc hs
    obtain ⟨H, hG, ⟨D, hD, hE⟩, hZ, hW, hJ⟩ := I
    obtain ⟨sw, hl', hsv⟩ := er_lookup ⟨D, hD, hE⟩ hx hl
    obtain ⟨hA, hbs⟩ := altsRel_of_check has
    obtain ⟨envO', br', hmc', hor⟩ := matchCases_rel H hE hsv _ (fun c c' => check nv zs ws js c c' = true)
      hA (opt_of_check hdf) hmc
    have hsm := matchCases_same hbs hmc'
    have hh := held_congr hsm (fun w hw => (hW w hw).1)
    have mk : ER nv ρ env' envO' → Inv n₀ nv ρ F zs ws js env' envO' jps jpsO h hO := fun hE' =>
      ⟨hh ▸ H, hh ▸ hG, hE', zs_congr hsm hZ, ws_congr hsm hW, hJ⟩
    refine .cases hl' (matchCases_strip hmc') ?_
    rcases hor with ⟨a, a', -, hP, rfl, rfl, hE'⟩ | ⟨hP, hE'⟩
    · exact ih (mk ⟨_, fun x hx => hD x (List.mem_filter.mp hx).1, hE'⟩) hP
    · exact ih (mk ⟨D, hD, hE'⟩) hP
  | @jp env jps h id params body k Q _ ih =>
    intro nv ρ F zs ws js envO jpsO hO cO I hc
    obtain ⟨zs, ws, envO, hO, cO, I, hc, hs, back⟩ := peel (prog := progO) cO I hc
    refine back _ ?_
    obtain ⟨qs, b', k', rfl, hp, hq, hnd, hcb, hck⟩ := inv_jp hc hs
    obtain ⟨H, hG, hE, hZ, hW, hJ⟩ := I
    have hK : KJP nv ρ (id, qs.length) (.mk id params env jps body) (.mk id (params ++ qs) envO jpsO b') := by
      simp only [KJP]; exact ⟨trivial, trivial, qs, zs, js, rfl, rfl, hp, hq, hnd, hcb, hE, hZ, hJ⟩
    exact .jp (ih ⟨H, hG, hE, hZ, hW, kjps_cons hK (kjps_filter _ hJ)⟩ hck)
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hm hf hb _ ih =>
    intro nv ρ F zs ws js envO jpsO hO cO I hc
    obtain ⟨zs, ws, envO, hO, cO, I, hc, hs, back⟩ := peel (prog := progO) cO I hc
    refine back _ ?_
    obtain ⟨ts, rfl, ha, hlen, hgv⟩ := inv_jmp hc hs
    obtain ⟨H, hG, hE, hZ, hW, hJ⟩ := I
    obtain ⟨⟨i', ps', capO, cjO, bO⟩, ⟨j1, m⟩, hf', hfj, hK⟩ := kjps_find _ hJ hf
    have hK0 := hK
    simp only [KJP] at hK
    obtain ⟨rfl, rfl, qs, zs', js', rfl, hqm, hps, hq, hnd, hcb, hEc, hZc, hJc⟩ := hK
    obtain ⟨ws', hm', hvs⟩ := er_mapM hE ha hm
    obtain ⟨us, hum, hus, hperm⟩ := gives_values hZ hW hgv
    obtain ⟨e1, hb1, hE1⟩ := er_params hEc hvs hb
    have hul : us.length = qs.length := by
      rw [hqm, ← read_length hum, hlen, hfj]; rfl
    obtain ⟨e2, hb2, hsame, hvals⟩ := bindParams_new e1 hul.symm hnd
    have hsm1 := bindParams_same hps hb1
    have hargs : (args ++ ts).mapM envO.lookup? = some (ws' ++ us) := by
      rw [List.mapM_append, hm', hum]; rfl
    have hh : held e2 (qs.map (·.id)) = cellsOf us := held_of_values hvals
    have hpF : (held envO ws ++ F).Perm (held e2 (qs.map (·.id)) ++ F) := (hh ▸ hperm.symm).append_right F
    refine .jmp hargs hf' ((bindParams_append hb1).trans hb2)
      (ih ⟨strip_congr (fun a => hpF.mem_iff) hO ▸ H, gOk_perm hpF hG, ?_, ?_, ?_, kjps_cons hK0 (kjps_filter _ hJc)⟩ hcb)
    · obtain ⟨D, hD, hE1⟩ := hE1
      refine ⟨D ++ qs.map (·.id), fun x hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · exact (hq x hx).1
      · rw [hsame x fun hm => hx (List.mem_append_right _ hm)]
        exact hE1 x fun hm => hx (List.mem_append_left _ hm)
    · intro z hz
      refine ⟨(hZc z hz).1, ?_⟩
      rw [hsame z fun hm => (hq z hm).2 hz, hsm1 z (hZc z hz).1]; exact (hZc z hz).2
    · intro w hw
      refine ⟨(hq w hw).1, ?_⟩
      have : e2.lookup? w ∈ us.map some := hvals ▸ List.mem_map_of_mem hw
      obtain ⟨u, hu, e⟩ := List.mem_map.mp this
      rw [← e]
      rcases hus u hu with ⟨n, rfl⟩ | ⟨a, rfl⟩
      · exact .inl ⟨n, rfl⟩
      · exact .inr ⟨a, rfl⟩
  | @guardTrue env jps h cond fast refFallback Q hg _ ih =>
    intro nv ρ F zs ws js envO jpsO hO cO I hc
    obtain ⟨zs, ws, envO, hO, cO, I, hc, hs, back⟩ := peel (prog := progO) cO I hc
    refine back _ ?_
    obtain ⟨f', r', rfl, hv, h1, h2⟩ := inv_guard hc hs
    obtain ⟨D, hD, hE⟩ := I.2.2.1
    exact .guardTrue (evalGuard_strip ((evalGuard_rel I.1 hE _ fun x hx hd =>
      Nat.not_le.mpr (by simpa using List.all_eq_true.mp hv x hx) (hD x hd)).trans hg)) (ih I h1)
  | @guardFalse env jps h cond fast refFallback Q hg _ ih =>
    intro nv ρ F zs ws js envO jpsO hO cO I hc
    obtain ⟨zs, ws, envO, hO, cO, I, hc, hs, back⟩ := peel (prog := progO) cO I hc
    refine back _ ?_
    obtain ⟨f', r', rfl, hv, h1, h2⟩ := inv_guard hc hs
    obtain ⟨D, hD, hE⟩ := I.2.2.1
    exact .guardFalse (evalGuard_strip ((evalGuard_rel I.1 hE _ fun x hx hd =>
      Nat.not_le.mpr (by simpa using List.all_eq_true.mp hv x hx) (hD x hd)).trans hg)) (ih I h2)

/-! ## The module -/

theorem runDecl_eq (d : Decl) : (runDecl d).name = d.name ∧ (runDecl d).params = d.params := by
  have key : ∀ (b c : Bool) (body : Code), (if b then d else if c then { d with body } else d).name = d.name ∧
      (if b then d else if c then { d with body } else d).params = d.params := by
    intro b c body; cases b <;> cases c <;> exact ⟨rfl, rfl⟩
  exact key _ _ _

theorem find_runDecl {fn : String} {d : Decl} {l : List Decl} (h : l.find? (·.name == fn) = some d) :
    (l.map runDecl).find? (·.name == fn) = some (runDecl d) := by
  have e : ((fun x : Decl => x.name == fn) ∘ runDecl) = fun x => x.name == fn := by
    funext x; simp [(runDecl_eq x).1]
  rw [List.find?_map, e, h]; rfl

theorem find_runDecl_none {fn : String} {l : List Decl} (h : l.find? (·.name == fn) = none) :
    (l.map runDecl).find? (·.name == fn) = none := by
  have e : ((fun x : Decl => x.name == fn) ∘ runDecl) = fun x => x.name == fn := by
    funext x; simp [(runDecl_eq x).1]
  rw [List.find?_map, e, h]; rfl

/-- **`DropToken` refines**, for every module. -/
theorem dropToken_modRefines {ext : ExtOracle} (hX : ∀ n₀ m, ExtRename n₀ (progOf ext m))
    (hF : ∀ m, ExtFrame (progOf ext m)) (m : Module) : ModRefines ext perceusAdm m (runModule m) := by
  unfold runModule; split
  · exact ModRefines.refl _ _ _
  unfold runChecked; dsimp only
  split
  · rename_i hall
    have hck : ∀ fn d, m.decls.find? (·.name == fn) = some d → d.params.all (·.id < d.maxVar + 1) = true ∧
        check (d.maxVar + 1) [] [] [] d.body (runDecl d).body = true := fun fn d hd => by
      have := List.all_eq_true.mp hall d (List.mem_of_find?_eq_some hd)
      simp only [checkDecl, Bool.and_eq_true] at this
      exact ⟨this.1.2, this.2⟩
    intro fn d hd
    refine ⟨runDecl d, find_runDecl hd, (runDecl_eq d).2, ?_⟩
    rintro roots env h Q ⟨hW, henv, hroots⟩ hQ hE
    have hnil : ∀ h : Heap, strip [] h = h := fun h => by
      show Heap.mk _ _ = h; rw [List.filter_eq_self.mpr (by simp)]
    have hst := hnil h
    have hS := check_sim (progR := progOf ext m) (progO := progOf ext { m with decls := m.decls.map runDecl }) rfl
      (hX h.nextAddr _) (hF _)
      (fun fn d hd => ⟨runDecl d, _, find_runDecl hd, (runDecl_eq d).2, hck fn d hd⟩)
      (fun fn hn => find_runDecl_none hn) hE (ρ := idBelow h.nextAddr) (F := []) (zs := []) (ws := []) (js := [])
      (envO := env) (jpsO := []) (hO := h)
      ⟨by simpa [held, hst] using heapRel_init hW, by simp [held, GOk, Off], ⟨[], by simp, envRel_init henv⟩,
        by simp [Zs], by simp [Ws], by simp [KJPs]⟩ (hck fn d hd).2
    refine OmniEval.mono hS fun w h' ⟨ρ', he, v, hR, hq, hv, H, _⟩ => ?_
    have hst' := hnil h'
    exact lift_obsClosed hQ hroots ⟨ρ', he, v, hR, hq, hv, hst' ▸ H⟩
  · exact ModRefines.refl _ _ _

end LeanNative.Proofs.Passes.DropTokenSim
