import LeanNative.Proofs.Passes.JoinCasesFacts
import LeanNative.Proofs.Passes.ModRefines

/-!
# `JoinCases` refines (`LeanNative.Proofs.Passes.JoinCasesProofs`)

`joinCases_modRefines`: the module after `JoinCases` refines the module before it, for every module, oracle and
admission. Nothing is assumed about the plan, only that `check` accepted it. The heap is the same on both sides.
-/

namespace LeanNative.Proofs.Passes.JoinCasesSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform.JoinCases
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-! ## Joins in scope -/

/-- The new joins `jps'` do for the jumps to the old join what `t` says. The number bounds how often one looks behind a
join; a run uses it one step at a time. -/
def EntR (nv : Nat) (H : List (JoinPointId × Hint)) : Nat → Target → JPEntry → JPEnv → Prop
  | 0, _, _, _ => True
  | n + 1, .same j σ J, .mk i ps env jps b, jps' => ∃ env' cap' b' f,
      jps'.find? (fun e => e.id == j) = some (.mk j ps env' cap' b') ∧ i = j ∧ EnvR nv σ env env' ∧ RenOk nv σ ∧
      ps.all (bindOk nv σ ·.id) = true ∧ Joins.free J j = true ∧
      check nv H f σ [] ((j, .same j σ J) :: J) b b' = true ∧
      ∀ i t e, Joins.get? J i = some t → jps.find? (fun e => e.id == i) = some e → EntR nv H n t e cap'
  | n + 1, .split i to σ J, .mk j ps env jps b, jps' => ∃ x as,
      b = .cases x as none ∧ (ps.map (·.id))[i]? = some x ∧ (ps.map (·.id)).Nodup ∧ Joins.get? J j = none ∧
      RenOk nv σ ∧ ∀ t j2, (t, j2) ∈ to → ∃ qs env' cap' b' f c,
        jps'.find? (fun e => e.id == j2) = some (.mk j2 qs env' cap' b') ∧ EnvR nv σ env env' ∧
        paramsOk nv ps qs σ = true ∧ Joins.free J j2 = true ∧ altOf t as = some c ∧
        check nv H f (addRen ps qs σ) [] J c b' = true ∧
        ∀ i t e, Joins.get? J i = some t → jps.find? (fun e => e.id == i) = some e → EntR nv H n t e cap'
  | n + 1, .fwd is t, .mk j ps _ jps b, jps' => ∃ i ys,
      b = .jmp i ys ∧ i ≠ j ∧ pick is (ps.map (·.id)) = some ys ∧ (ps.map (·.id)).Nodup ∧
      ∀ e, jps.find? (fun e => e.id == i) = some e → EntR nv H n t e jps'

def JR (nv : Nat) (H : List (JoinPointId × Hint)) (J : Joins) (jps jps' : JPEnv) : Prop :=
  ∀ n i t e, Joins.get? J i = some t → jps.find? (fun e => e.id == i) = some e → EntR nv H n t e jps'

theorem find_ne {i j : JoinPointId} (h : i ≠ j) : ∀ {l : JPEnv},
    (l.filter (fun e => e.id != j)).find? (fun e => e.id == i) = l.find? (fun e => e.id == i)
  | [] => rfl
  | e :: l => by
    by_cases ha : e.id = j
    · rw [List.filter_cons_of_neg (by simp [ha]), find_ne h, List.find?_cons_of_neg (by simpa [ha] using Ne.symm h)]
    · rw [List.filter_cons_of_pos (by simp [ha]), List.find?_cons, List.find?_cons, find_ne h]

theorem find_cons_ne {i : JoinPointId} {E : JPEntry} {l : JPEnv} (h : i ≠ E.id) :
    (E :: l.filter (fun x => x.id != E.id)).find? (fun x => x.id == i) = l.find? (fun x => x.id == i) := by
  rw [List.find?_cons_of_neg (by simpa using Ne.symm h), find_ne h]

/-- A new join with an unused name disturbs nothing. -/
theorem EntR.push {nv : Nat} {H : List (JoinPointId × Hint)} {E : JPEntry} : ∀ {n : Nat} {t : Target} {e : JPEntry} {jps' : JPEnv},
    t.names.contains E.id = false → EntR nv H n t e jps' → EntR nv H n t e (E :: jps'.filter (fun x => x.id != E.id))
  | 0, _, _, _, _, _ => by simp only [EntR]
  | n + 1, .same j σ J, .mk i ps env jps b, jps', hn, h => by
    simp only [EntR] at h ⊢
    obtain ⟨env', cap', b', f, hf, r⟩ := h
    exact ⟨env', cap', b', f, by rw [find_cons_ne (by simpa [Target.names, eq_comm] using hn)]; exact hf, r⟩
  | n + 1, .split i to σ J, .mk j ps env jps b, jps', hn, h => by
    simp only [EntR] at h ⊢
    obtain ⟨x, as, h1, h2, h3, h4, h5, h⟩ := h
    refine ⟨x, as, h1, h2, h3, h4, h5, fun t j2 hm => ?_⟩
    obtain ⟨qs, env', cap', b', f, c, hf, r⟩ := h t j2 hm
    refine ⟨qs, env', cap', b', f, c, ?_, r⟩
    rw [find_cons_ne]; exact hf
    rintro rfl
    simp only [Target.names, List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, not_exists, not_and] at hn
    exact hn _ hm rfl
  | n + 1, .fwd is t, .mk j ps env jps b, jps', hn, h => by
    simp only [EntR] at h ⊢
    obtain ⟨i, ys, h1, h2, h3, h4, h⟩ := h
    exact ⟨i, ys, h1, h2, h3, h4, fun e he => EntR.push (by simpa [Target.names] using hn) (h e he)⟩

theorem get_cons (J : Joins) (j i : JoinPointId) (t : Target) :
    Joins.get? ((j, t) :: J) i = if i = j then some t else Joins.get? J i := by
  unfold Joins.get?
  by_cases h : i = j
  · subst h; simp
  · rw [List.find?_cons_of_neg (by simpa using Ne.symm h), ite_eq_right h]

theorem free_get {J : Joins} {j i : JoinPointId} {t : Target} (h : Joins.free J j = true) (hi : Joins.get? J i = some t) :
    t.names.contains j = false := by
  simp only [Joins.get?, Option.map_eq_some_iff] at hi
  obtain ⟨p, hp, rfl⟩ := hi
  simpa using List.all_eq_true.mp h p (List.mem_of_find?_eq_some hp)

theorem JR.push {nv : Nat} {H : List (JoinPointId × Hint)} {J : Joins} {jps jps' : JPEnv} {E : JPEntry}
    (h : JR nv H J jps jps') (hf : Joins.free J E.id = true) : JR nv H J jps (E :: jps'.filter (fun x => x.id != E.id)) :=
  fun n i t e hi he => (h n i t e hi he).push (free_get hf hi)

/-- The old join `j` comes into scope and goes to `t`. -/
theorem JR.cons {nv : Nat} {H : List (JoinPointId × Hint)} {J : Joins} {jps jps' : JPEnv} {t : Target} {E : JPEntry}
    (h : JR nv H J jps jps') (ht : ∀ n, EntR nv H n t E jps') :
    JR nv H ((E.id, t) :: J) (E :: jps.filter (fun x => x.id != E.id)) jps' := by
  intro n i t' e hi he
  rw [get_cons] at hi
  split at hi
  · rename_i hij; subst hij; cases hi
    rw [List.find?_cons_of_pos (by simp)] at he; cases he; exact ht n
  · rename_i hij; rw [find_cons_ne hij] at he; exact h n i t' e hi he

theorem JR.skip {nv : Nat} {H : List (JoinPointId × Hint)} {J : Joins} {jps jps' : JPEnv} {E : JPEntry}
    (h : JR nv H J jps jps') (hn : Joins.get? J E.id = none) :
    JR nv H J (E :: jps.filter (fun x => x.id != E.id)) jps' := by
  intro n i t e hi he
  rw [find_cons_ne (fun e => by rw [e, hn] at hi; cases hi)] at he; exact h n i t e hi he

theorem get_drop (J : Joins) (j i : JoinPointId) :
    Joins.get? (J.filter (·.1 != j)) i = if i = j then none else Joins.get? J i := get_filter

theorem JR.drop {nv : Nat} {H : List (JoinPointId × Hint)} {J : Joins} {jps jps' : JPEnv} (h : JR nv H J jps jps')
    (j : JoinPointId) : JR nv H (J.filter (·.1 != j)) jps jps' := by
  intro n i t e hi he
  rw [get_drop] at hi
  split at hi
  · cases hi
  · exact h n i t e hi he

/-- An unchanged join, as its own body sees it. -/
theorem JR.same {nv : Nat} {H : List (JoinPointId × Hint)} {J : Joins} {jps cap' : JPEnv} {σ : Ren} {j : JoinPointId}
    {ps : List Param} {env env' : VarEnv} {b b' : Code} {f : Nat} (h : JR nv H J jps cap') (hE : EnvR nv σ env env')
    (hσ : RenOk nv σ) (hp : ps.all (bindOk nv σ ·.id) = true) (hf : Joins.free J j = true)
    (hc : check nv H f σ [] ((j, .same j σ J) :: J) b b' = true) :
    JR nv H ((j, .same j σ J) :: J) (.mk j ps env jps b :: jps.filter (fun x => x.id != j))
      (.mk j ps env' cap' b' :: cap'.filter (fun x => x.id != j)) := by
  refine JR.cons (E := .mk j ps env jps b) (h.push (E := .mk j ps env' cap' b') hf) fun n => ?_
  cases n with
  | zero => simp only [EntR]
  | succ n =>
    simp only [EntR]
    exact ⟨env', cap', b', f, by simp [JPEntry.id], trivial, hE, hσ, hp, hf, hc, h n⟩

/-! ## Jumps -/

/-- A jump to the old join with the values `vs` is a jump to `j'` with the values `us`. -/
def JumpV (h : Heap) (j' : JoinPointId) (us : List Val) : Target → List Val → Prop
  | .same j _ _, vs => j' = j ∧ us = vs
  | .split i to _ _, vs => us = vs ∧ ∃ t v, vs[i]? = some v ∧ TagOk h v t ∧ (t, j') ∈ to
  | .fwd is t, vs => ∃ ws, pickV is vs = some ws ∧ JumpV h j' us t ws

theorem jumpV_of_ok {nv : Nat} {σ : Ren} {T : Tags} {env env' : VarEnv} {h : Heap} (hE : EnvR nv σ env env')
    (hT : TagsOk T env h) {j' : JoinPointId} {xs' : List VarId} : ∀ {t : Target} {xs : List VarId} {vs : List Val},
      xs.all (· < nv) = true → xs.mapM env.lookup? = some vs → jumpOk σ T xs j' xs' t = true →
        ∃ us, xs'.mapM env'.lookup? = some us ∧ JumpV h j' us t vs
  | .same j _ _, xs, vs, ha, hx, hj => by
    simp only [jumpOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
    exact ⟨vs, hj.2 ▸ hE.mapM ha hx, hj.1, rfl⟩
  | .split i to _ _, xs, vs, ha, hx, hj => by
    simp only [jumpOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
    obtain ⟨hj, he⟩ := hj
    refine ⟨vs, he ▸ hE.mapM ha hx, rfl, ?_⟩
    split at hj
    · rename_i t ht
      obtain ⟨x, hi, ht⟩ := Option.bind_eq_some_iff.mp ht
      obtain ⟨v, hv, hl⟩ := mapM_get hx hi
      exact ⟨t, v, hv, hT x t ht v hl, by simpa using hj⟩
    · cases hj
  | .fwd is t, xs, vs, ha, hx, hj => by
    simp only [jumpOk] at hj
    split at hj
    · rename_i ys hp
      obtain ⟨ws, h1, h2⟩ := pick_vals hx hp
      have hys : ys.all (· < nv) = true := List.all_eq_true.mpr (pick_mem (List.all_eq_true.mp ha) hp)
      obtain ⟨us, h3, h4⟩ := jumpV_of_ok hE hT hys h2 hj
      exact ⟨us, h3, ws, h1, h4⟩
    · cases hj

/-! ## New joins -/

/-- The run goes into the new joins one after the other. -/
theorem split_run {prog : ProgEnv} {nv : Nat} {H : List (JoinPointId × Hint)} {σ : Ren} {J J0 : Joins} {ps : List Param}
    {as : List (Alt Code)} {f : Nat} {last : List (Nat × JoinPointId) → Code → Bool} {env env' : VarEnv} {jps : JPEnv}
    {h : Heap} {Q : Val → Heap → Prop} (hE : EnvR nv σ env env') :
    ∀ {to made : List (Nat × JoinPointId)} {new : Code} {jps' : JPEnv},
      splitOk nv σ J J0 ps as (fun σ' => check nv H f σ' [] J0) last to made new = true →
      JR nv H J jps jps' → JR nv H J0 jps jps' →
      (∀ t j2, (t, j2) ∈ made → ∃ qs env' cap' b' f c,
        jps'.find? (fun e => e.id == j2) = some (.mk j2 qs env' cap' b') ∧ EnvR nv σ env env' ∧
        paramsOk nv ps qs σ = true ∧ Joins.free J0 j2 = true ∧ altOf t as = some c ∧
        check nv H f (addRen ps qs σ) [] J0 c b' = true ∧ JR nv H J0 jps cap') →
      (∀ made' new' jps', last made' new' = true → JR nv H J jps jps' →
        (∀ t j2, (t, j2) ∈ made' → ∃ qs env' cap' b' f c,
          jps'.find? (fun e => e.id == j2) = some (.mk j2 qs env' cap' b') ∧ EnvR nv σ env env' ∧
          paramsOk nv ps qs σ = true ∧ Joins.free J0 j2 = true ∧ altOf t as = some c ∧
          check nv H f (addRen ps qs σ) [] J0 c b' = true ∧ JR nv H J0 jps cap') → OmniEval prog env' jps' h new' Q) →
      OmniEval prog env' jps' h new Q
  | [], made, new, jps', hc, hJ, _, hm, k => by
    simp only [splitOk] at hc; exact k made new jps' hc hJ hm
  | (t, j2) :: to, made, new, jps', hc, hJ, hJ0, hm, k => by
    cases new <;> simp only [splitOk, Bool.false_eq_true] at hc
    rename_i j' qs b' k'
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨rfl, hf⟩, hf0⟩, hfr⟩, hp⟩, hb⟩, hc⟩ := hc
    split at hb
    · rename_i c hal
      refine .jp (split_run hE (jps' := .mk j' qs env' jps' b' :: jps'.filter (fun x => x.id != j')) hc
        (hJ.push (E := .mk j' qs env' jps' b') hf) (hJ0.push (E := .mk j' qs env' jps' b') hf0) (fun t2 i hi => ?_) k)
      rcases List.mem_cons.mp hi with e | hi
      · cases e
        exact ⟨qs, env', jps', b', f, c, by simp [JPEntry.id], hE, hp, hf0, hal, hb, hJ0⟩
      · obtain ⟨qs2, env2, cap2, b2, f2, c2, hfd, r⟩ := hm t2 i hi
        refine ⟨qs2, env2, cap2, b2, f2, c2, ?_, r⟩
        have hne : i ≠ j' := by simpa using List.all_eq_true.mp hfr _ hi
        exact (find_cons_ne (E := .mk j' qs env' jps' b') hne).trans hfd
    · cases hb

/-! ## Simulation -/

/-- Every new body that `check` accepts for `c` has the outcomes of `c`. -/
def Runs (prog : ProgEnv) (env : VarEnv) (jps : JPEnv) (h : Heap) (c : Code) (Q : Val → Heap → Prop) : Prop :=
  ∀ nv H f σ T J env' jps' new, check nv H f σ T J c new = true → EnvR nv σ env env' → RenOk nv σ → TagsOk T env h →
    JR nv H J jps jps' → OmniEval prog env' jps' h new Q

/-- `Runs`, and what the body of a join must do besides: a `cases` whose constructor is known runs as that alternative,
and a jump runs from wherever its arguments are. -/
def Sim (prog : ProgEnv) (env : VarEnv) (jps : JPEnv) (h : Heap) (c : Code) (Q : Val → Heap → Prop) : Prop :=
  Runs prog env jps h c Q ∧
  (∀ x as v t b, c = .cases x as none → env.lookup? x = some v → TagOk h v t → altOf t as = some b →
    Runs prog env jps h b Q) ∧
  (∀ i ys vs e t j' us nv H env' jps' args', c = .jmp i ys → ys.mapM env.lookup? = some vs →
    jps.find? (fun e => e.id == i) = some e → (∀ n, EntR nv H n t e jps') → JumpV h j' us t vs →
    args'.mapM env'.lookup? = some us → OmniEval prog env' jps' h (.jmp j' args') Q)

theorem Sim.of_runs {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hr : Runs prog env jps h c Q) (h1 : ∀ x as, c ≠ .cases x as none) (h2 : ∀ i ys, c ≠ .jmp i ys) :
    Sim prog env jps h c Q :=
  ⟨hr, fun _ _ _ _ _ e => absurd e (h1 _ _), fun _ _ _ _ _ _ _ _ _ _ _ _ e => absurd e (h2 _ _)⟩

/-- What the modules have in common: each declaration is there on both sides, and `check` accepted the new one. -/
def Checked (ds ds' : List Decl) : Prop :=
  ∀ fn, (ds.find? (·.name == fn) = none → ds'.find? (·.name == fn) = none) ∧
    ∀ d, ds.find? (·.name == fn) = some d → ∃ d' H, ds'.find? (·.name == fn) = some d' ∧ d'.params = d.params ∧
      check (d.maxVar + 1) H fuel [] [] [] d.body d'.body = true

theorem jr_nil (nv : Nat) (H : List (JoinPointId × Hint)) (jps jps' : JPEnv) : JR nv H [] jps jps' :=
  fun _ _ _ _ h => by cases h

/-- The jump, given that the body of the join is simulated. -/
theorem jump_sim {prog : ProgEnv} {h : Heap} {Q : Val → Heap → Prop} {j : JoinPointId} {ps : List Param} {vs : List Val}
    {capEnv env1 : VarEnv} {cap : JPEnv} {body : Code} (hb : bindParamList ps vs capEnv = some env1)
    (hr : ∀ i ys, body = .jmp i ys →
      ∃ e, (JPEntry.mk j ps capEnv cap body :: cap.filter (fun e => e.id != j)).find? (fun e => e.id == i) = some e)
    (ih : Sim prog env1 (.mk j ps capEnv cap body :: cap.filter (fun e => e.id != j)) h body Q) {t : Target}
    {j' : JoinPointId} {us : List Val} {nv : Nat} {H : List (JoinPointId × Hint)} {env' : VarEnv} {jps' : JPEnv}
    {args' : List VarId} (he : ∀ n, EntR nv H n t (.mk j ps capEnv cap body) jps') (hj : JumpV h j' us t vs)
    (ha : args'.mapM env'.lookup? = some us) : OmniEval prog env' jps' h (.jmp j' args') Q := by
  cases t with
  | same i σ J =>
    obtain ⟨rfl, rfl⟩ := hj
    have h1 := he 1
    simp only [EntR] at h1
    obtain ⟨env2, cap', b', f, hf, rfl, hE, hσ, hp, hfr, hc, -⟩ := h1
    have hJ : JR nv H J cap cap' := by
      intro n
      have h2 := he (n + 1)
      simp only [EntR] at h2
      obtain ⟨_, _, _, _, hf', -, -, -, -, -, -, h2⟩ := h2
      rw [hf] at hf'; cases hf'; exact h2
    obtain ⟨env3, hb', hE'⟩ := bind_same hσ hp hE hb
    exact .jmp ha hf hb' (ih.1 _ _ _ _ _ _ _ _ _ hc hE' hσ (tagsOk_nil _ _) (hJ.same hE hσ hp hfr hc))
  | split i to σ J =>
    obtain ⟨rfl, t, v, hv, htag, hm⟩ := hj
    have h1 := he 1
    simp only [EntR] at h1
    obtain ⟨x, as, rfl, hx, hnd, hnj, hσ, h1⟩ := h1
    obtain ⟨qs, env2, cap', b', f, c, hf, hE, hp, hfr, hal, hc, -⟩ := h1 t j' hm
    have hJ : JR nv H J cap cap' := by
      intro n
      have h2 := he (n + 1)
      simp only [EntR] at h2
      obtain ⟨_, _, -, -, -, -, -, h2⟩ := h2
      obtain ⟨_, _, _, _, _, _, hf', -, -, -, -, -, h2⟩ := h2 t j' hm
      rw [hf] at hf'; cases hf'; exact h2
    obtain ⟨env3, hb', hE', hσ'⟩ := bind_new hp hσ hE hb
    exact .jmp ha hf hb' (ih.2.1 x as v t c rfl ((bind_get hnd hb hx).1.trans hv) htag hal _ _ _ _ _ _ _ _ _ hc hE' hσ'
      (tagsOk_nil _ _) ((hJ.skip (E := .mk j ps capEnv cap _) hnj).push (E := .mk j' qs env2 cap' b') hfr))
  | fwd is t =>
    obtain ⟨ws, hp, hj⟩ := hj
    have h1 := he 1
    simp only [EntR] at h1
    obtain ⟨i, ys, rfl, hij, hpk, hnd, -⟩ := h1
    obtain ⟨e, hfd⟩ := hr i ys rfl
    have hfc := (find_cons_ne (E := .mk j ps capEnv cap (.jmp i ys)) hij).symm.trans hfd
    refine ih.2.2 i ys ws e t j' us nv H env' jps' args' rfl ((pick_params hnd hb hpk).trans hp) hfd (fun n => ?_) hj ha
    have h2 := he (n + 1)
    simp only [EntR] at h2
    obtain ⟨_, _, e1, -, -, -, h2⟩ := h2
    cases e1; exact h2 e hfc

theorem sim {ext : ExtOracle} {m m' : Module} (hD : Checked m.decls m'.decls) {env : VarEnv} {jps : JPEnv} {h : Heap}
    {c : Code} {Q : Val → Heap → Prop} (hE : OmniEval (progOf ext m) env jps h c Q) :
    Sim (progOf ext m') env jps h c Q := by
  induction hE with
  | ret h1 h2 h3 =>
    refine .of_runs (fun nv H f σ T J env' jps' new hc hE hσ hT hJ => ?_) nofun nofun
    cases f <;> cases new <;> simp only [check, Bool.false_eq_true] at hc
    exact .ret (hE.read1 hc h1) h2 h3
  | letLit _ ih =>
    refine .of_runs (fun nv H f σ T J env' jps' new hc hE hσ hT hJ => ?_) nofun nofun
    cases f <;> cases new <;> simp only [check, Bool.false_eq_true] at hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩, hc⟩ := hc
    exact .letLit (ih.1 _ _ _ _ _ _ _ _ _ hc (hE.bind hσ hb _) hσ (hT.erase _ _) hJ)
  | letOp h1 h2 _ ih =>
    refine .of_runs (fun nv H f σ T J env' jps' new hc hE hσ hT hJ => ?_) nofun nofun
    cases f <;> cases new <;> simp only [check, Bool.false_eq_true] at hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩, hr⟩, hc⟩ := hc
    exact .letOp (hE.read hr h1) h2 (ih.1 _ _ _ _ _ _ _ _ _ hc (hE.bind hσ hb _) hσ (hT.op h1 h2) hJ)
  | alloc h1 h2 h3 _ ih =>
    refine .of_runs (fun nv H f σ T J env' jps' new hc hE hσ hT hJ => ?_) nofun nofun
    cases f <;> cases new <;> simp only [check, Bool.false_eq_true] at hc
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨e1, e2⟩, hb⟩, hr⟩, hr2⟩, hs⟩, hc⟩ := hc
    cases beq_iff_eq.mp e1; cases beq_iff_eq.mp e2
    exact .alloc (hE.read hr h1) (hE.scalars hr2 (of_decide_eq_true hs) h2) h3
      (ih.1 _ _ _ _ _ _ _ _ _ hc (hE.bind hσ hb _) hσ (tagsOk_one (tag_alloc h3)) hJ)
  | reuse h1 h2 h3 h4 _ ih =>
    refine .of_runs (fun nv H f σ T J env' jps' new hc hE hσ hT hJ => ?_) nofun nofun
    cases f <;> cases new <;> simp only [check, Bool.false_eq_true] at hc
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, hb⟩, hr0⟩, hr⟩, hr2⟩, hs⟩, hc⟩ := hc
    cases beq_iff_eq.mp e1; cases beq_iff_eq.mp e2
    exact .reuse (hE.read1 hr0 h1) (hE.read hr h2) (hE.scalars hr2 (of_decide_eq_true hs) h3) h4
      (ih.1 _ _ _ _ _ _ _ _ _ hc (hE.bind hσ hb _) hσ (tagsOk_one (tag_reuse h4)) hJ)
  | rcInc h1 h2 _ ih =>
    refine .of_runs (fun nv H f σ T J env' jps' new hc hE hσ hT hJ => ?_) nofun nofun
    cases f <;> cases new <;> simp only [check, Bool.false_eq_true] at hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨rfl, hr⟩, hc⟩ := hc
    exact .rcInc (hE.read1 hr h1) h2 (ih.1 _ _ _ _ _ _ _ _ _ hc hE hσ (hT.keeps (keeps_inc h2)) hJ)
  | rcDec h1 h2 _ ih =>
    refine .of_runs (fun nv H f σ T J env' jps' new hc hE hσ hT hJ => ?_) nofun nofun
    cases f <;> cases new <;> simp only [check, Bool.false_eq_true] at hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨rfl, hr⟩, hc⟩ := hc
    exact .rcDec (hE.read1 hr h1) h2 (ih.1 _ _ _ _ _ _ _ _ _ hc hE hσ (hT.keeps (keeps_dec h2)) hJ)
  | callInternal h1 h2 h3 _ _ ih1 ih2 =>
    refine .of_runs (fun nv H f σ T J env' jps' new hc hE hσ hT hJ => ?_) nofun nofun
    cases f <;> cases new <;> simp only [check, Bool.false_eq_true] at hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩, hr⟩, hc⟩ := hc
    obtain ⟨d', H', hf, hp, hd⟩ := (hD _).2 _ h2
    exact .callInternal (hE.read hr h1) hf (hp ▸ h3)
      (ih1.1 _ _ _ _ _ _ _ _ _ hd (envR_refl _ _) (by simp [RenOk]) (tagsOk_nil _ _) (jr_nil _ _ _ _))
      fun v hM hq => (ih2 v hM hq).1 _ _ _ _ _ _ _ _ _ hc (hE.bind hσ hb _) hσ (tagsOk_nil _ _) hJ
  | callExtern h1 h2 h3 _ ih =>
    refine .of_runs (fun nv H f σ T J env' jps' new hc hE hσ hT hJ => ?_) nofun nofun
    cases f <;> cases new <;> simp only [check, Bool.false_eq_true] at hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩, hr⟩, hc⟩ := hc
    exact .callExtern (hE.read hr h1) ((hD _).1 h2) h3
      fun v hM hq => (ih v hM hq).1 _ _ _ _ _ _ _ _ _ hc (hE.bind hσ hb _) hσ (tagsOk_nil _ _) hJ
  | cases h1 h2 _ ih =>
    refine ⟨fun nv H f σ T J env' jps' new hc hE hσ hT hJ => ?_, fun x as v t b e hx ht ha => ?_, nofun⟩
    · cases f <;> cases new <;> simp only [check, Bool.false_eq_true] at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hr, ha⟩, hd⟩ := hc
      obtain ⟨T1, env2, b', hm, hc, hE', hT'⟩ := match_alts (ok := fun T' => check nv H _ σ T' J) hσ hE hT hd ha h2
      exact .cases (hE.read1 hr h1) hm (ih.1 _ _ _ _ _ _ _ _ _ hc hE' hσ hT' hJ)
    · cases e
      cases h1.symm.trans hx
      obtain ⟨rfl, rfl⟩ := match_altOf ht ha h2
      exact ih.1
  | @jp env jps h j ps b k Q _ ih =>
    refine .of_runs (fun nv H f σ T J env' jps' new hc hE hσ hT hJ => ?_) nofun nofun
    cases f with
    | zero => simp only [check, Bool.false_eq_true] at hc
    | succ f =>
    unfold check at hc
    rw [Bool.and_eq_true] at hc
    replace hc := hc.2
    split at hc
    · split at hc
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hp⟩, hf⟩, hb⟩, hk⟩ := hc
        exact .jp (ih.1 _ _ _ _ _ _ _ _ _ hk hE hσ hT (hJ.same hE hσ hp hf hb))
      · cases hc
    · split at hc
      · rename_i is _ i ys _
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨hij, hp⟩, hn⟩, hc⟩ := hc
        split at hc
        · rename_i t ht
          refine ih.1 _ _ _ _ _ _ _ _ _ hc hE hσ hT (hJ.cons (E := .mk j ps env jps _) fun n => ?_)
          cases n with
          | zero => simp only [EntR]
          | succ n =>
            simp only [EntR]
            exact ⟨i, ys, rfl, hij, hp, hn, fun e he => hJ n i t e ht he⟩
        · cases hc
      · cases hc
    · split at hc
      · rename_i i to _ x as _
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨hx, hn⟩, hc⟩ := hc
        refine split_run hE hc hJ (hJ.drop j) (fun _ _ hm => by cases hm) fun made new' jps2 hk hJ2 hm => ?_
        refine ih.1 _ _ _ _ _ _ _ _ _ hk hE hσ hT (hJ2.cons (E := .mk j ps env jps _) fun n => ?_)
        cases n with
        | zero => simp only [EntR]
        | succ n =>
          simp only [EntR]
          refine ⟨x, as, rfl, by rw [List.getElem?_map]; exact hx, hn, by rw [get_drop, ite_eq_left rfl], hσ, fun t j2 hi => ?_⟩
          obtain ⟨qs, env2, cap', b', f, c, h1, h2, h3, h4, h5, h6, h7⟩ := hm t j2 hi
          exact ⟨qs, env2, cap', b', f, c, h1, h2, h3, h4, h5, h6, h7 n⟩
      · cases hc
  | @jmp env jps h j args vs ps cap capJps body env1 Q h1 h2 h3 h4 ih =>
    have hr : ∀ i ys, body = .jmp i ys → ∃ e, (JPEntry.mk j ps cap capJps body :: capJps.filter (fun e => e.id != j)).find?
        (fun e => e.id == i) = some e := fun i ys e => by
      subst e; cases h4 with | jmp _ hf _ _ => exact ⟨_, hf⟩
    refine ⟨fun nv H f σ T J env' jps' new hc hE hσ hT hJ => ?_, nofun,
      fun i ys vs e t j' us nv H env' jps' args' hc hx hf he hj ha => ?_⟩
    · cases f <;> cases new <;> simp only [check, Bool.false_eq_true] at hc
      rw [Bool.and_eq_true] at hc
      obtain ⟨hlt, hc⟩ := hc
      split at hc
      · rename_i t ht
        obtain ⟨us, ha, hj⟩ := jumpV_of_ok hE hT hlt h1 hc
        exact jump_sim h3 hr ih (fun n => hJ n _ t _ ht h2) hj ha
      · cases hc
    · cases hc
      cases h1.symm.trans hx
      cases h2.symm.trans hf
      exact jump_sim h3 hr ih he hj ha
  | guardTrue h1 _ ih =>
    refine .of_runs (fun nv H f σ T J env' jps' new hc hE hσ hT hJ => ?_) nofun nofun
    cases f <;> cases new <;> simp only [check, Bool.false_eq_true] at hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨ha, rfl⟩, hf⟩, hr⟩ := hc
    exact .guardTrue (hE.guard ha h1) (ih.1 _ _ _ _ _ _ _ _ _ hf hE hσ hT hJ)
  | guardFalse h1 _ ih =>
    refine .of_runs (fun nv H f σ T J env' jps' new hc hE hσ hT hJ => ?_) nofun nofun
    cases f <;> cases new <;> simp only [check, Bool.false_eq_true] at hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨ha, rfl⟩, hf⟩, hr⟩ := hc
    exact .guardFalse (hE.guard ha h1) (ih.1 _ _ _ _ _ _ _ _ _ hr hE hσ hT hJ)

/-! ## The pass -/

theorem checked_map : ∀ {ds : List Decl}, (ds.all fun d => let r := runDecl d; checkDecl r.2 d r.1) = true →
    Checked ds (ds.map (runDecl · |>.1))
  | [], _ => fun _ => ⟨fun _ => rfl, nofun⟩
  | d :: ds, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    simp only [Bool.and_eq_true, checkDecl, beq_iff_eq, decide_eq_true_eq] at h0
    obtain ⟨⟨hn, hp⟩, hc⟩ := h0
    intro fn
    simp only [List.map_cons, List.find?_cons, hn]
    split
    · exact ⟨nofun, fun d1 e => by cases e; exact ⟨_, _, rfl, hp, hc⟩⟩
    · exact checked_map h fn

/-- **`JoinCases` refines**: whatever has an outcome keeps it. -/
theorem joinCases_modRefines (ext : ExtOracle) (Adm : DeclAdmitted) (m : Module) :
    ModRefines ext Adm m (runModule m) := by
  unfold runModule; split
  · exact ModRefines.refl ext Adm m
  unfold runChecked; split
  · rename_i h
    have hD := checked_map h
    intro fn d hd
    obtain ⟨d', H, hf, hp, hc⟩ := (hD fn).2 d hd
    exact ⟨d', hf, hp, fun _ _ _ _ _ _ hE => (sim hD hE).1 _ _ _ _ _ _ _ _ _ hc (envR_refl _ _)
      (by simp [RenOk]) (tagsOk_nil _ _) (jr_nil _ _ _ _)⟩
  · exact ModRefines.refl ext Adm m

end LeanNative.Proofs.Passes.JoinCasesSim
