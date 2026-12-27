import LeanNative.Proofs.Passes.AiPccJoinProofs
import LeanNative.Proofs.Passes.InlineFoldFacts
import LeanNative.Transform.JoinCases

/-!
# Facts for `JoinCases` (`LeanNative.Proofs.Passes.JoinCasesFacts`)

What `JoinCases.check` means for variables (`EnvR`: the new environment holds the old values under the new names) and for
constructors (`TagsOk`: the cell of a variable, while it is live, has the noted constructor).
-/

namespace LeanNative.Proofs.Passes.JoinCasesSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform.JoinCases
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-! ## Constructors -/

/-- `v` is a cell that has constructor `t` for as long as it is live and no other cell is made. -/
def TagOk (h : Heap) (v : Val) (t : Nat) : Prop := ∃ a, v = .ptr a ∧ ∀ o, h.lookup? a = some o → o.tag = t

def TagsOk (T : Tags) (env : VarEnv) (h : Heap) : Prop :=
  ∀ x t, T.get? x = some t → ∀ v, env.lookup? x = some v → TagOk h v t

/-- The cells that are live in `h'` have their constructor from `h`. -/
def Keeps (h h' : Heap) : Prop := ∀ a o', h'.lookup? a = some o' → ∃ o, h.lookup? a = some o ∧ o.tag = o'.tag

theorem Keeps.refl (h : Heap) : Keeps h h := fun _ o hl => ⟨o, hl, rfl⟩

theorem Keeps.trans {h1 h2 h3 : Heap} (a : Keeps h1 h2) (b : Keeps h2 h3) : Keeps h1 h3 := by
  intro x o3 h3
  obtain ⟨o2, h2, e2⟩ := b x o3 h3
  obtain ⟨o1, h1, e1⟩ := a x o2 h2
  exact ⟨o1, h1, e1.trans e2⟩

theorem TagOk.keeps {h h' : Heap} {v : Val} {t : Nat} (k : Keeps h h') : TagOk h v t → TagOk h' v t := by
  rintro ⟨a, rfl, ht⟩
  refine ⟨a, rfl, fun o' hl => ?_⟩
  obtain ⟨o, ho, e⟩ := k a o' hl
  exact e ▸ ht o ho

theorem TagsOk.keeps {T : Tags} {env : VarEnv} {h h' : Heap} (k : Keeps h h') (hT : TagsOk T env h) : TagsOk T env h' :=
  fun x t hx v hv => (hT x t hx v hv).keeps k

theorem keeps_erase (h : Heap) (a : Addr) : Keeps h (h.eraseCell a) := by
  intro b o hl
  unfold Heap.lookup? Heap.eraseCell at hl
  by_cases hb : b = a
  · subst hb
    have : (h.cells.filter (·.1 != b)).find? (·.1 == b) = none := List.find?_eq_none.mpr fun p hp => by
      simpa using (List.mem_filter.mp hp).2
    simp only [this] at hl; cases hl
  · have : (h.cells.filter (·.1 != a)).find? (·.1 == b) = h.cells.find? (·.1 == b) := by
      rw [List.find?_filter]
      congr 1; funext p
      by_cases hp : p.1 = b
      · simp [hp, hb]
      · simp [hp]
    simp only [this] at hl; exact ⟨o, hl, rfl⟩

theorem keeps_rc {h : Heap} {a : Addr} {o : HeapObj} (ho : h.lookup? a = some o) {n : Nat} (hn : 1 ≤ n) :
    Keeps h (h.writeCell a { o with rc := n }) := by
  intro b o' hl
  by_cases hb : b = a
  · subst hb; rw [InlineFold.lookup_writeCell_eq hn] at hl; cases hl; exact ⟨o, ho, rfl⟩
  · rw [InlineFold.lookup_writeCell_ne hb] at hl; exact ⟨o', hl, rfl⟩

theorem lookup_pos {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) : 1 ≤ o.rc := by
  unfold Heap.lookup? at hl
  split at hl
  · split at hl
    · cases hl; assumption
    · cases hl
  · cases hl

mutual
theorem keeps_decAux : ∀ (f : Nat) (h : Heap) (v : Val) (n : Nat) (h' : Heap), heapRcDecAux f h v n = some h' → Keeps h h'
  | f, h, v, 0, h', e => by
    have : (if valWellFormed h v then some h else none) = some h' := by
      rw [← e]; cases f <;> cases v <;> simp only [heapRcDecAux]
    split at this <;> cases this; exact Keeps.refl h
  | f, h, .word _ _, n + 1, h', e => by unfold heapRcDecAux at e; cases e; exact Keeps.refl h
  | f, h, .imm _, n + 1, h', e => by unfold heapRcDecAux at e; cases e; exact Keeps.refl h
  | f, h, .unit, n + 1, h', e => by unfold heapRcDecAux at e; cases e; exact Keeps.refl h
  | f, h, .ptr a, n + 1, h', e => by
    unfold heapRcDecAux at e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨o, ho, e⟩ := e
    split at e
    · cases e
    · split at e
      · cases e; exact keeps_rc ho (by omega)
      · cases f with
        | zero => cases e
        | succ f => exact (keeps_erase h a).trans (keeps_decList f _ _ _ e)
theorem keeps_decList : ∀ (f : Nat) (h : Heap) (vs : List Val) (h' : Heap), heapRcDecList f h vs = some h' → Keeps h h'
  | f, h, [], h', e => by unfold heapRcDecList at e; cases e; exact Keeps.refl h
  | f, h, v :: vs, h', e => by
    unfold heapRcDecList at e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨h1, e1, e⟩ := e
    exact (keeps_decAux f h v 1 h1 e1).trans (keeps_decList f h1 vs h' e)
end

theorem keeps_dec {h h' : Heap} {v : Val} {n : Nat} (e : heapRcDec h v n = some h') : Keeps h h' :=
  keeps_decAux _ _ _ _ _ e

theorem keeps_inc {h h' : Heap} {v : Val} {n : Nat} (e : heapRcInc h v n = some h') : Keeps h h' := by
  unfold heapRcInc at e
  split at e
  · split at e <;> cases e; exact Keeps.refl h
  · split at e
    · cases e; exact Keeps.refl h
    · cases e; exact Keeps.refl h
    · cases e; exact Keeps.refl h
    · split at e
      · cases e
      · rename_i o ho
        cases e; exact keeps_rc ho (Nat.le_trans (lookup_pos ho) (Nat.le_add_right _ _))

theorem tag_alloc {h h' : Heap} {v : Val} {t : Nat} {os : List Val} {ss : List (ScalarTy × BitVec 64)}
    (e : heapAlloc h t os ss = some (v, h')) : TagOk h' v t := by
  unfold heapAlloc at e
  split at e
  · cases e
  · cases e
    refine ⟨h.nextAddr, rfl, fun o hl => ?_⟩
    have := (InlineFold.lookup_writeCell_eq (h := h) (a := h.nextAddr)
      (o := { rc := 1, tag := t, objs := os, scalars := ss }) (Nat.le_refl 1)).symm.trans hl
    cases this; rfl

theorem tag_reuse {h h' : Heap} {s v : Val} {t : Nat} {os : List Val} {ss : List (ScalarTy × BitVec 64)}
    (e : heapReuse h s t os ss = some (v, h')) : TagOk h' v t := by
  unfold heapReuse at e
  split at e
  · exact tag_alloc e
  · rename_i a
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨o, -, e⟩ := e
    split at e
    · simp only [Option.bind_eq_some_iff] at e
      obtain ⟨hD, eD, e⟩ := e
      split at e
      · cases e
      · split at e
        · cases e
          refine ⟨a, rfl, fun o hl => ?_⟩
          rw [InlineFold.lookup_writeCell_eq (Nat.le_refl 1)] at hl; cases hl; rfl
        · exact tag_alloc e
    · simp only [Option.bind_eq_some_iff] at e
      obtain ⟨hD, -, e⟩ := e
      exact tag_alloc e
  · cases e

/-! ## The noted constructors -/

theorem get_filter {α : Type} {x y : Nat} : ∀ {l : List (Nat × α)}, ((l.filter (·.1 != x)).find? (·.1 == y)).map Prod.snd =
    if y = x then none else (l.find? (·.1 == y)).map Prod.snd
  | [] => by simp
  | a :: l => by
    have ih := get_filter (x := x) (y := y) (l := l)
    by_cases ha : a.1 = x
    · rw [List.filter_cons_of_neg (by simp [ha]), ih]
      split
      · rfl
      · rename_i hy
        rw [List.find?_cons_of_neg (by simpa [ha] using Ne.symm hy)]
    · rw [List.filter_cons_of_pos (by simp [ha])]
      by_cases hb : a.1 = y
      · rw [List.find?_cons_of_pos (by simp [hb]), List.find?_cons_of_pos (by simp [hb]), ite_eq_right (hb ▸ ha)]
      · rw [List.find?_cons_of_neg (by simp [hb]), List.find?_cons_of_neg (by simp [hb]), ih]

theorem get_erase (T : Tags) (x y : VarId) : (T.erase x).get? y = if y = x then none else T.get? y := get_filter

theorem get_set (T : Tags) (x y : VarId) (t : Nat) : (T.set x t).get? y = if y = x then some t else T.get? y := by
  unfold Tags.set Tags.get?
  by_cases h : y = x
  · subst h; simp
  · rw [List.find?_cons_of_neg (by simpa using Ne.symm h), ite_eq_right h]
    have := get_erase T x y
    rwa [ite_eq_right h] at this

theorem tagsOk_nil (env : VarEnv) (h : Heap) : TagsOk [] env h := fun _ _ hx => by cases hx

theorem tagsOk_one {env : VarEnv} {h : Heap} {d : VarId} {v : Val} {t : Nat} (hv : TagOk h v t) :
    TagsOk [(d, t)] (env.bind d v) h := by
  intro x t' hx w hw
  unfold Tags.get? at hx
  by_cases he : d = x
  · subst he; simp at hx; subst hx; rw [lookup_bind, ite_eq_left rfl] at hw; cases hw; exact hv
  · simp [he] at hx

theorem TagsOk.erase {T : Tags} {env : VarEnv} {h : Heap} (hT : TagsOk T env h) (d : VarId) (v : Val) :
    TagsOk (T.erase d) (env.bind d v) h := by
  intro x t hx w hw
  rw [get_erase] at hx; rw [lookup_bind] at hw
  split at hx
  · cases hx
  · rename_i hne; rw [ite_eq_right hne] at hw; exact hT x t hx w hw

theorem TagsOk.set {T : Tags} {env : VarEnv} {h : Heap} (hT : TagsOk T env h) {d : VarId} {v : Val} {t : Nat}
    (hv : TagOk h v t) : TagsOk (T.set d t) (env.bind d v) h := by
  intro x t' hx w hw
  rw [get_set] at hx; rw [lookup_bind] at hw
  split at hx
  · rename_i he; rw [ite_eq_left he] at hw; cases hx; cases hw; exact hv
  · rename_i hne; rw [ite_eq_right hne] at hw; exact hT x t' hx w hw

theorem TagsOk.op {T : Tags} {env : VarEnv} {h : Heap} (hT : TagsOk T env h) {d : VarId} {op : PrimOp} {xs : List VarId}
    {vs : List Val} {v : Val} (hx : xs.mapM env.lookup? = some vs) (hv : evalPrimOp op vs h = some v) :
    TagsOk (T.op d op xs) (env.bind d v) h := by
  revert hx hv
  unfold Tags.op
  split <;> intro hx hv
  · rename_i x
    split
    · rename_i t ht
      obtain ⟨w, ws, hw, hr, rfl⟩ := mapM_cons_some hx
      cases hr
      have : (if valWellFormed h w then some w else none) = some v := hv
      split at this <;> cases this; exact hT.set (hT x t ht _ hw)
    · exact hT.erase d v
  · exact hT.erase d v

/-! ## Names -/

/-- New names are above all old ones. -/
def RenOk (nv : Nat) (σ : Ren) : Prop := ∀ p ∈ σ, nv ≤ p.2

def EnvR (nv : Nat) (σ : Ren) (env env' : VarEnv) : Prop :=
  ∀ x v, x < nv → env.lookup? x = some v → env'.lookup? (ren σ x) = some v

theorem ren_cons (p q x : VarId) (σ : Ren) : ren ((p, q) :: σ) x = if x = p then q else ren σ x := by
  unfold ren
  by_cases h : x = p
  · subst h; simp
  · rw [List.find?_cons_of_neg (by simpa using Ne.symm h), ite_eq_right h]

theorem ren_mem (σ : Ren) (x : VarId) : ren σ x = x ∨ ∃ p ∈ σ, p.1 = x ∧ p.2 = ren σ x := by
  unfold ren
  cases h : σ.find? (·.1 == x) with
  | none => exact .inl rfl
  | some p => exact .inr ⟨p, List.mem_of_find?_eq_some h, by simpa using List.find?_some h, rfl⟩

theorem ren_self {σ : Ren} {d : VarId} (h : σ.all (·.1 != d) = true) : ren σ d = d := by
  rcases ren_mem σ d with e | ⟨p, hp, e, -⟩
  · exact e
  · exact absurd e (by simpa using List.all_eq_true.mp h p hp)

theorem envR_refl (nv : Nat) (env : VarEnv) : EnvR nv [] env env := fun _ _ _ h => h

theorem EnvR.bind {nv : Nat} {σ : Ren} {env env' : VarEnv} (hE : EnvR nv σ env env') (hσ : RenOk nv σ) {d : VarId}
    (hd : bindOk nv σ d = true) (v : Val) : EnvR nv σ (env.bind d v) (env'.bind d v) := by
  simp only [bindOk, Bool.and_eq_true, decide_eq_true_eq] at hd
  intro x w hx hw
  rw [lookup_bind] at hw ⊢
  by_cases he : x = d
  · subst he; rw [ite_eq_left rfl] at hw; rw [ren_self hd.2, ite_eq_left rfl]; exact hw
  · rw [ite_eq_right he] at hw
    rw [ite_eq_right, hE x w hx hw]
    rcases ren_mem σ x with e | ⟨p, hp, -, e⟩
    · rw [e]; exact he
    · rw [← e]; exact fun h => Nat.not_le.mpr hd.1 (h ▸ hσ p hp)

theorem EnvR.mapM {nv : Nat} {σ : Ren} {env env' : VarEnv} (hE : EnvR nv σ env env') :
    ∀ {xs : List VarId} {vs : List Val}, xs.all (· < nv) = true → xs.mapM env.lookup? = some vs →
      (xs.map (ren σ)).mapM env'.lookup? = some vs
  | [], _, _, h => h
  | x :: xs, vs, ha, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨v, vs', hv, hr, rfl⟩ := mapM_cons_some h
    simp [List.mapM_cons, hE x v ha.1 hv, hE.mapM ha.2 hr]

theorem EnvR.read {nv : Nat} {σ : Ren} {env env' : VarEnv} (hE : EnvR nv σ env env') {xs xs' : List VarId} {vs : List Val}
    (hr : readOk nv σ xs xs' = true) (h : xs.mapM env.lookup? = some vs) : xs'.mapM env'.lookup? = some vs := by
  simp only [readOk, Bool.and_eq_true, beq_iff_eq] at hr
  rw [hr.2]; exact hE.mapM hr.1 h

theorem EnvR.read1 {nv : Nat} {σ : Ren} {env env' : VarEnv} (hE : EnvR nv σ env env') {x x' : VarId} {v : Val}
    (hr : readOk nv σ [x] [x'] = true) (h : env.lookup? x = some v) : env'.lookup? x' = some v := by
  simp only [readOk, Bool.and_eq_true, beq_iff_eq, List.map_cons, List.map_nil, List.cons.injEq, and_true, List.all_cons,
    List.all_nil, decide_eq_true_eq] at hr
  rw [hr.2]; exact hE x v hr.1 h

/-- The scalar fields of a new cell, as `OmniEval` reads them. -/
abbrev scalarOf (env : VarEnv) : VarId × ScalarTy → Option (ScalarTy × BitVec 64) := fun (x, s) => do
  match ← env.lookup? x with
  | .word s' bv => if s == s' then some (s, s.clamp bv) else none
  | _ => none

theorem EnvR.scalar {nv : Nat} {σ : Ren} {env env' : VarEnv} (hE : EnvR nv σ env env') {x : VarId} {s : ScalarTy}
    {r : ScalarTy × BitVec 64} (hx : x < nv) (h : scalarOf env (x, s) = some r) : scalarOf env' (ren σ x, s) = some r := by
  simp only [scalarOf] at h ⊢
  cases hv : env.lookup? x with
  | none => simp [hv] at h
  | some v => rw [hE x v hx hv]; rw [hv] at h; exact h

theorem EnvR.scalars {nv : Nat} {σ : Ren} {env env' : VarEnv} (hE : EnvR nv σ env env') :
    ∀ {ss ss' : List (VarId × ScalarTy)} {vs : List (ScalarTy × BitVec 64)},
      readOk nv σ (ss.map Prod.fst) (ss'.map Prod.fst) = true → ss.map Prod.snd = ss'.map Prod.snd →
      ss.mapM (scalarOf env) = some vs → ss'.mapM (scalarOf env') = some vs
  | [], [], _, _, _, h => h
  | [], _ :: _, _, hr, _, _ => by simp [readOk] at hr
  | _ :: _, [], _, hr, _, _ => by simp [readOk] at hr
  | (x, s) :: ss, (x', s') :: ss', vs, hr, hs, h => by
    simp only [readOk, List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.cons.injEq] at hr hs
    obtain ⟨⟨hx, ha⟩, rfl, hr⟩ := hr
    obtain ⟨rfl, hs⟩ := hs
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨r, h1, rs, h2, h3⟩ := h
    exact ⟨r, hE.scalar hx h1, rs, hE.scalars (by simp [readOk, ha, hr]) hs h2, h3⟩

theorem EnvR.guard {nv : Nat} {σ : Ren} {env env' : VarEnv} {h : Heap} (hE : EnvR nv σ env env') :
    ∀ {c : GuardCond} {b : Bool}, c.readVars.all (· < nv) = true → evalGuard c env h = some b →
      evalGuard (c.renameVars (ren σ)) env' h = some b := by
  have one : ∀ {α : Type} {x : VarId} {k : Val → Option α} {r : α}, x < nv → (env.lookup? x).bind k = some r →
      (env'.lookup? (ren σ x)).bind k = some r := by
    intro α x k r hx hr
    obtain ⟨v, hv, hk⟩ := Option.bind_eq_some_iff.mp hr
    exact Option.bind_eq_some_iff.mpr ⟨v, hE x v hx hv, hk⟩
  have two : ∀ {α : Type} {x y : VarId} {k : Val → Val → Option α} {r : α}, x < nv → y < nv →
      ((env.lookup? x).bind fun v => (env.lookup? y).bind (k v)) = some r →
      ((env'.lookup? (ren σ x)).bind fun v => (env'.lookup? (ren σ y)).bind (k v)) = some r := by
    intro α x y k r hx hy hr
    obtain ⟨v, hv, hk⟩ := Option.bind_eq_some_iff.mp hr
    exact Option.bind_eq_some_iff.mpr ⟨v, hE x v hx hv, one hy hk⟩
  intro c
  induction c with
  | constBool _ => exact fun _ h => h
  | varTrue x => intro b ha hb; simp [GuardCond.readVars] at ha; exact one ha hb
  | nonZero _ x => intro b ha hb; simp [GuardCond.readVars] at ha; exact one ha hb
  | hasTag x _ => intro b ha hb; simp [GuardCond.readVars] at ha; exact one ha hb
  | isUniqueObj x => intro b ha hb; simp [GuardCond.readVars] at ha; exact one ha hb
  | wordEq _ x y => intro b ha hb; simp [GuardCond.readVars] at ha; exact two ha.1 ha.2 hb
  | wordUlt _ x y => intro b ha hb; simp [GuardCond.readVars] at ha; exact two ha.1 ha.2 hb
  | ptrDisjoint x y => intro b ha hb; simp [GuardCond.readVars] at ha; exact two ha.1 ha.2 hb
  | conj g1 g2 ih1 ih2 =>
    intro b ha hb
    simp only [GuardCond.readVars, List.all_append, Bool.and_eq_true] at ha
    simp only [evalGuard, GuardCond.renameVars, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb ⊢
    obtain ⟨b1, h1, b2, h2, h3⟩ := hb
    exact ⟨b1, ih1 ha.1 h1, b2, ih2 ha.2 h2, h3⟩

/-! ## Parameters -/

theorem bind_same {nv : Nat} {σ : Ren} (hσ : RenOk nv σ) : ∀ {ps : List Param} {vs : List Val} {env env' env1 : VarEnv},
    ps.all (bindOk nv σ ·.id) = true → EnvR nv σ env env' → bindParamList ps vs env = some env1 →
      ∃ env1', bindParamList ps vs env' = some env1' ∧ EnvR nv σ env1 env1'
  | [], [], _, _, _, _, hE, h => by cases h; exact ⟨_, rfl, hE⟩
  | p :: ps, v :: vs, _, _, _, ha, hE, h => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    exact bind_same (ps := ps) (vs := vs) hσ ha.2 (hE.bind hσ ha.1 v) h
  | [], _ :: _, _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, _, _, h => by cases h

theorem bind_new {nv : Nat} : ∀ {ps qs : List Param} {σ : Ren} {vs : List Val} {env env' env1 : VarEnv},
    paramsOk nv ps qs σ = true → RenOk nv σ → EnvR nv σ env env' → bindParamList ps vs env = some env1 →
      ∃ env1', bindParamList qs vs env' = some env1' ∧ EnvR nv (addRen ps qs σ) env1 env1' ∧ RenOk nv (addRen ps qs σ)
  | [], [], _, [], _, _, _, _, hσ, hE, h => by cases h; exact ⟨_, rfl, hE, hσ⟩
  | p :: ps, q :: qs, σ, v :: vs, env, env', _, hp, hσ, hE, h => by
    simp only [paramsOk, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hq, hn⟩, hp⟩ := hp
    refine bind_new (env' := env'.bind q.id v) hp ?_ ?_ h
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hq
      · exact hσ r hr
    · intro x w hx hw
      rw [ren_cons]
      rw [lookup_bind] at hw ⊢
      by_cases he : x = p.id
      · rw [ite_eq_left he] at hw; rw [ite_eq_left he, ite_eq_left rfl]; exact hw
      · rw [ite_eq_right he] at hw
        rw [ite_eq_right he, ite_eq_right, hE x w hx hw]
        rcases ren_mem σ x with e | ⟨r, hr, -, e⟩
        · rw [e]; exact fun h => Nat.not_le.mpr hx (h ▸ hq)
        · rw [← e]; simpa using List.all_eq_true.mp hn r hr
  | [], [], _, _ :: _, _, _, _, _, _, _, h => by cases h
  | [], _ :: _, _, _, _, _, _, hp, _, _, _ => by simp [paramsOk] at hp
  | _ :: _, [], _, _, _, _, _, hp, _, _, _ => by simp [paramsOk] at hp
  | _ :: _, _ :: _, _, [], _, _, _, _, _, _, h => by cases h

theorem bind_keep {x : VarId} : ∀ {ps : List Param} {vs : List Val} {env env1 : VarEnv}, x ∉ ps.map (·.id) →
    bindParamList ps vs env = some env1 → env1.lookup? x = env.lookup? x
  | [], [], _, _, _, h => by cases h; rfl
  | p :: ps, v :: vs, env, _, hx, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    rw [bind_keep hx.2 h, lookup_bind, ite_eq_right hx.1]
  | [], _ :: _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, h => by cases h

/-- Parameter `i` has argument `i`. -/
theorem bind_get : ∀ {ps : List Param} {vs : List Val} {env env1 : VarEnv} {i : Nat} {x : VarId},
    (ps.map (·.id)).Nodup → bindParamList ps vs env = some env1 → (ps.map (·.id))[i]? = some x →
      env1.lookup? x = vs[i]? ∧ (vs[i]?).isSome
  | [], _, _, _, _, _, _, _, hi => by simp at hi
  | _ :: _, [], _, _, _, _, _, h, _ => by cases h
  | p :: ps, v :: vs, env, _, 0, x, hn, h, hi => by
    simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    rw [bind_keep (List.nodup_cons.mp hn).1 h, lookup_bind]; simp
  | p :: ps, v :: vs, env, _, i + 1, x, hn, h, hi => by
    simp only [List.map_cons, List.getElem?_cons_succ] at hi ⊢
    exact bind_get (List.nodup_cons.mp hn).2 h hi

/-- The values at the places `is`. -/
def pickV (is : List Nat) (vs : List Val) : Option (List Val) := is.mapM (vs[·]?)

theorem mapM_get {env : VarEnv} : ∀ {xs : List VarId} {vs : List Val} {i : Nat} {x : VarId},
    xs.mapM env.lookup? = some vs → xs[i]? = some x → ∃ v, vs[i]? = some v ∧ env.lookup? x = some v
  | [], _, _, _, _, hi => by simp at hi
  | y :: ys, _, 0, x, h, hi => by
    obtain ⟨v, vs', hv, -, rfl⟩ := mapM_cons_some h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨v, rfl, hv⟩
  | y :: ys, _, i + 1, x, h, hi => by
    obtain ⟨v, vs', -, hr, rfl⟩ := mapM_cons_some h
    simp only [List.getElem?_cons_succ] at hi ⊢
    exact mapM_get (xs := ys) hr hi

theorem pick_vals {env : VarEnv} {xs : List VarId} {vs : List Val} (h : xs.mapM env.lookup? = some vs) :
    ∀ {is : List Nat} {ys : List VarId}, pick is xs = some ys → ∃ ws, pickV is vs = some ws ∧ ys.mapM env.lookup? = some ws
  | [], _, hp => by cases hp; exact ⟨[], rfl, rfl⟩
  | i :: is, _, hp => by
    simp only [pick, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
    obtain ⟨y, hy, ys, hr, e⟩ := hp
    cases e
    obtain ⟨w, hw, hl⟩ := mapM_get h hy
    obtain ⟨ws, h1, h2⟩ := pick_vals h (is := is) hr
    refine ⟨w :: ws, ?_, by simp [List.mapM_cons, hl, h2]⟩
    simp only [pickV] at h1
    simp [pickV, List.mapM_cons, hw, h1]

theorem pick_mem {p : VarId → Prop} {xs : List VarId} (hx : ∀ x ∈ xs, p x) : ∀ {is : List Nat} {ys : List VarId},
    pick is xs = some ys → ∀ y ∈ ys, p y
  | [], _, h, _, hy => by cases h; cases hy
  | i :: is, _, h, y, hy => by
    simp only [pick, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, ys, hr, e⟩ := h
    cases e
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx _ (List.mem_of_getElem? hz)
    · exact pick_mem hx (is := is) hr y hy

/-- Behind the parameters `ps`, the names `ys = pick is ps` hold the arguments at the places `is`. -/
theorem pick_params {ps : List Param} {vs : List Val} {env env1 : VarEnv} (hn : (ps.map (·.id)).Nodup)
    (h : bindParamList ps vs env = some env1) : ∀ {is : List Nat} {ys : List VarId}, pick is (ps.map (·.id)) = some ys →
      ys.mapM env1.lookup? = pickV is vs
  | [], _, hp => by cases hp; rfl
  | i :: is, _, hp => by
    simp only [pick, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
    obtain ⟨y, hy, ys, hr, e⟩ := hp
    cases e
    have := pick_params hn h (is := is) hr
    simp only [pickV] at this ⊢
    simp [List.mapM_cons, (bind_get hn h hy).1, this]

/-! ## Alternatives -/

theorem envR_fold {nv : Nat} {σ : Ren} (hσ : RenOk nv σ) : ∀ (l : List (VarId × Val)) {env env' : VarEnv},
    (∀ p ∈ l, bindOk nv σ p.1 = true) → EnvR nv σ env env' →
      EnvR nv σ (l.foldl (fun e (x, v) => e.bind x v) env) (l.foldl (fun e (x, v) => e.bind x v) env')
  | [], _, _, _, hE => hE
  | p :: l, _, _, hb, hE =>
    envR_fold hσ l (fun q hq => hb q (List.mem_cons_of_mem _ hq)) (hE.bind hσ (hb p List.mem_cons_self) p.2)

theorem zip_ok {nv : Nat} {σ : Ren} {xs : List VarId} {vs : List Val} (h : xs.all (bindOk nv σ) = true) :
    ∀ p ∈ xs.zip vs, bindOk nv σ p.1 = true := fun _ hp => List.all_eq_true.mp h _ (List.of_mem_zip hp).1

theorem match_alts {nv : Nat} {σ : Ren} {T : Tags} {ok : Tags → Code → Code → Bool} (hσ : RenOk nv σ) {s : Val} {h : Heap}
    {env env' env1 : VarEnv} {b : Code} {df df' : Option Code} (hE : EnvR nv σ env env') (hT : TagsOk T env h)
    (hd : optOk (ok T) df df' = true) : ∀ {as as' : List (Alt Code)}, altsOk nv σ T ok as as' = true →
      matchCases s h env as df = some (env1, b) → ∃ T1 env1' b', matchCases s h env' as' df' = some (env1', b') ∧
        ok T1 b b' = true ∧ EnvR nv σ env1 env1' ∧ TagsOk T1 env1 h
  | [], [], _, hm => by
    cases df <;> cases df' <;> simp only [optOk, matchCases, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq] at hd hm ⊢
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨T, _, _, ⟨rfl, rfl⟩, hd, hE, hT⟩
  | [], _ :: _, ha, _ => by simp [altsOk] at ha
  | .litAlt _ _ :: _, [], ha, _ => by simp [altsOk] at ha
  | .ctorAlt _ _ _ _ :: _, [], ha, _ => by simp [altsOk] at ha
  | .litAlt _ _ :: _, .ctorAlt _ _ _ _ :: _, ha, _ => by simp [altsOk] at ha
  | .ctorAlt _ _ _ _ :: _, .litAlt _ _ :: _, ha, _ => by simp [altsOk] at ha
  | .litAlt l c :: as, .litAlt l' c' :: as', ha, hm => by
    simp only [altsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
    obtain ⟨⟨rfl, hc⟩, ha⟩ := ha
    simp only [matchCases] at hm ⊢
    split at hm
    · rename_i e; cases hm; simp only [e, ↓reduceIte]; exact ⟨T, _, _, rfl, hc, hE, hT⟩
    · rename_i e; simp only [e, Bool.false_eq_true, ↓reduceIte]; exact match_alts hσ hE hT hd ha hm
  | .ctorAlt t os ss c :: as, .ctorAlt t' os' ss' c' :: as', ha, hm => by
    simp only [altsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ho⟩, hs⟩, hc⟩, ha⟩ := ha
    simp only [matchCases] at hm ⊢
    cases s with
    | word _ _ => cases hm
    | unit => cases hm
    | imm n =>
      simp only at hm ⊢
      split at hm
      · rename_i e; cases hm; simp only [e, ↓reduceIte]
        simp only [Bool.and_eq_true] at e
        rw [ite_eq_left (by simp [e])] at hc
        exact ⟨T, _, _, rfl, hc, hE, hT⟩
      · rename_i e; simp only [e, Bool.false_eq_true, ↓reduceIte]; exact match_alts hσ hE hT hd ha hm
    | ptr a =>
      simp only at hm ⊢
      cases hl : h.lookup? a with
      | none => simp [hl] at hm
      | some o =>
        simp only [hl] at hm ⊢
        split at hm
        · rename_i e0
          simp only [e0, ↓reduceIte]
          split at hm
          · rename_i e; cases hm; rw [ite_eq_left (by simpa using e)] at hc; rw [ite_eq_left e]; exact ⟨T, _, _, rfl, hc, hE, hT⟩
          · rename_i e1
            rw [ite_eq_right (by simpa using e1)] at hc; rw [ite_eq_right e1]
            split at hm
            · rename_i e; cases hm; rw [ite_eq_left e]
              exact ⟨[], _, _, rfl, hc, envR_fold hσ _ (zip_ok (by simpa [List.all_map, Function.comp_def] using hs))
                (envR_fold hσ _ (zip_ok ho) hE), tagsOk_nil _ _⟩
            · cases hm
        · rename_i e; simp only [e, Bool.false_eq_true, ↓reduceIte]; exact match_alts hσ hE hT hd ha hm

/-- With the constructor `t`, a `cases` without a default goes to `altOf t`. -/
theorem match_altOf {t : Nat} {v : Val} {h : Heap} {env env1 : VarEnv} {b b' : Code} (hv : TagOk h v t) :
    ∀ {as : List (Alt Code)}, altOf t as = some b → matchCases v h env as none = some (env1, b') → env1 = env ∧ b' = b
  | [], ha, _ => by cases ha
  | .litAlt .. :: _, ha, _ => by cases ha
  | .ctorAlt t' os ss c :: as, ha, hm => by
    obtain ⟨a, rfl, ht⟩ := id hv
    simp only [matchCases] at hm
    simp only [altOf] at ha
    cases hl : h.lookup? a with
    | none => simp [hl] at hm
    | some o =>
      simp only [hl, ht o hl] at hm
      by_cases he : t' = t
      · subst he
        simp only [beq_self_eq_true, ↓reduceIte] at ha hm
        split at ha
        · rename_i e; rw [ite_eq_left e] at hm; cases ha; cases hm; exact ⟨rfl, rfl⟩
        · cases ha
      · have e1 : (t' == t) = false := by simpa using he
        have e2 : (t == t') = false := by simpa using Ne.symm he
        simp only [e1, e2, Bool.false_eq_true, ↓reduceIte] at ha hm
        exact match_altOf hv ha hm

end LeanNative.Proofs.Passes.JoinCasesSim
