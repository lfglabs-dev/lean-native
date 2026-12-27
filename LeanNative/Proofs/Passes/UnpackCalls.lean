import LeanNative.Proofs.Passes.UnpackShapes

/-!
# Calls, returns and joins of `UnpackLoops` (`LeanNative.Proofs.Passes.UnpackCalls`)

What the simulation in `UnpackSim` says about old code that stays (`UJP`), about the inlined calls that emitted code
returns to (`KOK`), about joins (`JRel`), and how a caller keeps its virtual objects while other code runs (`Keep`).
-/

namespace LeanNative.Proofs.Passes.UnpackCalls

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.HiddenCells
open LeanNative.Proofs.Passes.UnpackState LeanNative.Proofs.Passes.UnpackShapes
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)
open LeanNative.Transform.UnpackLoops

/-! ## Old code that stays -/

mutual
/-- Join points with the same body, in environments that agree up to `ρ`. -/
def UJP (ws : List String) (ρ : AMap) : JPEntry → JPEntry → Prop
  | .mk i ps capR cjR bR, .mk i' ps' capO cjO bO =>
    i = i' ∧ ps = ps' ∧ bO = bR ∧ UJPs ws ρ cjR cjO ∧ EnvRel ρ [] capR capO ∧ Clean ws bR
def UJPs (ws : List String) (ρ : AMap) : List JPEntry → List JPEntry → Prop
  | [], [] => True
  | a :: r, b :: s => UJP ws ρ a b ∧ UJPs ws ρ r s
  | _, _ => False
end

section
variable {ws : List String} {ρ ρ' : AMap}

mutual
theorem ujp_mono (he : AExt ρ ρ') : ∀ {a b : JPEntry}, UJP ws ρ a b → UJP ws ρ' a b
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [UJP] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, ujps_mono he h.2.2.2.1, envRel_mono he (fun _ h => h) h.2.2.2.2.1, h.2.2.2.2.2⟩
theorem ujps_mono (he : AExt ρ ρ') : ∀ {l1 l2 : List JPEntry}, UJPs ws ρ l1 l2 → UJPs ws ρ' l1 l2
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨ujp_mono he h.1, ujps_mono he h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

theorem ujp_id : ∀ {a b : JPEntry}, UJP ws ρ a b → a.id = b.id
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by simp only [UJP] at h; simp [JPEntry.id, h.1]

theorem ujps_filter (id : JoinPointId) : ∀ {l1 l2 : List JPEntry}, UJPs ws ρ l1 l2 →
    UJPs ws ρ (l1.filter (fun e => e.id != id)) (l2.filter (fun e => e.id != id))
  | [], [], _ => trivial
  | a :: r, b :: s, h => by
    have hid := ujp_id h.1
    simp only [List.filter_cons, hid]
    split
    · exact ⟨h.1, ujps_filter id h.2⟩
    · exact ujps_filter id h.2
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem ujps_find (id : JoinPointId) : ∀ {l1 l2 : List JPEntry} {e1 : JPEntry}, UJPs ws ρ l1 l2 →
    l1.find? (fun e => e.id == id) = some e1 → ∃ e2, l2.find? (fun e => e.id == id) = some e2 ∧ UJP ws ρ e1 e2
  | [], _, _, _, h => by simp at h
  | a :: r, b :: s, e1, hR, h => by
    have hid := ujp_id hR.1
    rw [List.find?_cons] at h
    rw [List.find?_cons, ← hid]
    split at h
    · cases h; exact ⟨b, rfl, hR.1⟩
    · exact ujps_find id hR.2 h
  | _ :: _, [], _, hR, _ => hR.elim
end

/-! ## Results -/

/-- The new code ends with a value and a heap that stand for ones that `Q` allows. -/
def Post (n₀ : Nat) (F : Frame0) (ρ : AMap) (Q : Val → Heap → Prop) : Val → Heap → Prop := fun w hO =>
  ∃ ρ' G v hR, AExt ρ ρ' ∧ Q v hR ∧ valWellFormed hR v = true ∧ ValRel ρ' v w ∧ Rel n₀ ρ' G hR hO ∧ Frozen F G hR

/-- The same without the well-formed value: what a call gives. -/
def PostC (n₀ : Nat) (F : Frame0) (ρ : AMap) (Q : Val → Heap → Prop) : Val → Heap → Prop := fun w hO =>
  ∃ ρ' G v hR, AExt ρ ρ' ∧ Q v hR ∧ ValRel ρ' v w ∧ Rel n₀ ρ' G hR hO ∧ Frozen F G hR

section
variable {n₀ : Nat} {F : Frame0}

theorem post_mono {ρ ρ' : AMap} (he : AExt ρ ρ') {Q : Val → Heap → Prop} {w : Val} {hO : Heap}
    (h : Post n₀ F ρ' Q w hO) : Post n₀ F ρ Q w hO := by
  obtain ⟨r, G, v, hR, h1, h2⟩ := h
  exact ⟨r, G, v, hR, aext_trans he h1, h2⟩

variable {W : World} {G : Addr → Bool} {s : Cells} {hR hO : Heap}

/-- While other code runs, the heap keeps what `F` says and the virtual objects of `s`. -/
noncomputable def Keep (F : Frame0) (W : World) (s : Cells) (hR : Heap) : Frame0 := fun a =>
  open Classical in
  if ∃ c rc tag os ss, s.get c = some (.virt rc tag os ss) ∧ W.α c = a then hR.lookup? a else F a

theorem keep_cell {c rc tag : Nat} {os : List SV} {ss : List (ScalarTy × SV)}
    (h : s.get c = some (.virt rc tag os ss)) : Keep F W s hR (W.α c) = hR.lookup? (W.α c) := by
  unfold Keep; rw [ite_eq_left ⟨c, rc, tag, os, ss, h, rfl⟩]

theorem keep_other {a : Addr} (h : ∀ c rc tag os ss, s.get c = some (.virt rc tag os ss) → W.α c ≠ a) :
    Keep F W s hR a = F a := by
  unfold Keep; rw [ite_eq_right]; rintro ⟨c, rc, tag, os, ss, h1, h2⟩; exact h c rc tag os ss h1 h2

theorem St.keep (H : St n₀ F W G s hR hO) : Frozen (Keep F W s hR) G hR := by
  intro a o e
  unfold Keep at e
  split at e
  · rename_i h; obtain ⟨c, rc, tag, os, ss, h1, rfl⟩ := h
    exact ⟨(H.virt _ _ _ _ _ h1).1, e⟩
  · exact H.frozen a o e

/-- The caller goes on. -/
theorem St.resume (H : St n₀ F W G s hR hO) {W' : World} {G' : Addr → Bool} {hR' hO' : Heap} (le : W.Le W')
    (hr : Rel n₀ W'.ρ G' hR' hO') (hF : Frozen (Keep F W s hR) G' hR') : St n₀ F W' G' s hR' hO' where
  rel := hr
  lt c o h := Nat.lt_of_lt_of_le (H.lt c o h) le.n
  virt c rc tag os ss h := by
    obtain ⟨_, o, h1, h2, h3, h4, h5⟩ := H.virt c rc tag os ss h
    rw [le.al c (H.lt _ _ h)]
    obtain ⟨g1, g2⟩ := hF (W.α c) o ((keep_cell h).trans h1)
    exact ⟨g1, o, g2, h2, h3, svsRel_mono le h4, scsRel_mono le h5⟩
  real c y h := by rw [le.al c (H.lt _ _ h)]; exact svRel_mono le (H.real c y h)
  inj c c' _ _ _ _ _ _ _ _ h h' e := H.inj c c' _ _ _ _ _ _ _ _ h h' (by
    rwa [le.al c (H.lt _ _ h), le.al c' (H.lt _ _ h')] at e)
  frozen a o e := by
    refine hF a o ?_
    rw [keep_other fun c _ _ _ _ h1 h2 => ?_]
    · exact e
    · rw [← h2, H.apart _ _ _ _ _ h1] at e; cases e
  apart c rc tag os ss h := by rw [le.al c (H.lt _ _ h)]; exact H.apart _ _ _ _ _ h

/-- `F`, and the objects at `as` as they are. -/
noncomputable def Also (F : Frame0) (as : List Addr) (hR : Heap) : Frame0 := fun a =>
  open Classical in if a ∈ as then hR.lookup? a else F a

/-- The objects that `split` took stay as they are while the arguments are made real. -/
theorem St.also {s' : Cells} {as : List Addr} (H : St n₀ F W G s hR hO) (L : Left W s s' as) :
    St n₀ (Also F as hR) W G s' hR hO := by
  have H' := H.sub L.sub
  refine ⟨H'.rel, H'.lt, H'.virt, H'.real, H'.inj, ?_, ?_⟩
  · intro a o e
    unfold Also at e
    split at e
    · rename_i h; obtain ⟨c, rc, tag, os, ss, h1, _, rfl⟩ := L.own a h
      exact ⟨(H.virt _ _ _ _ _ h1).1, e⟩
    · exact H.frozen a o e
  · intro c rc tag os ss h
    unfold Also
    rw [ite_eq_right, H'.apart _ _ _ _ _ h]
    intro hm
    obtain ⟨c', _, _, _, _, h1, h2, h3⟩ := L.own _ hm
    have := H.inj c' c _ _ _ _ _ _ _ _ h1 (L.sub _ _ h) h3
    subst this; rw [h2] at h; cases h

theorem St.unalso {as : List Addr} (H : St n₀ (Also F as hR) W G s hR hO) (hn : ∀ a ∈ as, F a = none)
    (hl : ∀ a ∈ as, ∃ o, hR.lookup? a = some o) :
    St n₀ F W G s hR hO ∧ (∀ a ∈ as, G a = true) ∧ Away W s as := by
  have e1 : ∀ a ∈ as, Also F as hR a = hR.lookup? a := fun a h => by unfold Also; rw [ite_eq_left h]
  have e2 : ∀ a, a ∉ as → Also F as hR a = F a := fun a h => by unfold Also; rw [ite_eq_right h]
  have aw : Away W s as := fun c _ _ _ _ h hm => by
    obtain ⟨o, ho⟩ := hl _ hm
    have := H.apart _ _ _ _ _ h
    rw [e1 _ hm, ho] at this; cases this
  refine ⟨⟨H.rel, H.lt, H.virt, H.real, H.inj, ?_, ?_⟩, ?_, aw⟩
  · intro a o e
    refine H.frozen a o ((e2 a fun hm => ?_).trans e)
    rw [hn a hm] at e; cases e
  · intro c _ _ _ _ h; rw [← e2 _ (aw _ _ _ _ _ h)]; exact H.apart _ _ _ _ _ h
  · intro a h; obtain ⟨o, ho⟩ := hl a h; exact (H.frozen a o ((e1 a h).trans ho)).1
end

/-! ## Inlined calls -/

section
variable (P : Plan) (decls : List Decl) (prog : ProgEnv) (n₀ : Nat)

/-- `k` continues with the result `x` of a call, wherever its code is made. -/
def T1 (envR : VarEnv) (x : VarId) (k : Code) (Q Qf : Val → Heap → Prop) : Prop :=
  ∀ v h, Q v h → ∀ (F : Frame0) (W : World) (G : Addr → Bool) (s : Cells) (hO : Heap) (e : SEnv) (f : Nat) (c' : Code)
    (n' : Nat), St n₀ F W G s h hO → EnvOK W e (envR.bind x v) → emit P decls f W.n s e [] [] k = .ok (c', n') →
    OmniEval prog W.env W.jo hO c' (Post n₀ F W.ρ Qf)

/-- Code that returns a value allowed by `Q` to `K` ends with a result allowed by `R`. -/
def Ret (F : Frame0) (W : World) (Q : Val → Heap → Prop) (K : List Frame) (R : Val → Heap → Prop) : Prop :=
  ∀ W', W.Le W' → ∀ G s hR hO v sv f c' n', St n₀ F W' G s hR hO → Q v hR → valWellFormed hR v = true →
    SVRel W' sv v → back P decls f W'.n s sv K = .ok (c', n') → OmniEval prog W'.env W'.jo hO c' R

def KOK (F : Frame0) (W : World) : (Val → Heap → Prop) → List Frame → (Val → Heap → Prop) → Prop
  | Q, [], R => Ret P decls prog n₀ F W Q [] R
  | Q, fr :: K, R => Ret P decls prog n₀ F W Q (fr :: K) R ∧ ∃ envR Qf, EnvOK W fr.env envR ∧
      T1 P decls prog n₀ envR fr.dst fr.k Q Qf ∧ KOK F W Qf K R
end

section
variable {P : Plan} {decls : List Decl} {prog : ProgEnv} {n₀ : Nat} {F : Frame0}

theorem kok_ret {W : World} {Q R : Val → Heap → Prop} : ∀ {K : List Frame}, KOK P decls prog n₀ F W Q K R →
    Ret P decls prog n₀ F W Q K R
  | [], h => h
  | _ :: _, h => h.1

theorem ret_mono {W W' : World} (le : W.Le W') {Q R : Val → Heap → Prop} {K : List Frame}
    (h : Ret P decls prog n₀ F W Q K R) : Ret P decls prog n₀ F W' Q K R := fun W2 l => h W2 (le.trans l)

theorem kok_mono {W W' : World} (le : W.Le W') : ∀ {K : List Frame} {Q R : Val → Heap → Prop},
    KOK P decls prog n₀ F W Q K R → KOK P decls prog n₀ F W' Q K R
  | [], _, _, h => ret_mono le h
  | _ :: _, _, _, ⟨h, envR, Qf, h1, h2, h3⟩ => ⟨ret_mono le h, envR, Qf, envOK_mono le h1, h2, kok_mono le h3⟩

theorem kok_anti {W : World} {Q Q' R : Val → Heap → Prop} (hq : ∀ v h, Q' v h → Q v h) : ∀ {K : List Frame},
    KOK P decls prog n₀ F W Q K R → KOK P decls prog n₀ F W Q' K R
  | [], h => fun W' l G s hR hO v sv f c n H q => h W' l G s hR hO v sv f c n H (hq _ _ q)
  | _ :: _, ⟨h, envR, Qf, h1, h2, h3⟩ =>
    ⟨fun W' l G s hR hO v sv f c n H q => h W' l G s hR hO v sv f c n H (hq _ _ q), envR, Qf, h1,
      fun v h q => h2 v h (hq _ _ q), h3⟩

/-- A function that is not inlined returns its value. -/
theorem kok_nil (hs : SetterOK prog) (W : World) (Q : Val → Heap → Prop) :
    KOK P decls prog n₀ F W Q [] (Post n₀ F W.ρ Q) := by
  intro W' le G s hR hO v sv f c' n' H hq hw hv h
  cases f with
  | zero => simp [back] at h
  | succ f =>
    simp only [back] at h
    obtain ⟨⟨y, a, n1, s1⟩, h1, h⟩ := bind_ok h
    cases h
    obtain ⟨W2, G2, hO2, X, hy⟩ := hold_ok hs _ _ _ (lift_ok h1) H hv
    refine X.goes _ _ ?_
    obtain ⟨_, w, h2, h3⟩ := hy
    exact .ret h2 ((X.st.rel.wf h3).trans hw)
      ⟨W2.ρ, G2, v, hR, aext_trans le.rho X.le.rho, hq, hw, h3, X.st.rel, X.st.frozen⟩
end

/-! ## Joins -/

/-- All names in `s` are below `n`. -/
def Bnd (n : Nat) (s : Cells) : Prop :=
  (∀ c o, s.get c = some o → c < n) ∧
  (∀ c rc tag os ss, s.get c = some (.virt rc tag os ss) → (∀ y, .var y ∈ os → y < n) ∧ (∀ c', .cell c' ∈ os → c' < n) ∧
    (∀ t y, (t, .var y) ∈ ss → y < n) ∧ (∀ t c', (t, .cell c') ∈ ss → c' < n)) ∧
  ∀ c y, s.get c = some (.real y) → y < n

theorem all2_mem {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {m : List β}, All2 R l m → ∀ a ∈ l, ∃ b, R a b
  | _ :: _, _ :: _, h, a, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, h.1⟩
    · exact all2_mem h.2 a hm
  | [], _, _, _, h => by cases h
  | _ :: _, [], h, _, _ => h.elim

theorem St.bnd {n₀ : Nat} {F : Frame0} {W : World} {G : Addr → Bool} {s : Cells} {hR hO : Heap}
    (H : St n₀ F W G s hR hO) : Bnd W.n s := by
  refine ⟨H.lt, fun c rc tag os ss h => ?_, fun c y h => (H.real c y h).1⟩
  obtain ⟨_, o, _, _, _, h4, h5⟩ := H.virt _ _ _ _ _ h
  exact ⟨fun y hm => (all2_mem h4 _ hm).choose_spec.1, fun y hm => (all2_mem h4 _ hm).choose_spec.1,
    fun t y hm => (all2_mem h5 _ hm).choose_spec.choose_spec.1.1,
    fun t y hm => (all2_mem h5 _ hm).choose_spec.choose_spec.1.1⟩

section
variable (P : Plan) (decls : List Decl) (prog : ProgEnv) (n₀ : Nat) (F : Frame0) (Q : Val → Heap → Prop)
  (K : List Frame) (R : Val → Heap → Prop)

/-- What a kept join is in the new code. It was made in the world `W0`. -/
structure Kept (W0 W : World) (ps : List Param) (env : SEnv) (js : List SJP) (id : JoinPointId) (body : Code)
    (j : Nat) (s0 : Cells) (body' : Code) : Prop where
  num : j = W0.n
  lt : j < W.n
  entry : W.jo.find? (·.id == j) = some (.mk j (ps.mapIdx fun i p => { id := j + 1 + i, ty := p.ty }) W0.env W0.jo body')
  kok : KOK P decls prog n₀ F W0 Q K R
  bnd : Bnd W0.n s0
  code : ∃ e f n1, bindAll ps (ps.mapIdx fun i _ => SV.var (j + 1 + i)) env = some e ∧
    emit P decls f (j + 1 + ps.length) s0 e (.mk id ps env js body none :: js.filter (·.id != id)) K body = .ok (body', n1)

/-- A join of the old code and what `emit` knows about it. -/
inductive JRel : World → SJP → JPEntry → Prop
  | mk {W W0 : World} {i : JoinPointId} {ps : List Param} {e : SEnv} {js : List SJP} {body : Code}
      {out : Option (JoinPointId × Cells)} {capR : VarEnv} {cjR : List JPEntry} (g : JoinPointId → JPEntry) :
      W0.Le W → EnvOK W0 e capR →
      (∀ id e1, js.find? (·.id == id) = some e1 → cjR.find? (·.id == id) = some (g id)) →
      (∀ id e1, js.find? (·.id == id) = some e1 → JRel W0 e1 (g id)) →
      (∀ j s0, out = some (j, s0) → ∃ body', Kept P decls prog n₀ F Q K R W0 W ps e js i body j s0 body') →
      JRel W (.mk i ps e js body out) (.mk i ps capR cjR body)

def JSR (W : World) (jps : List SJP) (jpsR : List JPEntry) : Prop :=
  ∀ id e1, jps.find? (·.id == id) = some e1 → ∃ eR, jpsR.find? (·.id == id) = some eR ∧
    JRel P decls prog n₀ F Q K R W e1 eR
end

section
variable {P : Plan} {decls : List Decl} {prog : ProgEnv} {n₀ : Nat} {F : Frame0} {Q : Val → Heap → Prop}
  {K : List Frame} {R : Val → Heap → Prop} {W W' : World}

theorem jrel_mono (le : W.Le W') {a : SJP} {b : JPEntry} (h : JRel P decls prog n₀ F Q K R W a b) :
    JRel P decls prog n₀ F Q K R W' a b := by
  cases h with
  | mk g h1 h2 h3 h4 h5 =>
    refine .mk g (h1.trans le) h2 h3 h4 fun j s0 e => ?_
    obtain ⟨body', x⟩ := h5 j s0 e
    exact ⟨body', x.num, Nat.lt_of_lt_of_le x.lt le.n, (le.jo _ x.lt).trans x.entry, x.kok, x.bnd, x.code⟩

theorem jsr_mono (le : W.Le W') {a : List SJP} {b : List JPEntry} (h : JSR P decls prog n₀ F Q K R W a b) :
    JSR P decls prog n₀ F Q K R W' a b := fun id e1 h1 => by
  obtain ⟨eR, h2, h3⟩ := h id e1 h1
  exact ⟨eR, h2, jrel_mono le h3⟩

theorem jsr_nil {b : List JPEntry} : JSR P decls prog n₀ F Q K R W [] b := fun _ _ h => by simp at h

theorem jsr_cons {id : JoinPointId} {ps : List Param} {e : SEnv} {js : List SJP} {body : Code}
    {out : Option (JoinPointId × Cells)} {eR : JPEntry} {jps : List SJP} {jpsR : List JPEntry} (hid : eR.id = id)
    (h1 : JRel P decls prog n₀ F Q K R W (.mk id ps e js body out) eR) (h2 : JSR P decls prog n₀ F Q K R W jps jpsR) :
    JSR P decls prog n₀ F Q K R W (.mk id ps e js body out :: jps.filter (·.id != id))
      (eR :: jpsR.filter (fun e => e.id != id)) := by
  intro i e1 h
  rw [List.find?_cons] at h ⊢
  by_cases hi : id = i
  · subst hi
    simp only [SJP.id, beq_self_eq_true, Option.some.injEq] at h
    subst h
    exact ⟨eR, by simp [hid], h1⟩
  · have e1' : (id == i) = false := by simp [hi]
    have e2 : ((SJP.mk id ps e js body out).id == i) = false := e1'
    have e3 : (eR.id == i) = false := by rw [hid]; exact e1'
    simp only [e2] at h
    simp only [e3]
    have key : ∀ {α : Type} (g : α → JoinPointId) (l : List α),
        (l.filter fun x => g x != id).find? (fun x => g x == i) = l.find? fun x => g x == i := by
      intro α g l
      rw [List.find?_filter]
      congr 1; funext x
      by_cases hx : g x = i
      · simp [hx, Ne.symm hi]
      · simp [hx]
    rw [key SJP.id] at h
    rw [key JPEntry.id]
    exact h2 i e1 h

/-- A new join, without a copy in the new code or with one. -/
theorem jrel_new {id : JoinPointId} {ps : List Param} {e : SEnv} {js : List SJP} {body : Code}
    {out : Option (JoinPointId × Cells)} {capR : VarEnv} {cjR : List JPEntry} {W0 : World} (le : W0.Le W)
    (he : EnvOK W0 e capR) (hj : JSR P decls prog n₀ F Q K R W0 js cjR)
    (ho : ∀ j s0, out = some (j, s0) → ∃ body', Kept P decls prog n₀ F Q K R W0 W ps e js id body j s0 body') :
    JRel P decls prog n₀ F Q K R W (.mk id ps e js body out) (.mk id ps capR cjR body) := by
  classical
  refine .mk (fun i => (cjR.find? (·.id == i)).getD (.mk id ps capR cjR body)) le he ?_ ?_ ho
  · intro i e1 h
    obtain ⟨eR, h1, _⟩ := hj i e1 h
    simp only [h1, Option.getD_some]
  · intro i e1 h
    obtain ⟨eR, h1, h2⟩ := hj i e1 h
    simp only [h1, Option.getD_some]; exact h2
end

end LeanNative.Proofs.Passes.UnpackCalls
