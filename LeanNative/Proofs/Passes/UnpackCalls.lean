import LeanNative.Proofs.Passes.UnpackShapes

/-!
# Calls, returns and joins of `UnpackLoops` (`LeanNative.Proofs.Passes.UnpackCalls`)

What the simulation in `UnpackSim` says about old code that stays (`UJP`), about the inlined calls that emitted code
returns to (`KOK`), and about joins (`JRel`).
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

/-- The new code ends with a value and a heap that stand for ones that `Q` allows. No cell is hidden. -/
def Post (n₀ : Nat) (ρ : AMap) (Q : Val → Heap → Prop) : Val → Heap → Prop := fun w hO =>
  ∃ ρ' v hR, AExt ρ ρ' ∧ Q v hR ∧ valWellFormed hR v = true ∧ ValRel ρ' v w ∧ Rel n₀ ρ' (fun _ => false) hR hO

/-- The same without the well-formed value: what a call gives. -/
def PostC (n₀ : Nat) (ρ : AMap) (Q : Val → Heap → Prop) : Val → Heap → Prop := fun w hO =>
  ∃ ρ' v hR, AExt ρ ρ' ∧ Q v hR ∧ ValRel ρ' v w ∧ Rel n₀ ρ' (fun _ => false) hR hO

theorem post_mono {n₀ : Nat} {ρ ρ' : AMap} (he : AExt ρ ρ') {Q : Val → Heap → Prop} {w : Val} {hO : Heap}
    (h : Post n₀ ρ' Q w hO) : Post n₀ ρ Q w hO := by
  obtain ⟨r, v, hR, h1, h2⟩ := h
  exact ⟨r, v, hR, aext_trans he h1, h2⟩

/-! ## Inlined calls -/

section
variable (P : Plan) (decls : List Decl) (prog : ProgEnv) (n₀ : Nat)

/-- `k` continues with the result `x` of a call, wherever its code is made. -/
def T1 (envR : VarEnv) (x : VarId) (k : Code) (Q Qf : Val → Heap → Prop) : Prop :=
  ∀ v h, Q v h → ∀ (W : World) (G : Addr → Bool) (s : Cells) (hO : Heap) (e : SEnv) (f g : Nat) (c' : Code)
    (n' : Nat), St n₀ [] W G s h hO → EnvOK W e (envR.bind x v) → emit P decls f g W.n s e [] [] k = .ok (c', n') →
    OmniEval prog W.env W.jo hO c' (Post n₀ W.ρ Qf)

/-- Code that returns a value allowed by `Q` to `K` ends with a result allowed by `R`. -/
def Ret (W : World) (Q : Val → Heap → Prop) (K : List Frame) (R : Val → Heap → Prop) : Prop :=
  ∀ W', W.Le W' → ∀ G s hR hO v sv f g c' n', St n₀ [] W' G s hR hO → Q v hR → valWellFormed hR v = true →
    SVRel W' sv v → back P decls f g W'.n s sv K = .ok (c', n') → OmniEval prog W'.env W'.jo hO c' R

/-- What is known of a frame apart from the ones below it, which satisfy `B`. Its code may be made again for other frames
    below, so the third part speaks of all that satisfy `B`. Where the frame already has a join point, a jump runs it. -/
def FrameOK (B : World → List Frame → Prop) (W : World) (Q : Val → Heap → Prop) (fr : Frame)
    (Qf R : Val → Heap → Prop) : Prop :=
  (∃ envR, EnvOK W fr.env envR ∧ T1 P decls prog n₀ envR fr.dst fr.k Q Qf) ∧
  (∀ W', W.Le W' → ∀ K, B W' K → ∀ G s hR hO v sv f g c' n', St n₀ [] W' G s hR hO → Q v hR → SVRel W' sv v →
    emit P decls f g W'.n s (fr.env.set fr.dst sv) fr.jps K fr.k = .ok (c', n') → OmniEval prog W'.env W'.jo hO c' R) ∧
  ∀ j s0, fr.out = some (j, s0) → ∀ W', W.Le W' → ∀ G hR hO v y, St n₀ [] W' G s0 hR hO → Q v hR →
    valWellFormed hR v = true → SVRel W' (.var y) v → OmniEval prog W'.env W'.jo hO (.jmp j [y]) R

/-- Code that returns to `n` inlined calls. The number is an argument because `FrameOK` speaks of other frames too. -/
def KOKn : Nat → World → (Val → Heap → Prop) → List Frame → (Val → Heap → Prop) → Prop
  | 0, W, Q, K, R => K = [] ∧ Ret P decls prog n₀ W Q [] R
  | _ + 1, _, _, [], _ => False
  | n + 1, W, Q, fr :: K, R =>
    ∃ Qf, FrameOK P decls prog n₀ (fun W' K' => KOKn n W' Qf K' R) W Q fr Qf R ∧ KOKn n W Qf K R

def KOK (W : World) (Q : Val → Heap → Prop) (K : List Frame) (R : Val → Heap → Prop) : Prop :=
  KOKn P decls prog n₀ K.length W Q K R
end

section
variable {P : Plan} {decls : List Decl} {prog : ProgEnv} {n₀ : Nat}

theorem ret_mono {W W' : World} (le : W.Le W') {Q R : Val → Heap → Prop} {K : List Frame}
    (h : Ret P decls prog n₀ W Q K R) : Ret P decls prog n₀ W' Q K R := fun W2 l => h W2 (le.trans l)

theorem kokn_length : ∀ {n : Nat} {W : World} {Q R : Val → Heap → Prop} {K : List Frame},
    KOKn P decls prog n₀ n W Q K R → K.length = n
  | 0, _, _, _, _, h => by rw [h.1]; rfl
  | _ + 1, _, _, _, [], h => h.elim
  | _ + 1, _, _, _, _ :: _, ⟨_, _, h⟩ => congrArg Nat.succ (kokn_length h)

theorem kokn_kok {n : Nat} {W : World} {Q R : Val → Heap → Prop} {K : List Frame}
    (h : KOKn P decls prog n₀ n W Q K R) : KOK P decls prog n₀ W Q K R := by
  unfold KOK; rw [kokn_length h]; exact h

theorem FrameOK.mono {B : World → List Frame → Prop} {W W' : World} (le : W.Le W') {Q Qf R : Val → Heap → Prop}
    {fr : Frame} (h : FrameOK P decls prog n₀ B W Q fr Qf R) : FrameOK P decls prog n₀ B W' Q fr Qf R :=
  ⟨h.1.imp fun _ h => ⟨envOK_mono le h.1, h.2⟩, fun W2 l => h.2.1 W2 (le.trans l),
    fun j s0 e W2 l => h.2.2 j s0 e W2 (le.trans l)⟩

theorem FrameOK.anti {B : World → List Frame → Prop} {W : World} {Q Q' Qf R : Val → Heap → Prop} {fr : Frame}
    (hq : ∀ v h, Q' v h → Q v h) (h : FrameOK P decls prog n₀ B W Q fr Qf R) :
    FrameOK P decls prog n₀ B W Q' fr Qf R :=
  ⟨h.1.imp fun _ h => ⟨h.1, fun v h' q => h.2 v h' (hq _ _ q)⟩,
    fun W' l K b G s hR hO v sv f g c n H q => h.2.1 W' l K b G s hR hO v sv f g c n H (hq _ _ q),
    fun j s0 e W' l G hR hO v y H q => h.2.2 j s0 e W' l G hR hO v y H (hq _ _ q)⟩

theorem kokn_mono {W W' : World} (le : W.Le W') : ∀ {n : Nat} {K : List Frame} {Q R : Val → Heap → Prop},
    KOKn P decls prog n₀ n W Q K R → KOKn P decls prog n₀ n W' Q K R
  | 0, _, _, _, h => ⟨h.1, ret_mono le h.2⟩
  | _ + 1, [], _, _, h => h.elim
  | _ + 1, _ :: _, _, _, ⟨Qf, h1, h2⟩ => ⟨Qf, h1.mono le, kokn_mono le h2⟩

theorem kok_mono {W W' : World} (le : W.Le W') {K : List Frame} {Q R : Val → Heap → Prop}
    (h : KOK P decls prog n₀ W Q K R) : KOK P decls prog n₀ W' Q K R := kokn_mono le h

theorem kok_anti {W : World} {Q Q' R : Val → Heap → Prop} (hq : ∀ v h, Q' v h → Q v h) : ∀ {K : List Frame},
    KOK P decls prog n₀ W Q K R → KOK P decls prog n₀ W Q' K R
  | [], h => ⟨rfl, fun W' l G s hR hO v sv f g c n H q => h.2 W' l G s hR hO v sv f g c n H (hq _ _ q)⟩
  | _ :: _, ⟨Qf, h1, h2⟩ => ⟨Qf, h1.anti hq, h2⟩

theorem mem_of_get : ∀ {s : Cells} {c : Nat} {o : SCell}, s.get c = some o → (c, o) ∈ s := by
  intro s c o h
  simp only [Cells.get, Option.map_eq_some_iff] at h
  obtain ⟨⟨c', o'⟩, h1, rfl⟩ := h
  have := List.find?_some h1
  simp only [beq_iff_eq] at this
  exact this ▸ List.mem_of_find?_eq_some h1

/-- A jump to the join point of a frame. -/
theorem arrive_ok (hs : SetterOK prog) {W : World} {G : Addr → Bool} {s s0 : Cells} {hR hO : Heap} {v : Val} {sv : SV}
    {j j' : JoinPointId} {a : List Step} {y : VarId} {n' : Nat} (h : arrive W.n s sv (j, s0) = some (a, j', y, n'))
    (H : St n₀ [] W G s hR hO) (hv : SVRel W sv v) :
    j' = j ∧ ∃ W' G' hO', Held prog n₀ [] W hR hO a n' s0 W' G' hO' ∧ SVRel W' (.var y) v := by
  simp only [arrive, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨y1, a1, n1, s1, h1, b, n2, s2, h2, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i hc
  cases h
  obtain ⟨W1, G1, hO1, X, hy⟩ := hold_ok hs _ _ _ h1 H hv
  obtain rfl := X.n
  obtain ⟨W2, G2, hO2, Y, hn⟩ := flush_ok hs h2 X.st
  have Z := X.trans Y
  refine ⟨rfl, W2, G2, hO2, ⟨Z.le, Z.n, Z.jo, Z.st.drop hn fun c o e => ?_, Z.goes⟩, svRel_mono Y.le hy⟩
  have := List.all_eq_true.mp hc _ (mem_of_get e)
  simp only [decide_eq_true_eq] at this
  exact this.trans e

theorem kok_ret (hs : SetterOK prog) {W : World} {Q R : Val → Heap → Prop} : ∀ {K : List Frame},
    KOK P decls prog n₀ W Q K R → Ret P decls prog n₀ W Q K R
  | [], h => h.2
  | fr :: K, ⟨Qf, h1, h2⟩ => by
    intro W' le G s hR hO v sv f g c' n' H hq hw hv h
    cases f with
    | zero => simp [back] at h
    | succ f =>
      simp only [back] at h
      split at h
      · rename_i a j y n1 ha
        cases h
        rw [Option.bind_eq_some_iff] at ha
        obtain ⟨⟨j0, s0⟩, e, ha⟩ := ha
        obtain ⟨rfl, W1, G1, hO1, X, hy⟩ := arrive_ok hs ha H hv
        refine X.goes _ _ ?_
        rw [← X.jo]
        exact h1.2.2 _ _ e W1 (le.trans X.le) G1 hR hO1 v y X.st hq hw hy
      · exact h1.2.1 W' le K (kokn_mono le h2) G s hR hO v sv f g c' n' H hq hv h

/-- A function that is not inlined returns its value. -/
theorem kok_nil (hs : SetterOK prog) (W : World) (Q : Val → Heap → Prop) :
    KOK P decls prog n₀ W Q [] (Post n₀ W.ρ Q) := by
  refine ⟨rfl, ?_⟩
  intro W' le G s hR hO v sv f g c' n' H hq hw hv h
  cases f with
  | zero => simp [back] at h
  | succ f =>
    simp only [back] at h
    obtain ⟨⟨y, a, n1, s1⟩, h1, h⟩ := bind_ok h
    obtain ⟨⟨b, n2, s2⟩, h2, h⟩ := bind_ok h
    cases h
    obtain ⟨W1, G1, hO1, X, hy⟩ := hold_ok hs _ _ _ (lift_ok h1) H hv
    obtain rfl := X.n
    obtain ⟨W2, G2, hO2, Y, hn⟩ := flush_ok hs (lift_ok h2) X.st
    refine (X.trans Y).goes _ _ ?_
    obtain ⟨_, w, h2, h3⟩ := svRel_mono Y.le (show SVRel W1 (.var y) v from hy)
    have hr := Y.st.clear hn
    exact .ret h2 ((hr.wf h3).trans hw)
      ⟨W2.ρ, v, hR, aext_trans le.rho (X.le.trans Y.le).rho, hq, hw, h3, hr⟩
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

theorem St.bnd {n₀ : Nat} {W : World} {G : Addr → Bool} {s : Cells} {hR hO : Heap}
    (H : St n₀ [] W G s hR hO) : Bnd W.n s := by
  refine ⟨H.lt, fun c rc tag os ss h => ?_, fun c y h => (H.real c y h).1⟩
  obtain ⟨_, o, _, _, _, h4, h5, -⟩ := H.virt _ _ _ _ _ h
  obtain ⟨_, h5, _⟩ := h5
  exact ⟨fun y hm => (all2_mem h4 _ hm).choose_spec.1, fun y hm => (all2_mem h4 _ hm).choose_spec.1,
    fun t y hm => (all2_mem h5 _ hm).choose_spec.choose_spec.1.1,
    fun t y hm => (all2_mem h5 _ hm).choose_spec.choose_spec.1.1⟩

section
variable (P : Plan) (decls : List Decl) (prog : ProgEnv) (n₀ : Nat) (Q : Val → Heap → Prop)
  (R : Val → Heap → Prop)

/-- What a kept join is in the new code. It was made in the world `W0`, where its body returned to `K`. -/
structure Kept (W0 W : World) (ps : List Param) (env : SEnv) (js : List SJP) (id : JoinPointId) (body : Code)
    (j : Nat) (s0 : Cells) (body' : Code) : Prop where
  num : j = W0.n
  lt : j < W.n
  entry : W.jo.find? (·.id == j) = some (.mk j (ps.mapIdx fun i p => { id := j + 1 + i, ty := p.ty }) W0.env W0.jo body')
  bnd : Bnd W0.n s0
  code : ∃ K e f g n1, KOK P decls prog n₀ W0 Q K R ∧
    bindAll ps (ps.mapIdx fun i _ => SV.var (j + 1 + i)) env = some e ∧
    emit P decls f g (j + 1 + ps.length) s0 e (.mk id ps env js body none :: js.filter (·.id != id)) K body = .ok (body', n1)

mutual
/-- A join of the old code and what `emit` knows about it. -/
def JRel (W : World) : SJP → JPEntry → Prop
  | .mk i ps e js body out, eR => ∃ W0 capR cjR, eR = .mk i ps capR cjR body ∧ W0.Le W ∧ EnvOK W0 e capR ∧
      JSR W0 js cjR ∧ ∀ j s0, out = some (j, s0) → ∃ body', Kept P decls prog n₀ Q R W0 W ps e js i body j s0 body'
def JSR (W : World) : List SJP → List JPEntry → Prop
  | [], _ => True
  | a :: r, l => (∃ eR, l.find? (·.id == a.id) = some eR ∧ JRel W a eR) ∧ JSR W r l
end
end

section
variable {P : Plan} {decls : List Decl} {prog : ProgEnv} {n₀ : Nat} {Q : Val → Heap → Prop}
  {R : Val → Heap → Prop} {W W' : World}

theorem jrel_mono (le : W.Le W') : ∀ {a : SJP} {b : JPEntry}, JRel P decls prog n₀ Q R W a b →
    JRel P decls prog n₀ Q R W' a b
  | .mk _ _ _ _ _ _, _, h => by
    simp only [JRel] at h ⊢
    obtain ⟨W0, capR, cjR, h0, h1, h2, h3, h5⟩ := h
    refine ⟨W0, capR, cjR, h0, h1.trans le, h2, h3, fun j s0 e => ?_⟩
    obtain ⟨body', x⟩ := h5 j s0 e
    exact ⟨body', x.num, Nat.lt_of_lt_of_le x.lt le.n, (le.jo _ x.lt).trans x.entry, x.bnd, x.code⟩

theorem jsr_mono (le : W.Le W') : ∀ {a : List SJP} {b : List JPEntry}, JSR P decls prog n₀ Q R W a b →
    JSR P decls prog n₀ Q R W' a b
  | [], _, _ => by simp only [JSR]
  | _ :: _, _, h => by
    simp only [JSR] at h ⊢
    obtain ⟨⟨eR, h1, h2⟩, h3⟩ := h
    exact ⟨⟨eR, h1, jrel_mono le h2⟩, jsr_mono le h3⟩

theorem jsr_nil {b : List JPEntry} : JSR P decls prog n₀ Q R W [] b := by simp only [JSR]

theorem jsr_find {id : JoinPointId} : ∀ {a : List SJP} {b : List JPEntry} {e1 : SJP},
    JSR P decls prog n₀ Q R W a b → a.find? (·.id == id) = some e1 →
    ∃ eR, b.find? (·.id == id) = some eR ∧ JRel P decls prog n₀ Q R W e1 eR
  | [], _, _, _, h => by simp at h
  | a :: r, b, e1, hj, h => by
    simp only [JSR] at hj
    rw [List.find?_cons] at h
    split at h
    · rename_i hi
      cases h
      exact beq_iff_eq.mp hi ▸ hj.1
    · exact jsr_find hj.2 h

theorem jsr_cons {id : JoinPointId} {ps : List Param} {e : SEnv} {js : List SJP} {body : Code}
    {out : Option (JoinPointId × Cells)} {eR : JPEntry} {jps : List SJP} {jpsR : List JPEntry} (hid : eR.id = id)
    (h1 : JRel P decls prog n₀ Q R W (.mk id ps e js body out) eR) (h2 : JSR P decls prog n₀ Q R W jps jpsR) :
    JSR P decls prog n₀ Q R W (.mk id ps e js body out :: jps.filter (·.id != id))
      (eR :: jpsR.filter (fun e => e.id != id)) := by
  simp only [JSR]
  refine ⟨⟨eR, by simp [hid, SJP.id], h1⟩, ?_⟩
  induction jps with
  | nil => simp only [List.filter_nil, JSR]
  | cons a r ih =>
    simp only [JSR] at h2
    rw [List.filter_cons]
    split
    case isFalse => exact ih h2.2
    rename_i ha
    simp only [JSR]
    refine ⟨?_, ih h2.2⟩
    have ha : a.id ≠ id := bne_iff_ne.mp ha
    obtain ⟨eA, q1, q2⟩ := h2.1
    refine ⟨eA, ?_, q2⟩
    have : (eR.id == a.id) = false := by rw [hid]; exact beq_eq_false_iff_ne.mpr (Ne.symm ha)
    rw [List.find?_cons, this, List.find?_filter, ← q1]
    show List.find? _ jpsR = _
    congr 1; funext x
    by_cases hx : x.id = a.id
    · simp [hx, ha]
    · simp [hx]

/-- A new join, without a copy in the new code or with one. -/
theorem jrel_new {id : JoinPointId} {ps : List Param} {e : SEnv} {js : List SJP} {body : Code}
    {out : Option (JoinPointId × Cells)} {capR : VarEnv} {cjR : List JPEntry} {W0 : World} (le : W0.Le W)
    (he : EnvOK W0 e capR) (hj : JSR P decls prog n₀ Q R W0 js cjR)
    (ho : ∀ j s0, out = some (j, s0) → ∃ body', Kept P decls prog n₀ Q R W0 W ps e js id body j s0 body') :
    JRel P decls prog n₀ Q R W (.mk id ps e js body out) (.mk id ps capR cjR body) := by
  simp only [JRel]
  exact ⟨W0, capR, cjR, rfl, le, he, hj, ho⟩
end

end LeanNative.Proofs.Passes.UnpackCalls
