import LeanNative.Proofs.Passes.UnpackCalls

/-!
# Calls of functions and of workers (`LeanNative.Proofs.Passes.UnpackWorker`)

`AOf` says what the simulation proves about old code, `BOf` what it proves about new code. From both follow calls of
the functions of the module (`internal_ok`), calls of workers (`worker_ok`), jumps to joins that stay (`jump_ok`),
and `cases` that stay (`emitAlts_ok`).
-/

namespace LeanNative.Proofs.Passes.UnpackWorker

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.HiddenCells
open LeanNative.Proofs.Passes.UnpackState LeanNative.Proofs.Passes.UnpackShapes
open LeanNative.Proofs.Passes.UnpackCalls
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)
open LeanNative.Transform.UnpackLoops

/-- Code that stays, in a heap that agrees with the old one up to hidden cells. -/
def AOf (ws : List String) (progO : ProgEnv) (n₀ : Nat) (envR : VarEnv) (jpsR : JPEnv) (hR : Heap) (c : Code)
    (Q : Val → Heap → Prop) : Prop :=
  ∀ F ρ G hO envO jpsO, Rel n₀ ρ G hR hO → Frozen F G hR → EnvRel ρ [] envR envO → UJPs ws ρ jpsR jpsO →
    Clean ws c → OmniEval progO envO jpsO hO c (Post n₀ F ρ Q)

/-- Code that `emit` makes. -/
def BOf (P : Plan) (decls : List Decl) (progO : ProgEnv) (n₀ : Nat) (envR : VarEnv) (jpsR : JPEnv) (hR : Heap)
    (c : Code) (Q : Val → Heap → Prop) : Prop :=
  ∀ F W G s hO env jps K R f c' n', St n₀ F W G s hR hO → EnvOK W env envR →
    JSR P decls progO n₀ F Q K R W jps jpsR → KOK P decls progO n₀ F W Q K R →
    emit P decls f W.n s env jps K c = .ok (c', n') → OmniEval progO W.env W.jo hO c' R

/-- What a caller needs to know about a call. -/
def CallOK (progO : ProgEnv) (n₀ : Nat) (fn : String) (vs : List Val) (hR : Heap) (Qm : Val → Heap → Prop) : Prop :=
  ∀ F ρ G hO ws, Rel n₀ ρ G hR hO → Frozen F G hR → ValsRel ρ vs ws → ∀ dst ty envO jo args k R,
    args.mapM envO.lookup? = some ws →
    (∀ w h, PostC n₀ F ρ Qm w h → OmniEval progO (envO.bind dst w) jo h k R) →
    OmniEval progO envO jo hO (.call dst ty fn args k) R

/-- A function outside the module sees only what its arguments reach: it does not see that some cells are missing or
    that addresses differ, and it leaves cells it cannot reach as they are. -/
def ExtLocal (n₀ : Nat) (ext : String → List Val → Heap → (Val → Heap → Prop) → Prop) : Prop :=
  ∀ fn args args' hR hO ρ G Q, ext fn args hR Q → Rel n₀ ρ G hR hO → ValsRel ρ args args' →
    ext fn args' hO fun w hO' => ∃ ρ' v hR', AExt ρ ρ' ∧ Q v hR' ∧ ValRel ρ' v w ∧ Rel n₀ ρ' G hR' hO' ∧ Same G hR hR'

theorem mapM_cons_some {α β : Type} {f : α → Option β} {a : α} {l : List α} {r : List β}
    (h : (a :: l).mapM f = some r) : ∃ b bs, f a = some b ∧ l.mapM f = some bs ∧ r = b :: bs := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨b, h1, bs, h2, rfl⟩ := h
  exact ⟨b, bs, h1, h2, rfl⟩

section
variable {P : Plan} {m m' : Module} {progO : ProgEnv} {n₀ : Nat} {Q : Val → Heap → Prop} {hR : Heap}

theorem extern_ok {fn : String} {vs : List Val} (hx : ExtLocal n₀ progO.extCall)
    (hf : progO.decls.find? (·.name == fn) = none) (h : progO.extCall fn vs hR Q) : CallOK progO n₀ fn vs hR Q := by
  intro F ρ G hO ws H hF hv dst ty envO jo args k R hm hk
  refine .callExtern hm hf (hx _ _ _ _ _ _ _ _ h H hv) ?_
  rintro w hO' ⟨ρ', v, hR', h1, h2, h3, h4, h5⟩
  exact hk w hO' ⟨ρ', G, v, hR', h1, h2, h3, h4, hF.same h5⟩

theorem bindParams_has : ∀ {ps : List Param} {vs : List Val} {env env' : VarEnv}, bindParamList ps vs env = some env' →
    (∀ x v, env.lookup? x = some v → ∃ v, env'.lookup? x = some v) ∧ ∀ p ∈ ps, ∃ v, env'.lookup? p.id = some v
  | [], [], _, _, h => by cases h; exact ⟨fun _ v h => ⟨v, h⟩, fun _ h => by cases h⟩
  | p :: ps, v :: vs, env, env', h => by
    obtain ⟨h1, h2⟩ := bindParams_has (ps := ps) (vs := vs) h
    refine ⟨fun x u hu => ?_, fun q hq => ?_⟩
    · by_cases hx : x = p.id
      · exact h1 x v (by rw [lookup_bind, ite_eq_left hx])
      · exact h1 x u (by rw [lookup_bind, ite_eq_right hx]; exact hu)
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact h1 _ v (by rw [lookup_bind, ite_eq_left rfl])
      · exact h2 q hq
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h

theorem get_params {x : VarId} {sv : SV} : ∀ {ps : List Param}, SEnv.get (ps.map fun p => (p.id, SV.var p.id)) x = some sv →
    sv = .var x ∧ ∃ p ∈ ps, p.id = x
  | [], h => by simp [SEnv.get] at h
  | p :: ps, h => by
    by_cases hx : p.id = x
    · subst hx
      simp only [SEnv.get, List.map_cons, List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at h
      exact ⟨h.symm, p, List.mem_cons_self, rfl⟩
    · have e : (p.id == x) = false := by simp [hx]
      simp only [SEnv.get, List.map_cons, List.find?_cons, e] at h
      obtain ⟨a, q, b, c⟩ := get_params (ps := ps) h
      exact ⟨a, q, List.mem_cons_of_mem _ b, c⟩

theorem internal_ok (B : Built P m m') (hs : SetterOK progO) (hp : progO.decls = m'.decls) {fn : String} {d : Decl}
    {vs : List Val} {cEnv : VarEnv} (hd : m.decls.find? (·.name == fn) = some d)
    (hb : bindParamList d.params vs [] = some cEnv)
    (hA : AOf (P.workers.map (·.name)) progO n₀ cEnv [] hR d.body Q)
    (hB : BOf P m.decls progO n₀ cEnv [] hR d.body Q) : CallOK progO n₀ fn vs hR Q := by
  intro F ρ G hO ws H hF hv dst ty envO jo args k R hm hk
  obtain ⟨cO, hb', hE⟩ := bindParamList_rel hv (envRel_nil ρ) hb
  refine .callInternal hm (by rw [hp]; exact B.old fn d hd) (by rw [newDecl_params]; exact hb')
    (Qmid := Post n₀ F ρ Q) ?_ ?_
  · unfold newDecl
    split
    · split
      · rename_i body n' he
        refine hB F ⟨ρ, cO, [], fun _ => 0, d.maxVar + 1⟩ G [] hO _ [] [] _ _ body n'
          ⟨H, fun _ _ h => by simp [Cells.get] at h, fun _ _ _ _ _ h => by simp [Cells.get] at h,
            fun _ _ h => by simp [Cells.get] at h, fun _ _ _ _ _ _ _ _ _ _ h => by simp [Cells.get] at h, hF,
            fun _ _ _ _ _ h => by simp [Cells.get] at h⟩ ?_ jsr_nil (kok_nil hs _ _) he
        intro x sv hx
        obtain ⟨rfl, p, hp, rfl⟩ := get_params hx
        obtain ⟨v, hv⟩ := (bindParams_has hb).2 p hp
        obtain ⟨w, hw, hvw⟩ := envRel_lookup hE (by simp) hv
        exact ⟨v, hv, Nat.lt_succ_of_le (param_le_maxVar hp), w, hw, hvw⟩
      · exact hA F ρ G hO cO [] H hF hE trivial (B.clean d (List.mem_of_find?_eq_some hd))
    · exact hA F ρ G hO cO [] H hF hE trivial (B.clean d (List.mem_of_find?_eq_some hd))
  · rintro w h ⟨ρ', G', v, hR', h1, h2, _, h3⟩
    exact hk w h ⟨ρ', G', v, hR', h1, h2, h3⟩

/-! ## Workers -/

theorem All2.length' {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {k : List β}, All2 R l k → l.length = k.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg Nat.succ (All2.length' h.2)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem all2_take {α β : Type} {R : α → β → Prop} : ∀ (k : Nat) {l : List α} {r : List β}, All2 R l r →
    All2 R (l.take k) (r.take k) ∧ All2 R (l.drop k) (r.drop k)
  | 0, _, _, h => ⟨by simp only [List.take_zero]; trivial, h⟩
  | k + 1, _ :: _, _ :: _, h => ⟨⟨h.1, (all2_take k h.2).1⟩, (all2_take k h.2).2⟩
  | _ + 1, [], [], _ => ⟨trivial, trivial⟩
  | _ + 1, [], _ :: _, h => h.elim
  | _ + 1, _ :: _, [], h => h.elim

theorem reads_length : ∀ {ts : List ScalarTy} {vs : List Val} {scs : List (ScalarTy × BitVec 64)}, Reads ts vs scs →
    ts.length = vs.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, h => congrArg Nat.succ (reads_length h.2)
  | [], _ :: _, _, h => by cases h
  | [], [], _ :: _, h => h.elim
  | _ :: _, [], _, h => by cases h
  | _ :: _, _ :: _, [], h => h.elim

mutual
theorem owns_length {L : Addr → Option HeapObj} : ∀ (p : Pat) {v : Val} {ws : List Val} {as : List Addr} (n : Nat)
    (s : Cells), Owns L p v ws as → (join p n s).2.1.length = ws.length
  | .any _, v, ws, as, n, s, h => by rw [h.1]; rfl
  | .cell tag ps ts, v, ws, as, n, s, h => by
    obtain ⟨a, o, w1, w2, as', _, _, _, _, rfl, _, h1, h2⟩ := h
    have := ownsAll_length ps n s h1
    simp only [join]
    generalize joinAll ps n s = r at this
    obtain ⟨os, a1, n1, s1⟩ := r
    simp only [List.length_append, List.length_mapIdx, reads_length h2] at this ⊢
    rw [this]
theorem ownsAll_length {L : Addr → Option HeapObj} : ∀ (ps : List Pat) {vs ws : List Val} {as : List Addr} (n : Nat)
    (s : Cells), OwnsAll L ps vs ws as → (joinAll ps n s).2.1.length = ws.length
  | [], vs, ws, as, n, s, h => by rw [h.2.1]; rfl
  | p :: ps, vs, ws, as, n, s, h => by
    obtain ⟨v, vr, w1, w2, a1, a2, _, rfl, _, h1, h2⟩ := h
    have e1 := owns_length p n s h1
    simp only [joinAll]
    generalize join p n s = r at e1
    obtain ⟨os, a1, n1, s1⟩ := r
    simp only [List.length_append, ownsAll_length ps n1 s1 h2] at e1 ⊢
    rw [e1]
end

theorem ownsAll_vals {L : Addr → Option HeapObj} : ∀ (ps : List Pat) {vs ws : List Val} {as : List Addr},
    OwnsAll L ps vs ws as → ps.length = vs.length
  | [], _, _, _, h => by rw [h.1]; rfl
  | _ :: ps, _, _, _, ⟨_, _, _, _, _, _, h, _, _, _, h2⟩ => by rw [h]; exact congrArg Nat.succ (ownsAll_vals ps h2)

mutual
theorem owns_live {L : Addr → Option HeapObj} : ∀ (p : Pat) {v : Val} {ws : List Val} {as : List Addr},
    Owns L p v ws as → ∀ a ∈ as, ∃ o, L a = some o
  | .any _, _, _, _, h, a, ha => by rw [h.2] at ha; cases ha
  | .cell _ ps _, _, _, _, h, a, ha => by
    obtain ⟨a', o, w1, w2, as', _, hl, _, _, _, rfl, h1, _⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨o, hl⟩
    · exact ownsAll_live ps h1 a ha
theorem ownsAll_live {L : Addr → Option HeapObj} : ∀ (ps : List Pat) {vs ws : List Val} {as : List Addr},
    OwnsAll L ps vs ws as → ∀ a ∈ as, ∃ o, L a = some o
  | [], _, _, _, h, a, ha => by rw [h.2.2] at ha; cases ha
  | p :: ps, _, _, _, h, a, ha => by
    obtain ⟨v, vr, w1, w2, a1, a2, _, _, rfl, h1, h2⟩ := h
    rcases List.mem_append.mp ha with ha | ha
    · exact owns_live p h1 a ha
    · exact ownsAll_live ps h2 a ha
end

theorem envOK_zip {W : World} {envR : VarEnv} : ∀ {xs : List VarId} {svs : List SV} {vs : List Val},
    xs.mapM envR.lookup? = some vs → SVsRel W svs vs → EnvOK W (xs.zip svs) envR
  | [], _, _, _, _ => envOK_nil _ _
  | x :: xs, sv :: svs, vs, h, hv => by
    obtain ⟨v, vs', h1, h2, rfl⟩ := mapM_cons_some h
    intro y sv' hy
    by_cases hx : x = y
    · subst hx
      simp only [SEnv.get, List.zip_cons_cons, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.some.injEq] at hy
      exact ⟨v, h1, hy ▸ hv.1⟩
    · have e : (x == y) = false := by simp [hx]
      simp only [SEnv.get, List.zip_cons_cons, List.find?_cons, e] at hy
      exact envOK_zip h2 hv.2 y sv' hy
  | _ :: _, [], _, _, _ => envOK_nil _ _

/-- Where the code of a worker returns to. -/
def frames : Option Tail → List SV → List Frame
  | some t, svs => [⟨t.dst, (t.caps.map (·.1)).zip svs, [], t.k⟩]
  | none, _ => []

def tailCaps : Option Tail → List (VarId × Pat)
  | some t => t.caps
  | none => []

theorem enter_ok (hs : SetterOK progO) {decls : List Decl} {F : Frame0} {W : World} {w : Worker} {fn : String}
    {s s' : Cells} {svs svs' : List SV} {K K1 : List Frame} {R : Val → Heap → Prop}
    (h : enter w fn s svs K = some (svs', s', K1)) (hK : KOK P decls progO n₀ F W Q K R) :
    w.fn = fn ∧ ∃ svC vC Qr, splitAll (w.pats ++ (tailCaps w.tail).map (·.2)) s (svs ++ svC) = some (svs', s') ∧
      SVsRel W svC vC ∧ svC.length = (tailCaps w.tail).length ∧ KOK P decls progO n₀ F W Qr K1 R ∧
      ∀ F2 W2 sv2, SVsRel W2 sv2 vC →
        KOK P decls progO n₀ F2 W2 Q (frames w.tail sv2) (Post n₀ F2 W2.ρ Qr) := by
  unfold enter at h
  split at h
  · cases h
  rename_i hfn
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hfn
  refine ⟨hfn, ?_⟩
  split at h
  · rename_i ht
    simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨a, b, h1, rfl, rfl, rfl⟩ := h
    refine ⟨[], [], Q, by simpa [ht, tailCaps] using h1, trivial, by simp [ht, tailCaps], hK, fun F2 W2 sv2 _ => ?_⟩
    rw [ht]; exact kok_nil hs _ _
  · rename_i t fr K' ht
    split at h
    · cases h
    rename_i hc
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hc1, hc2⟩ := hc
    have hc2 := Code.exactEq_sound _ _ hc2
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨svC, h1, a, b, h2, rfl, rfl, rfl⟩ := h
    obtain ⟨_, envR, Qf, k1, k2, k3⟩ := hK
    obtain ⟨vC, e1, e2⟩ := envOK_mapM k1 h1
    refine ⟨svC, vC, Qf, by rw [ht]; exact h2, e2, ?_, k3, fun F2 W2 sv2 hv2 => ?_⟩
    · have := All2.length' (mapM_all2 h1)
      rw [ht]; simpa [tailCaps] using this.symm
    · rw [ht]
      have key : T1 P decls progO n₀ envR t.dst t.k Q Qf := by rw [← hc1, ← hc2]; exact k2
      have he : EnvOK W2 ((t.caps.map (·.1)).zip sv2) envR := envOK_zip e1 hv2
      refine ⟨?_, envR, Qf, he, key, kok_nil hs _ _⟩
      intro W3 le G s hR hO v sv f c' n' H hq hw hv hb
      cases f with
      | zero => simp [back] at hb
      | succ f =>
        simp only [back] at hb
        exact OmniEval.mono (key v hR hq F2 W3 G s hO _ f c' n' H (envOK_set (envOK_mono le he) _ hv) hb)
          fun _ _ => post_mono le.rho
  · cases h
where
  mapM_all2 {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
      All2 (fun a b => f a = some b) l r
    | [], r, h => by simp at h; subst h; trivial
    | a :: l, r, h => by
      obtain ⟨b, bs, h1, h2, rfl⟩ := mapM_cons_some h
      exact ⟨h1, mapM_all2 h2⟩

theorem workerDecl_ok {w : Worker} {d' : Decl} (h : workerDecl P m w = .ok d') :
    ∃ d e nb, m.decls.find? (·.name == w.fn) = some d ∧
      let r := joinAll (w.pats ++ (tailCaps w.tail).map (·.2)) 0 []
      d'.params = r.2.1 ∧ bindAll d.params (r.1.take w.pats.length) [] = some e ∧
      emit P m.decls fuel r.2.2.1 r.2.2.2 e [] (frames w.tail (r.1.drop w.pats.length)) d.body = .ok (d'.body, nb) := by
  unfold workerDecl at h
  obtain ⟨d, h1, h⟩ := bind_ok h
  have h1 := lift_ok h1
  cases ht : w.tail with
  | none =>
    simp only [ht] at h
    obtain ⟨e, h2, h⟩ := bind_ok h
    obtain ⟨⟨b, nb⟩, h3, h⟩ := bind_ok h
    cases h
    exact ⟨d, e, nb, h1, rfl, lift_ok h2, h3⟩
  | some t =>
    simp only [ht] at h
    obtain ⟨e, h2, h⟩ := bind_ok h
    obtain ⟨⟨b, nb⟩, h3, h⟩ := bind_ok h
    cases h
    exact ⟨d, e, nb, h1, rfl, lift_ok h2, h3⟩

theorem worker_ok (B : Built P m m') (hs : SetterOK progO) (hp : progO.decls = m'.decls) {w : Worker}
    (hw : w ∈ P.workers) {fn : String} {d : Decl} {vs : List Val} {cEnv : VarEnv} {F : Frame0} {W : World}
    {G : Addr → Bool} {s s' s1 : Cells} {hO : Heap} {svs svs' : List SV} {K K1 : List Frame} {R : Val → Heap → Prop}
    {ys : List VarId} {a : List Step} {n1 n2 f : Nat} {k' : Code} {ty : LNIRType}
    (hd : m.decls.find? (·.name == fn) = some d) (hb : bindParamList d.params vs [] = some cEnv)
    (hB : BOf P m.decls progO n₀ cEnv [] hR d.body Q) (h : enter w fn s svs K = some (svs', s', K1))
    (H : St n₀ F W G s hR hO) (hvs : SVsRel W svs vs) (hK : KOK P m.decls progO n₀ F W Q K R)
    (hh : holdAll 100 W.n s' svs' = some (ys, a, n1, s1))
    (hk : back P m.decls f (n1 + 1) s1 (.var n1) K1 = .ok (k', n2)) :
    OmniEval progO W.env W.jo hO (wrap a (.call n1 ty w.name ys k')) R := by
  obtain ⟨rfl, svC, vC, Qr, hsp, hvC, hlen, hK1, hfr⟩ := enter_ok hs h hK
  obtain ⟨ws, as, own, hws, L⟩ := splitAll_ok _ H hsp (hvs.append hvC)
  have hFn : ∀ x ∈ as, F x = none := fun x hx => by
    obtain ⟨c, _, _, _, _, h1, _, rfl⟩ := L.own x hx; exact H.apart _ _ _ _ _ h1
  obtain ⟨W1, G1, hO1, X, hys⟩ := holdAll_ok hs _ _ _ hh (St.also H L) hws
  obtain ⟨H1, hG, aw⟩ := St.unalso X.st hFn (ownsAll_live _ own)
  obtain rfl := X.n
  obtain ⟨wsO, hm, hvw, _⟩ := varsRel_vals hys
  refine X.goes _ _ ?_
  obtain ⟨d', hw1, hw2⟩ := B.worker w hw
  obtain ⟨d0, e, nb, q1, q2, q3, q4⟩ := workerDecl_ok hw1
  rw [hd] at q1; cases q1
  have hln := ownsAll_length _ 0 [] own
  have hnd := (joinAll_fresh (w.pats ++ (tailCaps w.tail).map (·.2)) 0 []).2.1
  generalize hj : joinAll (w.pats ++ (tailCaps w.tail).map (·.2)) 0 [] = r at q2 q3 q4 hln hnd
  obtain ⟨svP, ps, nP, sP⟩ := r
  dsimp only at q2 q3 q4 hln hnd
  subst q2
  have hl2 : ws.length = wsO.length := by
    have : ∀ {l r : List Val}, ValsRel W1.ρ l r → l.length = r.length := by
      intro l
      induction l with
      | nil => intro r h; cases r with | nil => rfl | cons _ _ => exact h.elim
      | cons _ _ ih => intro r h; cases r with | nil => exact h.elim | cons _ _ => exact congrArg Nat.succ (ih h.2)
    exact this hvw
  obtain ⟨envW, hbW⟩ := bindParams_exists (env := []) (hln.trans hl2)
  have St0 : St n₀ (Keep F W1 s1 hR) ⟨W1.ρ, envW, [], fun _ => 0, 0⟩ G1 [] hR hO1 :=
    ⟨H1.rel, fun _ _ h => by simp [Cells.get] at h, fun _ _ _ _ _ h => by simp [Cells.get] at h,
      fun _ _ h => by simp [Cells.get] at h, fun _ _ _ _ _ _ _ _ _ _ h => by simp [Cells.get] at h, St.keep H1,
      fun _ _ _ _ _ h => by simp [Cells.get] at h⟩
  obtain ⟨Ww, J, hsv, _⟩ := joinAll_ok (pr := []) (wr := []) _ St0 hj own L.nodup
    (fun x hx => ⟨hG x hx, by
      rw [keep_other fun c _ _ _ _ h1 h2 => aw c _ _ _ _ h1 (h2 ▸ hx)]; exact hFn x hx⟩)
    (fun _ _ _ _ _ h => by simp [Cells.get] at h)
    (by simp only [List.append_nil]; exact bound_of (bindParams_lookup hbW hnd).2 hvw)
  have hlp : w.pats.length = vs.length := by
    have h1 := ownsAll_vals _ own
    have h2 := All2.length' hvC
    simp only [List.length_append, List.length_map] at h1
    omega
  obtain ⟨t1, t2⟩ := all2_take w.pats.length hsv
  rw [hlp, List.take_left' rfl] at t1
  rw [hlp, List.drop_left' rfl] at t2
  rw [hlp] at q3 q4
  obtain rfl := J.n
  have body := hB (Keep F W1 s1 hR) Ww G1 sP hO1 e [] _ _ _ _ _ J.st (bindAll_ok q3 t1 (envOK_nil _ _) hb) jsr_nil
    (hfr _ Ww _ t2) q4
  rw [J.env, J.jo, J.rho] at body
  rw [← X.jo]
  refine .callInternal hm (by rw [hp]; exact hw2) hbW body ?_
  rintro w' h' ⟨ρ', G', v, hR', e1, e2, e3, e4, e5, e6⟩
  have le2 : W1.Le ⟨ρ', W1.env.bind W1.n w', W1.jo, W1.α, W1.n + 1⟩ :=
    ⟨e1, Nat.le_succ _, fun y hy => lookup_bind_lt _ _ hy, fun _ _ => rfl, fun _ _ => rfl⟩
  exact kok_ret hK1 _ (X.le.trans le2) G' s1 hR' h' v (.var W1.n) f k' n2 (St.resume H1 le2 e5 e6) e2 e3
    ⟨Nat.lt_succ_self _, w', lookup_bind_self _ _ _, e4⟩ hk

/-! ## Joins that stay -/

theorem svRel_move {W0 W1 Wx : World} (l1 : W0.Le W1) (l2 : W0.Le Wx) (hρ : Wx.ρ = W1.ρ) (hα : Wx.α = W1.α) {sv : SV}
    {v : Val} (hb : (∀ y, sv = .var y → y < W0.n) ∧ ∀ c, sv = .cell c → c < W0.n) (h : SVRel W1 sv v) :
    SVRel Wx sv v := by
  cases sv with
  | var y =>
    obtain ⟨_, w, h1, h2⟩ := h
    have hy := hb.1 y rfl
    exact ⟨Nat.lt_of_lt_of_le hy l2.n, w, by rw [l2.env y hy, ← l1.env y hy]; exact h1, by rw [hρ]; exact h2⟩
  | lit l => exact h
  | cell c => exact ⟨Nat.lt_of_lt_of_le (hb.2 c rfl) l2.n, by rw [hα]; exact h.2⟩

theorem all2_imp {α β : Type} {R S : α → β → Prop} : ∀ {l : List α} {r : List β}, (∀ a ∈ l, ∀ b, R a b → S a b) →
    All2 R l r → All2 S l r
  | [], [], _, _ => trivial
  | a :: l, _ :: _, h, h' => ⟨h a List.mem_cons_self _ h'.1, all2_imp (fun a ha => h a (List.mem_cons_of_mem _ ha)) h'.2⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem St.move {F : Frame0} {W0 W1 Wx : World} {G : Addr → Bool} {s : Cells} {hO : Heap}
    (H : St n₀ F W1 G s hR hO) (hb : Bnd W0.n s) (l1 : W0.Le W1) (l2 : W0.Le Wx) (hρ : Wx.ρ = W1.ρ)
    (hα : Wx.α = W1.α) : St n₀ F Wx G s hR hO where
  rel := by rw [hρ]; exact H.rel
  lt c o h := Nat.lt_of_lt_of_le (hb.1 c o h) l2.n
  virt c rc tag os ss h := by
    obtain ⟨g, o, h1, h2, h3, h4, h5⟩ := H.virt c rc tag os ss h
    obtain ⟨b1, b2, b3, b4⟩ := hb.2.1 c rc tag os ss h
    rw [hα]
    refine ⟨g, o, h1, h2, h3, all2_imp (fun sv hm v hv => svRel_move l1 l2 hρ hα
      ⟨fun y e => b1 y (e ▸ hm), fun y e => b2 y (e ▸ hm)⟩ hv) h4, all2_imp (fun p hm q hq => ?_) h5⟩
    obtain ⟨v, hv, hq⟩ := hq
    exact ⟨v, svRel_move l1 l2 hρ hα ⟨fun y e => b3 p.1 y (by rw [← e]; exact hm),
      fun y e => b4 p.1 y (by rw [← e]; exact hm)⟩ hv, hq⟩
  real c y h := by
    rw [hα]
    exact svRel_move l1 l2 hρ hα ⟨fun z e => by cases e; exact hb.2.2 c y h, fun _ e => by cases e⟩ (H.real c y h)
  inj c c' _ _ _ _ _ _ _ _ h h' e := by rw [hα] at e; exact H.inj c c' _ _ _ _ _ _ _ _ h h' e
  frozen := H.frozen
  apart c _ _ _ _ h := by rw [hα]; exact H.apart _ _ _ _ _ h

theorem varParams {W : World} : ∀ (ps : List Param) (n i : Nat) {vs : List Val},
    Bound W (ps.mapIdx fun k p => { id := n + (i + k), ty := p.ty }) vs → n + (i + ps.length) ≤ W.n →
    SVsRel W (ps.mapIdx fun k _ => SV.var (n + (i + k))) vs
  | [], _, _, [], _, _ => trivial
  | p :: ps, n, i, v :: vs, h, hn => by
    simp only [List.mapIdx_cons, List.length_cons] at h hn ⊢
    obtain ⟨⟨w, h1, h2⟩, h⟩ := h
    refine ⟨⟨Nat.lt_of_lt_of_le (by omega) hn, w, h1, h2⟩, ?_⟩
    have e : (fun (k : Nat) (p : Param) => ({ id := n + (i + (k + 1)), ty := p.ty } : Param)) =
        fun k p => { id := n + ((i + 1) + k), ty := p.ty } := by funext k p; congr 2; omega
    have e' : (fun (k : Nat) (_ : Param) => SV.var (n + (i + (k + 1)))) = fun k _ => .var (n + ((i + 1) + k)) := by
      funext k p; congr 2; omega
    rw [e] at h
    rw [e']
    exact varParams ps n (i + 1) h (by omega)
  | [], _, _, _ :: _, h, _ => h.elim
  | _ :: _, _, _, [], h, _ => by simp only [List.mapIdx_cons] at h; exact h.elim

theorem jump_ok {decls : List Decl} {F : Frame0} {W0 W1 : World} {G : Addr → Bool} {s0 : Cells} {hO : Heap}
    {K : List Frame} {R : Val → Heap → Prop} {ps : List Param} {env : SEnv} {js : List SJP} {id j : JoinPointId}
    {body body' : Code} {capR envR' : VarEnv} {cjR : List JPEntry} {ys : List VarId} {vs : List Val}
    (hk : Kept P decls progO n₀ F Q K R W0 W1 ps env js id body j s0 body') (le : W0.Le W1)
    (H : St n₀ F W1 G s0 hR hO) (hys : VarsRel W1 ys vs) (hl : ys.length = ps.length) (he : EnvOK W0 env capR)
    (hj : JSR P decls progO n₀ F Q K R W0 js cjR) (hb : bindParamList ps vs capR = some envR')
    (hB : BOf P decls progO n₀ envR' (.mk id ps capR cjR body :: cjR.filter (fun e => e.id != id)) hR body Q) :
    OmniEval progO W1.env W1.jo hO (.jmp j ys) R := by
  obtain ⟨rfl, hlt, entry, kok, bnd, e, f, n1, hbe, hemit⟩ := hk
  obtain ⟨ws, hm, hv, hy⟩ := varsRel_vals hys
  have hfresh := Fresh.mapIdx (fun i (p : Param) => ({ id := W0.n + 1 + i, ty := p.ty } : Param)) (W0.n + 1) ps
    fun _ _ => rfl
  have hlen : (ps.mapIdx fun i (p : Param) => ({ id := W0.n + 1 + i, ty := p.ty } : Param)).length = ws.length := by
    rw [List.length_mapIdx, ← hl]; exact All2.length' hy
  obtain ⟨envN, hbN⟩ := bindParams_exists (env := W0.env) hlen
  obtain ⟨n1', n2'⟩ := bindParams_lookup hbN hfresh.2.1
  refine .jmp hm entry hbN ?_
  let Wx : World := ⟨W1.ρ, envN, .mk W0.n (ps.mapIdx fun i p => { id := W0.n + 1 + i, ty := p.ty }) W0.env W0.jo body' ::
    W0.jo.filter (fun e => e.id != W0.n), W1.α, W0.n + 1 + ps.length⟩
  have lx : W0.Le Wx := by
    refine ⟨le.rho, by show W0.n ≤ W0.n + 1 + ps.length; omega, fun y hy => ?_, fun i hi => ?_, le.al⟩
    · refine n1' y fun hm => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact absurd (hfresh.2.2 p hp).1 (by omega)
    · have e1 : (W0.n == i) = false := by simp; omega
      show List.find? _ (_ :: _) = _
      rw [List.find?_cons]
      simp only [JPEntry.id, e1]
      have key : ∀ l : List JPEntry, (l.filter fun x => x.id != W0.n).find? (fun x => x.id == i) =
          l.find? fun x => x.id == i := by
        intro l
        rw [List.find?_filter]
        congr 1; funext x
        by_cases hx : x.id = i
        · simp [hx]; omega
        · simp [hx]
      exact key W0.jo
  have hbd : Bound Wx (ps.mapIdx fun k p => { id := W0.n + 1 + (0 + k), ty := p.ty }) vs := by
    simp only [Nat.zero_add]; exact bound_of n2' hv
  have hvars := varParams ps (W0.n + 1) 0 hbd (by show W0.n + 1 + (0 + ps.length) ≤ W0.n + 1 + ps.length; omega)
  simp only [Nat.zero_add] at hvars
  exact hB F Wx G s0 hO e _ K R f body' n1 (St.move H bnd le lx rfl rfl) (bindAll_ok hbe hvars (envOK_mono lx he) hb)
    (jsr_cons rfl (jrel_new lx he hj fun _ _ h => by cases h) (jsr_mono lx hj)) (kok_mono lx kok) hemit

/-! ## `cases` that stay -/

theorem alt_empty {os : List VarId} {ss : List (VarId × ScalarTy)} (h : (os.isEmpty && ss.isEmpty) = true) :
    os = [] ∧ ss = [] := by
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h; exact h

/-- Whether a constructor alternative without binders is taken. -/
def hit (v : Val) (h : Heap) (t : Nat) : Option Bool :=
  match v with
  | .imm k => some (k == t)
  | .ptr a => (h.lookup? a).map (·.tag == t)
  | _ => none

theorem matchCases_ctor {v : Val} {h : Heap} {env : VarEnv} {t : Nat} {b : Code} {r : List (Alt Code)}
    {d : Option Code} : matchCases v h env (.ctorAlt t [] [] b :: r) d =
      (hit v h t).bind fun c => if c then some (env, b) else matchCases v h env r d := by
  cases v with
  | imm k => simp [matchCases, hit]
  | ptr a => simp only [matchCases, hit]; cases h.lookup? a <;> simp
  | word _ _ => rfl
  | unit => rfl

theorem hit_rel {ρ : AMap} {G : Addr → Bool} {hO : Heap} (H : Rel n₀ ρ G hR hO) {v w : Val} (hv : ValRel ρ v w)
    {t : Nat} {c : Bool} (h : hit v hR t = some c) : hit w hO t = some c := by
  rcases valRel_cases hv with ⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, hp⟩
  · simp only [hit, Option.map_eq_some_iff] at h ⊢
    obtain ⟨o, hl, rfl⟩ := h
    obtain ⟨o', hl', _, ht, _⟩ := H.lookup hab hl
    exact ⟨o', hl', by rw [ht]⟩
  · cases w with
    | ptr a => exact absurd rfl (hp a)
    | imm _ => exact h
    | word _ _ => exact h
    | unit => exact h

theorem lit_rel {ρ : AMap} {v w : Val} (hv : ValRel ρ v w) (l : Lit) : (evalLit l == w) = (evalLit l == v) := by
  rcases valRel_cases hv with ⟨a, b, rfl, rfl, hab⟩ | ⟨rfl, _⟩
  · rw [evalLit_beq_ptr, evalLit_beq_ptr]
  · rfl

/-- What `emitAlts` makes of one alternative. -/
def AltOut (P : Plan) (decls : List Decl) (f n : Nat) (s : Cells) (env : SEnv) (jps : List SJP) (K : List Frame) :
    Alt Code → Alt Code → Nat → Prop
  | .litAlt l b, a', n1 => ∃ b', a' = .litAlt l b' ∧ emit P decls f n s env jps K b = .ok (b', n1)
  | .ctorAlt t os ss b, a', n1 => os = [] ∧ ss = [] ∧ ∃ b', a' = .ctorAlt t [] [] b' ∧
      emit P decls f n s env jps K b = .ok (b', n1)

theorem emitAlts_ok {decls : List Decl} {ρ : AMap} {G : Addr → Bool} {hO : Heap} (H : Rel n₀ ρ G hR hO) {v w : Val}
    (hv : ValRel ρ v w) {s : Cells} {env : SEnv} {jps : List SJP} {K : List Frame} {envR envO : VarEnv}
    {dR dO : Option Code} : ∀ (f n : Nat) {alts alts' : List (Alt Code)} {n' : Nat},
      emitAlts P decls f n s env jps K alts = .ok (alts', n') → n ≤ n' ∧
      ∀ e b, matchCases v hR envR alts dR = some (e, b) → e = envR ∧
        ((∃ f1 n1 b' n2, n ≤ n1 ∧ emit P decls f1 n1 s env jps K b = .ok (b', n2) ∧
            matchCases w hO envO alts' dO = some (envO, b')) ∨
          (dR = some b ∧ matchCases w hO envO alts' dO = dO.map (envO, ·)))
  | 0, _, _, _, _, h => by simp [emitAlts] at h
  | f + 1, n, [], _, _, h => by
    simp only [emitAlts, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Nat.le_refl _, fun e b hm => ?_⟩
    cases dR with
    | none => cases hm
    | some d => cases hm; exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | f + 1, n, a :: r, altsN, nN, h => by
    have key : ∃ a' n1 r', altsN = a' :: r' ∧ AltOut P decls f n s env jps K a a' n1 ∧ n ≤ n1 ∧
        emitAlts P decls f n1 s env jps K r = .ok (r', nN) := by
      simp only [emitAlts] at h
      cases a with
      | litAlt l b0 =>
        obtain ⟨⟨b1, n1⟩, h3, h⟩ := bind_ok h
        simp only [pure, Except.pure, bind, Except.bind] at h
        split at h
        case isFalse => cases h
        rename_i hn
        obtain ⟨⟨r', n2⟩, h2, h⟩ := bind_ok h
        cases h
        exact ⟨_, n1, r', rfl, ⟨b1, rfl, h3⟩, hn, h2⟩
      | ctorAlt t os ss b0 =>
        dsimp only at h
        split at h
        case isFalse => cases h
        rename_i he
        obtain ⟨rfl, rfl⟩ := alt_empty he
        obtain ⟨⟨b1, n1⟩, h3, h⟩ := bind_ok h
        simp only [pure, Except.pure, bind, Except.bind] at h
        split at h
        case isFalse => cases h
        rename_i hn
        obtain ⟨⟨r', n2⟩, h2, h⟩ := bind_ok h
        cases h
        exact ⟨_, n1, r', rfl, ⟨rfl, rfl, b1, rfl, h3⟩, hn, h2⟩
    clear h
    obtain ⟨a', n1, r', rfl, h1, hn, h2⟩ := key
    obtain ⟨hn2, ih⟩ := emitAlts_ok H hv (envR := envR) (envO := envO) (dR := dR) (dO := dO) f n1 h2
    refine ⟨Nat.le_trans hn hn2, fun e b hm => ?_⟩
    have rest : matchCases v hR envR r dR = some (e, b) →
        matchCases w hO envO (a' :: r') dO = matchCases w hO envO r' dO → e = envR ∧
        ((∃ f1 n3 b' n4, n ≤ n3 ∧ emit P decls f1 n3 s env jps K b = .ok (b', n4) ∧
            matchCases w hO envO (a' :: r') dO = some (envO, b')) ∨
          (dR = some b ∧ matchCases w hO envO (a' :: r') dO = dO.map (envO, ·))) := fun h3 h4 => by
      obtain ⟨q1, q2⟩ := ih e b h3
      refine ⟨q1, ?_⟩
      rcases q2 with ⟨f1, n3, b', n4, p1, p2, p3⟩ | ⟨p1, p2⟩
      · exact .inl ⟨f1, n3, b', n4, Nat.le_trans hn p1, p2, h4.trans p3⟩
      · exact .inr ⟨p1, h4.trans p2⟩
    cases a with
    | litAlt l b0 =>
      obtain ⟨b1, rfl, h3⟩ := h1
      simp only [matchCases] at hm
      split at hm
      · rename_i hc
        cases hm
        refine ⟨rfl, .inl ⟨f, n, b1, n1, Nat.le_refl _, h3, ?_⟩⟩
        simp only [matchCases, lit_rel hv, hc, ↓reduceIte]
      · rename_i hc
        exact rest hm (by simp only [matchCases, lit_rel hv, hc]; rfl)
    | ctorAlt t os ss b0 =>
      obtain ⟨rfl, rfl, b1, rfl, h3⟩ := h1
      rw [matchCases_ctor, Option.bind_eq_some_iff] at hm
      obtain ⟨c, hc, hm⟩ := hm
      have hc' := hit_rel H hv hc
      cases c with
      | true =>
        cases hm
        exact ⟨rfl, .inl ⟨f, n, b1, n1, Nat.le_refl _, h3, by rw [matchCases_ctor, hc']; rfl⟩⟩
      | false => exact rest hm (by rw [matchCases_ctor, hc']; rfl)
end

end LeanNative.Proofs.Passes.UnpackWorker
