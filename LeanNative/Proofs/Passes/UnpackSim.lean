import LeanNative.Proofs.Passes.UnpackGuard

/-!
# The simulation of `UnpackLoops` (`LeanNative.Proofs.Passes.UnpackSim`)

`sim`: every run of old code is matched by the old code in the new module (`AOf`) and by the code that `emit` makes
of it (`BOf`). One induction over the reference run proves both.
-/

namespace LeanNative.Proofs.Passes.UnpackSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.HiddenCells
open LeanNative.Proofs.Passes.UnpackState LeanNative.Proofs.Passes.UnpackShapes
open LeanNative.Proofs.Passes.UnpackCalls LeanNative.Proofs.Passes.UnpackWorker LeanNative.Proofs.Passes.UnpackGuard
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)
open LeanNative.Transform.UnpackLoops hiding small

/-! ## Guards -/

theorem evalGuard_hide {G : Addr → Bool} {env : VarEnv} {h : Heap}
    (hv : ∀ x a, env.lookup? x = some (.ptr a) → G a = false) :
    ∀ g : GuardCond, evalGuard g env (hide G h) = evalGuard g env h
  | .constBool _ => rfl
  | .varTrue _ => rfl
  | .wordEq .. => rfl
  | .wordUlt .. => rfl
  | .nonZero .. => rfl
  | .hasTag v _ => by
    simp only [evalGuard]
    cases hl : env.lookup? v with
    | none => rfl
    | some w => cases w with
      | ptr a => simp only [Option.bind_eq_bind, Option.bind_some, lookup_hide, hv v a hl]; rfl
      | _ => rfl
  | .isUniqueObj v => by
    simp only [evalGuard]
    cases hl : env.lookup? v with
    | none => rfl
    | some w => cases w with
      | ptr a => simp only [Option.bind_eq_bind, Option.bind_some, lookup_hide, hv v a hl]; rfl
      | _ => rfl
  | .ptrDisjoint a b => by
    simp only [evalGuard]
    cases hl : env.lookup? a with
    | none => rfl
    | some w =>
      cases hl' : env.lookup? b with
      | none => rfl
      | some w' =>
        cases w with
        | ptr p =>
          cases w' with
          | ptr q =>
            simp only [Option.bind_eq_bind, Option.bind_some, Heap.isLive, lookup_hide, hv a p hl, hv b q hl']; rfl
          | _ => rfl
        | _ => rfl
  | .conj a b => by simp only [evalGuard, evalGuard_hide hv a, evalGuard_hide hv b]

theorem envRel_vis {n₀ : Nat} {ρ : AMap} {G : Addr → Bool} {hR hO : Heap} (H : Rel n₀ ρ G hR hO) {envR envO : VarEnv}
    (hE : EnvRel ρ [] envR envO) : ∀ x a, envR.lookup? x = some (.ptr a) → G a = false := fun x a h => by
  obtain ⟨w, _, hw⟩ := envRel_lookup hE (by simp) h
  rcases valRel_cases hw with ⟨_, b, e, _, hab⟩ | ⟨_, hp⟩
  · cases e; exact H.vis _ b hab
  · exact absurd rfl (hp a)

theorem scs_env {W : World} {env : SEnv} {envR : VarEnv} (he : EnvOK W env envR) :
    ∀ {ss : List (VarId × ScalarTy)} {svs : List SV} {scs : List (ScalarTy × BitVec 64)},
      (ss.map (·.1)).mapM env.get = some svs → ss.mapM (scRead envR) = some scs →
      ∃ vs, SVsRel W svs vs ∧ Reads (ss.map (·.2)) vs scs
  | [], _, _, h, h' => by simp at h h'; subst h h'; exact ⟨[], trivial, trivial⟩
  | (x, t) :: ss, _, _, h, h' => by
    obtain ⟨sv, svs, h1, h2, rfl⟩ := mapM_cons_some h
    obtain ⟨q, qs, h3, h4, rfl⟩ := mapM_cons_some h'
    obtain ⟨vs, h5, h6⟩ := scs_env he h2 h4
    obtain ⟨v, h7, h8⟩ := he _ _ h1
    rw [scRead_eq, h7] at h3
    exact ⟨v :: vs, ⟨h8, h5⟩, h3, h6⟩

section
variable {P : Plan} {m m' : Module} {progR progO : ProgEnv} {n₀ : Nat}

theorem push_ok (hs : SetterOK progO) {W : World} {envR : VarEnv} {jpsR : JPEnv} {x : VarId} {ty : LNIRType}
    {k : Code} {Qm Q R : Val → Heap → Prop} {env : SEnv} {jps : List SJP} {K : List Frame}
    (hk : ∀ v h, Qm v h → OmniEval progR (envR.bind x v) jpsR h k Q)
    (hB : ∀ v h, Qm v h → BOf P m.decls progO n₀ (envR.bind x v) jpsR h k Q) (he : EnvOK W env envR)
    (hj : JSR P m.decls progO n₀ Q R W jps jpsR) (hK : KOK P m.decls progO n₀ W Q K R) :
    KOK P m.decls progO n₀ W Qm (push x ty env jps k K) R := by
  have full : KOK P m.decls progO n₀ W Qm ({ dst := x, ty, env, jps, k } :: K) R := by
    refine ⟨Q, ⟨⟨envR, he, fun v h hq W' G s hO e f g c' n' H he' h' =>
      hB v h hq W' G s hO e [] [] _ f g c' n' H he' jsr_nil (kok_nil hs _ _) h'⟩, ?_, fun _ _ h => by cases h⟩, hK⟩
    intro W' le K' hK' G s hR hO v sv f g c' n' H hq hv h
    exact hB v hR hq W' G s hO _ jps K' R f g c' n' H (envOK_set (envOK_mono le he) _ hv) (jsr_mono le hj)
      (kokn_kok hK') h
  unfold push
  split
  · rename_i y
    split
    · rename_i hy
      have hy : x = y := by simpa using hy
      subst hy
      refine kok_anti (fun v h hq => ?_) hK
      cases hk v h hq with
      | ret hl _ hq' =>
        rw [lookup_bind, ite_eq_left rfl] at hl; cases hl; exact hq'
    · exact full
  · exact full

/-- Before a count goes down: every object is built, or nothing happens. -/
theorem early_ok (hs : SetterOK progO) {E : List Addr} {c : Bool} {s s' : Cells} {W : World} {G : Addr → Bool}
    {hR hO : Heap} {a : List Step} {n' : Nat}
    (h : (if c then flush W.n s else some ([], W.n, s)) = some (a, n', s')) (H : St n₀ E W G s hR hO) :
    ∃ W' G' hO', Held progO n₀ E W hR hO a n' s' W' G' hO' := by
  split at h
  · obtain ⟨W', G', hO', X, _⟩ := flush_ok hs h H
    exact ⟨W', G', hO', X⟩
  · cases h
    exact ⟨W, G, hO, .refl W, rfl, rfl, H, Goes.nil⟩

theorem ite_error {α : Type} {c : Prop} [Decidable c] {e : Miss} {x : Out α} {r : α}
    (h : (if c then .error e else x) = .ok r) : x = .ok r := by
  split at h
  · cases h
  · exact h

/-- A call that stays. -/
theorem plain_ok (hs : SetterOK progO) {W : World} {G : Addr → Bool} {s s1 : Cells} {hR hO : Heap}
    {envR : VarEnv} {jpsR : JPEnv} {x : VarId} {ty : LNIRType} {fn : String} {k k' : Code}
    {Qm Q R : Val → Heap → Prop} {env : SEnv} {jps : List SJP} {K : List Frame} {svs : List SV} {vs : List Val}
    {ys : List VarId} {a b : List Step} {s2 : Cells} {n1 n2 n3 f g : Nat} (C : CallOK progO n₀ fn vs hR Qm)
    (hB : ∀ v h, Qm v h → BOf P m.decls progO n₀ (envR.bind x v) jpsR h k Q) (H : St n₀ [] W G s hR hO)
    (he : EnvOK W env envR) (hj : JSR P m.decls progO n₀ Q R W jps jpsR) (hK : KOK P m.decls progO n₀ W Q K R)
    (hvs : SVsRel W svs vs) (hh : holdAll 100 W.n s svs = some (ys, a, n1, s1))
    (hh' : flush n1 s1 = some (b, n2, s2))
    (h : emit P m.decls f g (n2 + 1) s2 (env.set x (.var n2)) jps K k = .ok (k', n3)) :
    OmniEval progO W.env W.jo hO (wrap (a ++ b) (.call n2 ty fn ys k')) R := by
  obtain ⟨W1, G1, hO1, X, hys⟩ := holdAll_ok hs _ _ _ hh H hvs
  obtain rfl := X.n
  obtain ⟨W2, G2, hO2, Y, hn⟩ := flush_ok hs hh' X.st
  obtain rfl := Y.n
  have Z := X.trans Y
  obtain ⟨ws, hm, hv, _⟩ := varsRel_vals (varsRel_mono Y.le hys)
  refine Z.goes _ _ (C W2.ρ hO2 ws (Y.st.clear hn) hv _ _ _ _ _ _ _ hm ?_)
  rintro w h' ⟨ρ', v, hR', e1, e2, e3, e4⟩
  have le2 : W2.Le ⟨ρ', W2.env.bind W2.n w, W2.jo, W2.α, W2.n + 1⟩ :=
    ⟨e1, Nat.le_succ _, fun y hy => lookup_bind_lt _ _ hy, fun _ _ => rfl, fun _ _ => rfl⟩
  have le := Z.le.trans le2
  rw [← Z.jo]
  exact hB v hR' e2 _ _ s2 h' _ jps K R f g k' n3 (Y.st.after hn le2 e4)
    (envOK_set (sv := .var _) (envOK_mono le he) _ ⟨Nat.lt_succ_self _, w, lookup_bind_self _ _ _, e3⟩) (jsr_mono le hj)
    (kok_mono le hK) h

theorem sim (B : Built P m m') (hs : SetterOK progO) (hloc : ExtLocal n₀ progO.extCall)
    (hR : progR.decls = m.decls) (hO : progO.decls = m'.decls) (hX : progR.extCall = progO.extCall) {envR : VarEnv}
    {jpsR : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop} (hEv : OmniEval progR envR jpsR h c Q) :
    AOf (P.workers.map (·.name)) progO n₀ envR jpsR h c Q ∧ BOf P m.decls progO n₀ envR jpsR h c Q := by
  induction hEv with
  | @ret env jps h x v Q hl hw hq =>
    constructor
    · intro ρ hO envO jpsO H hE hJ hC
      obtain ⟨w, h1, h2⟩ := envRel_lookup hE (by simp) hl
      exact .ret h1 ((H.wf h2).trans hw) ⟨ρ, v, h, aext_refl _, hq, hw, h2, H⟩
    · intro W G s hO env' jps' K R f g c' n' H he hj hK h
      cases f with
      | zero => simp [emit] at h
      | succ f =>
      simp only [emit] at h
      split at h
      · cases h
      obtain ⟨sv, h1, h⟩ := bind_ok h
      obtain ⟨v', h2, h3⟩ := he _ _ (lift_ok h1)
      rw [hl] at h2; cases h2
      exact kok_ret hs hK W (.refl _) G s _ hO v sv f g c' n' H hq hw h3 h
  | @letLit env jps h dst ty lit k Q _ ih =>
    constructor
    · intro ρ hO envO jpsO H hE hJ hC
      exact .letLit (ih.1 ρ hO _ _ H (envRel_bind' dst (valRel_refl_nonptr (evalLit_ne_ptr lit)) hE) hJ hC)
    · intro W G s hO env' jps' K R f g c' n' H he hj hK h
      cases f with
      | zero => simp [emit] at h
      | succ f =>
      simp only [emit] at h
      split at h
      · cases h
      have le := W.le_skip (Nat.le_succ W.n)
      exact ih.2 (W.skip (W.n + 1)) G s hO _ jps' K R f g c' n' (H.skip (Nat.le_succ _))
        (envOK_set (sv := .lit _) (envOK_mono le he) _ rfl) (jsr_mono le hj) (kok_mono le hK) h
  | @letOp env jps h dst ty op args argVals v k Q hm he _ ih =>
    constructor
    · intro ρ hO envO jpsO H hE hJ hC
      obtain ⟨ws, h1, h2⟩ := mapM_rel hE (by simp) hm
      obtain ⟨w, h3, h4⟩ := H.primOp h2 he
      exact .letOp h1 h3 (ih.1 ρ hO _ _ H (envRel_bind' dst h4 hE) hJ hC)
    · intro W G s hO env' jps' K R f g c' n' H hE hj hK h
      cases f with
      | zero => simp [emit] at h
      | succ f =>
      simp only [emit] at h
      split at h
      · cases h
      obtain ⟨svs, h1, h⟩ := bind_ok h
      obtain ⟨vs, h2, hvs⟩ := envOK_mapM hE (lift_ok h1)
      rw [hm] at h2; cases h2
      split at h
      · rename_i sv hf
        have le := W.le_skip (Nat.le_succ W.n)
        exact ih.2 (W.skip (W.n + 1)) G s hO _ jps' K R f g c' n' (H.skip (Nat.le_succ _))
          (envOK_set (envOK_mono le hE) _ (svRel_mono le (fold_ok hf H (norms_ok H hvs) he))) (jsr_mono le hj)
          (kok_mono le hK) h
      · obtain ⟨⟨ys, a, n1, s1⟩, h3, h⟩ := bind_ok h
        obtain ⟨⟨k', n2⟩, h4, h⟩ := bind_ok h
        cases h
        obtain ⟨W1, G1, hO1, X, hys⟩ := holdAll_ok hs _ _ _ (lift_ok h3) H hvs
        obtain rfl := X.n
        obtain ⟨ws, e1, e2, _⟩ := varsRel_vals hys
        obtain ⟨w, e3, e4⟩ := X.st.rel.primOp e2 he
        have le := X.le.trans (W1.le_bind w)
        refine X.goes _ _ (.letOp e1 e3 ?_)
        rw [← X.jo]
        exact ih.2 (W1.bind w) G1 s1 hO1 _ jps' K R f g k' _ (X.st.bind w)
          (envOK_set (sv := .var _) (envOK_mono le hE) _ ⟨Nat.lt_succ_self _, w, lookup_bind_self _ _ _, e4⟩) (jsr_mono le hj)
          (kok_mono le hK) h4
  | @alloc env jps h h' dst tag objs scalars objVals scPairs v k Q hm hsc ha _ ih =>
    constructor
    · intro ρ hO envO jpsO H hE hJ hC
      obtain ⟨ws, h1, h2⟩ := mapM_rel hE (by simp) hm
      obtain ⟨ρ', w, hO', h3, h4, h5, h6, h7⟩ := H.alloc h2 ha
      exact .alloc h1 (scalars_rel hE (by simp) hsc) h3 (OmniEval.mono (ih.1 ρ' hO' _ _ h6
        (envRel_bind' dst h5 (envRel_mono h4 (fun _ h => h) hE)) (ujps_mono h4 hJ) hC) fun _ _ => post_mono h4)
    · intro W G s hO env' jps' K R f g c' n' H hE hj hK h
      cases f with
      | zero => simp [emit] at h
      | succ f =>
      simp only [emit] at h
      split at h
      · cases h
      obtain ⟨svs, h1, h⟩ := bind_ok h
      obtain ⟨sws, h1', h⟩ := bind_ok h
      obtain ⟨vs, h2, hvs⟩ := envOK_mapM hE (lift_ok h1)
      rw [hm] at h2; cases h2
      obtain ⟨us, hus, hrd⟩ := scs_env hE (lift_ok h1') hsc
      split at h
      · obtain ⟨a, G', rfl, H'⟩ := H.alloc ha hvs ⟨_, scs_join hus hrd, rfl⟩
        have le := W.le_cell a
        exact ih.2 (W.cell a) G' _ hO _ jps' K R f g c' n' H'
          (envOK_set (sv := .cell _) (envOK_mono le hE) _ ⟨Nat.lt_succ_self _, by simp [World.cell]⟩) (jsr_mono le hj)
          (kok_mono le hK) h
      · obtain ⟨⟨ys, a, n1, s1⟩, h3, h⟩ := bind_ok h
        obtain ⟨⟨zs, b, n2, s2⟩, h3', h⟩ := bind_ok h
        obtain ⟨⟨k', n3⟩, h4, h⟩ := bind_ok h
        cases h
        obtain ⟨W1, G1, hO1, X, hys⟩ := holdAll_ok hs _ _ _ (lift_ok h3) H hvs
        obtain rfl := X.n
        obtain ⟨W2, G2, hO2, Y, hzs⟩ := holdAll_ok hs _ _ _ (lift_ok h3') X.st (svsRel_mono X.le hus)
        obtain rfl := Y.n
        have Z := X.trans Y
        obtain ⟨ws, e1, e2, _⟩ := varsRel_vals (varsRel_mono Y.le hys)
        obtain ⟨ρ', w, hO', e3, e4, e5, e6, e7⟩ := Z.st.rel.alloc e2 ha
        have le2 : W2.Le ⟨ρ', W2.env.bind W2.n w, W2.jo, W2.α, W2.n + 1⟩ :=
          ⟨e4, Nat.le_succ _, fun y hy => lookup_bind_lt _ _ hy, fun _ _ => rfl, fun _ _ => rfl⟩
        have le := Z.le.trans le2
        refine Z.goes _ _ (.alloc e1 (reads_mapM hzs hrd) e3 ?_)
        rw [← Z.jo]
        exact ih.2 _ G2 s2 hO' _ jps' K R f g k' _
          (Z.st.step le2 e6 e7)
          (envOK_set (sv := .var _) (envOK_mono le hE) _ ⟨Nat.lt_succ_self _, w, lookup_bind_self _ _ _, e5⟩) (jsr_mono le hj)
          (kok_mono le hK) h4
  | @reuse env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q hsl hm hsc ha _ ih =>
    constructor
    · intro ρ hO envO jpsO H hE hJ hC
      obtain ⟨sw, h0, h0'⟩ := envRel_lookup hE (by simp) hsl
      obtain ⟨ws, h1, h2⟩ := mapM_rel hE (by simp) hm
      obtain ⟨ρ', w, hO', h3, h4, h5, h6, h7⟩ := H.reuse h0' h2 ha
      exact .reuse h0 h1 (scalars_rel hE (by simp) hsc) h3 (OmniEval.mono (ih.1 ρ' hO' _ _ h6
        (envRel_bind' dst h5 (envRel_mono h4 (fun _ h => h) hE)) (ujps_mono h4 hJ) hC) fun _ _ => post_mono h4)
    · intro W G s hO env' jps' K R f g c' n' H hE hj hK h
      cases f with
      | zero => simp [emit] at h
      | succ f => simp only [emit] at h; split at h <;> cases h
  | @rcInc env jps h h' src v n k Q hl hi _ ih =>
    constructor
    · intro ρ hO envO jpsO H hE hJ hC
      obtain ⟨w, h1, h2⟩ := envRel_lookup hE (by simp) hl
      obtain ⟨hO', h3, h4, h5⟩ := H.rcInc h2 hi
      exact .rcInc h1 h3 (ih.1 ρ hO' _ _ h4 hE hJ hC)
    · intro W G s hO env' jps' K R f g c' n' H hE hj hK h
      cases f with
      | zero => simp [emit] at h
      | succ f =>
      simp only [emit] at h
      split at h
      · cases h
      obtain ⟨sv, h1, h⟩ := bind_ok h
      obtain ⟨⟨a, s1⟩, h2, h⟩ := bind_ok h
      obtain ⟨⟨k', n1⟩, h3, h⟩ := bind_ok h
      cases h
      obtain ⟨v', h4, h5⟩ := hE _ _ (lift_ok h1)
      rw [hl] at h4; cases h4
      obtain ⟨hO1, H1, go⟩ := incr_ok (prog := progO) (lift_ok h2) H h5 hi
      have le := W.le_skip (Nat.le_succ W.n)
      exact go _ _ (ih.2 (W.skip (W.n + 1)) G s1 hO1 _ jps' K R f g k' _ (H1.skip (Nat.le_succ _)) (envOK_mono le hE)
        (jsr_mono le hj) (kok_mono le hK) h3)
  | @rcDec env jps h h' src v n k Q hl hi _ ih =>
    constructor
    · intro ρ hO envO jpsO H hE hJ hC
      obtain ⟨w, h1, h2⟩ := envRel_lookup hE (by simp) hl
      obtain ⟨hO', h3, h4, h5⟩ := H.rcDec h2 hi
      exact .rcDec h1 h3 (ih.1 ρ hO' _ _ h4 hE hJ hC)
    · intro W G s hO env' jps' K R f g c' n' H hE hj hK h
      cases f with
      | zero => simp [emit] at h
      | succ f =>
      simp only [emit] at h
      split at h
      · cases h
      obtain ⟨sv, h1, h⟩ := bind_ok h
      obtain ⟨⟨b, n0, s0⟩, h0, h⟩ := bind_ok h
      obtain ⟨⟨a, s1⟩, h2, h⟩ := bind_ok h
      obtain ⟨⟨k', n1⟩, h3, h⟩ := bind_ok h
      cases h
      obtain ⟨v', h4, h5⟩ := hE _ _ (lift_ok h1)
      rw [hl] at h4; cases h4
      obtain ⟨W0, G0, hO0, X⟩ := early_ok hs (lift_ok h0) H
      obtain rfl := X.n
      obtain ⟨hO1, H1, go⟩ := decr_ok (prog := progO) _ (lift_ok h2) X.st (svRel_mono X.le h5) hi
      have le := X.le.trans (W0.le_skip (Nat.le_succ W0.n))
      refine (X.goes.append (by rw [← X.jo]; exact go)) _ _ ?_
      rw [← X.jo]
      exact ih.2 (W0.skip (W0.n + 1)) G0 s1 hO1 _ jps' K R f g k' _ (H1.skip (Nat.le_succ _)) (envOK_mono le hE)
        (jsr_mono le hj) (kok_mono le hK) h3
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hm hf hb hbody hk ihb ihk =>
    rw [hR] at hf
    have C : CallOK progO n₀ fn argVals h Qmid := internal_ok B hs hO hf hb ihb.1 ihb.2
    constructor
    · intro ρ hO envO jpsO H hE hJ hC
      obtain ⟨ws, h1, h2⟩ := mapM_rel hE (by simp) hm
      refine C ρ hO ws H h2 _ _ _ _ _ _ _ h1 ?_
      rintro w h' ⟨ρ', v, hR', e1, e2, e3, e4⟩
      exact OmniEval.mono ((ihk v hR' e2).1 ρ' h' _ _ e4
        (envRel_bind' dst e3 (envRel_mono e1 (fun _ h => h) hE)) (ujps_mono e1 hJ)
        (hC.sub fun _ hw => List.mem_cons_of_mem _ hw)) fun _ _ => post_mono e1
    · intro W G s hO' env' jps' K R f g c' n' H hE hj hK h
      cases f with
      | zero => simp [emit] at h
      | succ f =>
      simp only [emit] at h
      split at h
      · cases h
      split at h
      · cases h
      obtain ⟨svs, h1, h⟩ := bind_ok h
      obtain ⟨vs, h2, hvs⟩ := envOK_mapM hE (lift_ok h1)
      rw [hm] at h2; cases h2
      have hP := push_ok (ty := ty) hs hk (fun v h q => (ihk v h q).2) hE hj hK
      have inside : ¬ (m.decls.all (·.name != fn)) = true := fun e => by
        have hn := List.find?_some hf
        have := List.all_eq_true.mp e d (List.mem_of_find?_eq_some hf)
        simp_all
      split at h
      · rename_i s1 hst
        rw [ite_eq_right fun e => inside (by simp only [Bool.and_eq_true] at e; exact e.1)] at hst; cases hst
      split at h
      · rename_i op hop
        rw [ite_eq_right fun e => inside (by simp only [Bool.and_eq_true] at e; exact e.1.1)] at hop; cases hop
      split at h
      · rename_i d' hd'
        split at hd'
        case isFalse => cases hd'
        rw [hf] at hd'; cases hd'
        obtain ⟨e, h3, h⟩ := bind_ok h
        have le := W.le_skip (Nat.le_succ W.n)
        exact ihb.2 (W.skip (W.n + 1)) G s hO' e [] _ R f g c' n' (H.skip (Nat.le_succ _))
          (envOK_mono le (bindAll_ok (lift_ok h3) hvs (envOK_nil _ _) hb)) jsr_nil (kok_mono le hP) h
      have h := ite_error h
      split at h
      · rename_i w svs' s1 K1 hw
        obtain ⟨w', hw1, hw2⟩ := List.exists_of_findSome?_eq_some hw
        replace hw1 := (List.mem_filter.mp hw1).1
        obtain ⟨⟨_, _, _⟩, hw3, hw4⟩ := Option.map_eq_some_iff.mp hw2
        cases hw4
        obtain ⟨⟨ys, a, n1, s2⟩, h3, h⟩ := bind_ok h
        obtain ⟨⟨b, n2, s3⟩, h3', h⟩ := bind_ok h
        obtain ⟨⟨k', n3⟩, h4, h⟩ := bind_ok h
        cases h
        exact worker_ok B hs hO hw1 hf hb ihb.2 hw3 H hvs hP (lift_ok h3) (lift_ok h3') h4
      · obtain ⟨⟨ys, a, n1, s2⟩, h3, h⟩ := bind_ok h
        obtain ⟨⟨b, n2, s3⟩, h3', h⟩ := bind_ok h
        obtain ⟨⟨k', n3⟩, h4, h⟩ := bind_ok h
        cases h
        exact plain_ok hs C (fun v h q => (ihk v h q).2) H hE hj hK hvs (lift_ok h3) (lift_ok h3') h4
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hm hf hx hk ihk =>
    rw [hR] at hf
    rw [hX] at hx
    have C : fn ∉ P.workers.map (·.name) → CallOK progO n₀ fn argVals h Qmid := fun hn =>
      extern_ok hloc (by rw [hO]; exact B.no fn hf hn) hx
    constructor
    · intro ρ hO envO jpsO H hE hJ hC
      obtain ⟨ws, h1, h2⟩ := mapM_rel hE (by simp) hm
      refine C (fun hn => hC fn hn List.mem_cons_self) ρ hO ws H h2 _ _ _ _ _ _ _ h1 ?_
      rintro w h' ⟨ρ', v, hR', e1, e2, e3, e4⟩
      exact OmniEval.mono ((ihk v hR' e2).1 ρ' h' _ _ e4
        (envRel_bind' dst e3 (envRel_mono e1 (fun _ h => h) hE)) (ujps_mono e1 hJ)
        (hC.sub fun _ hw => List.mem_cons_of_mem _ hw)) fun _ _ => post_mono e1
    · intro W G s hO' env' jps' K R f g c' n' H hE hj hK h
      cases f with
      | zero => simp [emit] at h
      | succ f =>
      simp only [emit] at h
      split at h
      · cases h
      split at h
      · cases h
      rename_i hnw
      have hnw : fn ∉ P.workers.map (·.name) := by simpa using hnw
      obtain ⟨svs, h1, h⟩ := bind_ok h
      obtain ⟨vs, h2, hvs⟩ := envOK_mapM hE (lift_ok h1)
      rw [hm] at h2; cases h2
      split at h
      · rename_i s1 hst
        split at hst
        case isFalse => cases hst
        obtain ⟨hR', q, H'⟩ := shim_ok hs.spec hst H (norms_ok H hvs) hx
        have le := W.le_skip (Nat.le_succ W.n)
        exact (ihk _ _ q).2 (W.skip (W.n + 1)) G s1 hO' _ jps' K R f g c' n' (H'.skip (Nat.le_succ _))
          (envOK_set (sv := .lit .unit) (envOK_mono le hE) _ rfl) (jsr_mono le hj) (kok_mono le hK) h
      split at h
      · rename_i op hop
        split at hop
        case isFalse => cases hop
        obtain ⟨⟨ys, a, n1, s1⟩, h3, h⟩ := bind_ok h
        dsimp only at h
        split at h
        case h_2 => cases h
        obtain ⟨⟨fast, n2⟩, h4, h⟩ := bind_ok h
        dsimp only at h
        split at h
        case isFalse => cases h
        rename_i hn
        obtain ⟨⟨b, n3, s2⟩, h5, h⟩ := bind_ok h
        obtain ⟨⟨ts, n4, K'⟩, h6, h⟩ := bind_ok h
        obtain ⟨⟨slow, n5⟩, h7, h⟩ := bind_ok h
        cases h
        refine guard_ok hs hop ?_ hx (C hnw) (fun v h q => (ihk v h q).2) H hE hj hK hvs (lift_ok h3) h4 hn (lift_ok h5) h6 h7
        cases op with
        | cmp _ => exact ⟨fun e => by (cases e), fun e => by cases e⟩
        | arith o => exact bounds_fits o svs
      split at h
      · rename_i d' hd'
        split at hd'
        case isFalse => cases hd'
        rw [hf] at hd'; cases hd'
      have h := ite_error h
      split at h
      · rename_i w svs' s1 K1 hw
        obtain ⟨w', hw1, hw2⟩ := List.exists_of_findSome?_eq_some hw
        replace hw1 := (List.mem_filter.mp hw1).1
        obtain ⟨⟨_, _, _⟩, hw3, hw4⟩ := Option.map_eq_some_iff.mp hw2
        cases hw4
        obtain ⟨d', q1, _⟩ := B.worker w hw1
        obtain ⟨d0, _, _, q2, _⟩ := workerDecl_ok q1
        have : w.fn = fn := by
          unfold enter at hw3; split at hw3
          · cases hw3
          · rename_i e; simpa using e
        rw [this, hf] at q2; cases q2
      · obtain ⟨⟨ys, a, n1, s2⟩, h3, h⟩ := bind_ok h
        obtain ⟨⟨b, n2, s3⟩, h3', h⟩ := bind_ok h
        obtain ⟨⟨k', n3⟩, h4, h⟩ := bind_ok h
        cases h
        exact plain_ok hs (C hnw) (fun v h q => (ihk v h q).2) H hE hj hK hvs (lift_ok h3) (lift_ok h3') h4
  | @cases env jps h scrut scrutVal alts default? env' branch Q hl hmc _ ih =>
    constructor
    · intro ρ hO envO jpsO H hE hJ hC
      obtain ⟨sw, h1, h2⟩ := envRel_lookup hE (by simp) hl
      have hmc' : matchCases scrutVal (hide (fun _ => false) h) env alts default? = some (env', branch) := by
        rw [matchCases_heap (fun a e => ?_)]; exact hmc
        subst e; rw [lookup_hide, envRel_vis H hE _ _ hl]; rfl
      obtain ⟨envO', br', e1, e2⟩ := matchCases_rel H.base hE h2 (fun a a' => a' = a ∧ a ∈ alts)
        (fun c c' => c' = c ∧ default? = some c)
        (altsRel_of_mem (P := fun a a' => a' = a ∧ a ∈ alts) alts (fun a ha => ⟨rfl, ha⟩))
        (fun c hc => ⟨c, hc, rfl, hc⟩) hmc'
      rcases e2 with ⟨a, a', -, ⟨rfl, hmem⟩, rfl, rfl, hE'⟩ | ⟨⟨rfl, hd⟩, hE'⟩
      · refine .cases h1 e1 (ih.1 ρ hO _ _ H hE' hJ (hC.sub fun w hw => ?_))
        unfold Code.callees
        exact List.mem_append_left _ (callees_alt hmem w hw)
      · refine .cases h1 e1 (ih.1 ρ hO _ _ H hE' hJ (hC.sub fun w hw => ?_))
        unfold Code.callees
        rw [hd]
        exact List.mem_append_right _ hw
    · intro W G s hO env2 jps' K R f g c' n' H hE hj hK h
      cases f with
      | zero => simp [emit] at h
      | succ f =>
      simp only [emit] at h
      split at h
      · cases h
      obtain ⟨sv, h1, h⟩ := bind_ok h
      obtain ⟨v', h2, hv⟩ := hE _ _ (lift_ok h1)
      rw [hl] at h2; cases h2
      have hv := norm_ok H hv
      have go : ∀ {n1 f1 : Nat} {b' : Code} {n2 : Nat}, W.n ≤ n1 →
          emit P m.decls f1 g n1 s env2 jps' K branch = .ok (b', n2) → env' = env →
          OmniEval progO W.env W.jo hO b' R := fun {n1 f1 b' n2} hn e1 e2 => by
        subst e2
        have le := W.le_skip hn
        exact ih.2 (W.skip n1) G s hO _ jps' K R f1 g b' n2 (H.skip hn) (envOK_mono le hE) (jsr_mono le hj)
          (kok_mono le hK) e1
      split at h
      · rename_i l hn
        rw [hn] at hv
        have hv : scrutVal = evalLit l := hv
        subst hv
        split at h
        · rename_i b hp
          rw [pickLit_ok _ _ hp] at hmc
          cases hmc
          exact go (Nat.le_succ _) h rfl
        · cases h
      · rename_i c hn
        rw [hn] at hv
        obtain ⟨_, rfl⟩ : _ ∧ scrutVal = .ptr (W.α c) := hv
        split at h
        · rename_i rc tag os ss hg
          obtain ⟨b, h3, h⟩ := bind_ok h
          obtain ⟨_, o, e1, _, rfl, _⟩ := H.virt _ _ _ _ _ hg
          obtain ⟨e2, rfl⟩ := pick_ok e1 (lift_ok h3) hmc
          exact go (Nat.le_succ _) h e2
        · cases h
      · rename_i y hn
        rw [hn] at hv
        obtain ⟨hy, w, e1, e2⟩ := hv
        obtain ⟨⟨alts', n1⟩, h3, h⟩ := bind_ok h
        cases default? with
        | none =>
          cases h
          obtain ⟨_, key⟩ := emitAlts_ok (envR := env) (envO := W.env) (dR := none) (dO := none) H.rel e2 f g _ h3
          obtain ⟨q1, q2⟩ := key _ _ hmc
          rcases q2 with ⟨f1, n3, b', n4, p1, p2, p3⟩ | ⟨p1, _⟩
          · exact .cases e1 p3 (go (Nat.le_trans (Nat.le_succ _) p1) p2 q1)
          · cases p1
        | some d =>
          obtain ⟨⟨d', n2⟩, h4, h⟩ := bind_ok h
          cases h
          obtain ⟨p0, key⟩ := emitAlts_ok (envR := env) (envO := W.env) (dR := some d) (dO := some d') H.rel e2 f g _ h3
          obtain ⟨q1, q2⟩ := key _ _ hmc
          rcases q2 with ⟨f1, n3, b', n4, p1, p2, p3⟩ | ⟨p1, p2⟩
          · exact .cases e1 p3 (go (Nat.le_trans (Nat.le_succ _) p1) p2 q1)
          · cases p1
            exact .cases e1 p2 (go (Nat.le_trans (Nat.le_succ _) (Nat.le_trans p0 (Nat.le_succ _))) h4 q1)
  | @jp env jps h id params body k Q _ ih =>
    constructor
    · intro ρ hO envO jpsO H hE hJ hC
      refine .jp (ih.1 ρ hO _ _ H hE ⟨?_, ujps_filter id hJ⟩
        (hC.sub fun _ hw => List.mem_append_right _ hw))
      simp only [UJP, true_and]
      exact ⟨hJ, hE, hC.sub fun _ hw => List.mem_append_left _ hw⟩
    · intro W G s hO env' jps' K R f g c' n' H hE hj hK h
      cases f with
      | zero => simp [emit] at h
      | succ f =>
      simp only [emit] at h
      split at h
      · cases h
      split at h
      · obtain ⟨e, h1, h⟩ := bind_ok h
        obtain ⟨⟨body', n1⟩, h2, h⟩ := bind_ok h
        dsimp only at h
        split at h
        case isFalse => cases h
        rename_i hn
        obtain ⟨⟨k', n2⟩, h3, h⟩ := bind_ok h
        cases h
        have le := le_joinWorld W (params.mapIdx fun i p => { id := W.n + 1 + i, ty := p.ty }) body'
          (Nat.le_of_succ_le hn)
        refine .jp (ih.2 (joinWorld W _ body' n1) G s hO env' _ K R f (left g body') k' _ (H.lift le H.rel) (envOK_mono le hE)
          (jsr_cons rfl (jrel_new le hE hj ?_) (jsr_mono le hj)) (kok_mono le hK) h3)
        rintro j s0 e0
        cases e0
        exact ⟨body', rfl, hn, by simp [joinWorld, JPEntry.id], St.bnd H, K, e, f, g, n1, hK, lift_ok h1, h2⟩
      · have le := W.le_skip (Nat.le_succ W.n)
        exact ih.2 (W.skip (W.n + 1)) G s hO _ _ K R f g c' n' (H.skip (Nat.le_succ _)) (envOK_mono le hE)
          (jsr_cons rfl (jrel_new le hE hj fun _ _ e => by cases e) (jsr_mono le hj)) (kok_mono le hK) h
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hm hf hb _ ih =>
    constructor
    · intro ρ hO envO jpsO H hE hJ hC
      obtain ⟨ws, h1, h2⟩ := mapM_rel hE (by simp) hm
      obtain ⟨⟨i', ps', capO, cjO, bO⟩, h3, h4⟩ := ujps_find id hJ hf
      have h4' := h4
      simp only [UJP] at h4
      obtain ⟨rfl, rfl, rfl, hJc, hEc, hUc⟩ := h4
      obtain ⟨envO', h5, h6⟩ := bindParamList_rel h2 hEc hb
      exact .jmp h1 h3 h5 (ih.1 ρ hO _ _ H h6 ⟨h4', ujps_filter _ hJc⟩ hUc)
    · intro W G s hO env2 jps' K R f g c' n' H hE hj hK h
      cases f with
      | zero => simp [emit] at h
      | succ f =>
      simp only [emit] at h
      split at h
      · cases h
      obtain ⟨svs, h1, h⟩ := bind_ok h
      obtain ⟨vs, h2, hvs⟩ := envOK_mapM hE (lift_ok h1)
      rw [hm] at h2; cases h2
      split at h
      case h_2 => cases h
      rename_i i ps e js b out hfi
      obtain ⟨eR, h3, h4⟩ := jsr_find hj hfi
      rw [hf] at h3; cases h3
      simp only [JRel] at h4
      obtain ⟨W0, _, _, h4, le, he, hj0, hout⟩ := h4
      cases h4
      have copy : ∀ {c' n'}, (do
          let e' ← lift (bindAll params svs e)
          emit P m.decls f g (W.n + 1) s e' (.mk id params e js body none :: js.filter (·.id != id)) K body) =
            Except.ok (c', n') → OmniEval progO W.env W.jo hO c' R := fun {c' n'} h => by
        obtain ⟨e', h5, h⟩ := bind_ok h
        have l2 := W.le_skip (Nat.le_succ W.n)
        have l3 := le.trans l2
        exact ih.2 (W.skip (W.n + 1)) G s hO e' _ K R f g c' n' (H.skip (Nat.le_succ _))
          (envOK_mono l2 (bindAll_ok (lift_ok h5) hvs (envOK_mono le he) hb))
          (jsr_cons rfl (jrel_new l3 he hj0 fun _ _ e => by cases e) (jsr_mono l3 hj0)) (kok_mono l2 hK) h
      split at h
      · exact copy h
      · rename_i j s0
        split at h
        · rename_i ys a n1 s1 hh
          split at h
          · rename_i hc
            obtain ⟨rfl, hl⟩ := hc
            cases h
            obtain ⟨W1, G1, hO1, X, hys⟩ := holdAll_ok hs _ _ _ hh H hvs
            obtain ⟨body', x⟩ := hout j s1 rfl
            refine X.goes _ _ ?_
            rw [← X.jo]
            exact jump_ok ⟨x.num, Nat.lt_of_lt_of_le x.lt X.le.n, (X.le.jo _ x.lt).trans x.entry, x.bnd, x.code⟩
              (le.trans X.le) X.st hys hl he hj0 hb ih.2
          · exact copy h
        · exact copy h
  | @guardTrue env jps h cond fast refFallback Q hg _ ih =>
    constructor
    · intro ρ hO envO jpsO H hE hJ hC
      exact .guardTrue (((evalGuard_rel H.base hE cond (by simp)).trans (evalGuard_hide (envRel_vis H hE) cond)).trans hg)
        (ih.1 ρ hO _ _ H hE hJ (hC.sub fun _ hw => List.mem_append_left _ hw))
    · intro W G s hO env' jps' K R f g c' n' H hE hj hK h
      cases f with
      | zero => simp [emit] at h
      | succ f => simp only [emit] at h; split at h <;> cases h
  | @guardFalse env jps h cond fast refFallback Q hg _ ih =>
    constructor
    · intro ρ hO envO jpsO H hE hJ hC
      exact .guardFalse (((evalGuard_rel H.base hE cond (by simp)).trans (evalGuard_hide (envRel_vis H hE) cond)).trans hg)
        (ih.1 ρ hO _ _ H hE hJ (hC.sub fun _ hw => List.mem_append_right _ hw))
    · intro W G s hO env' jps' K R f g c' n' H hE hj hK h
      cases f with
      | zero => simp [emit] at h
      | succ f => simp only [emit] at h; split at h <;> cases h
end

end LeanNative.Proofs.Passes.UnpackSim
