import LeanNative.Proofs.Passes.DropTokenHeap

/-!
# `DropToken` keeps the behaviour (`LeanNative.Proofs.Passes.DropTokenSim`)

`check_sim`: if `check` accepts, the new code runs wherever the old code runs, with the same result up to a renaming
of addresses. Two assumptions about external functions: `ExtRename`, as for the other passes that change addresses, and
`ExtFrame`: a function that got no reference to a cell neither changes it nor behaves differently because of it.
-/

namespace LeanNative.Proofs.Passes.DropTokenSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.DropToken
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.BlankCells
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

/-! ## Environments -/

theorem filterMap_congr' {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congr' fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- The cells that the variables `ws` hold. -/
def held (env : VarEnv) (ws : List VarId) : List Addr :=
  ws.filterMap fun w => match env.lookup? w with | some (.ptr a) => some a | _ => none

/-- The variables from `nv` upwards have the same values. -/
def SameNew (nv : Nat) (env env' : VarEnv) : Prop := ∀ x, nv ≤ x → env'.lookup? x = env.lookup? x

def Zs (nv : Nat) (env : VarEnv) (zs : List VarId) : Prop := ∀ z ∈ zs, nv ≤ z ∧ env.lookup? z = some (.imm 0)

def Ws (nv : Nat) (env : VarEnv) (ws : List VarId) : Prop :=
  ∀ w ∈ ws, nv ≤ w ∧ ((∃ n, env.lookup? w = some (.imm n)) ∨ ∃ a, env.lookup? w = some (.ptr a))

/-- The environments agree below `nv`. -/
def ER (nv : Nat) (ρ : AMap) (envR envO : VarEnv) : Prop := ∃ D, (∀ x ∈ D, nv ≤ x) ∧ EnvRel ρ D envR envO

theorem held_congr {nv : Nat} {env env' : VarEnv} {ws : List VarId} (hs : SameNew nv env env')
    (hw : ∀ w ∈ ws, nv ≤ w) : held env' ws = held env ws :=
  filterMap_congr' fun w hm => by rw [hs w (hw w hm)]

theorem zs_congr {nv : Nat} {env env' : VarEnv} {zs : List VarId} (hs : SameNew nv env env') (h : Zs nv env zs) :
    Zs nv env' zs := fun z hz => ⟨(h z hz).1, (hs z (h z hz).1).trans (h z hz).2⟩

theorem ws_congr {nv : Nat} {env env' : VarEnv} {ws : List VarId} (hs : SameNew nv env env') (h : Ws nv env ws) :
    Ws nv env' ws := fun w hw => ⟨(h w hw).1, by rw [hs w (h w hw).1]; exact (h w hw).2⟩

theorem sameNew_bind {nv : Nat} (env : VarEnv) {d : VarId} (hd : d < nv) (v : Val) : SameNew nv env (env.bind d v) :=
  fun x hx => by
    rw [lookup_bind, ite_eq_right (show ¬x = d from fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hd (e ▸ hx)))]

theorem er_mono {nv : Nat} {ρ ρ' : AMap} (he : AExt ρ ρ') {eR eO : VarEnv} (h : ER nv ρ eR eO) : ER nv ρ' eR eO :=
  let ⟨D, hD, h⟩ := h; ⟨D, hD, envRel_mono he (fun _ hm => hm) h⟩

theorem er_bind {nv : Nat} {ρ : AMap} {eR eO : VarEnv} (h : ER nv ρ eR eO) (d : VarId) {v w : Val} (hv : ValRel ρ v w) :
    ER nv ρ (eR.bind d v) (eO.bind d w) :=
  let ⟨D, hD, h⟩ := h; ⟨D, hD, envRel_bind' d hv h⟩

theorem er_bindNew {nv : Nat} {ρ : AMap} {eR eO : VarEnv} (h : ER nv ρ eR eO) {d : VarId} (hd : nv ≤ d) (w : Val) :
    ER nv ρ eR (eO.bind d w) := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨d :: D, fun x hx => ?_, fun x hx => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hd
    · exact hD x hx
  · rw [lookup_bind, ite_eq_right (show ¬x = d from fun e => hx (by rw [e]; exact List.mem_cons_self))]
    exact h x fun hm => hx (List.mem_cons_of_mem _ hm)

theorem er_lookup {nv : Nat} {ρ : AMap} {eR eO : VarEnv} (h : ER nv ρ eR eO) {x : VarId} (hx : x < nv) {v : Val}
    (hl : eR.lookup? x = some v) : ∃ w, eO.lookup? x = some w ∧ ValRel ρ v w :=
  let ⟨_, hD, h⟩ := h; envRel_lookup h (fun hm => Nat.not_le.mpr hx (hD x hm)) hl

theorem er_mapM {nv : Nat} {ρ : AMap} {eR eO : VarEnv} (h : ER nv ρ eR eO) {xs : List VarId}
    (hx : xs.all (· < nv) = true) {vs : List Val} (hm : xs.mapM eR.lookup? = some vs) :
    ∃ ws, xs.mapM eO.lookup? = some ws ∧ ValsRel ρ vs ws :=
  let ⟨_, hD, h⟩ := h
  mapM_rel h (fun x hm hd => Nat.not_le.mpr (by simpa using List.all_eq_true.mp hx x hm) (hD x hd)) hm

theorem er_scalars {nv : Nat} {ρ : AMap} {eR eO : VarEnv} (h : ER nv ρ eR eO) {xs : List (VarId × ScalarTy)}
    (hx : xs.all (·.1 < nv) = true) {sp : List (ScalarTy × BitVec 64)} (hm : xs.mapM (scRead eR) = some sp) :
    xs.mapM (scRead eO) = some sp :=
  let ⟨_, hD, h⟩ := h
  scalars_rel h (fun x hm hd => Nat.not_le.mpr (by simpa using List.all_eq_true.mp hx x hm) (hD _ hd)) hm

theorem held_erase {env : VarEnv} {ws : List VarId} {w : VarId} (hw : w ∈ ws) :
    (held env ws).Perm (held env [w] ++ held env (ws.erase w)) := by
  have := (List.perm_cons_erase hw).filterMap
    fun w => match env.lookup? w with | some (.ptr a) => some a | _ => none
  refine this.trans (List.Perm.of_eq ?_)
  simp only [held, ← List.filterMap_append, List.singleton_append]

/-! ## Joins -/

mutual
/-- A join and its new version. The new one has `m` more parameters, which take over the waiting cells. -/
def KJP (nv : Nat) (ρ : AMap) (j : JoinPointId × Nat) : JPEntry → JPEntry → Prop
  | .mk i ps capR cjR bR, .mk i' ps' capO cjO bO =>
    j.1 = i ∧ i = i' ∧ ∃ (qs : List Param) (zs : List VarId) (js : Joins), ps' = ps ++ qs ∧ qs.length = j.2 ∧
      ps.all (·.id < nv) = true ∧ (∀ q ∈ qs.map (·.id), nv ≤ q ∧ q ∉ zs) ∧ (qs.map (·.id)).Nodup ∧
      check nv zs (qs.map (·.id)) (j :: js.filter (·.1 != j.1)) bR bO = true ∧
      ER nv ρ capR capO ∧ Zs nv capO zs ∧ KJPs nv ρ js cjR cjO

def KJPs (nv : Nat) (ρ : AMap) : Joins → List JPEntry → List JPEntry → Prop
  | [], [], [] => True
  | j :: js, a :: r, b :: s => KJP nv ρ j a b ∧ KJPs nv ρ js r s
  | _, _, _ => False
end

mutual
theorem kjp_mono {nv : Nat} {ρ ρ' : AMap} (he : AExt ρ ρ') {j : JoinPointId × Nat} :
    ∀ {a b : JPEntry}, KJP nv ρ j a b → KJP nv ρ' j a b
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [KJP] at h ⊢
    obtain ⟨h1, h2, qs, zs, js, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
    exact ⟨h1, h2, qs, zs, js, h3, h4, h5, h6, h7, h8, er_mono he h9, h10, kjps_mono he h11⟩

theorem kjps_mono {nv : Nat} {ρ ρ' : AMap} (he : AExt ρ ρ') :
    ∀ {js : Joins} {l1 l2 : List JPEntry}, KJPs nv ρ js l1 l2 → KJPs nv ρ' js l1 l2
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, h => ⟨kjp_mono he h.1, kjps_mono he h.2⟩
  | [], _ :: _, _, h => by simp [KJPs] at h
  | [], [], _ :: _, h => by simp [KJPs] at h
  | _ :: _, [], _, h => by simp [KJPs] at h
  | _ :: _, _ :: _, [], h => by simp [KJPs] at h
end

theorem kjp_id {nv : Nat} {ρ : AMap} {j : JoinPointId × Nat} : ∀ {a b : JPEntry}, KJP nv ρ j a b → a.id = j.1 ∧ b.id = j.1
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [KJP] at h; simp only [JPEntry.id]; exact ⟨h.1.symm, (h.1.trans h.2.1).symm⟩

theorem kjps_filter {nv : Nat} {ρ : AMap} (i : JoinPointId) : ∀ {js : Joins} {l1 l2 : List JPEntry}, KJPs nv ρ js l1 l2 →
    KJPs nv ρ (js.filter (·.1 != i)) (l1.filter (fun e => e.id != i)) (l2.filter (fun e => e.id != i))
  | [], [], [], _ => trivial
  | j :: js, a :: r, b :: s, h => by
    obtain ⟨h1, h2⟩ := kjp_id h.1
    simp only [List.filter_cons, h1, h2]
    split
    · exact ⟨h.1, kjps_filter i h.2⟩
    · exact kjps_filter i h.2
  | [], _ :: _, _, h => by simp [KJPs] at h
  | [], [], _ :: _, h => by simp [KJPs] at h
  | _ :: _, [], _, h => by simp [KJPs] at h
  | _ :: _, _ :: _, [], h => by simp [KJPs] at h

theorem kjps_find {nv : Nat} {ρ : AMap} (i : JoinPointId) : ∀ {js : Joins} {l1 l2 : List JPEntry} {e1 : JPEntry},
    KJPs nv ρ js l1 l2 → l1.find? (fun e => e.id == i) = some e1 →
      ∃ e2 j, l2.find? (fun e => e.id == i) = some e2 ∧ js.find? (·.1 == i) = some j ∧ KJP nv ρ j e1 e2
  | [], [], [], _, _, hf => by simp at hf
  | j :: js, a :: r, b :: s, e1, h, hf => by
    obtain ⟨h1, h2⟩ := kjp_id h.1
    simp only [List.find?_cons, h1, h2] at hf ⊢
    split at hf
    · cases hf; exact ⟨b, j, rfl, rfl, h.1⟩
    · exact kjps_find i h.2 hf
  | [], _ :: _, _, _, h, _ => by simp [KJPs] at h
  | [], [], _ :: _, _, h, _ => by simp [KJPs] at h
  | _ :: _, [], _, _, h, _ => by simp [KJPs] at h
  | _ :: _, _ :: _, [], _, h, _ => by simp [KJPs] at h

/-! ## The invariant -/

def Inv (n₀ nv : Nat) (ρ : AMap) (F : List Addr) (zs ws : List VarId) (js : Joins) (envR envO : VarEnv)
    (jpsR jpsO : JPEnv) (hR hO : Heap) : Prop :=
  HeapRel n₀ ρ hR (strip (held envO ws ++ F) hO) ∧ GOk n₀ ρ (held envO ws ++ F) hO ∧ ER nv ρ envR envO ∧
    Zs nv envO zs ∧ Ws nv envO ws ∧ KJPs nv ρ js jpsR jpsO

/-- `Q` holds of a related result, and the cells `F` are still there. -/
def LiftG (n₀ : Nat) (ρ : AMap) (F : List Addr) (Q : Val → Heap → Prop) : Val → Heap → Prop :=
  fun w h => ∃ ρ', AExt ρ ρ' ∧ ∃ v hR, Q v hR ∧ ValRel ρ' v w ∧ HeapRel n₀ ρ' hR (strip F h) ∧ GOk n₀ ρ' F h

theorem liftG_mono {n₀ : Nat} {ρ ρ' : AMap} {F : List Addr} {Q : Val → Heap → Prop} (he : AExt ρ ρ') {w : Val}
    {h : Heap} (hL : LiftG n₀ ρ' F Q w h) : LiftG n₀ ρ F Q w h :=
  let ⟨ρ'', he', hr⟩ := hL; ⟨ρ'', aext_trans he he', hr⟩

/-- A step that binds an old variable on both sides. -/
theorem inv_bind {n₀ nv : Nat} {ρ ρ' : AMap} {F : List Addr} {zs ws : List VarId} {js : Joins} {envR envO : VarEnv}
    {jpsR jpsO : JPEnv} {hR hO hR' hO' : Heap} (I : Inv n₀ nv ρ F zs ws js envR envO jpsR jpsO hR hO)
    (he : AExt ρ ρ') {d : VarId} (hd : d < nv) {v w : Val} (hv : ValRel ρ' v w) {ws' : List VarId}
    (hs : ∀ w ∈ ws', w ∈ ws) (H : HeapRel n₀ ρ' hR' (strip (held envO ws' ++ F) hO'))
    (hG : GOk n₀ ρ' (held envO ws' ++ F) hO') :
    Inv n₀ nv ρ' F zs ws' js (envR.bind d v) (envO.bind d w) jpsR jpsO hR' hO' := by
  obtain ⟨-, -, hE, hZ, hW, hJ⟩ := I
  have hsm := sameNew_bind envO hd w
  have hW' : Ws nv envO ws' := fun w hw => hW w (hs w hw)
  have hh := held_congr hsm (fun w hw => (hW' w hw).1)
  exact ⟨hh ▸ H, hh ▸ hG, er_bind (er_mono he hE) d hv, zs_congr hsm hZ, ws_congr hsm hW', kjps_mono he hJ⟩

theorem inv_heap {n₀ nv : Nat} {ρ : AMap} {F : List Addr} {zs ws : List VarId} {js : Joins} {envR envO : VarEnv}
    {jpsR jpsO : JPEnv} {hR hO hR' hO' : Heap} (I : Inv n₀ nv ρ F zs ws js envR envO jpsR jpsO hR hO)
    {ws' : List VarId} (hs : ∀ w ∈ ws', w ∈ ws) (H : HeapRel n₀ ρ hR' (strip (held envO ws' ++ F) hO'))
    (hG : GOk n₀ ρ (held envO ws' ++ F) hO') : Inv n₀ nv ρ F zs ws' js envR envO jpsR jpsO hR' hO' :=
  ⟨H, hG, I.2.2.1, I.2.2.2.1, fun w hw => I.2.2.2.2.1 w (hs w hw), I.2.2.2.2.2⟩

/-- What one of the waiting variables holds. -/
theorem inv_take {n₀ nv : Nat} {ρ : AMap} {F : List Addr} {zs ws : List VarId} {js : Joins} {envR envO : VarEnv}
    {jpsR jpsO : JPEnv} {hR hO : Heap} (I : Inv n₀ nv ρ F zs ws js envR envO jpsR jpsO hR hO) {w : VarId} (hw : w ∈ ws) :
    ((∃ n, envO.lookup? w = some (.imm n)) ∧ HeapRel n₀ ρ hR (strip (held envO (ws.erase w) ++ F) hO) ∧
        GOk n₀ ρ (held envO (ws.erase w) ++ F) hO) ∨
      ∃ g, envO.lookup? w = some (.ptr g) ∧ HeapRel n₀ ρ hR (strip (g :: (held envO (ws.erase w) ++ F)) hO) ∧
        GOk n₀ ρ (g :: (held envO (ws.erase w) ++ F)) hO := by
  obtain ⟨H, hG, -, -, hW, -⟩ := I
  have hp : (held envO ws ++ F).Perm (held envO [w] ++ (held envO (ws.erase w) ++ F)) := by
    rw [← List.append_assoc]; exact (held_erase hw).append_right F
  have H' := strip_congr (fun a => hp.mem_iff) hO ▸ H
  have hG' := gOk_perm hp hG
  rcases (hW w hw).2 with ⟨n, hl⟩ | ⟨a, hl⟩
  · have e : held envO [w] = [] := by simp [held, hl]
    rw [e, List.nil_append] at H' hG'
    exact .inl ⟨⟨n, hl⟩, H', hG'⟩
  · have e : held envO [w] = [a] := by simp [held, hl]
    rw [e, List.singleton_append] at H' hG'
    exact .inr ⟨a, hl, H', hG'⟩

/-! ## Inserted instructions -/

/-- The code does not start with an instruction that only the new code has. -/
def settled (nv : Nat) : Code → Bool
  | .letLit d _ _ _ | .alloc d _ _ _ _ => decide (d < nv)
  | .rcDec x _ _ => decide (x < nv)
  | _ => true

theorem mapM_zeros {env : VarEnv} {zs : List VarId} {nv : Nat} (hZ : Zs nv env zs) : ∀ {os : List VarId},
    os.all zs.contains = true → ∃ vs, os.mapM env.lookup? = some vs ∧ ∀ v ∈ vs, v = .imm 0
  | [], _ => ⟨[], rfl, by simp⟩
  | o :: os, h => by
    simp only [List.all_cons, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    obtain ⟨vs, e, hv⟩ := mapM_zeros hZ (os := os) (by simpa using h.2)
    exact ⟨.imm 0 :: vs, by simp [List.mapM_cons, (hZ o h.1).2, e], by simpa using hv⟩

/-- The instructions in front that only the new code has can be run while the old code waits. -/
theorem peel {n₀ nv : Nat} {ρ : AMap} {F : List Addr} {js : Joins} {envR : VarEnv} {jpsR jpsO : JPEnv} {hR : Heap}
    {prog : ProgEnv} {c : Code} : ∀ (cO : Code) {zs ws : List VarId} {envO : VarEnv} {hO : Heap},
    Inv n₀ nv ρ F zs ws js envR envO jpsR jpsO hR hO → check nv zs ws js c cO = true →
    ∃ zs' ws' envO' hO' cO', Inv n₀ nv ρ F zs' ws' js envR envO' jpsR jpsO hR hO' ∧ check nv zs' ws' js c cO' = true ∧
      settled nv cO' = true ∧ ∀ Q, OmniEval prog envO' jpsO hO' cO' Q → OmniEval prog envO jpsO hO cO Q
  | .letLit d t l k, zs, ws, envO, hO, I, hc => by
    by_cases hd : nv ≤ d
    · have hl : l = .imm 0 ∧ d ∉ ws ∧ check nv (d :: zs) ws js c k = true := by
        unfold check at hc
        simp only [hd, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc
        refine ⟨?_, hc.1.2, hc.2⟩
        have := hc.1.1; split at this <;> simp_all
      obtain ⟨rfl, hdw, hc⟩ := hl
      obtain ⟨H, hG, hE, hZ, hW, hJ⟩ := I
      have hlk : ∀ x, x ≠ d → (envO.bind d (.imm 0)).lookup? x = envO.lookup? x := fun x hx => by
        rw [lookup_bind, ite_eq_right hx]
      have hh : held (envO.bind d (.imm 0)) ws = held envO ws :=
        filterMap_congr' fun w hw => by rw [hlk w fun e => hdw (e ▸ hw)]
      have I' : Inv n₀ nv ρ F (d :: zs) ws js envR (envO.bind d (.imm 0)) jpsR jpsO hR hO := by
        refine ⟨hh ▸ H, hh ▸ hG, er_bindNew hE hd _, fun z hz => ?_, fun w hw => ?_, hJ⟩
        · by_cases e : z = d
          · subst e; exact ⟨hd, by rw [lookup_bind, ite_eq_left rfl]⟩
          · rw [hlk z e]; exact hZ z ((List.mem_cons.mp hz).resolve_left e)
        · rw [hlk w fun e => hdw (e ▸ hw)]; exact hW w hw
      obtain ⟨zs', ws', envO', hO', cO', h1, h2, h3, h4⟩ := peel k I' hc
      exact ⟨zs', ws', envO', hO', cO', h1, h2, h3, fun Q hq => .letLit (h4 Q hq)⟩
    · exact ⟨zs, ws, envO, hO, _, I, hc, decide_eq_true (Nat.lt_of_not_le hd), fun _ hq => hq⟩
  | .alloc d t os ss k, zs, ws, envO, hO, I, hc => by
    by_cases hd : nv ≤ d
    · have hl : ss = [] ∧ os.all zs.contains = true ∧ d ∉ zs ∧ d ∉ ws ∧ check nv zs (d :: ws) js c k = true := by
        unfold check at hc
        simp only [hd, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at hc
        exact ⟨hc.1.1.1.1, by simpa using hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
      obtain ⟨rfl, hos, hdz, hdw, hc⟩ := hl
      obtain ⟨H, hG, hE, hZ, hW, hJ⟩ := I
      obtain ⟨vs, hm, hvs⟩ := mapM_zeros hZ hos
      obtain ⟨h1, ea, H1, G1⟩ := alloc_blank H hG t hvs
      have hlk : ∀ x, x ≠ d → (envO.bind d (.ptr hO.nextAddr)).lookup? x = envO.lookup? x := fun x hx => by
        rw [lookup_bind, ite_eq_right hx]
      have hself : (envO.bind d (.ptr hO.nextAddr)).lookup? d = some (.ptr hO.nextAddr) := by
        rw [lookup_bind, ite_eq_left rfl]
      have hh : held (envO.bind d (.ptr hO.nextAddr)) (d :: ws) = hO.nextAddr :: held envO ws := by
        simp only [held, List.filterMap_cons, hself, List.cons.injEq, true_and]
        exact filterMap_congr' fun w hw => by rw [hlk w fun e => hdw (e ▸ hw)]
      have I' : Inv n₀ nv ρ F zs (d :: ws) js envR (envO.bind d (.ptr hO.nextAddr)) jpsR jpsO hR h1 := by
        refine ⟨hh ▸ H1, hh ▸ G1, er_bindNew hE hd _, fun z hz => ?_, fun w hw => ?_, hJ⟩
        · rw [hlk z fun e => hdz (e ▸ hz)]; exact hZ z hz
        · by_cases e : w = d
          · subst e; exact ⟨hd, .inr ⟨_, hself⟩⟩
          · rw [hlk w e]; exact hW w ((List.mem_cons.mp hw).resolve_left e)
      obtain ⟨zs', ws', envO', hO', cO', h1, h2, h3, h4⟩ := peel k I' hc
      exact ⟨zs', ws', envO', hO', cO', h1, h2, h3, fun Q hq => .alloc hm rfl ea (h4 Q hq)⟩
    · exact ⟨zs, ws, envO, hO, _, I, hc, decide_eq_true (Nat.lt_of_not_le hd), fun _ hq => hq⟩
  | .rcDec x n k, zs, ws, envO, hO, I, hc => by
    by_cases hd : nv ≤ x
    · have hl : n = 1 ∧ x ∈ ws ∧ check nv zs (ws.erase x) js c k = true := by
        unfold check at hc
        simp only [hd, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hc
        exact ⟨hc.1.1, hc.1.2, hc.2⟩
      obtain ⟨rfl, hxw, hc⟩ := hl
      have hsub : ∀ w ∈ ws.erase x, w ∈ ws := fun w hw => List.mem_of_mem_erase hw
      rcases inv_take I hxw with ⟨⟨m, hl⟩, H, hG⟩ | ⟨g, hl, H, hG⟩
      · obtain ⟨zs', ws', envO', hO', cO', h1, h2, h3, h4⟩ := peel k (inv_heap I hsub H hG) hc
        refine ⟨zs', ws', envO', hO', cO', h1, h2, h3, fun Q hq => .rcDec hl ?_ (h4 Q hq)⟩
        exact heapRcDec_of_aux (f := 0) (by simp [heapRcDecAux])
      · obtain ⟨h1, e, H1, G1⟩ := drop_blank H hG
        obtain ⟨zs', ws', envO', hO', cO', h1, h2, h3, h4⟩ := peel k (inv_heap I hsub H1 G1) hc
        exact ⟨zs', ws', envO', hO', cO', h1, h2, h3, fun Q hq => .rcDec hl e (h4 Q hq)⟩
    · exact ⟨zs, ws, envO, hO, _, I, hc, decide_eq_true (Nat.lt_of_not_le hd), fun _ hq => hq⟩
  | .letOp _ _ _ _ _, zs, ws, envO, hO, I, hc | .reuse _ _ _ _ _ _, zs, ws, envO, hO, I, hc
  | .rcInc _ _ _, zs, ws, envO, hO, I, hc | .call _ _ _ _ _, zs, ws, envO, hO, I, hc
  | .cases _ _ _, zs, ws, envO, hO, I, hc | .jp _ _ _ _, zs, ws, envO, hO, I, hc
  | .jmp _ _, zs, ws, envO, hO, I, hc | .guard _ _ _, zs, ws, envO, hO, I, hc
  | .ret _, zs, ws, envO, hO, I, hc | .unreachable, zs, ws, envO, hO, I, hc =>
    ⟨zs, ws, envO, hO, _, I, hc, rfl, fun _ hq => hq⟩

end LeanNative.Proofs.Passes.DropTokenSim
