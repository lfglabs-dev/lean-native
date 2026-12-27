import LeanNative.Proofs.Lowering.RtExec

/-!
# Arguments, parameters and join points (`RtJoin`)

`JPsRel` relates the join points in scope in LNIR0 to those in the lowering state. A join point can jump to
itself, so the relation is an invariant: a set of scopes that contains the current one and is closed under
going to the body of a join point.
-/

namespace LeanNative.Proofs.Lowering.RtSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Backend.RuntimeAbi LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Passes.HeapRename

/-! ## Arguments -/

/-- Arguments in LNIR0 and their operands. -/
theorem args_rel {φ na nt nj L env σ} (hE : EnvR φ na nt nj L env σ) : ∀ (args : List VarId) (vals : List Val)
    (tos : List (LNIRType × Operand)), args.mapM env.lookup? = some vals → args.mapM L = some tos →
    TysO φ (tos.map (·.1)) vals (tos.map fun t => evalOperand σ t.2) ∧ ValsBelow na vals ∧
      (∀ t ∈ tos, OpOldJ nt nj t.2)
  | [], vals, tos, h1, h2 => by
    simp at h1 h2; subst h1; subst h2; exact ⟨trivial, by simp [ValsBelow], by simp⟩
  | a :: r, vals, tos, h1, h2 => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h1 h2
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h1
    obtain ⟨⟨ty, op⟩, hp, ts, hts, rfl⟩ := h2
    obtain ⟨i1, i2, i3⟩ := args_rel hE r vs ts hvs hts
    obtain ⟨v', e1, e2, e3, e4⟩ := hE a ty op hp
    rw [hv] at e1; cases e1
    refine ⟨⟨e2, i1⟩, ?_, ?_⟩
    · intro x hx b hb
      rcases List.mem_cons.1 hx with rfl | hx
      · exact e4 b hb
      · exact i2 x hx b hb
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact e3
      · exact i3 t ht

theorem argPairs_look {st : LowerState} : ∀ (args : List VarId) (ps : List (LLVMType × Operand)),
    args.mapM (argPairOf st) = some ps →
    ∃ tos, args.mapM st.lookupVar? = some tos ∧ ps = tos.map fun t => (llvmTypeOfLNIR t.1, t.2)
  | [], ps, h => by simp at h; subst h; exact ⟨[], rfl, rfl⟩
  | a :: r, ps, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨p, hp, qs, hqs, rfl⟩ := h
    obtain ⟨ts, h1, rfl⟩ := argPairs_look r qs hqs
    simp only [argPairOf, bind, Option.bind_eq_some_iff] at hp
    obtain ⟨⟨ty, op⟩, hl, hp⟩ := hp
    simp at hp; subst hp
    exact ⟨(ty, op) :: ts, by simp [List.mapM_cons, hl, h1], by simp⟩

theorem look_tys {st : LowerState} : ∀ (args : List VarId) (tos : List (LNIRType × Operand)),
    args.mapM st.lookupVar? = some tos → args.map (tyOf st.varTys) = tos.map fun t => some t.1
  | [], tos, h => by simp at h; subst h; rfl
  | a :: r, tos, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨p, hp, qs, hqs, rfl⟩ := h
    simp [lookupVar_ty hp, look_tys r qs hqs]

/-! ## Parameters -/

/-- Entering a join point: its parameters are bound to the phi registers of `uid`. -/
theorem jpParams_bind {φ na uid ntc nt nj} {σj : ExecState} {used : List Nat} (hnt : ntc ≤ nt) (hnj : uid < nj) :
    ∀ (ps : List Param) (vals : List Val) (ops : List Operand) (st : LowerState) (env env' : VarEnv) (σ : ExecState),
      hasNoDupNat (ps.map (·.id)) = true → (∀ u ∈ used, u ∉ ps.map (·.id)) →
      TysO φ (ps.map (·.ty)) vals (ops.map (evalOperand σj)) → ValsBelow na vals →
      bindParamList ps vals env = some env' →
      (∀ x ty op, st.lookupVar? x = some (ty, op) → ∃ v, env.lookup? x = some v ∧ VRel φ ty v (evalOperand σ op) ∧
          (OpOldJ ntc uid op ∨ ∃ pid ∈ used, op = .reg (jpPhiReg uid pid)) ∧ ∀ a, v = .ptr a → a < na) →
      EnvR φ na nt nj
        (ps.foldl (fun (s : LowerState) (p : Param) => s.bindVar p.id p.ty (.reg (jpPhiReg uid p.id))) st).lookupVar? env'
        (commitPhis σ ((ps.zip ops).map fun (p, op) => (jpPhiReg uid p.id, evalOperand σj op)))
  | [], vals, ops, st, env, env', σ, _, _, htl, _, hb, hinv => by
    cases ops <;> cases vals <;> simp [TysO] at htl
    simp [bindParamList] at hb
    subst hb
    intro x ty op hx
    obtain ⟨v, e1, e2, e4, e5⟩ := hinv x ty op hx
    refine ⟨v, e1, e2, ?_, e5⟩
    rcases e4 with hold | ⟨pid, -, rfl⟩
    · exact hold.mono hnt (Nat.le_of_lt hnj)
    · exact Or.inl ⟨_, rfl, Or.inr ⟨uid, pid, hnj, rfl⟩⟩
  | p :: ps, vals, ops, st, env, env', σ, hnd, hdisj, htl, hvb, hb, hinv => by
    cases ops with
    | nil => cases vals <;> simp [TysO] at htl
    | cons op ops =>
      cases vals with
      | nil => simp [TysO] at htl
      | cons v vals =>
        simp only [List.map_cons, hasNoDupNat, Bool.and_eq_true, Bool.not_eq_true'] at hnd
        obtain ⟨hvl, htl'⟩ := htl
        simp only [bindParamList] at hb
        simp only [List.foldl_cons, List.zip_cons_cons, List.map_cons, commitPhis]
        refine jpParams_bind (used := p.id :: used) hnt hnj ps vals ops
          (st.bindVar p.id p.ty (.reg (jpPhiReg uid p.id))) (env.bind p.id v) env'
          (bindReg σ (jpPhiReg uid p.id) (evalOperand σj op))
          hnd.2 ?_ htl' (fun x hx => hvb x (by simp [hx])) hb ?_
        · intro u hu
          rcases List.mem_cons.1 hu with rfl | hu
          · intro hm
            have hc := List.contains_iff_mem.2 hm
            rw [hnd.1] at hc
            cases hc
          · exact fun hm => hdisj u hu (List.mem_cons_of_mem _ hm)
        · intro x ty op' hx
          rw [lookupVar_bindVar] at hx
          by_cases hxp : x = p.id
          · simp only [hxp, ite_true, Option.some.injEq, Prod.mk.injEq] at hx
            obtain ⟨rfl, rfl⟩ := hx
            refine ⟨v, by simp [lookup_bind, hxp], ?_, Or.inr ⟨p.id, by simp, rfl⟩, hvb v (by simp)⟩
            simpa [evalOperand, lookupReg, bindReg, List.lookup] using hvl
          · simp only [hxp, ite_false] at hx
            obtain ⟨v0, e1, e2, e4, e5⟩ := hinv x ty op' hx
            refine ⟨v0, by simp [lookup_bind, hxp, e1], ?_, ?_, e5⟩
            · rcases e4 with hold | ⟨pid, hpid, rfl⟩
              · rw [evalOperand_bindReg_oldJ σ hold (fun r hr => jpPhiReg_freshJ hr p.id)]
                exact e2
              · have hnePid : pid ≠ p.id := fun e => hdisj pid hpid (by simp [e])
                have hneReg : jpPhiReg uid pid ≠ jpPhiReg uid p.id :=
                  fun e => hnePid (jpPhiReg_inj e).2
                have hbReg : (jpPhiReg uid pid == jpPhiReg uid p.id) = false :=
                  Bool.eq_false_iff.2 (fun e => hneReg (eq_of_beq e))
                simpa [evalOperand, lookupReg, bindReg, List.lookup, hbReg] using e2
            · rcases e4 with hold | ⟨pid, hpid, rfl⟩
              · exact Or.inl hold
              · exact Or.inr ⟨pid, List.mem_cons_of_mem _ hpid, rfl⟩

theorem commitPhis_mem : ∀ (l : List (RegName × LLVMVal)) (σ : ExecState), (commitPhis σ l).mem = σ.mem
  | [], _ => rfl
  | p :: l, σ => commitPhis_mem l (bindReg σ p.1 p.2)

/-- Phi registers of `uid` are not registers of earlier code. -/
theorem commitPhis_agree {uid ntc} : ∀ (l : List (Nat × LLVMVal)) (σ : ExecState),
    AgreeBelow ntc uid σ (commitPhis σ (l.map fun p => (jpPhiReg uid p.1, p.2)))
  | [], _ => AgreeBelow.refl _ _ _
  | p :: l, σ => by
    have h : AgreeBelow ntc uid σ (bindReg σ (jpPhiReg uid p.1) p.2) :=
      agree_bind (σ := σ) (fun _ hr => jpPhiReg_freshJ hr p.1) σ.mem
    exact AgreeBelow.trans h (commitPhis_agree l _) (Nat.le_refl _) (Nat.le_refl _)

theorem jpFold_ctx (uid : Nat) : ∀ (ps : List Param) (s : LowerState),
    let s' := ps.foldl (fun (a : LowerState) (p : Param) => a.bindVar p.id p.ty (.reg (jpPhiReg uid p.id))) s
    s'.activeJps = s.activeJps ∧ s'.varTys = ps.foldl (fun g p => (p.id, p.ty) :: g) s.varTys
  | [], _ => ⟨rfl, rfl⟩
  | p :: ps, s => jpFold_ctx uid ps (s.bindVar p.id p.ty (.reg (jpPhiReg uid p.id)))

/-- The parameters of a function. -/
theorem params_bind {φ na} : ∀ (ps : List Param) (vals : List Val) (lvs : List LLVMVal) (st : LowerState)
    (acc : List LLVMParam) (env env' : VarEnv) (σ : ExecState),
    TysO φ (ps.map (·.ty)) vals lvs → ValsBelow na vals → EnvR φ na st.nextTmp st.nextJpUid st.lookupVar? env σ →
    bindParamList ps vals env = some env' →
    ∃ ps' σ', (ps.foldl paramStep (st, acc)).2 = acc ++ ps' ∧ bindArgs σ ps' lvs = some σ' ∧ σ'.mem = σ.mem ∧
      EnvR φ na (ps.foldl paramStep (st, acc)).1.nextTmp (ps.foldl paramStep (st, acc)).1.nextJpUid
        (ps.foldl paramStep (st, acc)).1.lookupVar? env' σ' ∧
      (ps.foldl paramStep (st, acc)).1.varTys = ps.foldl (fun g p => (p.id, p.ty) :: g) st.varTys
  | [], vals, lvs, st, acc, env, env', σ, hA, _, hE, hb => by
    cases vals <;> cases lvs <;> simp [TysO] at hA
    simp [bindParamList] at hb; subst hb
    exact ⟨[], σ, by simp, rfl, rfl, hE, rfl⟩
  | p :: ps, vals, lvs, st, acc, env, env', σ, hA, hN, hE, hb => by
    cases vals with
    | nil => simp [TysO] at hA
    | cons v vs =>
      cases lvs with
      | nil => simp [TysO] at hA
      | cons a as =>
        obtain ⟨hv, hA'⟩ := hA
        have hE' : EnvR φ na (st.nextTmp + 1) st.nextJpUid
            (paramStep (st, acc) p).1.lookupVar? (env.bind p.id v) (bindReg σ (varReg p.id st.nextTmp) a) := by
          have h1 := (hE.mono (nt' := st.nextTmp + 1) (fun _ _ => rfl) (Nat.le_refl _) (Nat.le_succ _) (Nat.le_refl _)
            (agree_var (lv := a) p.id (Nat.le_refl st.nextTmp) σ.mem)).bind (d := p.id) (ty := p.ty) (v := v)
              (op := .reg (varReg p.id st.nextTmp)) (by rw [eval_bindReg_self]; exact hv) (opOld_var _ (Nat.lt_succ_self _))
              (hN v (by simp))
          have e : (paramStep (st, acc) p).1.lookupVar? = Look.set st.lookupVar? p.id p.ty (.reg (varReg p.id st.nextTmp)) := by
            funext x
            simp only [paramStep, LowerState.freshVarReg, lookupVar_bindVar, Look.set]
            rfl
          rw [e]; exact h1
        obtain ⟨ps', σ', h1, h2, h3, h4, h5⟩ := params_bind ps vs as (paramStep (st, acc) p).1 (paramStep (st, acc) p).2 _ env' _
          hA' (fun x hx => hN x (by simp [hx])) hE' hb
        refine ⟨{ name := varReg p.id st.nextTmp, ty := llvmTypeOfLNIR p.ty } :: ps', σ', ?_, ?_, h3, h4, h5⟩
        · simp only [List.foldl_cons]; refine h1.trans ?_; simp [paramStep, LowerState.freshVarReg]
        · simpa [bindArgs] using h2

/-! ## Join points -/

/-- Newest entry first, older entries with the same key removed. -/
theorem find_push {α : Type} (key : α → Nat) (a : α) (l : List α) (i : Nat) :
    (a :: l.filter (fun x => key x != key a)).find? (fun x => key x == i) =
      if i = key a then some a else l.find? (fun x => key x == i) := by
  by_cases h : i = key a
  · simp [h]
  · have hb : (key a == i) = false := by simp; exact fun e => h e.symm
    simp only [List.find?_cons, hb, h, ite_false]
    induction l with
    | nil => rfl
    | cons x l ih =>
      by_cases hx : key x = key a
      · have : (key x == i) = false := by simp; exact fun e => h (e ▸ hx)
        simp [hx, hb, ih]
      · simp only [List.filter_cons, bne_iff_ne, ne_eq, hx, not_false_eq_true, ite_true, List.find?_cons, ih]

structure Scope where
  J : JPEnv
  A : List (JoinPointId × Nat)
  Δ : JPTys
  nt : Nat
  nj : Nat

/-- The lowering of the body of join point `info`, if some jump goes there. -/
def BodyRec (F : Code → Prop) (rt : LLVMType) (cf : Nat) (st2 : LowerState) (info : JPInfo) (ntc : Nat) : Prop :=
  (incomingOf st2.allJps info.uid).isEmpty = false →
  ∃ stD infoD stAfter, JPTblG F (jpBodySt stD infoD) ∧ ntc ≤ stD.nextTmp ∧ info.uid < stD.nextJpUid ∧ JPCoreEq infoD info ∧
    lowerCodeCFG rt cf (jpLabel info.uid) [] [] (jpBodySt stD infoD) info.body = some stAfter ∧ DrainsTo F rt cf stAfter st2

/-- One join point in scope: `info` in the final table, its captured environment, and the scope of its body. -/
def JPOne (S : Sigs) (ret : LNIRType) (rt : LLVMType) (cf : Nat) (st2 : LowerState) (φ : AddrMap) (na : Nat) (σ : ExecState)
    (I : Scope → Prop) (s : Scope) (id : JoinPointId) (ptys : JoinPointId × List LNIRType) : Prop :=
  ∃ info ps capEnv capJps body Δc ntc, s.A.find? (·.1 == id) = some (id, info.uid) ∧
    s.J.find? (fun e => e.id == id) = some (.mk id ps capEnv capJps body) ∧
    info ∈ st2.allJps ∧ info.params = ps ∧ info.body = body ∧ ptys.2 = ps.map (·.ty) ∧
    rtCode S ret (ps.foldl (fun g p => (p.id, p.ty) :: g) info.capVars) Δc body = true ∧
    ntc ≤ s.nt ∧ info.uid < s.nj ∧
    (∀ stD : LowerState, stD.varTys = info.capVars → stD.varOps = info.capOps → EnvR φ na ntc info.uid stD.lookupVar? capEnv σ) ∧
    BodyRec (RtF S ret) rt cf st2 info ntc ∧
    I ⟨.mk id ps capEnv capJps body :: capJps.filter (fun e => e.id != id), info.capActiveJps, Δc, ntc, info.uid + 1⟩

def JPsRel (S : Sigs) (ret : LNIRType) (rt : LLVMType) (cf : Nat) (st2 : LowerState) (φ : AddrMap) (na : Nat) (σ : ExecState)
    (s : Scope) : Prop :=
  ∃ I : Scope → Prop, I s ∧ ∀ s', I s' → s'.nt ≤ s.nt ∧ s'.nj ≤ s.nj ∧
    ∀ id ptys, s'.Δ.find? (·.1 == id) = some ptys → JPOne S ret rt cf st2 φ na σ I s' id ptys

variable {S : Sigs} {ret : LNIRType} {rt : LLVMType} {cf : Nat} {st2 : LowerState}

theorem JPOne.mono {φ φ' na na' σ σ' I I' s s' id ptys} (h : JPOne S ret rt cf st2 φ na σ I s id ptys)
    (hφ : ∀ b, b < na → φ' b = φ b) (hna : na ≤ na') (hag : ∀ u, u < s.nj → AgreeBelow s.nt u σ σ')
    (hI : ∀ x, I x → I' x) (hA : s'.A.find? (·.1 == id) = s.A.find? (·.1 == id))
    (hJ : s'.J.find? (fun e => e.id == id) = s.J.find? (fun e => e.id == id)) (hnt : s.nt ≤ s'.nt) (hnj : s.nj ≤ s'.nj) :
    JPOne S ret rt cf st2 φ' na' σ' I' s' id ptys := by
  obtain ⟨info, ps, ce, cj, body, Δc, ntc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨info, ps, ce, cj, body, Δc, ntc, hA.trans h1, hJ.trans h2, h3, h4, h5, h6, h7, by omega, by omega,
    fun stD e1 e2 => ?_, h11, hI _ h12⟩
  exact (h10 stD e1 e2).mono hφ hna (Nat.le_refl _) (Nat.le_refl _)
    (fun r hr => hag info.uid h9 r (RegBelowJ.mono hr h8 (Nat.le_refl _)))

theorem JPsRel.mono {φ φ' na na' σ σ' s nt' nj'} (h : JPsRel S ret rt cf st2 φ na σ s)
    (hφ : ∀ b, b < na → φ' b = φ b) (hna : na ≤ na') (hag : ∀ u, u < s.nj → AgreeBelow s.nt u σ σ')
    (hnt : s.nt ≤ nt') (hnj : s.nj ≤ nj') : JPsRel S ret rt cf st2 φ' na' σ' { s with nt := nt', nj := nj' } := by
  obtain ⟨I, h0, h⟩ := h
  refine ⟨fun x => I x ∨ x = { s with nt := nt', nj := nj' }, Or.inr rfl, ?_⟩
  rintro s' (hs' | rfl)
  · obtain ⟨a, b, c⟩ := h s' hs'
    refine ⟨Nat.le_trans a hnt, Nat.le_trans b hnj, fun id p hp => ?_⟩
    exact (c id p hp).mono hφ hna (fun u hu r hr => hag u (by omega) r (RegBelowJ.mono hr a (Nat.le_refl _)))
      (fun _ => Or.inl) rfl rfl (Nat.le_refl _) (Nat.le_refl _)
  · refine ⟨Nat.le_refl _, Nat.le_refl _, fun id p hp => ?_⟩
    exact ((h s h0).2.2 id p hp).mono hφ hna hag (fun _ => Or.inl) rfl rfl hnt hnj

/-- No join point in scope. -/
theorem JPsRel.nil (φ na σ J A nt nj) : JPsRel S ret rt cf st2 φ na σ ⟨J, A, [], nt, nj⟩ :=
  ⟨fun x => x = ⟨J, A, [], nt, nj⟩, rfl, by rintro _ rfl; exact ⟨Nat.le_refl _, Nat.le_refl _, by simp⟩⟩

/-- Registering a join point. -/
theorem JPsRel.push {φ na σ J A Δ nt nj info id ps env body} (h : JPsRel S ret rt cf st2 φ na σ ⟨J, A, Δ, nt, nj⟩)
    (hi : info ∈ st2.allJps) (hu : info.uid = nj) (hp : info.params = ps) (hb : info.body = body)
    (hact : info.capActiveJps = (id, nj) :: A.filter (·.1 != id))
    (hc : rtCode S ret (ps.foldl (fun g p => (p.id, p.ty) :: g) info.capVars)
      ((id, ps.map (·.ty)) :: Δ.filter (·.1 != id)) body = true)
    (hE : ∀ stD : LowerState, stD.varTys = info.capVars → stD.varOps = info.capOps → EnvR φ na nt nj stD.lookupVar? env σ)
    (hR : BodyRec (RtF S ret) rt cf st2 info nt) :
    JPsRel S ret rt cf st2 φ na σ ⟨.mk id ps env J body :: J.filter (fun e => e.id != id), (id, nj) :: A.filter (·.1 != id),
      (id, ps.map (·.ty)) :: Δ.filter (·.1 != id), nt, nj + 1⟩ := by
  obtain ⟨I, h0, h⟩ := h
  let s1 : Scope := ⟨.mk id ps env J body :: J.filter (fun e => e.id != id), (id, nj) :: A.filter (·.1 != id),
      (id, ps.map (·.ty)) :: Δ.filter (·.1 != id), nt, nj + 1⟩
  have fA := fun i => find_push (·.1) (id, nj) A i
  have fΔ := fun i => find_push (·.1) (id, ps.map (·.ty)) Δ i
  have fJ := fun i => find_push JPEntry.id (.mk id ps env J body) J i
  refine ⟨fun x => I x ∨ x = s1, Or.inr rfl, ?_⟩
  rintro s' (hs' | rfl)
  · obtain ⟨a, b, c⟩ := h s' hs'
    refine ⟨a, Nat.le_succ_of_le b, fun i p hp => ?_⟩
    exact (c i p hp).mono (fun _ _ => rfl) (Nat.le_refl _) (fun _ _ => AgreeBelow.refl _ _ _)
      (fun _ => Or.inl) rfl rfl (Nat.le_refl _) (Nat.le_refl _)
  · refine ⟨Nat.le_refl _, Nat.le_refl _, fun i p hpp => ?_⟩
    have e1 := (fΔ i).symm.trans hpp
    by_cases hid : i = id
    · subst hid
      simp at e1; subst e1
      refine ⟨info, ps, env, J, body, _, nt, ?_, ?_, hi, hp, hb, rfl, hc, Nat.le_refl _, ?_, ?_, hR, ?_⟩
      · exact (fA i).trans (by simp [hu])
      · exact (fJ i).trans (by simp [JPEntry.id])
      · show info.uid < nj + 1; omega
      · rw [hu]; exact hE
      · right; rw [hact, hu]
    · rw [ite_eq_right hid] at e1
      refine ((h _ h0).2.2 i p e1).mono (fun _ _ => rfl) (Nat.le_refl _) (fun _ _ => AgreeBelow.refl _ _ _)
        (fun _ => Or.inl) ?_ ?_ (Nat.le_refl _) (Nat.le_succ _)
      · exact (fA i).trans (ite_eq_right hid)
      · exact (fJ i).trans (ite_eq_right hid)

end LeanNative.Proofs.Lowering.RtSim
