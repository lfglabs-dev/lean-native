import LeanNative.Proofs.Lowering.RtInstr

/-!
# What a run of lowered code has to show (`RtScope`)

`Sim` is the statement that the main induction proves for each piece of code. This file proves its cases for
branches and join points.
-/

namespace LeanNative.Proofs.Lowering.RtSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Backend.RuntimeAbi LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Passes.HeapRename

/-- How a function may end: it returns a value that LNIR0 allows, or it stopped at a call. -/
def Good (Rel : MemRel) (Stop : Prop) (ret : LNIRType) (φ : AddrMap) (h : Heap) (Q : Val → Heap → Prop) (out : CalleeRes) : Prop :=
  (∃ lv m v h' φ', out = .returned (some lv) m ∧ Q v h' ∧ After Rel φ h φ' h' m ∧ VRel φ' ret v lv ∧
    ∀ a, v = .ptr a → a < h'.nextAddr) ∨ (out = stopped ∧ Stop)

theorem After.trans {Rel φ h φ1 h1 m1 φ2 h2 m2} (a : After Rel φ h φ1 h1 m1) (b : After Rel φ1 h1 φ2 h2 m2) :
    After Rel φ h φ2 h2 m2 :=
  ⟨b.rel, Nat.le_trans a.next b.next, fun x hx => (b.keep x (Nat.lt_of_lt_of_le hx a.next)).trans (a.keep x hx)⟩

theorem Good.after {Rel Stop ret φ h φ1 h1 m1 Q out} (a : After Rel φ h φ1 h1 m1) (g : Good Rel Stop ret φ1 h1 Q out) :
    Good Rel Stop ret φ h Q out := by
  rcases g with ⟨lv, m, v, h', φ', e, q, b, r⟩ | g
  · exact Or.inl ⟨lv, m, v, h', φ', e, q, a.trans b, r⟩
  · exact Or.inr g

def lookOf (sv : TyEnv) (so : List (VarId × Operand)) : Look := ({ varTys := sv, varOps := so } : LowerState).lookupVar?

/-- The LLVM state `σ` represents the LNIR0 state, at a place in the code with the given names in scope. -/
structure At (S : Sigs) (ret : LNIRType) (cf : Nat) (st2 : LowerState) (Rel : MemRel) (φ : AddrMap) (h : Heap)
    (env : VarEnv) (jps : JPEnv) (Δ : JPTys) (sv : TyEnv) (so : List (VarId × Operand)) (sj : List (JoinPointId × Nat))
    (nt nj : Nat) (σ : ExecState) : Prop where
  env : EnvR φ h.nextAddr nt nj (lookOf sv so) env σ
  rel : Rel φ h σ.mem
  jps : JPsRel S ret (llvmTypeOfLNIR ret) cf st2 φ h.nextAddr σ ⟨jps, sj, Δ, nt, nj⟩

variable {mod_ : LLVMModule} {oracle : Oracle} {Stops : StopsAt} {Rel : MemRel} {S : Sigs} {ret : LNIRType}
  {cf : Nat} {st2 : LowerState}

/-- Going to a scope from which only earlier scopes can be reached. -/
theorem JPsRel.enter {rt φ na σ s} {I : Scope → Prop} (h0 : I s)
    (h : ∀ s', I s' → ∀ id ptys, s'.Δ.find? (·.1 == id) = some ptys → JPOne S ret rt cf st2 φ na σ I s' id ptys) :
    JPsRel S ret rt cf st2 φ na σ s := by
  refine ⟨fun x => I x ∧ x.nt ≤ s.nt ∧ x.nj ≤ s.nj, ⟨h0, Nat.le_refl _, Nat.le_refl _⟩, ?_⟩
  rintro s' ⟨hs, a, b⟩
  refine ⟨a, b, fun id ptys hp => ?_⟩
  obtain ⟨info, ps, ce, cj, body, Δc, ntc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h s' hs id ptys hp
  exact ⟨info, ps, ce, cj, body, Δc, ntc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    Nat.le_trans h8 a, Nat.le_trans h9 b⟩

theorem JPsRel.moved {φ h φ' h' σ σ' J A Δ nt nj nt' nj'}
    (hJ : JPsRel S ret (llvmTypeOfLNIR ret) cf st2 φ h.nextAddr σ ⟨J, A, Δ, nt, nj⟩)
    (m : Moved Rel φ h nt nj σ φ' h' σ') (ht : nt ≤ nt') (hj : nj ≤ nj') :
    JPsRel S ret (llvmTypeOfLNIR ret) cf st2 φ' h'.nextAddr σ' ⟨J, A, Δ, nt', nj'⟩ :=
  JPsRel.mono hJ m.keep m.next
    (fun _ hu r hr => m.agree r (RegBelowJ.mono hr (Nat.le_refl _) (Nat.le_of_lt hu))) ht hj

theorem At.moved {φ h φ' h' env jps Δ sv so sj nt nj nt' nj' σ σ'} (hA : At S ret cf st2 Rel φ h env jps Δ sv so sj nt nj σ)
    (m : Moved Rel φ h nt nj σ φ' h' σ') (ht : nt ≤ nt') (hj : nj ≤ nj') :
    At S ret cf st2 Rel φ' h' env jps Δ sv so sj nt' nj' σ' :=
  ⟨hA.env.moved m ht hj, m.rel, hA.jps.moved m ht hj⟩

/-- The lowered code of `c` does what LNIR0 says. -/
def Sim (mod_ : LLVMModule) (oracle : Oracle) (Stops : StopsAt) (Rel : MemRel) (S : Sigs) (env : VarEnv) (jps : JPEnv) (h : Heap)
    (c : Code) (Q : Val → Heap → Prop) : Prop :=
  ∀ ret cf st2 fn, FnOK (RtF S ret) (llvmTypeOfLNIR ret) cf st2 fn → ∀ Δ fuel lbl acc st st' φ σ,
    rtCode S ret st.varTys Δ c = true → lowerCodeCFG (llvmTypeOfLNIR ret) fuel lbl [] acc st c = some st' →
    JPTblG (RtF S ret) st → DrainsTo (RtF S ret) (llvmTypeOfLNIR ret) cf st' st2 →
    At S ret cf st2 Rel φ h env jps Δ st.varTys st.varOps st.activeJps st.nextTmp st.nextJpUid σ →
    Concl (Calls mod_ oracle) fn st' lbl acc σ (Good Rel (Stuck oracle Stops) ret φ h Q)

/-- Straight-line code that binds a variable, then the rest. -/
theorem Sim.bind {fn Δ n lbl acc st st1 st' φ h env jps σ d ty o ins k Q} {Qm : Val → Heap → Prop}
    (hF : FnOK (RtF S ret) (llvmTypeOfLNIR ret) cf st2 fn) (hB : LineB st st1 d ty o)
    (hl : lowerCodeCFG (llvmTypeOfLNIR ret) n lbl [] (acc ++ ins) st1 k = some st')
    (hc : rtCode S ret ((d, ty) :: st.varTys) Δ k = true) (hT : JPTblG (RtF S ret) st)
    (hD : DrainsTo (RtF S ret) (llvmTypeOfLNIR ret) cf st' st2)
    (hA : At S ret cf st2 Rel φ h env jps Δ st.varTys st.varOps st.activeJps st.nextTmp st.nextJpUid σ)
    (hs : Step (Calls mod_ oracle) (Stuck oracle Stops) σ ins
      (BindsTo Rel φ h st.nextTmp st.nextJpUid σ st1.nextTmp ty o Qm))
    (hk : ∀ v h', Qm v h' → Sim mod_ oracle Stops Rel S (env.bind d v) jps h' k Q) :
    Concl (Calls mod_ oracle) fn st' lbl acc σ (Good Rel (Stuck oracle Stops) ret φ h Q) := by
  refine Concl.step (hF.cfg _ _ _ _ _ _ (hB.toLine.tbl hT) ⟨_, _, hc⟩ hl) hs (fun h => Or.inr ⟨rfl, h⟩) ?_
  intro σ' hb
  obtain ⟨φ', v, h', q, m, he⟩ := hb.env hA.env hB.nt d
  refine (hk v h' q ret cf st2 fn hF Δ n lbl (acc ++ ins) st1 st' φ' σ' (by rw [hB.tys]; exact hc) hl
    (hB.toLine.tbl hT) hD ⟨?_, m.rel, ?_⟩).mono (fun _ g => g.after m.toAfter)
  · have e : lookOf st1.varTys st1.varOps = Look.set (lookOf st.varTys st.varOps) d ty o := funext hB.lookup
    rw [e, hB.nj]; exact he
  · rw [hB.act, hB.nj]
    exact hA.jps.moved m hB.nt (Nat.le_refl _)

/-- Straight-line code that binds nothing, then the rest. -/
theorem Sim.next {fn Δ n lbl acc st st1 st' φ h h' env jps σ ins k Q}
    (hF : FnOK (RtF S ret) (llvmTypeOfLNIR ret) cf st2 fn) (hB : LineN st st1)
    (hl : lowerCodeCFG (llvmTypeOfLNIR ret) n lbl [] (acc ++ ins) st1 k = some st')
    (hc : rtCode S ret st.varTys Δ k = true) (hT : JPTblG (RtF S ret) st)
    (hD : DrainsTo (RtF S ret) (llvmTypeOfLNIR ret) cf st' st2)
    (hA : At S ret cf st2 Rel φ h env jps Δ st.varTys st.varOps st.activeJps st.nextTmp st.nextJpUid σ)
    (hs : Step (Calls mod_ oracle) (Stuck oracle Stops) σ ins
      fun σ' => ∃ φ', Moved Rel φ h st.nextTmp st.nextJpUid σ φ' h' σ')
    (hk : Sim mod_ oracle Stops Rel S env jps h' k Q) :
    Concl (Calls mod_ oracle) fn st' lbl acc σ (Good Rel (Stuck oracle Stops) ret φ h Q) := by
  refine Concl.step (hF.cfg _ _ _ _ _ _ (hB.toLine.tbl hT) ⟨_, _, hc⟩ hl) hs (fun h => Or.inr ⟨rfl, h⟩) ?_
  rintro σ' ⟨φ', m⟩
  refine (hk ret cf st2 fn hF Δ n lbl (acc ++ ins) st1 st' φ' σ' (by rw [hB.tys]; exact hc) hl
    (hB.toLine.tbl hT) hD ?_).mono (fun _ g => g.after m.toAfter)
  rw [hB.tys, hB.ops, hB.act, hB.nj]
  exact hA.moved m hB.nt (Nat.le_refl _)

/-! ## Branches -/

/-- After the comparison, in either branch. -/
theorem At.cmp {φ h env jps Δ sv so sj nt nj nt' nj' σ lv lbl} (hA : At S ret cf st2 Rel φ h env jps Δ sv so sj nt nj σ)
    (ht : nt ≤ nt') (hj : nj ≤ nj') :
    At S ret cf st2 Rel φ h env jps Δ sv so sj nt' nj' { bindReg σ (tmpReg nt) lv with prevBlock := some lbl } :=
  hA.moved ⟨⟨hA.rel, Nat.le_refl _, fun _ _ => rfl⟩, fun r hr => agree_tmp (Nat.le_refl nt) σ.mem r hr⟩ ht hj

theorem eval_cmp {nt nj o σ lv lbl} (ho : OpOldJ nt nj o) :
    evalOperand { bindReg σ (tmpReg nt) lv with prevBlock := some lbl } o = evalOperand σ o :=
  evalOperand_agreeBelow ho (fun r hr => agree_tmp (Nat.le_refl nt) σ.mem r hr)

theorem wAlts_sim {fn Δ sv so sj s o φ h env env' jps branch Q bv} {d? : Option Code} (hn : s.clamp bv = bv)
    (hF : FnOK (RtF S ret) (llvmTypeOfLNIR ret) cf st2 fn)
    (hd : ∀ c, d? = some c → rtCode S ret sv Δ c = true) (hk : Sim mod_ oracle Stops Rel S env' jps h branch Q) :
    ∀ alts rem lbl ins cur st' σ, wAlts (rtCode S ret sv Δ) alts = true →
      lowerCodeCFG.emitScalarAlts (llvmTypeOfLNIR ret) d? o sv so sj s (intWidthOfScalar s) rem lbl [] ins cur alts = some st' →
      JPTblG (RtF S ret) cur → DrainsTo (RtF S ret) (llvmTypeOfLNIR ret) cf st' st2 →
      matchCases (.word s bv) h env alts d? = some (env', branch) →
      At S ret cf st2 Rel φ h env jps Δ sv so sj cur.nextTmp cur.nextJpUid σ → OpOldJ cur.nextTmp cur.nextJpUid o →
      ValLL (.scalar s) (.word s bv) (evalOperand σ o) →
      Concl (Calls mod_ oracle) fn st' lbl ins σ (Good Rel (Stuck oracle Stops) ret φ h Q)
  | [], rem, lbl, ins, cur, st', σ, _, hl, hT, hD, hm, hA, _, _ => by
    cases rem with
    | zero => simp [lowerCodeCFG.emitScalarAlts] at hl
    | succ rf =>
      cases hdd : d? with
      | none => simp [matchCases, hdd] at hm
      | some dc =>
        simp only [lowerCodeCFG.emitScalarAlts, hdd] at hl
        simp only [matchCases, hdd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact hk ret cf st2 fn hF Δ rf lbl ins { cur with varTys := sv, varOps := so, activeJps := sj } st' φ σ
          (hd _ hdd) hl hT hD hA
  | .ctorAlt .. :: _, _, _, _, _, _, _, ha, _, _, _, _, _, _, _ => by simp [wAlts] at ha
  | .litAlt l b :: more, rem, lbl, ins, cur, st', σ, ha, hl, hT, hD, hm, hA, ho, hv => by
    cases rem with
    | zero => simp [lowerCodeCFG.emitScalarAlts] at hl
    | succ rf =>
      obtain ⟨lb, s5, rfl, h5, h6⟩ := emitW_cons hl
      simp only [wAlts, Bool.and_eq_true] at ha
      have hT0 : JPTblG (RtF S ret) (cmpSt cur (cmpBlk cur lbl ins (.int (intWidthOfScalar s)) o (constWordOp s lb)) sv so sj) :=
        cmpSt_tbl hT
      have g5 := hF.cfg _ _ _ _ _ _ hT0 ⟨_, _, ha.1⟩ h5
      have g6 := wAlts_cfg (N := rf) (fun c hc => ⟨_, _, hc⟩) (fun rf _ lbl acc st c st' h1 h2 h3 => hF.cfg _ _ _ _ _ _ h1 h2 h3)
        (fun c hc => ⟨_, _, hd c hc⟩) more rf _ _ _ _ (Nat.le_refl _) g5.tbl ha.2 h6
      refine Concl.cmp (b := evalLit (Lit.word s lb).normalized == Val.word s bv) (Stop := Stuck oracle Stops) hF hD g5 g6
        (fun R => cases_cmp R σ _ lb bv o hn (hv.2.trans (by rw [BitVec.ofNat_toNat]; rfl))) (fun h => Or.inr ⟨rfl, h⟩) ?_
      simp only [matchCases] at hm
      dsimp only
      split
      · rename_i hb
        rw [ite_eq_left hb] at hm
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact hk ret cf st2 fn hF Δ rf _ [] _ s5 φ _ ha.1 h5 hT0
          (DrainsTo.of_cfgStep rfl rfl (Nat.le_refl _) (Nat.le_refl _) rfl rfl g6 hD) (hA.cmp (Nat.le_succ _) (Nat.le_refl _))
      · rename_i hb
        rw [ite_eq_right hb] at hm
        have e1 : cur.nextTmp ≤ s5.nextTmp := Nat.le_trans (Nat.le_succ _) g5.1
        have e2 : cur.nextJpUid ≤ s5.nextJpUid := g5.2.2.1
        refine wAlts_sim hn hF hd hk more rf _ [] s5 st' _ ha.2 h6 g5.tbl hD hm (hA.cmp e1 e2) (ho.mono e1 e2) ?_
        rw [eval_cmp ho]; exact hv

/-- A match without a default branch finds a tag that the emitted tests can tell apart. -/
theorem match_tag_lt {rt o sv so sj r1 r2 r3 p v h env r t} (ht : scrutTag h v = some t) : ∀ alts rem lbl ins cur st',
    oAlts p alts = true → lowerCodeCFG.emitObjAlts rt none o sv so sj r1 r2 r3 rem lbl [] ins cur alts = some st' →
    matchCases v h env alts none = some r → t < 245
  | [], _, _, _, _, _, _, _, hm => by simp [matchCases] at hm
  | .litAlt .. :: _, _, _, _, _, _, ha, _, _ => by simp [oAlts] at ha
  | .ctorAlt _ (_ :: _) _ _ :: _, _, _, _, _, _, ha, _, _ => by simp [oAlts] at ha
  | .ctorAlt _ [] (_ :: _) _ :: _, _, _, _, _, _, ha, _, _ => by simp [oAlts] at ha
  | .ctorAlt tg [] [] b :: more, rem, lbl, ins, cur, st', ha, hl, hm => by
    cases rem with
    | zero => simp [lowerCodeCFG.emitObjAlts] at hl
    | succ rf =>
      obtain ⟨s5, hg, -, h6⟩ := emitO_cons hl
      simp only [oAlts, Bool.and_eq_true] at ha
      obtain ⟨t', e, hc⟩ := matchCases_ctor hm
      rw [ht] at e; cases e
      rcases hc with ⟨rfl, -⟩ | ⟨-, hm⟩
      · exact hg
      · exact match_tag_lt ht more _ _ _ _ _ ha.2 h6 hm

theorem oAlts_sim {fn Δ sv so sj o r1 r2 r3 φ h env env' jps branch Q v t}
    (hF : FnOK (RtF S ret) (llvmTypeOfLNIR ret) cf st2 fn) (hk : Sim mod_ oracle Stops Rel S env' jps h branch Q)
    (ht : scrutTag h v = some t) (ht' : t < 245) :
    ∀ alts rem lbl ins cur st' σ, oAlts (rtCode S ret sv Δ) alts = true →
      lowerCodeCFG.emitObjAlts (llvmTypeOfLNIR ret) none o sv so sj r1 r2 r3 rem lbl [] ins cur alts = some st' →
      JPTblG (RtF S ret) cur → DrainsTo (RtF S ret) (llvmTypeOfLNIR ret) cf st' st2 →
      matchCases v h env alts none = some (env', branch) →
      At S ret cf st2 Rel φ h env jps Δ sv so sj cur.nextTmp cur.nextJpUid σ → OpOldJ cur.nextTmp cur.nextJpUid (.reg r3) →
      evalOperand σ (.reg r3) = .bits .i32 (BitVec.ofNat 32 t) →
      Concl (Calls mod_ oracle) fn st' lbl ins σ (Good Rel (Stuck oracle Stops) ret φ h Q)
  | [], _, _, _, _, _, _, _, _, _, _, hm, _, _, _ => by simp [matchCases] at hm
  | .litAlt .. :: _, _, _, _, _, _, _, ha, _, _, _, _, _, _, _ => by simp [oAlts] at ha
  | .ctorAlt _ (_ :: _) _ _ :: _, _, _, _, _, _, _, ha, _, _, _, _, _, _, _ => by simp [oAlts] at ha
  | .ctorAlt _ [] (_ :: _) _ :: _, _, _, _, _, _, _, ha, _, _, _, _, _, _, _ => by simp [oAlts] at ha
  | .ctorAlt tg [] [] b :: more, rem, lbl, ins, cur, st', σ, ha, hl, hT, hD, hm, hA, ho, hv => by
    cases rem with
    | zero => simp [lowerCodeCFG.emitObjAlts] at hl
    | succ rf =>
      obtain ⟨s5, hg, h5, h6⟩ := emitO_cons hl
      simp only [oAlts, Bool.and_eq_true] at ha
      have hT0 : JPTblG (RtF S ret) (cmpSt cur (cmpBlk cur lbl ins (.int .i32) (.reg r3) (.constInt .i32 (BitVec.ofNat 32 tg))) sv so sj) :=
        cmpSt_tbl hT
      have g5 := hF.cfg _ _ _ _ _ _ hT0 ⟨_, _, ha.1⟩ h5
      have g6 := oAlts_cfg (N := rf) (d? := none) (fun c hc => ⟨_, _, hc⟩)
        (fun rf _ lbl acc st c st' h1 h2 h3 => hF.cfg _ _ _ _ _ _ h1 h2 h3)
        (by simp) more rf _ _ _ _ (Nat.le_refl _) g5.tbl ha.2 h6
      obtain ⟨t', e, hc⟩ := matchCases_ctor hm
      rw [ht] at e; cases e
      refine Concl.cmp (b := t == tg) (Stop := Stuck oracle Stops) hF hD g5 g6
        (fun R => tag_cmp R hv ht' hg) (fun h => Or.inr ⟨rfl, h⟩) ?_
      dsimp only
      split
      · rename_i hb
        have hb := eq_of_beq hb
        rcases hc with ⟨-, e⟩ | ⟨hn, -⟩
        · simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact hk ret cf st2 fn hF Δ rf _ [] _ s5 φ _ ha.1 h5 hT0
            (DrainsTo.of_cfgStep rfl rfl (Nat.le_refl _) (Nat.le_refl _) rfl rfl g6 hD) (hA.cmp (Nat.le_succ _) (Nat.le_refl _))
        · exact absurd hb hn
      · rename_i hb
        rcases hc with ⟨e, -⟩ | ⟨-, hm⟩
        · exact absurd (beq_iff_eq.2 e) hb
        · have e1 : cur.nextTmp ≤ s5.nextTmp := Nat.le_trans (Nat.le_succ _) g5.1
          have e2 : cur.nextJpUid ≤ s5.nextJpUid := g5.2.2.1
          refine oAlts_sim hF hk ht ht' more rf _ [] s5 st' _ ha.2 h6 g5.tbl hD hm (hA.cmp e1 e2) (ho.mono e1 e2) ?_
          rw [eval_cmp ho]; exact hv

/-! ## Join points -/

theorem registerJP_inv {st st1 : LowerState} {id ps body} (hr : st.registerJP id ps body = some st1) :
    ∃ info ∈ st1.allJps, info.uid = st.nextJpUid ∧ info.params = ps ∧ info.body = body ∧ info.capVars = st.varTys ∧
      info.capOps = st.varOps ∧ info.capActiveJps = (id, st.nextJpUid) :: st.activeJps.filter (·.1 != id) ∧
      st1.activeJps = (id, st.nextJpUid) :: st.activeJps.filter (·.1 != id) ∧ st1.varTys = st.varTys ∧
      st1.varOps = st.varOps ∧ hasNoDupNat (ps.map (·.id)) = true := by
  unfold LowerState.registerJP at hr
  split at hr
  · cases hr
  · rename_i hnd
    simp only [Option.some.injEq] at hr; subst hr
    exact ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simpa using hnd⟩

/-- The state in which the parameters of a join point are bound. -/
abbrev bodyStart (st : LowerState) (info : JPInfo) : LowerState :=
  { st with allJps := st.allJps.map (fun j => if j.uid == info.uid then { j with elaborated := true } else j),
            varTys := info.capVars, varOps := info.capOps, activeJps := info.capActiveJps,
            countdownUid := countdownWatch st.fastArmUid info }

theorem jpBodySt_tbl {F : Code → Prop} {st : LowerState} (info : JPInfo) (h : JPTblG F st) : JPTblG F (jpBodySt st info) := by
  have fp := jpParamsFold_pres info.uid info.params
    { st with allJps := st.allJps.map (fun j => if j.uid == info.uid then { j with elaborated := true } else j),
              varTys := info.capVars, varOps := info.capOps, activeJps := info.capActiveJps,
              countdownUid := countdownWatch st.fastArmUid info }
  have e1 : (jpBodySt st info).allJps = _ := fp.1
  have e2 : (jpBodySt st info).nextJpUid = st.nextJpUid := fp.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · rw [e1, e2, List.map_map, ← h.1]
    exact List.map_congr_left fun j _ => by dsimp only [Function.comp]; split <;> rfl
  · intro j' hj'
    rw [e1] at hj'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
    have := h.2 j hj
    split <;> exact this

/-- The body of a registered join point is lowered later, if something jumps there. -/
theorem bodyRec_of {F : Code → Prop} {rt} {st1 : LowerState} {info info2 : JPInfo} (HF : CfgOK F rt)
    (hD : DrainsTo F rt cf st1 st2) (hi : info ∈ st1.allJps) (he : info.elaborated = false) (hu : info.uid < st1.nextJpUid)
    (hc : JPCoreEq info2 info) {ntc} (hn : ntc ≤ st1.nextTmp) : BodyRec F rt cf st2 info2 ntc := by
  intro hne
  obtain ⟨stTop, topB, t1, t2, -, -, -, -, hold, hwf, hd⟩ := hD
  obtain ⟨jT, hjT, cT, eT⟩ := hold info hi
  obtain ⟨rem, stD, infoD, stA, w1, w2, w3, -, -, w4, w5, w6, w7⟩ := drain_elaborates_of_false HF topB hwf hd hjT (eT.trans he)
    (by rw [cT.1, ← hc.1]; exact hne)
  refine ⟨stD, infoD, stA, jpBodySt_tbl _ w1.1, by omega, by rw [hc.1]; omega, ?_, ?_, .of_direct w6 w7⟩
  · have h := w4.trans cT
    exact ⟨h.1.trans hc.1.symm, h.2.1.trans hc.2.1.symm, h.2.2.1.trans hc.2.2.1.symm, h.2.2.2.1.trans hc.2.2.2.1.symm,
      h.2.2.2.2.1.trans hc.2.2.2.2.1.symm, h.2.2.2.2.2.1.trans hc.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.trans hc.2.2.2.2.2.2.symm⟩
  · rw [hc.1, hc.2.2.2.1, ← cT.1, ← cT.2.2.2.1]; exact w5

theorem jp_sim {fn Δ n lbl acc st st' φ h env jps σ id ps body k Q}
    (hk : Sim mod_ oracle Stops Rel S env (.mk id ps env jps body :: jps.filter (fun e => e.id != id)) h k Q)
    (hF : FnOK (RtF S ret) (llvmTypeOfLNIR ret) cf st2 fn)
    (hc : rtCode S ret st.varTys Δ (.jp id ps body k) = true)
    (hl : lowerCodeCFG (llvmTypeOfLNIR ret) (n + 1) lbl [] acc st (.jp id ps body k) = some st')
    (hT : JPTblG (RtF S ret) st) (hD : DrainsTo (RtF S ret) (llvmTypeOfLNIR ret) cf st' st2)
    (hA : At S ret cf st2 Rel φ h env jps Δ st.varTys st.varOps st.activeJps st.nextTmp st.nextJpUid σ) :
    Concl (Calls mod_ oracle) fn st' lbl acc σ (Good Rel (Stuck oracle Stops) ret φ h Q) := by
  simp only [rtCode, Bool.and_eq_true] at hc
  simp only [lowerCodeCFG, bind, Option.bind_eq_some_iff] at hl
  obtain ⟨st1, hr, hl⟩ := hl
  obtain ⟨t1, t2, -, -, t5, -, -, -, t9, -⟩ := registerJP_step hT ⟨_, _, hc.1⟩ hr
  obtain ⟨info, hi, e1, e2, e3, e4, e5, e6, e7, e8, e9, -⟩ := registerJP_inv hr
  have hs := hF.cfg _ _ _ _ _ _ t1 ⟨_, _, hc.2⟩ hl
  have hD1 : DrainsTo (RtF S ret) (llvmTypeOfLNIR ret) cf st1 st2 :=
    .of_cfgStep rfl rfl (Nat.le_refl _) (Nat.le_refl _) rfl rfl hs hD
  obtain ⟨info2, hi2, hc2⟩ := (hD1.sub_st2 hF.cfg).2.2 info hi
  refine hk ret cf st2 fn hF _ n lbl acc st1 st' φ σ (by rw [e8]; exact hc.2) hl t1 hD ⟨?_, hA.rel, ?_⟩
  · rw [e8, e9, t2, t5]
    exact hA.env.mono (fun _ _ => rfl) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_succ _) (AgreeBelow.refl _ _ _)
  · rw [e7, t2, t5]
    refine hA.jps.push hi2 (hc2.1.trans e1) (hc2.2.2.1.trans e2) (hc2.2.2.2.1.trans e3) (hc2.2.2.2.2.2.2.trans e6) ?_ ?_ ?_
    · rw [hc2.2.2.2.2.1, e4]; exact hc.1
    · intro stD h1 h2
      have : stD.lookupVar? = lookOf st.varTys st.varOps := by
        funext x; simp only [lookOf, LowerState.lookupVar?, h1, h2, hc2.2.2.2.2.1, hc2.2.2.2.2.2.1, e4, e5]
      rw [this]; exact hA.env
    · exact bodyRec_of hF.cfg hD1 hi (t9 info hi (by omega)) (by omega) hc2 (by omega)

theorem zipArgs {L : Look} : ∀ (ps : List Param) (args : List VarId) (ops : List Operand), ps.length = args.length →
    ((ps.zip args).mapM fun (p, v) => do
      let (vTy, op) ← L v
      if llvmTypeOfLNIR vTy == llvmTypeOfLNIR p.ty then some op else none) = some ops →
    ∃ tos, args.mapM L = some tos ∧ ops = tos.map (·.2)
  | [], [], ops, _, h => by simp at h; subst h; exact ⟨[], rfl, rfl⟩
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | p :: ps, a :: as, ops, hlen, h => by
    simp only [List.zip_cons_cons, List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨op, ⟨⟨ty, op'⟩, h1, h2⟩, os, h3, rfl⟩ := h
    obtain ⟨ts, i1, rfl⟩ := zipArgs ps as os (by simpa using hlen) h3
    split at h2
    · simp only [Option.some.injEq] at h2; subst h2
      exact ⟨(ty, op') :: ts, by simp [List.mapM_cons, h1, i1], rfl⟩
    · cases h2

theorem find_map_uid {f : JPInfo → JPInfo} (hf : ∀ j, (f j).uid = j.uid) : ∀ (jps : List JPInfo) (u : Nat),
    (jps.map f).find? (·.uid == u) = (jps.find? (·.uid == u)).map f
  | [], _ => rfl
  | j :: js, u => by
    simp only [List.map_cons, List.find?_cons, hf]
    split
    · rfl
    · exact find_map_uid hf js u

theorem recordJump_inv {st st1 : LowerState} {id lbl args tl u} (ha : st.activeJps.find? (·.1 == id) = some (id, u))
    (hr : st.recordJump id lbl args = some (tl, st1)) :
    ∃ tos, args.mapM st.lookupVar? = some tos ∧ (lbl, tos.map (·.2)) ∈ incomingOf st1.allJps u ∧ tl = jpLabel u := by
  unfold LowerState.recordJump at hr
  simp only [bind, ha, Option.bind_some, Option.bind_eq_some_iff] at hr
  obtain ⟨info, hf, hr⟩ := hr
  split at hr
  · cases hr
  · rename_i hlen
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨ops, ho, rfl, rfl⟩ := hr
    obtain ⟨tos, h1, rfl⟩ := zipArgs info.params args ops (by simpa using hlen) ho
    refine ⟨tos, h1, ?_, rfl⟩
    have hu : (info.uid == u) = true := by simpa using List.find?_some hf
    unfold incomingOf
    have := find_map_uid (f := fun j => if j.uid == u then
        { j with
          incoming := j.incoming ++ [(lbl, tos.map (·.2))]
          backedge := if st.countdownUid == some u then j.backedge ++ [lbl] else j.backedge }
      else j) (fun j => by split <;> rfl) st.allJps u
    rw [this, hf]
    simp only [Option.map_some, hu, ite_true]
    exact List.mem_append_right _ (List.mem_singleton.2 rfl)

theorem jmp_sim {fn Δ n lbl acc st st' φ h env env' jps σ id args vals ps capEnv capJps body Q}
    (hv : args.mapM env.lookup? = some vals)
    (hj : jps.find? (fun e => e.id == id) = some (.mk id ps capEnv capJps body))
    (hb : bindParamList ps vals capEnv = some env')
    (hk : Sim mod_ oracle Stops Rel S env' (.mk id ps capEnv capJps body :: capJps.filter (fun e => e.id != id)) h body Q)
    (hF : FnOK (RtF S ret) (llvmTypeOfLNIR ret) cf st2 fn)
    (hc : rtCode S ret st.varTys Δ (.jmp id args) = true)
    (hl : lowerCodeCFG (llvmTypeOfLNIR ret) (n + 1) lbl [] acc st (.jmp id args) = some st')
    (hD : DrainsTo (RtF S ret) (llvmTypeOfLNIR ret) cf st' st2)
    (hA : At S ret cf st2 Rel φ h env jps Δ st.varTys st.varOps st.activeJps st.nextTmp st.nextJpUid σ) :
    Concl (Calls mod_ oracle) fn st' lbl acc σ (Good Rel (Stuck oracle Stops) ret φ h Q) := by
  simp only [rtCode] at hc
  split at hc
  · rename_i id' ptys hf
    simp only [decide_eq_true_eq] at hc
    simp only [lowerCodeCFG, bind, Option.bind_eq_some_iff] at hl
    obtain ⟨⟨tl, st1⟩, hr, hl⟩ := hl
    simp only [Option.some.injEq] at hl; subst hl
    obtain ⟨I, hI, hJ⟩ := hA.jps
    obtain ⟨info, ps0, ce0, cj0, b0, Δc, ntc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := (hJ _ hI).2.2 id _ hf
    dsimp only at h1 h2 h6 h8 h9
    rw [hj] at h2
    simp only [Option.some.injEq, JPEntry.mk.injEq, true_and] at h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
    obtain ⟨tos, g1, g2, rfl⟩ := recordJump_inv h1 hr
    have hsub := hD.sub_st2 hF.cfg
    have hin : (lbl, tos.map (·.2)) ∈ info.incoming := by
      have := hsub.2.1 info.uid _ g2
      simpa only [incomingOf, (find_uid_of_mem hF.wf.1.1 h3).1] using this
    obtain ⟨stD, infoD, stA, k1, k2, k3, k4, k5, k6⟩ := h11 (by
      simp only [incomingOf, (find_uid_of_mem hF.wf.1.1 h3).1]
      cases hi : info.incoming with
      | nil => rw [hi] at hin; simp at hin
      | cons => rfl)
    obtain ⟨a1, a2, a3⟩ := args_rel (L := st.lookupVar?) hA.env args vals tos hv g1
    have hty : tos.map (·.1) = ps.map (·.ty) := by
      rw [← h6]
      have : (tos.map (·.1)).map some = ptys.map some := by
        rw [← hc, look_tys args tos g1, List.map_map]; rfl
      exact List.map_inj_right (fun _ _ e => Option.some.inj e) |>.1 this
    have hops : ∀ op ∈ tos.map (·.2), OpOldJ st.nextTmp st.nextJpUid op := by
      intro op hop
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hop
      exact a3 t ht
    have hlen : info.params.length = (tos.map (·.2)).length := by
      have := congrArg List.length hty
      rw [h4]; simpa using this.symm
    let σ0 : ExecState := { σ with prevBlock := some lbl }
    let σ1 := commitPhis σ0 ((ps.zip (tos.map (·.2))).map fun (p, op) => (jpPhiReg info.uid p.id, evalOperand σ op))
    have hmem : σ1.mem = σ.mem := commitPhis_mem _ _
    have hag : AgreeBelow ntc info.uid σ σ1 := by
      have := commitPhis_agree (uid := info.uid) (ntc := ntc)
        ((ps.zip (tos.map (·.2))).map fun (p, op) => (p.id, evalOperand σ op)) σ0
      rw [List.map_map] at this
      exact this
    have fp := jpParamsFold_pres infoD.uid infoD.params
      (bodyStart stD infoD)
    have ft : (jpBodySt stD infoD).nextTmp = stD.nextTmp := fp.2.2.1
    have fj : (jpBodySt stD infoD).nextJpUid = stD.nextJpUid := fp.2.2.2.2.1
    have fc := jpFold_ctx infoD.uid infoD.params
      (bodyStart stD infoD)
    have fv : (jpBodySt stD infoD).varTys = ps.foldl (fun g p => (p.id, p.ty) :: g) info.capVars := by
      refine Eq.trans fc.2 ?_
      dsimp only
      rw [k4.2.2.1, h4, k4.2.2.2.2.1]
    have fa : (jpBodySt stD infoD).activeJps = info.capActiveJps := Eq.trans fc.1 k4.2.2.2.2.2.2
    have hnd : hasNoDupNat (ps.map (·.id)) = true := by rw [← h4]; exact (hF.wf.1.2 info h3).1
    have hE : EnvR φ h.nextAddr stD.nextTmp stD.nextJpUid (jpBodySt stD infoD).lookupVar? env' σ1 := by
      have := jpParams_bind (φ := φ) (na := h.nextAddr) (uid := info.uid) (ntc := ntc) (nt := stD.nextTmp) (nj := stD.nextJpUid)
        (σj := σ) (used := []) k2 k3 ps vals (tos.map (·.2))
        (bodyStart stD infoD) capEnv env' σ0 hnd (by simp)
        (by rw [← hty, List.map_map]; exact a1) a2 hb
        (fun x ty op hx => by
          obtain ⟨v, i1, i2, i3, i4⟩ := h10 _ k4.2.2.2.2.1 k4.2.2.2.2.2.1 x ty op hx
          exact ⟨v, i1, by rw [evalOperand_agreeBelow (σ1 := σ) (σ2 := σ0) i3 (fun _ _ => rfl)]; exact i2, Or.inl i3, i4⟩)
      have e : jpBodySt stD infoD = ps.foldl (fun (s : LowerState) (p : Param) => s.bindVar p.id p.ty (.reg (jpPhiReg info.uid p.id)))
          (bodyStart stD infoD) := by
        rw [← k4.1, ← h4, ← k4.2.2.1]; rfl
      rw [e]; exact this
    obtain ⟨b, b1, b2, b3, r, b4, b5⟩ := hk ret cf st2 fn hF Δc cf (jpLabel info.uid) [] (jpBodySt stD infoD) stA φ σ1
      (by rw [fv]; exact h7) (by rw [← h5]; exact k5) k1 k6 ⟨by rw [ft, fj]; exact hE, by rw [hmem]; exact hA.rel, by
        rw [ft, fj, fa]
        exact JPsRel.mono (s := ⟨_, info.capActiveJps, Δc, ntc, info.uid + 1⟩) (JPsRel.enter h12 fun s' hs => (hJ s' hs).2.2) (fun _ _ => rfl) (Nat.le_refl _)
          (fun u hu r hr => hag r (RegBelowJ.mono hr (Nat.le_refl _) (Nat.le_of_lt_succ hu))) k2 k3⟩
    simp only [List.nil_append] at b4
    subst b4
    obtain ⟨c1, c2⟩ := hF.join b ((k6.sub_st2 hF.cfg).1 b b1) info h3 b2
    have c1 : ∀ l, b.label = l → findBlock fn l = some { b with phis := jpPhisOf info } := by
      intro l e; subst e; exact c1
    refine ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), rfl, rfl, [], (List.append_nil _).symm, ?_⟩
    refine Ends.br (c1 _ b2) (Ends.phis b3 ?_)
    rw [show ({ σ with prevBlock := some lbl } : ExecState).prevBlock = some lbl from rfl,
      evalPhis_jpPhisOf σ c2 hin hlen hops, h4]
    exact b5
  · cases hc

end LeanNative.Proofs.Lowering.RtSim
