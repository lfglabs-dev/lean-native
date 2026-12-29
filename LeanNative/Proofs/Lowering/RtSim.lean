import LeanNative.Proofs.Lowering.RtKeeps

/-!
# The emitted code of functions with runtime calls (`RtSim`)

`rt_sim` is the main theorem: for every LNIR0 run of a function that passes the check `rtCode`, the lowered function
runs to a result that LNIR0 allows, or it stops at a call that the C code does not survive. The laws of the C code are the
hypothesis `RtLaws`. The proof is by induction on the LNIR0 run, so it covers recursion and joins that jump to themselves.
-/

namespace LeanNative.Proofs.Lowering.RtSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Backend.RuntimeAbi LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Passes.HeapRename

variable {mod_ : LLVMModule} {oracle : Oracle} {Stops : StopsAt} {Safe : SafeHeap} {Rel : MemRel} {S : Sigs}
  {ext : String → List Val → Heap → (Val → Heap → Prop) → Prop}

/-! ## A whole function -/

/-- The block that the drain finds first stays first. -/
theorem drain_head {F : Code → Prop} {rt cf} (HF : CfgOK F rt) : ∀ budget {sA sB : LowerState}, WFG F sA →
    drainDeferredJPs rt budget cf sA = some sB → ∃ extra, sB.blocks = sA.blocks ++ extra
  | 0, _, _, _, hx => by simp [drainDeferredJPs] at hx
  | budget + 1, sA, sB, hwf, hx => by
    unfold drainDeferredJPs at hx
    cases hfd : sA.allJps.find? (fun i => !i.incoming.isEmpty && !i.elaborated) with
    | none => simp [hfd] at hx; subst hx; exact ⟨[], by simp⟩
    | some inf =>
      simp only [hfd, List.forIn_pure_yield_eq_foldl] at hx
      simp only [pure, bind, Option.bind] at hx
      have hbEq : List.foldl (fun (b : LowerState) (a : Param) =>
          b.bindVar a.id a.ty (.reg (jpPhiReg inf.uid a.id))) (bodyStart sA inf) inf.params = jpBodySt sA inf := rfl
      rw [hbEq] at hx
      cases hlc : lowerCodeCFG rt cf (jpLabel inf.uid) [] [] (jpBodySt sA inf) inf.body with
      | none => rw [hlc] at hx; cases hx
      | some sAfter =>
        rw [hlc] at hx
        dsimp only at hx
        obtain ⟨hwfAf, _⟩ := drain_step_wf HF hwf hfd hlc
        obtain ⟨ex2, hex2⟩ := drain_head HF budget hwfAf hx
        have him : inf ∈ sA.allJps := List.mem_of_find?_eq_some hfd
        obtain ⟨-, -, -, -, -, -, -, -, X, hX, -⟩ := HF _ _ _ _ _ _ (jpBodySt_tbl inf hwf.1) (hwf.1.2 inf him).2 hlc
        have hbb : (jpBodySt sA inf).blocks = sA.blocks := (jpParamsFold_pres inf.uid inf.params _).2.1
        rw [hbb] at hX
        exact ⟨X ++ ex2, by rw [hex2, hX, List.append_assoc]⟩

/-! ### The marks do not change the calls -/

/-- Two functions make the same calls if `g` maps the blocks of one to those of the other, and keeps the phi nodes, the label, the
branches and what the instructions do. -/
theorem blockTrace_congr {R R' : RunCall} {RT RT' : CallTrace} {fn fn' : LLVMFn} (g : LLVMBlock → LLVMBlock)
    (hf : ∀ l, findBlock fn' l = (findBlock fn l).map g) (hp : ∀ b, (g b).phis = b.phis) (hl : ∀ b, (g b).label = b.label)
    (hn : ∀ b σ, nextLabel σ (g b).term = nextLabel σ b.term)
    (hi : ∀ b σ, execInstrsBy R' σ (g b).body = execInstrsBy R σ b.body)
    (ht : ∀ b σ, instrsTrace R' RT' σ (g b).body = instrsTrace R RT σ b.body) :
    ∀ k σ b, blockTrace R' RT' fn' k σ (g b) = blockTrace R RT fn k σ b
  | 0, _, _ => rfl
  | k + 1, σ, b => by
    simp only [blockTrace, hp, hl, hi, ht]
    congr 1
    cases execInstrsBy R (commitPhis σ (evalPhis σ σ.prevBlock b.phis)) b.body with
    | inl _ => rfl
    | inr σ2 =>
      dsimp only
      rw [hn]
      cases nextLabel σ2 b.term with
      | none => rfl
      | some l =>
        simp only [Option.bind_some, hf]
        cases findBlock fn l with
        | none => rfl
        | some next => exact blockTrace_congr g hf hp hl hn hi ht k _ next

theorem instrsTrace_markLast (R RT) (f : LLVMFn) (t : Terminator) : ∀ (is : List LLVMInstr) (σ : ExecState),
    instrsTrace R RT σ (markLast f t is) = instrsTrace R RT σ is
  | [], _ => rfl
  | [i], σ => by cases i <;> rfl
  | i :: j :: is, σ => by
    have hs : stepInstrBy R σ (setMust false i) = stepInstrBy R σ i := by cases i <;> rfl
    have ht : stepTrace RT σ (setMust false i) = stepTrace RT σ i := by cases i <;> rfl
    simp only [markLast, instrsTrace, hs, ht]
    congr 1
    split
    · rfl
    · exact instrsTrace_markLast R RT f t (j :: is) _

theorem blockTrace_markFn (R RT) (fn : LLVMFn) (k σ b) :
    blockTrace R RT (markFn fn) k σ (markBlock fn b) = blockTrace R RT fn k σ b :=
  blockTrace_congr (markBlock fn) (findBlock_markFn fn) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun b σ => execInstrsBy_markLast R fn b.term b.body σ) (fun b σ => instrsTrace_markLast R RT fn b.term b.body σ) k σ b

theorem blockTrace_mark (R RT) (preds : List BlockLabel) (fn : LLVMFn) (k σ b) :
    blockTrace R RT { fn with blocks := fn.blocks.map (markOne preds) } k σ (markOne preds b) = blockTrace R RT fn k σ b := by
  have hb : ∀ b, (markOne preds b).body = b.body := fun b => by
    unfold markOne; repeat' split
    all_goals rfl
  refine blockTrace_congr (fn := fn) (fn' := { fn with blocks := fn.blocks.map (markOne preds) }) (markOne preds) (fun l => find?_mark preds fn.blocks l) (fun b => ?_) (markOne_label preds) (fun b σ => ?_)
    (fun b σ => by rw [hb]) (fun b σ => by rw [hb]) k σ b
  · unfold markOne; repeat' split
    all_goals rfl
  · rcases markOne_term_cases preds b with e | ⟨l, e1, e2⟩
    · rw [e]
    · rw [e1, e2]; rfl

/-- Running a lowered function from its entry block. -/
theorem decl_run {d fuel L E fn e φ h vals lvs env Q mem} (globals : List (GlobalSym × BitVec 64))
    (hc : rtCode S d.retTy (d.params.foldl (fun g p => (p.id, p.ty) :: g) []) [] d.body = true)
    (hl : lowerDeclToFn L d fuel E = some (fn, e))
    (hb : bindParamList d.params vals [] = some env) (hA : TysO φ (d.params.map (·.ty)) vals lvs)
    (hN : ValsBelow h.nextAddr vals) (hR : Rel φ h mem) (hS : Sim mod_ oracle Stops Rel S env [] h d.body Q) :
    ∃ entry rest σ, fn.blocks = entry :: rest ∧ bindArgs { mem := mem, globals := globals } fn.params lvs = some σ ∧
      Ends mod_ oracle Stops fn σ entry (Good Rel d.retTy φ h Q) := by
  obtain ⟨g, hg, rfl⟩ := lowerDeclToFn_inv hl
  replace hl := hg
  simp only [lowerDeclToFnRaw, List.forIn_pure_yield_eq_foldl] at hl
  split at hl
  · simp at hl
  · let s0 : LowerState := { localSigs := L, externSigs := E, armCountdown := guardedCountdown d.body }
    have hfold : List.foldl (fun (b : LowerState × List LLVMParam) (a : Param) =>
        ((b.fst.freshVarReg a.id).snd.bindVar a.id a.ty (Operand.reg (b.fst.freshVarReg a.id).fst),
          b.snd ++ [({ name := (b.fst.freshVarReg a.id).fst, ty := llvmTypeOfLNIR a.ty } : LLVMParam)]))
        (s0, ([] : List LLVMParam)) d.params = d.params.foldl paramStep (s0, []) := rfl
    rw [hfold] at hl
    obtain ⟨ps', σ, h1, h2, h3, h4, h5⟩ := params_bind (φ := φ) (na := h.nextAddr) d.params vals lvs s0 [] [] env
      { mem := mem, globals := globals } hA hN (by intro x ty op hx; simp [s0, LowerState.lookupVar?] at hx) hb
    obtain ⟨hb0, hj0, hnb0, hnj0, ha0⟩ := paramFold_presJ d.params (s0, [])
    simp only [pure, bind, Option.bind] at hl
    generalize hst0 : d.params.foldl paramStep (s0, []) = st0 at hl h1 h4 h5 hb0 hj0 hnb0 hnj0 ha0
    have HF := rtCode_cfgOK S d.retTy (llvmTypeOfLNIR d.retTy)
    cases hst1 : lowerCodeCFG (llvmTypeOfLNIR d.retTy) fuel "entry" [] [] st0.1 d.body with
    | none => rw [hst1] at hl; cases hl
    | some st1 =>
      rw [hst1] at hl
      dsimp only at hl
      cases hd : drainDeferredJPs (llvmTypeOfLNIR d.retTy) fuel fuel st1 with
      | none => rw [hd] at hl; cases hl
      | some st2 =>
        rw [hd] at hl
        dsimp only at hl
        cases ha : attachJPPhis st2 with
        | none => rw [ha] at hl; cases hl
        | some bs =>
          rw [ha] at hl
          simp only [Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨rfl, -⟩ := hl
          have hc0 : rtCode S d.retTy st0.1.varTys [] d.body = true := by rw [h5]; exact hc
          have htbl0 : JPTblG (RtF S d.retTy) st0.1 := ⟨by rw [hj0, hnj0]; rfl, fun _ hx => by rw [hj0] at hx; simp [s0] at hx⟩
          have hs1 := HF _ _ _ _ _ _ htbl0 ⟨_, _, hc0⟩ hst1
          obtain ⟨hwf1, -⟩ := entry_wf_of_cfg hb0 hj0 hnb0 hnj0 hs1
          obtain ⟨hwf2, -⟩ := drain_inv HF fuel hwf1 hd
          have hAt := attachJPPhis_inv hwf2 ha
          let fnO : LLVMFn := { name := d.name, retTy := llvmTypeOfLNIR d.retTy, params := st0.2, blocks := bs, cc := .ccc }
          have hFn : FnHas fnO bs := fnHas_of_nodup (fn := fnO) hAt.2.1
          have hOK : FnOK (RtF S d.retTy) (llvmTypeOfLNIR d.retTy) fuel st2 fnO :=
            ⟨HF, hwf2, fun b hb hp => hFn b (hAt.2.2.1 b hb hp), fun b hb i hi hli =>
              ⟨hFn _ (hAt.2.2.2 b hb i hi hli).1, (hAt.2.2.2 b hb i hi hli).2⟩⟩
          obtain ⟨b, b1, b2, b3, r, b4, b5⟩ := hS d.retTy fuel st2 fnO hOK [] fuel "entry" [] st0.1 st1 φ σ hc0 hst1 htbl0
            (DrainsTo.of_direct hwf1 hd) ⟨h4, by rw [h3]; exact hR, JPsRel.nil _ _ _ _ _ _ _⟩
          simp only [List.nil_append] at b4; subst b4
          obtain ⟨-, -, -, -, -, -, -, -, X, hX, -, -, -, hd0, X', rest, rfl, k1, -⟩ := hs1
          rw [hb0] at hX
          obtain ⟨extra, hex⟩ := drain_head HF fuel hwf1 hd
          have hm := (drain_mono_blocks_inc HF fuel hwf1 hd).1
          have hlb := hAt.1
          rw [hex, hX] at hlb
          cases bs with
          | nil => simp [s0] at hlb
          | cons hdB restB =>
            have hhl : hdB.label = "entry" := by
              simp only [s0, List.nil_append, List.cons_append, List.map_cons, List.cons.injEq] at hlb
              exact hlb.1.trans k1
            have e1 := hFn hdB (List.mem_cons_self ..)
            have e2 := hOK.plain b (hm b b1) (fun u => by rw [b2]; exact entry_ne_jpLabel u)
            rw [b2] at e2; rw [hhl, e2] at e1
            cases e1
            refine ⟨markBlock _ (markOne (latchPreds st2.allJps) b), (restB.map (markOne (latchPreds st2.allJps))).map (markBlock _), σ,
              markFn_blocks (by simp [applyLatchMarks_eq_map, List.map_cons]), by simpa [markFn, h1] using h2, ?_⟩
            · refine Runs.map id b5 (fun K => ⟨K, fun N k hN hk => ⟨N, k, hN, hk, fun o => ?_⟩⟩) rfl fun _ g => g
              refine Prod.ext ((blockTrace_markFn ..).trans ?_) ((execBlockBy_markFn ..).trans ?_)
              all_goals rw [applyLatchMarks_eq_map]
              · exact blockTrace_mark _ _ (latchPreds st2.allJps) fnO k σ b
              · exact execBlockBy_mark (Calls mod_ o N) (latchPreds st2.allJps) fnO k σ b

/-! ## Calls of functions of the module -/

/-- The module holds the lowered code of the functions in `S.loc`, and only declares those in `S.ext`. -/
structure ModOK (mod_ : LLVMModule) (prog : ProgEnv) (S : Sigs) : Prop where
  noShim : NoShimFns mod_
  loc : ∀ f ptys rty, S.loc f = some (ptys, rty) → ∃ d fn L fuel E e, prog.decls.find? (·.name == f) = some d ∧
    d.params.map (·.ty) = ptys ∧ d.retTy = rty ∧ mod_.fns.find? (fun g => g.name == f) = some fn ∧
    lowerDeclToFn L d fuel E = some (fn, e) ∧
    rtCode S d.retTy (d.params.foldl (fun g p => (p.id, p.ty) :: g) []) [] d.body = true
  ext : ∀ f s, S.loc f = none → S.ext f = some s →
    prog.decls.find? (·.name == f) = none ∧ mod_.fns.find? (fun g => g.name == f) = none

theorem local_call {φ h σ Q f ps ty fn entry rest σc lvs}
    (hll : f.startsWith "llvm." = false) (hv : voidShim f ty = false)
    (hfn : mod_.fns.find? (fun g => g.name == f) = some fn) (hcc : fn.cc = .ccc)
    (hp : ps.map (fun p => evalTypedOperand σ p.1 p.2) = lvs) (hb : fn.blocks = entry :: rest)
    (ha : bindArgs { mem := σ.mem, globals := σ.globals } fn.params lvs = some σc)
    (hE : Ends mod_ oracle Stops fn σc entry (Good Rel ty φ h Q)) :
    CallSteps mod_ oracle Stops Rel f ps ty φ h σ Q := by
  intro nt nj
  refine ⟨fun d n hn _ => ?_, fun hx => by rw [hv] at hx; cases hx⟩
  obtain ⟨hi1, hi2⟩ := intrinsic_none hll lvs
  subst hp
  have h1 : Runs oracle Stops (fun o N _ => runBlock mod_ fn σc entry o (N - 1) N) stopped (Good Rel ty φ h Q) :=
    Runs.map id hE (fun K => ⟨K + 1, fun N _ hN _ => ⟨N - 1, N, by omega, by omega, fun _ => rfl⟩⟩) rfl fun _ g => g
  refine Runs.bind h1 (fun o N _ hN _ e => ?_) ?_
  · obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel, runBlock] at e ⊢
    unfold Calls at e
    simp [runInstrs, instrsTrace, stepTrace, callTrace, execInstrsBy, stepInstrBy, runCallWith, hi1, hi2, hfn, hcc, hb, ha, e]
  · rintro _ ⟨lv, m, v, h', φ', rfl, q, a, hvr, hpb⟩
    refine ⟨fun _ _ _ => ([], .inr (bindReg { σ with mem := m } (varReg d n) lv)), fun o N _ hN _ e => ?_,
      .done _ (fun _ _ _ _ => rfl) ⟨_, rfl, φ', v, h', q, ⟨⟨a.rel, a.next, a.keep⟩, ?_⟩, ?_, opOld_var _ (Nat.lt_succ_self _), hpb⟩⟩
    · obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel, runBlock] at e ⊢
      unfold Calls at e
      simp [runInstrs, instrsTrace, stepTrace, callTrace, execInstrsBy, stepInstrBy, runCallWith, hi1, hi2, hfn, hcc, hb, ha, e]
    · exact agree_bind (σ := σ) (below_later hn (Nat.le_refl _) fun _ hr => varReg_freshJ hr d) m
    · rw [eval_bindReg_self]; exact hvr

/-! ## Straight-line code -/

theorem BindsTo.weaken {φ h nt nj σ nt1 nt2 ty op Q σ'} (hB : BindsTo Rel φ h nt nj σ nt1 ty op Q σ') (hn : nt1 ≤ nt2) :
    BindsTo Rel φ h nt nj σ nt2 ty op Q σ' := by
  obtain ⟨φ', v, h', q, m, hv, ho, hp⟩ := hB
  exact ⟨φ', v, h', q, m, hv, ho.mono hn (Nat.le_refl _), hp⟩

/-- A call, from its steps and the code after it. -/
theorem call_sim {env jps h f dst ty args k Q Qm vals}
    (_hv : args.mapM env.lookup? = some vals)
    (hs : ∀ (st : LowerState) φ σ ps, callOK S f (args.map (tyOf st.varTys)) ty = true →
      EnvR φ h.nextAddr st.nextTmp st.nextJpUid st.lookupVar? env σ → Rel φ h σ.mem → args.mapM (argPairOf st) = some ps →
      CallSteps mod_ oracle Stops Rel f ps ty φ h σ Qm)
    (hk : ∀ v h', Qm v h' → Sim mod_ oracle Stops Rel S (env.bind dst v) jps h' k Q) :
    Sim mod_ oracle Stops Rel S env jps h (.call dst ty f args k) Q := by
  intro ret cf st2 fn hF Δ fuel lbl acc st st' φ σ hc hl hT hD hA
  cases fuel with
  | zero => simp [lowerCodeCFG] at hl
  | succ n =>
    simp only [rtCode, Bool.and_eq_true] at hc
    obtain ⟨ps, hp, hl⟩ := lower_call hl
    have hC := hs st φ σ ps hc.1 hA.env hA.rel hp st.nextTmp st.nextJpUid
    rcases hl with ⟨hvs, st1, hB, hl2⟩ | ⟨hvs, st1, hB, hlt, hl⟩
    · obtain rfl := voidShim_unit hvs
      exact Sim.bind hF hB hl2 hc.2 hT hD hA ((hC.2 hvs).mono fun _ b => b.weaken hB.nt) hk
    · exact Sim.bind hF hB hl hc.2 hT hD hA ((hC.1 dst _ (Nat.le_refl _) hvs).mono fun _ b => b.weaken hlt) hk

theorem rc_code {env jps h h1 x v m k Q} (L : RtLaws oracle Stops Safe Rel S.ext ext) (hM : NoShimFns mod_) (inc : Bool)
    (hv : env.lookup? x = some v) (hh : (if inc then heapRcInc h v m else heapRcDec h v m) = some h1) (hS0 : Safe h)
    (hS : ∀ j h', j ≤ m → (if inc then heapRcInc h v j else heapRcDec h v j) = some h' → Safe h')
    (hk : Sim mod_ oracle Stops Rel S env jps h1 k Q) :
    Sim mod_ oracle Stops Rel S env jps h (if inc then .rcInc x m k else .rcDec x m k) Q := by
  intro ret cf st2 fn hF Δ fuel lbl acc st st' φ σ hc hl hT hD hA
  cases fuel with
  | zero => cases inc <;> simp [lowerCodeCFG] at hl
  | succ n =>
    have hc : rtCode S ret st.varTys Δ k = true := by cases inc <;> simpa [rtCode] using hc
    obtain ⟨ty, op, st1, hx, hB, hl⟩ := lower_rc inc hl
    exact Sim.next hF hB hl hc hT hD hA (rc_sim L hM inc hA.env hA.rel hx hv hh hS0 hS) hk

theorem ctor_code {env jps h h1 d tag objs scs k Q objVals scVals v} (L : RtLaws oracle Stops Safe Rel S.ext ext) (hM : NoShimFns mod_)
    (hobjs : objs.mapM env.lookup? = some objVals) (hscs : scs.mapM (scPair env) = some scVals) (hS : Safe h1)
    (hk : Sim mod_ oracle Stops Rel S (env.bind d v) jps h1 k Q) :
    (heapAlloc h tag objVals (layoutScalars scVals) = some (v, h1) → Sim mod_ oracle Stops Rel S env jps h (.alloc d tag objs scs k) Q) ∧
    (∀ x sv, env.lookup? x = some sv → CtorObj h sv → heapReuse h sv tag objVals (layoutScalars scVals) = some (v, h1) →
      Sim mod_ oracle Stops Rel S env jps h (.reuse d x tag objs scs k) Q) := by
  constructor
  · intro hev ret cf st2 fn hF Δ fuel lbl acc st st' φ σ hc hl hT hD hA
    cases fuel with
    | zero => simp [lowerCodeCFG] at hl
    | succ n =>
      simp only [rtCode, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨ins, st1, he, hl⟩ := lower_alloc hl
      exact Sim.bind hF (ctorSeq_lineB he).1 hl hc.2 hT hD hA
        (ctor_step (slot? := none) (sv? := none) L hM he hc.1.1.1 hc.1.1.2 hc.1.2 hA.env hA.rel (by simp) (by simp) rfl hobjs hscs hev hS)
        (by rintro _ _ ⟨rfl, rfl⟩; exact hk)
  · intro x sv hx hsc hev ret cf st2 fn hF Δ fuel lbl acc st st' φ σ hc hl hT hD hA
    cases fuel with
    | zero => simp [lowerCodeCFG] at hl
    | succ n =>
      simp only [rtCode, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨op, ins, st1, hlx, he, hl⟩ := lower_reuse hl
      exact Sim.bind hF (ctorSeq_lineB he).1 hl hc.2 hT hD hA
        (ctor_step (slot? := some (x, op)) (sv? := some sv) L hM he hc.1.1.1 hc.1.1.2 hc.1.2 hA.env hA.rel (by simpa using hlx) (by simpa using hsc) (by simp [hx])
          hobjs hscs hev hS)
        (by rintro _ _ ⟨rfl, rfl⟩; exact hk)

theorem cases_code {env env' jps h x v alts d? b Q} (L : RtLaws oracle Stops Safe Rel S.ext ext) (hM : NoShimFns mod_)
    (hv : env.lookup? x = some v) (hm : matchCases v h env alts d? = some (env', b))
    (hk : Sim mod_ oracle Stops Rel S env' jps h b Q) : Sim mod_ oracle Stops Rel S env jps h (.cases x alts d?) Q := by
  intro ret cf st2 fn hF Δ fuel lbl acc st st' φ σ hc hl hT hD hA
  cases fuel with
  | zero => simp [lowerCodeCFG] at hl
  | succ n =>
    have hE := hA.env
    cases hx : st.lookupVar? x with
    | none => simp [lowerCodeCFG, hx] at hl
    | some p =>
      obtain ⟨tx, o⟩ := p
      have htx := lookupVar_ty hx
      obtain ⟨v', e1, e2, e3, e4⟩ := hE x tx o hx
      rw [hv] at e1; cases e1
      rcases rtCode_cases hc with ⟨s, ht, ha, hd⟩ | ⟨ht, hne, ha, rfl⟩
      · rw [htx] at ht; cases ht
        obtain ⟨e2, en⟩ := e2
        cases v with
        | word s' bv =>
          obtain rfl : s' = s := e2.1
          exact wAlts_sim en hF hd hk alts n lbl acc st st' σ ha (lower_casesW hx hl) hT hD hm hA e3 e2
        | _ => simp [ValLL] at e2
      · rw [htx] at ht; cases ht
        obtain ⟨st1, hB, hnt, hl⟩ := lower_casesO hx hl
        obtain ⟨t, hst⟩ : ∃ t, scrutTag h v = some t := by
          cases alts with
          | nil => exact absurd rfl hne
          | cons a more =>
            cases a with
            | litAlt => simp [oAlts] at ha
            | ctorAlt tg ob sb b =>
              cases ob <;> cases sb <;> first
                | (obtain ⟨t, h1, -⟩ := matchCases_ctor hm; exact ⟨t, h1⟩)
                | simp [oAlts] at ha
        have ht := match_tag_lt hst alts _ _ _ _ _ ha hl hm
        have hT1 := hB.toLine.tbl hT
        have hs := oAlts_cfg (N := n) (d? := none) (fun c hc => ⟨_, _, hc⟩)
          (fun rf _ lbl acc st c st' h1 h2 h3 => hF.cfg _ _ _ _ _ _ h1 h2 h3)
          (by simp) alts n _ _ _ _ (Nat.le_refl _) hT1 ha hl
        refine Concl.step hs (objPre_step L hM hA.rel e3 e2 e4 hst) ?_
        rintro σ' ⟨φ', m, hr⟩
        refine ⟨_, oAlts_sim hF hk hst ht alts n lbl _ st1 st' σ' ha hl hT1 hD hm (hA.moved m hB.nt (Nat.le_of_eq hB.nj.symm))
          (opOld_tmp (by omega)) hr, fun _ g => g.after m.toAfter⟩

/-- **Every LNIR0 run that stays in `Safe` is a run of the lowered code.** `I` holds the configurations of the run. -/
theorem rt_code {prog : ProgEnv} (hM : ModOK mod_ prog S) (L : RtLaws oracle Stops Safe Rel S.ext prog.extCall)
    {I : Configs} (hI : Inv Safe prog I) (hr : ReadsIn I) {env jps h c Q} (H : OmniEval prog env jps h c Q) :
    ∀ {P}, I env jps h c P → Sim mod_ oracle Stops Rel S env jps h c fun v h' => Q v h' ∧ P v h' := by
  induction H with
  | ret hx hw hq =>
    intro P i ret cf st2 fn hF Δ fuel lbl acc st st' φ σ hc hl hT hD hA
    cases fuel with
    | zero => simp [lowerCodeCFG] at hl
    | succ n =>
      simp only [rtCode, decide_eq_true_eq] at hc
      simp only [lowerCodeCFG, bind, Option.bind_eq_some_iff] at hl
      obtain ⟨⟨tx, o⟩, hlx, hl⟩ := hl
      obtain ⟨v', e1, e2, e3, e4⟩ := hA.env _ tx o hlx
      rw [hx] at e1; cases e1
      have ht := lookupVar_ty hlx
      rw [hc] at ht; cases ht
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, Option.some.injEq] at hl
      subst hl
      refine ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), rfl, rfl, [], (List.append_nil _).symm, Ends.ret ?_⟩
      refine ⟨_, _, _, _, φ, rfl, ⟨hq, hI.ret i hx⟩, ⟨hA.rel, Nat.le_refl _, fun _ _ => rfl⟩, ?_, e4⟩
      rw [evalTypedOperand_of_opOldJ σ _ e3]; exact e2
  | @letLit env jps h dst ty lit k Q _ ih =>
    intro P i ret cf st2 fn hF Δ fuel lbl acc st st' φ σ hc hl hT hD hA
    have ih := ih (hI.letLit i)
    cases fuel with
    | zero => simp [lowerCodeCFG] at hl
    | succ n =>
      simp only [rtCode] at hc
      obtain ⟨ins, st1, o, hB, hl, hs⟩ := letLit_step L hM.noShim hl
      exact Sim.bind hF hB hl hc hT hD hA (hs φ h σ hA.rel) (by rintro _ _ ⟨rfl, rfl⟩; exact ih)
  | @letOp env jps h dst ty op args vals v k Q ha hev _ ih =>
    intro P i ret cf st2 fn hF Δ fuel lbl acc st st' φ σ hc hl hT hD hA
    have ih := ih (hI.letOp i ha hev)
    cases fuel with
    | zero => simp [lowerCodeCFG] at hl
    | succ n =>
      simp only [rtCode, Bool.and_eq_true, Bool.or_eq_true] at hc
      obtain ⟨ins, st1, hp, hl⟩ := lower_letOp hl
      rcases hc.1 with hok | hok
      · obtain ⟨o, hB, hs⟩ := word_op_step (mod_ := mod_) (oracle := oracle) (Stops := Stops) hok hp hA.env hA.rel ha hev
        exact Sim.bind hF hB hl hc.2 hT hD hA hs (by rintro _ _ ⟨rfl, rfl⟩; exact ih)
      · obtain ⟨o, hB, hs⟩ := obj_op_step L hM.noShim hok hp hA.env hA.rel ha hev (hr.letOp i ha)
        exact Sim.bind hF hB hl hc.2 hT hD hA hs (by rintro _ _ ⟨rfl, rfl⟩; exact ih)
  | alloc ho hs hev _ ih =>
    intro P i
    have i' := hI.alloc i ho hs hev
    exact (ctor_code L hM.noShim ho hs (hI.safe i') (ih i')).1 hev
  | reuse hx ho hs hev _ ih =>
    intro P i
    have i' := hI.reuse i hx ho hs hev
    exact (ctor_code L hM.noShim ho hs (hI.safe i') (ih i')).2 _ _ hx (hr.reuse i hx) hev
  | rcInc hx hh _ ih =>
    intro P i
    have i' := hI.rcInc i hx hh
    exact rc_code L hM.noShim true hx hh (hI.safe i) i'.1 (ih i'.2)
  | rcDec hx hh _ ih =>
    intro P i
    have i' := hI.rcDec i hx hh
    exact rc_code L hM.noShim false hx hh (hI.safe i) i'.1 (ih i'.2)
  | @callInternal env jps h dst ty f args vals d cenv k Q Qm ha hd hb _ _ ihb ihk =>
    intro P i
    have ihb := ihb (hI.callInternal i ha hd hb)
    refine call_sim ha (fun st φ σ ps hc hE hR hp => ?_) fun v h' (q : _ ∧ _) => ihk v h' q.1 q.2
    obtain ⟨tys, lvs, h1, h2, h3, h4⟩ := callArgs hE ha hp
    simp only [callOK, Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨hll, hc⟩ := hc
    split at hc
    · rename_i ptys rty hloc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨hsh, -⟩, ht⟩, rfl⟩ := hc
      obtain ⟨d', fn, L', fuel, E, e, g1, g2, g3, g4, g5, g6⟩ := hM.loc f ptys rty hloc
      rw [hd] at g1; cases g1
      have hT : tys = ptys := by
        rw [h1] at ht
        exact List.map_inj_right (fun _ _ e => Option.some.inj e) |>.1 ht
      obtain ⟨entry, rest, σc, r1, r2, r3⟩ := decl_run σ.globals g6 g5 hb (by rw [g2, ← hT]; exact h2) h3 hR ihb
      refine local_call hll ?_ g4 (lowerDeclToFn_cc g5) h4 r1 r2 (g3 ▸ r3)
      have : lookupRuntimeShim? f = none := by simpa using hsh
      simp [voidShim, this]
    · rename_i hloc
      split at hc
      · rename_i s hs
        rw [(hM.ext f _ hloc hs).1] at hd; cases hd
      · cases hc
  | @callExtern env jps h dst ty f args vals k Q Qm ha hd hq _ ihk =>
    intro P i
    obtain ⟨Q', hq, hQ⟩ := hI.callExtern i ha hd hq
    refine call_sim (Qm := Q') ha (fun st φ σ ps hc hE hR hp => ?_) fun v h' q => ihk v h' (hQ v h' q).1 (hQ v h' q).2
    have hloc : S.loc f = none := by
      cases hx : S.loc f with
      | none => rfl
      | some s =>
        obtain ⟨d', _, _, _, _, _, g1, _⟩ := hM.loc f s.1 s.2 hx
        rw [hd] at g1; cases g1
    have hs : ∃ s, S.ext f = some s := by
      simp only [callOK, hloc, Bool.and_eq_true] at hc
      cases hx : S.ext f with
      | none => rw [hx] at hc; simp at hc
      | some s => exact ⟨s, rfl⟩
    obtain ⟨s, hs⟩ := hs
    exact extern_call L hE hR hc hloc (hM.ext f s hloc hs).2 ha hp hq fun v h' q => hI.safe (hQ v h' q).2
  | cases hx hm _ ih => intro P i; exact cases_code L hM.noShim hx hm (ih (hI.cases i hx hm))
  | jp _ ih =>
    intro P i ret cf st2 fn hF Δ fuel lbl acc st st' φ σ hc hl hT hD hA
    cases fuel with
    | zero => simp [lowerCodeCFG] at hl
    | succ n => exact jp_sim (ih (hI.jp i)) hF hc hl hT hD hA
  | jmp ha hj hb _ ih =>
    intro P i ret cf st2 fn hF Δ fuel lbl acc st st' φ σ hc hl hT hD hA
    cases fuel with
    | zero => simp [lowerCodeCFG] at hl
    | succ n => exact jmp_sim ha hj hb (ih (hI.jmp i ha hj hb)) hF hc hl hD hA
  | guardTrue => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc; simp [rtCode] at hc
  | guardFalse => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc; simp [rtCode] at hc

/-- **A function with runtime calls.** The arguments are related at a memory `mem` that represents the heap `h`. Then the
emitted function runs, from some fuel on, to one result. Either all its calls have answers and it returns a value and a
memory that represent a result of LNIR0, or it stopped at the first call without an answer, from which the C function
does not return (`Runs`). The LNIR0 run has to stay in `Safe`. -/
theorem rt_sim {prog : ProgEnv} (hM : ModOK mod_ prog S) (L : RtLaws oracle Stops Safe Rel S.ext prog.extCall)
    {f ptys rty d fn φ h vals lvs env Q mem globals} (hf : S.loc f = some (ptys, rty))
    (hd : prog.decls.find? (·.name == f) = some d) (hfn : mod_.fns.find? (fun g => g.name == f) = some fn)
    (hA : TysO φ ptys vals lvs) (hN : ValsBelow h.nextAddr vals) (hR : Rel φ h mem)
    (hb : bindParamList d.params vals [] = some env) (H : OmniEval prog env [] h d.body Q)
    (hK : Keeps Safe prog env h d.body) (hC : ReadsCtors prog env h d.body) :
    ∃ entry rest σ, fn.blocks = entry :: rest ∧ bindArgs { mem := mem, globals := globals } fn.params lvs = some σ ∧
      Ends mod_ oracle Stops fn σ entry (Good Rel rty φ h Q) := by
  obtain ⟨d', fn', L', fuel, E, e, g1, g2, g3, g4, g5, g6⟩ := hM.loc f ptys rty hf
  rw [hd] at g1; cases g1
  rw [hfn] at g4; cases g4
  subst g3
  obtain ⟨I, hI, hr, i⟩ := hK.reads hC
  obtain ⟨entry, rest, σ, r1, r2, r3⟩ := decl_run globals g6 g5 hb (by rw [g2]; exact hA) hN hR (rt_code hM L hI hr H i)
  refine ⟨entry, rest, σ, r1, r2, Runs.mono r3 ?_⟩
  rintro _ ⟨lv, m, v, h', φ', rfl, q, r⟩
  exact ⟨lv, m, v, h', φ', rfl, q.1, r⟩

end LeanNative.Proofs.Lowering.RtSim
