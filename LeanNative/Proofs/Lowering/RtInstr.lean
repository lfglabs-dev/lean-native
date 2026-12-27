import LeanNative.Proofs.Lowering.RtJoin

/-!
# One LNIR0 instruction and its emitted code (`RtInstr`)

For literals, reference counts, calls of declared functions and the tag tests: what lowering emitted, and what a
run of it does under the laws of the runtime.
-/

namespace LeanNative.Proofs.Lowering.RtSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Backend.RuntimeAbi LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Lowering.RcSplit

variable {mod_ : LLVMModule} {oracle : Oracle} {Stops : StopsAt} {Safe : SafeHeap} {Rel : MemRel}
  {sig : String → Option (List LLVMType × LNIRType)} {ext : String → List Val → Heap → (Val → Heap → Prop) → Prop}

theorem letLit_step (L : RtLaws oracle Stops Safe Rel sig ext) (hM : NoShimFns mod_) {rt n lbl acc st d ty lit k st'}
    (h : lowerCodeCFG rt (n + 1) lbl [] acc st (.letLit d ty lit k) = some st') :
    ∃ ins st1 o, LineB st st1 d ty o ∧ lowerCodeCFG rt n lbl [] (acc ++ ins) st1 k = some st' ∧
      ∀ φ h σ, Rel φ h σ.mem → Step mod_ oracle Stops σ ins
        (BindsTo Rel φ h st.nextTmp st.nextJpUid σ st1.nextTmp ty o (Exactly (evalLit lit) h)) := by
  rcases lower_letLit h with ⟨s, bv, rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨t, rfl, rfl, ht, h⟩
  · refine ⟨[], _, _, lineB_bind st d _ _, by simpa using h, fun φ h σ hR => ?_⟩
    exact .pure σ (fun _ => rfl) ⟨φ, _, _, ⟨rfl, rfl⟩, .refl hR,
      ⟨by simp [evalLit, ValLL, evalOperand, constWordOp, BitVec.ofNat_toNat], by simp [evalLit, ValNorm, clamp_idem]⟩,
      Or.inr ⟨_, _, rfl⟩, by simp [evalLit]⟩
  · refine ⟨[], _, _, lineB_bind st d _ _, by simpa using h, fun φ h σ hR => ?_⟩
    exact .pure σ (fun _ => rfl) ⟨φ, _, _, ⟨rfl, rfl⟩, .refl hR, ⟨rfl, trivial⟩, Or.inr ⟨_, _, rfl⟩, by simp [evalLit]⟩
  · refine ⟨_, _, _, lineB_call st 1 _ d _ _, h, fun φ h σ hR => ?_⟩
    have hn : (BitVec.ofNat 64 t).toNat = t := by simp; omega
    exact obeys_step (tys := [.scalar .i64]) (vals := [.word .i64 (BitVec.ofNat 64 t)]) (lvs := [_]) L.box (by simp)
      (shim_name (by simp) hM) hR rfl ⟨⟨⟨rfl, by rw [hn]; rfl⟩, clamp_i64 _⟩, trivial⟩ rfl (below1 (by simp))
      ⟨_, rfl, by rw [hn]; omega, by rw [hn]; rfl, rfl⟩ rfl (fun _ hr => varReg_freshJ hr d)
      (opOld_var _ (call_lt st _ (by omega)))

/-- Reference counts, for a variable of any type. -/
theorem rc_sim (L : RtLaws oracle Stops Safe Rel sig ext) (hM : NoShimFns mod_) (inc : Bool) {φ h h1 env σ nt nj Lk x v m ty op}
    (hE : EnvR φ h.nextAddr nt nj Lk env σ) (hR : Rel φ h σ.mem) (hx : Lk x = some (ty, op)) (hv : env.lookup? x = some v)
    (hh : (if inc then heapRcInc h v m else heapRcDec h v m) = some h1) (hS0 : Safe h)
    (hS : ∀ j h', j ≤ m → (if inc then heapRcInc h v j else heapRcDec h v j) = some h' → Safe h') :
    Step mod_ oracle Stops σ (if ty = .obj then
        List.replicate m (rcInstr (if inc then "lean_native_rt_inc" else "lean_native_rt_dec") op) else [])
      fun σ' => ∃ φ', Moved Rel φ h nt nj σ φ' h1 σ' := by
  obtain ⟨v', e1, e2, e3, e4⟩ := hE x ty op hx
  rw [hv] at e1; cases e1
  have h0 : ∀ w, (if inc then heapRcInc h w 0 else heapRcDec h w 0) = some h1 → h = h1 := by
    intro w hw; cases inc <;> simp [heapRcInc, heapRcDec, heapRcDecAux] at hw <;> exact hw.2
  cases ty with
  | obj =>
    simp only [ite_true]
    refine rc_step L hM inc e3 m hR e2 e4 ?_ fun j h' hj he => ?_
    rotate_left
    · cases j with
      | zero => have : h = h' := by cases inc <;> simpa [incSteps, decSteps] using he
                exact this ▸ hS0
      | succ j =>
        refine hS (j + 1) h' hj ?_
        cases inc
        · simpa [heapRcDec_eq_decSteps _ _ _ (L.wf _ _ _ hR).2] using he
        · simpa [heapRcInc_eq_incSteps] using he
    cases m with
    | zero => have := h0 v hh; subst this; cases inc <;> rfl
    | succ m =>
      cases inc
      · simpa [heapRcDec_eq_decSteps _ _ _ (L.wf _ _ _ hR).2] using hh
      · simpa [heapRcInc_eq_incSteps] using hh
  | _ =>
    simp only [reduceCtorEq, ite_false]
    have : h = h1 := by
      cases m with
      | zero => exact h0 v hh
      | succ m => cases inc <;> cases v <;>
          first | (simpa [heapRcInc, heapRcDec, heapRcDecAux] using hh) | (exact absurd e2.1 (by simp [ValLL]))
    subst this
    exact .pure σ (fun _ => rfl) ⟨φ, .refl hR⟩

/-- The arguments of a call. -/
theorem callArgs {φ na env σ} {st : LowerState} {args : List VarId} {vals ps}
    (hE : EnvR φ na st.nextTmp st.nextJpUid st.lookupVar? env σ)
    (hv : args.mapM env.lookup? = some vals) (hp : args.mapM (argPairOf st) = some ps) :
    ∃ tys lvs, args.map (tyOf st.varTys) = tys.map some ∧ TysO φ tys vals lvs ∧ ValsBelow na vals ∧
      ps.map (fun p => evalTypedOperand σ p.1 p.2) = lvs := by
  obtain ⟨tos, h1, rfl⟩ := argPairs_look args ps hp
  obtain ⟨i1, i2, i3⟩ := args_rel hE args vals tos hv h1
  refine ⟨_, _, by rw [look_tys args tos h1, List.map_map]; rfl, i1, i2, ?_⟩
  rw [List.map_map]
  exact List.map_congr_left fun t ht => evalTypedOperand_of_opOldJ σ _ (i3 t ht)

/-- What a call has to do: run the instruction and leave the result. `void` functions leave `.unit`. -/
def CallSteps (mod_ : LLVMModule) (oracle : Oracle) (Stops : StopsAt) (Rel : MemRel) (f : String) (ps : List (LLVMType × Operand))
    (ty : LNIRType) (φ : AddrMap) (h : Heap) (σ : ExecState) (Q : Val → Heap → Prop) : Prop :=
  ∀ nt nj, (∀ d n, nt ≤ n → voidShim f ty = false → Step mod_ oracle Stops σ
      [.call (some (varReg d n)) (llvmTypeOfLNIR ty) f ps] (BindsTo Rel φ h nt nj σ (n + 1) ty (.reg (varReg d n)) Q)) ∧
    (voidShim f ty = true → Step mod_ oracle Stops σ [.call none .void f ps]
      (BindsTo Rel φ h nt nj σ nt .unit (.constInt .i8 0) Q))

theorem voidShim_unit {f ty} (h : voidShim f ty = true) : ty = .unit := by
  simp only [voidShim, Bool.and_eq_true, beq_iff_eq] at h; exact h.1

/-- A call of a declared function, from the one law for all of them. -/
theorem extern_call {S : Sigs} (L : RtLaws oracle Stops Safe Rel S.ext ext) {φ h env σ Q} {st : LowerState} {f ty} {args : List VarId} {vals ps}
    (hE : EnvR φ h.nextAddr st.nextTmp st.nextJpUid st.lookupVar? env σ) (hR : Rel φ h σ.mem)
    (hc : callOK S f (args.map (tyOf st.varTys)) ty = true) (hloc : S.loc f = none)
    (hnf : mod_.fns.find? (fun g => g.name == f) = none)
    (hv : args.mapM env.lookup? = some vals) (hp : args.mapM (argPairOf st) = some ps) (hq : ext f vals h Q)
    (hS : ∀ v h', Q v h' → Safe h') :
    CallSteps mod_ oracle Stops Rel f ps ty φ h σ Q := by
  obtain ⟨tys, lvs, h1, h2, h3, h4⟩ := callArgs hE hv hp
  simp only [callOK, hloc, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨hll, hc⟩ := hc
  split at hc
  · rename_i ltys rty hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨ht, rfl⟩ := hc
    have hT : tys.map llvmTypeOfLNIR = ltys := by
      rw [h1, List.map_map] at ht
      have : (tys.map llvmTypeOfLNIR).map some = ltys.map some := by rw [← ht, List.map_map]; rfl
      exact List.map_inj_right (fun _ _ e => Option.some.inj e) |>.1 this
    intro nt nj
    refine ⟨fun d n hn hvs => ?_, fun hvs => ?_⟩
    · exact obeys_step (L.ext f ltys rty hs) hll hnf hR hT h2 h4 h3 ⟨hq, hS⟩ hvs
        (fun _ hr => varReg_freshJ (RegBelowJ.mono hr hn (Nat.le_refl _)) d) (opOld_var _ (Nat.lt_succ_self _))
    · have hu := voidShim_unit hvs
      refine (obeys_stepV (nt := nt) (nj := nj) (L.ext f ltys rty hs) hll hnf hR hT h2 h4 h3 ⟨hq, hS⟩).mono ?_
      rintro σ' ⟨φ', v, h', q, m, hv'⟩
      obtain rfl := hv' hu
      exact ⟨φ', _, h', q, m, ⟨rfl, trivial⟩, Or.inr ⟨_, _, rfl⟩, by simp⟩
  · cases hc

/-! ## Tag tests -/

/-- The tag that an object `cases` looks at. -/
def scrutTag (h : Heap) : Val → Option Nat
  | .imm t => some t
  | .ptr a => (h.lookup? a).map (·.tag)
  | _ => none

theorem i32_tag (φ : AddrMap) {t : Nat} {lv} (h : VRel φ (.scalar .i32) (.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 t))) lv) :
    lv = .bits .i32 (BitVec.ofNat 32 t) := by
  have e := h.1.2
  rw [e]
  have := trunc_clamp (s := .i32) (by decide) t
  simp only [intWidthOfScalar] at this ⊢
  rw [← this]
  refine congrArg _ (BitVec.eq_of_toNat_eq ?_)
  simp [IntWidth.bits]

theorem icmp_run (R : RunCall) (σ : ExecState) (c : RegName) (p : ICmpPred) (w : IntWidth) (oa ob : Operand) (a b : BitVec w.bits)
    (ha : evalOperand σ oa = .bits w a) (hb : evalOperand σ ob = .bits w b) :
    execInstrsBy R σ [.icmp c p (.int w) oa ob] = .inr (bindReg σ c (.bits .i1 (if icmpEval p w a b then 1#1 else 0#1))) := by
  simp only [execInstrsBy, icmp_bits R σ c p w oa ob a b ha hb]

/-- The instructions in front of the tag tests leave the tag in the last register. -/
theorem objPre_step (L : RtLaws oracle Stops Safe Rel sig ext) (hM : NoShimFns mod_) {φ h σ nt nj o v t} (hR : Rel φ h σ.mem)
    (ho : OpOldJ nt nj o) (hv : ValRel φ v (evalOperand σ o)) (hp : ∀ a, v = .ptr a → a < h.nextAddr) (ht : scrutTag h v = some t) :
    Step mod_ oracle Stops σ (objPre o nt) fun σ' =>
      ∃ φ', Moved Rel φ h nt nj σ φ' h σ' ∧ evalOperand σ' (.reg (tmpReg (nt + 3))) = .bits .i32 (BitVec.ofNat 32 t) := by
  have h1 : ∃ b : BitVec 64, (b = 0#64 ∨ b = 1#64) ∧ ∀ Q : Val → Heap → Prop, Q (.word .i8 b) h →
      ((∃ n, [v] = [.imm n] ∧ Q (.word .i8 1#64) h) ∨ (∃ a, [v] = [.ptr a] ∧ h.isLive a = true ∧ Q (.word .i8 0#64) h)) := by
    cases v with
    | imm n => exact ⟨1#64, Or.inr rfl, fun Q hq => Or.inl ⟨n, rfl, hq⟩⟩
    | ptr a =>
      refine ⟨0#64, Or.inl rfl, fun Q hq => Or.inr ⟨a, rfl, ?_, hq⟩⟩
      simp only [scrutTag, Option.map_eq_some_iff] at ht
      obtain ⟨ob, hob, -⟩ := ht
      simp [Heap.isLive, hob]
    | _ => simp [scrutTag] at ht
  have h2 : evalPrimOp .ctorTag [v] h = some (.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 t))) := by
    cases v with
    | imm n => simp [scrutTag] at ht; subst ht; rfl
    | ptr a =>
      simp only [scrutTag, Option.map_eq_some_iff] at ht
      obtain ⟨ob, hob, rfl⟩ := ht
      simp [evalPrimOp, hob]
    | _ => simp [scrutTag] at ht
  obtain ⟨b, -, hb⟩ := h1
  refine Step.cons ((obeys_step (nt := nt) (nj := nj) (nt1 := nt + 1) (tys := [.obj]) (vals := [v]) (lvs := [_])
      (Q := Exactly (.word .i8 b) h) L.isScalar (by simp) (shim_name (by simp) hM) hR rfl ⟨hv, trivial⟩
      (by simp [evalTypedOperand_of_opOldJ σ _ ho]) (below1 hp) (hb _ ⟨rfl, rfl⟩) rfl
      (fun _ hr => tmpReg_freshJ hr) (opOld_tmp (by omega))).mono ?_)
  rintro σ1 ⟨φ1, _, h, ⟨rfl, rfl⟩, m1, hv1, -, -⟩
  have e1 := hv1.1.2
  refine Step.cons (.pure _ (fun R => icmp_run R σ1 (tmpReg (nt + 1)) .ne .i8 _ _ _ _ e1 rfl) ?_)
  have m2 := m1.bind (r := tmpReg (nt + 1)) (lv := .bits .i1 (if icmpEval .ne .i8 (BitVec.ofNat 8 b.toNat) (0 : BitVec 8) then 1#1 else 0#1))
    (agree_tmp (by omega) σ1.mem)
  have hne : tmpReg nt ≠ tmpReg (nt + 1) := fun e => by
    have := tmpReg_freshJ (nj := 0) (nt := nt + 1) (r := tmpReg nt) (Or.inl (Or.inr ⟨nt, by omega, rfl⟩))
    exact this e.symm
  have e2 : evalOperand (bindReg σ1 (tmpReg (nt + 1)) (.bits .i1 (if icmpEval .ne .i8 (BitVec.ofNat 8 b.toNat) (0 : BitVec 8) then 1#1 else 0#1)))
      (.reg (tmpReg nt)) = .bits .i8 (BitVec.ofNat 8 b.toNat) := by
    rw [evalOperand_bindReg_oldJ (nt := nt + 1) (nj := 0) σ1 (opOld_tmp (by omega)) (fun _ hr => tmpReg_freshJ hr)]
    exact e1
  refine Step.cons (.pure _ (fun R => icmp_run R _ (tmpReg (nt + 2)) .eq .i8 _ _ _ _ e2 rfl) ?_)
  have m3 := m2.bind (r := tmpReg (nt + 2)) (lv := .bits .i1 (if icmpEval .eq .i8 (BitVec.ofNat 8 b.toNat) (0 : BitVec 8) then 1#1 else 0#1))
    (agree_tmp (by omega) _)
  refine (obeys_step (nt := nt) (nj := nj) (nt1 := nt + 4) (tys := [.obj]) (vals := [v]) (lvs := [_])
      (Q := Exactly (.word .i32 (ScalarTy.i32.clamp (BitVec.ofNat 64 t))) h) L.tag (by simp) (shim_name (by simp) hM) m3.rel rfl
      ⟨?_, trivial⟩ (by simp [evalTypedOperand_of_opOldJ _ _ ho]; rfl) (below1 hp) ⟨_, h2, rfl, rfl⟩ rfl
      (fun _ hr => tmpReg_freshJ (RegBelowJ.mono hr (Nat.le_add_right _ _) (Nat.le_refl _))) (opOld_tmp (by omega))).mono ?_
  · exact Eq.mpr (congrArg (VRel φ1 .obj v) (evalOperand_agreeBelow ho m3.agree)) (vrel_agree (ty := .obj) m1.keep hp hv)
  · rintro σ4 ⟨φ4, _, h, ⟨rfl, rfl⟩, m4, hv4, -, -⟩
    exact ⟨φ4, m3.trans m4 (Nat.le_refl _) (Nat.le_refl _), i32_tag φ4 hv4⟩

/-- One tag test. -/
theorem tag_cmp (R : RunCall) {σ : ExecState} {r c : RegName} {t tg : Nat} (hr : evalOperand σ (.reg r) = .bits .i32 (BitVec.ofNat 32 t))
    (ht : t < 245) (hg : tg < 245) :
    stepInstrBy R σ (.icmp c .eq (.int .i32) (.reg r) (.constInt .i32 (BitVec.ofNat 32 tg))) =
      .inr (bindReg σ c (.bits .i1 (if t == tg then 1#1 else 0#1))) := by
  rw [icmp_bits R σ c .eq .i32 _ _ _ _ hr rfl]
  have e : icmpEval .eq .i32 (BitVec.ofNat 32 t) (BitVec.ofNat 32 tg) = (t == tg) := by
    have h1 : (BitVec.ofNat 32 t).toNat = t := by simp; omega
    have h2 : (BitVec.ofNat 32 tg).toNat = tg := by simp; omega
    have key : ∀ a b : BitVec 32, icmpEval .eq .i32 a b = decide (a = b) := fun a b => by
      show (a == b) = _
      by_cases h : a = b <;> simp [h]
    rw [key, show (t == tg) = decide (t = tg) from rfl]
    exact decide_eq_decide.2 ⟨fun e => by rw [← h1, ← h2, e], fun e => by rw [e]⟩
  rw [e]

/-- LNIR0 takes the alternative whose tag is the tag of the value. -/
theorem matchCases_ctor {h : Heap} {env : VarEnv} {v : Val} {tg : Nat} {b : Code} {more : List (Alt Code)} {r}
    (hm : matchCases v h env (.ctorAlt tg [] [] b :: more) none = some r) :
    ∃ t, scrutTag h v = some t ∧ ((t = tg ∧ r = (env, b)) ∨ (t ≠ tg ∧ matchCases v h env more none = some r)) := by
  cases v with
  | imm t =>
    refine ⟨t, rfl, ?_⟩
    simp only [matchCases, List.isEmpty_nil, Bool.and_true, beq_iff_eq] at hm
    split at hm
    · rename_i e; exact Or.inl ⟨e, by simpa using hm.symm⟩
    · rename_i e; exact Or.inr ⟨e, hm⟩
  | ptr a =>
    simp only [matchCases] at hm
    split at hm
    · cases hm
    · rename_i o ho
      refine ⟨o.tag, by simp [scrutTag, ho], ?_⟩
      split at hm
      · rename_i e; exact Or.inl ⟨by simpa using e, by simpa using hm.symm⟩
      · rename_i e; exact Or.inr ⟨by simpa using e, hm⟩
  | _ => simp [matchCases] at hm

end LeanNative.Proofs.Lowering.RtSim
