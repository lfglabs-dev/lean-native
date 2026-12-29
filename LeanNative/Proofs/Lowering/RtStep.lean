import LeanNative.Proofs.Lowering.RtLaws
import LeanNative.Proofs.Lowering.LowerJPDag

/-!
# One LNIR0 instruction against its emitted instructions (`RtStep`)

Each lemma runs the instructions that lowering emits for one LNIR0 instruction and gives `BindsTo`: the operand
that lowering binds holds the LNIR0 result, the heaps are related again, and no older register changed.
-/

namespace LeanNative.Proofs.Lowering.RtSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Backend.RuntimeAbi LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Lowering.RcSplit

/-- After a step from heap `h` and state `σ`: `op` holds a value `v` of type `ty` with `Q v h'`. -/
def BindsTo (Rel : MemRel) (φ : AddrMap) (h : Heap) (nt nj : Nat) (σ : ExecState) (nt1 : Nat) (ty : LNIRType)
    (op : Operand) (Q : Val → Heap → Prop) (σ' : ExecState) : Prop :=
  ∃ φ' v h', Q v h' ∧ Moved Rel φ h nt nj σ φ' h' σ' ∧ VRel φ' ty v (evalOperand σ' op) ∧ OpOldJ nt1 nj op ∧
    ∀ a, v = .ptr a → a < h'.nextAddr

theorem BindsTo.env {Rel φ h nt nj σ nt1 ty op Q σ' L env} (hB : BindsTo Rel φ h nt nj σ nt1 ty op Q σ')
    (hE : EnvR φ h.nextAddr nt nj L env σ) (hn : nt ≤ nt1) (d : VarId) :
    ∃ φ' v h', Q v h' ∧ Moved Rel φ h nt nj σ φ' h' σ' ∧ EnvR φ' h'.nextAddr nt1 nj (L.set d ty op) (env.bind d v) σ' := by
  obtain ⟨φ', v, h', q, m, hv, ho, hp⟩ := hB
  exact ⟨φ', v, h', q, m, (hE.moved m hn (Nat.le_refl _)).bind hv ho hp⟩

variable {mod_ : LLVMModule} {oracle : Oracle} {Stops : StopsAt} {Safe : SafeHeap} {Rel : MemRel}

/-- A call with a result, from the law of its callee. -/
theorem obeys_step {f ltys rty sem φ h σ tys vals lvs Q args dst cty nt nj nt1}
    (hO : Obeys oracle Stops Rel f ltys rty sem) (hf : f.startsWith "llvm." = false)
    (hnf : mod_.fns.find? (fun g => g.name == f) = none) (hR : Rel φ h σ.mem) (hT : tys.map llvmTypeOfLNIR = ltys)
    (hTy : TysO φ tys vals lvs) (hev : args.map (fun p => evalTypedOperand σ p.1 p.2) = lvs)
    (hb : ValsBelow h.nextAddr vals) (hs : sem vals h Q) (hv : voidShim f rty = false)
    (hfr : ∀ r, RegBelowJ nt nj r → dst ≠ r) (hold : OpOldJ nt1 nj (.reg dst)) :
    Step mod_ oracle Stops σ [.call (some dst) cty f args]
      (BindsTo Rel φ h nt nj σ nt1 rty (.reg dst) Q) := by
  have hA := hO φ h σ.mem tys vals lvs Q hT hR hTy hb hs
  refine (call_step hf hnf hev hA ?_).mono ?_
  · rintro er ⟨v, h', φ', -, -, -, hd | ⟨lv, hlv, -⟩⟩
    · rw [hv] at hd; exact absurd hd.1 (by simp)
    · exact ⟨lv, hlv⟩
  · rintro σ' ⟨er, lv, ⟨v, h', φ', q, hA, hp, hd⟩, hlv, rfl⟩
    rcases hd with hd | ⟨lv', hlv', hvr⟩
    · rw [hv] at hd; exact absurd hd.1 (by simp)
    · rw [hlv] at hlv'; cases hlv'
      exact ⟨φ', v, h', q, ⟨⟨hA.rel, hA.next, hA.keep⟩, agree_bind hfr _⟩, by rw [eval_bindReg_self]; exact hvr, hold, hp⟩

/-- A call whose result is ignored, from the law of its callee. -/
theorem obeys_stepV {f ltys rty sem φ h σ tys vals lvs Q args cty nt nj}
    (hO : Obeys oracle Stops Rel f ltys rty sem) (hf : f.startsWith "llvm." = false)
    (hnf : mod_.fns.find? (fun g => g.name == f) = none) (hR : Rel φ h σ.mem) (hT : tys.map llvmTypeOfLNIR = ltys)
    (hTy : TysO φ tys vals lvs) (hev : args.map (fun p => evalTypedOperand σ p.1 p.2) = lvs)
    (hb : ValsBelow h.nextAddr vals) (hs : sem vals h Q) :
    Step mod_ oracle Stops σ [.call none cty f args]
      fun σ' => ∃ φ' v h', Q v h' ∧ Moved Rel φ h nt nj σ φ' h' σ' ∧ (rty = .unit → v = .unit) := by
  have hA := hO φ h σ.mem tys vals lvs Q hT hR hTy hb hs
  refine (call_stepV hf hnf hev hA).mono ?_
  rintro σ' ⟨er, ⟨v, h', φ', q, hA, hp, hd⟩, rfl⟩
  refine ⟨φ', v, h', q, ⟨⟨hA.rel, hA.next, hA.keep⟩, fun _ _ => rfl⟩, ?_⟩
  rintro rfl
  rcases hd with hd | ⟨lv, -, hvr⟩
  · exact hd.2
  · cases v <;> first | rfl | exact absurd hvr.1 (by simp [ValLL])

/-! ## Operations on words -/

/-- The state `st` with other variables. -/
abbrev reVar (st : LowerState) (T : TyEnv) (O : List (VarId × Operand)) : LowerState :=
  { st with varTys := T, varOps := O }

/-- A word operation reads only its arguments, so it lowers in the same way next to other variables. -/
theorem op_restrict {st : LowerState} {d ty op args ins st1} (hok : opOK op args = true) (hc : op ≠ .copy)
    (hl : lowerPrimOp st d ty op args = some (ins, st1)) :
    (∀ a ∈ args, ∃ s o, st.lookupVar? a = some (.scalar s, o)) ∧ (∃ s, ty = .scalar s) ∧
    ∃ r, LineB st st1 d ty r ∧ ∀ T O, (∀ a ∈ args, (reVar st T O).lookupVar? a = st.lookupVar? a) →
        ∃ st2, lowerPrimOp (reVar st T O) d ty op args = some (ins, st2) ∧ LineB (reVar st T O) st2 d ty r ∧
          st2.nextTmp = st1.nextTmp := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨e, _ | ⟨_, _⟩⟩⟩⟩
  · cases op <;> simp [opOK] at hok
  · cases ha : st.lookupVar? a with
    | none => cases op <;> simp [opOK] at hok <;> simp [lowerPrimOp, ha] at hl
    | some pa =>
      obtain ⟨tA, oa⟩ := pa
      cases op <;> simp [opOK] at hok
      case copy => exact absurd rfl hc
      case not s =>
        simp [lowerPrimOp, ha, LowerState.freshVarReg] at hl
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hl
        refine ⟨by simp [ha], ⟨_, rfl⟩, _, (lineN_tmp st 1).bind (lineB_bind _ _ _ _), fun T O h => ?_⟩
        have h1 := h a (by simp)
        rw [ha] at h1
        exact ⟨_, by simp [lowerPrimOp, h1, LowerState.freshVarReg],
          (lineN_tmp (reVar st T O) 1).bind (lineB_bind _ _ _ _), rfl⟩
      case zext s1 s2 =>
        simp [lowerPrimOp, ha, LowerState.freshVarReg] at hl
        obtain ⟨⟨⟨rfl, rfl⟩, hb⟩, hl⟩ := hl
        have hb' := Nat.not_lt.2 hb
        split at hl
        · rename_i hw
          simp only [Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          refine ⟨by simp [ha], ⟨_, rfl⟩, _, lineB_bind _ _ _ _, fun T O h => ?_⟩
          have h1 := h a (by simp)
          rw [ha] at h1
          exact ⟨_, by simp [lowerPrimOp, h1, hb, hw], lineB_bind (reVar st T O) _ _ _, rfl⟩
        · rename_i hw
          split at hl
          · rename_i hlt
            simp only [Option.some.injEq, Prod.mk.injEq] at hl
            obtain ⟨rfl, rfl⟩ := hl
            refine ⟨by simp [ha], ⟨_, rfl⟩, _, (lineN_tmp st 1).bind (lineB_bind _ _ _ _), fun T O h => ?_⟩
            have h1 := h a (by simp)
            rw [ha] at h1
            exact ⟨_, by simp [lowerPrimOp, h1, hb, hw, hlt, LowerState.freshVarReg],
              (lineN_tmp (reVar st T O) 1).bind (lineB_bind _ _ _ _), rfl⟩
          · cases hl
  · cases ha : st.lookupVar? a with
    | none => cases op <;> simp [opOK, isBin] at hok <;> simp [lowerPrimOp, ha] at hl
    | some pa =>
    cases hb : st.lookupVar? b with
    | none => cases op <;> simp [opOK, isBin] at hok <;> simp [lowerPrimOp, ha, hb] at hl
    | some pb =>
      obtain ⟨tA, oa⟩ := pa
      obtain ⟨tB, ob⟩ := pb
      cases op <;> simp [opOK, isBin] at hok
      case add | sub | mul | band | bor | bxor =>
        simp [lowerPrimOp, ha, hb, LowerState.freshVarReg] at hl
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := hl
        refine ⟨by simp [ha, hb], ⟨_, rfl⟩, _, (lineN_tmp st 1).bind (lineB_bind _ _ _ _), fun T O h => ?_⟩
        have h1 := h a (by simp)
        have h2 := h b (by simp)
        rw [ha] at h1; rw [hb] at h2
        exact ⟨_, by simp [lowerPrimOp, h1, h2, LowerState.freshVarReg],
          (lineN_tmp (reVar st T O) 1).bind (lineB_bind _ _ _ _), rfl⟩
      case shl | lshr =>
        simp [lowerPrimOp, ha, hb, emitSafeShift, LowerState.freshTmp] at hl
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := hl
        refine ⟨by simp [ha, hb], ⟨_, rfl⟩, _, (lineN_tmp st 2).bind (lineB_bind _ _ _ _), fun T O h => ?_⟩
        have h1 := h a (by simp)
        have h2 := h b (by simp)
        rw [ha] at h1; rw [hb] at h2
        exact ⟨_, by simp [lowerPrimOp, h1, h2, emitSafeShift, LowerState.freshTmp],
          (lineN_tmp (reVar st T O) 2).bind (lineB_bind _ _ _ _), rfl⟩
      case udiv | urem =>
        simp [lowerPrimOp, ha, hb, emitSafeDivRem, LowerState.freshTmp] at hl
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := hl
        refine ⟨by simp [ha, hb], ⟨_, rfl⟩, _, (lineN_tmp st 4).bind (lineB_bind _ _ _ _), fun T O h => ?_⟩
        have h1 := h a (by simp)
        have h2 := h b (by simp)
        rw [ha] at h1; rw [hb] at h2
        exact ⟨_, by simp [lowerPrimOp, h1, h2, emitSafeDivRem, LowerState.freshTmp],
          (lineN_tmp (reVar st T O) 4).bind (lineB_bind _ _ _ _), rfl⟩
      case eq | ne | ult | ule =>
        cases ty with
        | scalar t =>
          cases t <;> simp [lowerPrimOp, ha, hb, emitCmpToTy, LowerState.freshTmp] at hl
          obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hl
          refine ⟨by simp [ha, hb], ⟨_, rfl⟩, _, (lineN_tmp st 1).bind (lineB_bind _ _ _ _), fun T O h => ?_⟩
          have h1 := h a (by simp)
          have h2 := h b (by simp)
          rw [ha] at h1; rw [hb] at h2
          exact ⟨_, by simp [lowerPrimOp, h1, h2, emitCmpToTy, LowerState.freshTmp],
            (lineN_tmp (reVar st T O) 1).bind (lineB_bind _ _ _ _), rfl⟩
        | _ => simp [lowerPrimOp, ha, hb, emitCmpToTy] at hl
  · cases ha : st.lookupVar? a with
    | none => cases op <;> simp [opOK] at hok <;> simp [lowerPrimOp, ha] at hl
    | some pa =>
    cases hb : st.lookupVar? b with
    | none => cases op <;> simp [opOK] at hok <;> simp [lowerPrimOp, ha, hb] at hl
    | some pb =>
    cases he : st.lookupVar? e with
    | none => cases op <;> simp [opOK] at hok <;> simp [lowerPrimOp, ha, hb, he] at hl
    | some pe =>
      obtain ⟨tA, oa⟩ := pa
      obtain ⟨tB, ob⟩ := pb
      obtain ⟨tE, oe⟩ := pe
      cases op <;> simp [opOK] at hok
      case select s =>
        cases tA with
        | scalar cs =>
          cases cs <;>
            simp [lowerPrimOp, ha, hb, he, LowerState.freshVarReg, LowerState.freshTmp] at hl <;>
            obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := hl
          · refine ⟨by simp [ha, hb, he], ⟨_, rfl⟩, _, (lineN_tmp st 1).bind (lineB_bind _ _ _ _), fun T O h => ?_⟩
            have h1 := h a (by simp); have h2 := h b (by simp); have h3 := h e (by simp)
            rw [ha] at h1; rw [hb] at h2; rw [he] at h3
            exact ⟨_, by simp [lowerPrimOp, h1, h2, h3, LowerState.freshVarReg],
              (lineN_tmp (reVar st T O) 1).bind (lineB_bind _ _ _ _), rfl⟩
          all_goals
            refine ⟨by simp [ha, hb, he], ⟨_, rfl⟩, _, (lineN_tmp st 2).bind (lineB_bind _ _ _ _), fun T O h => ?_⟩
            have h1 := h a (by simp); have h2 := h b (by simp); have h3 := h e (by simp)
            rw [ha] at h1; rw [hb] at h2; rw [he] at h3
            exact ⟨_, by simp [lowerPrimOp, h1, h2, h3, LowerState.freshVarReg, LowerState.freshTmp],
              (lineN_tmp (reVar st T O) 2).bind (lineB_bind _ _ _ _), rfl⟩
        | _ => simp [lowerPrimOp, ha, hb, he] at hl
  · cases op <;> simp [opOK] at hok

theorem mem_unchanged {R : RunCall} {nt : Nat} : ∀ {ins : List LLVMInstr} {σ σ' : ExecState},
    (∀ i ∈ ins, InstrFreshAbove nt i) → execInstrsBy R σ ins = .inr σ' → σ'.mem = σ.mem
  | [], σ, σ', _, h => by cases h; rfl
  | i :: ins, σ, σ', hi, h => by
    simp only [execInstrsBy] at h
    cases hs : stepInstrBy R σ i with
    | inl o => simp [hs] at h
    | inr σ1 =>
      simp only [hs] at h
      rw [mem_unchanged (fun j hj => hi j (List.mem_cons_of_mem _ hj)) h]
      have hj := hi i (by simp)
      cases i <;> try (simp [InstrFreshAbove] at hj)
      all_goals
        simp only [stepInstrBy, binResult, divOrRem, shiftResult] at hs
        repeat' (split at hs)
        all_goals first | (cases hs; rfl) | cases hs

/-- Instructions of words never call, so the callee semantics does not matter. -/
theorem execInstrsBy_congr_fresh {R R' : RunCall} {nt : Nat} : ∀ {ins : List LLVMInstr},
    (∀ i ∈ ins, InstrFreshAbove nt i) → ∀ σ, execInstrsBy R σ ins = execInstrsBy R' σ ins
  | [], _, _ => rfl
  | i :: ins, hi, σ => by
    have hj := hi i (by simp)
    have hs : stepInstrBy R σ i = stepInstrBy R' σ i := by
      cases i <;> first | rfl | (simp [InstrFreshAbove] at hj)
    simp only [execInstrsBy, hs]
    split
    · rfl
    · exact execInstrsBy_congr_fresh (fun j hj => hi j (List.mem_cons_of_mem _ hj)) _

/-- A state that knows only the variables in `args`. -/
theorem restrict_vars (st : LowerState) : ∀ args : List VarId, (∀ a ∈ args, ∃ s o, st.lookupVar? a = some (.scalar s, o)) →
    ∃ T O, ∀ x, (reVar st T O).lookupVar? x = if x ∈ args then st.lookupVar? x else none
  | [], _ => ⟨[], [], fun x => by simp [LowerState.lookupVar?]⟩
  | a :: rest, h => by
    obtain ⟨T, O, ih⟩ := restrict_vars st rest fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨s, o, ha⟩ := h a (by simp)
    refine ⟨(a, .scalar s) :: T, (a, o) :: O, fun x => ?_⟩
    have := lookupVar_bindVar (reVar st T O) a (.scalar s) o x
    rw [ih] at this
    refine this.trans ?_
    by_cases hx : x = a
    · simp [hx, ha]
    · simp [hx]

/-- What one instruction leaves behind when it binds exactly the value `v` in the heap `h1`. -/
abbrev Exactly (v : Val) (h1 : Heap) : Val → Heap → Prop := fun v' h' => v' = v ∧ h' = h1

theorem word_op_step {st : LowerState} {d ty op args ins st1 φ h env σ vals v} (hok : opOK op args = true)
    (hl : lowerPrimOp st d ty op args = some (ins, st1))
    (hE : EnvR φ h.nextAddr st.nextTmp st.nextJpUid st.lookupVar? env σ) (hR : Rel φ h σ.mem)
    (hargs : args.mapM env.lookup? = some vals) (hev : evalPrimOp op vals h = some v) :
    ∃ o, LineB st st1 d ty o ∧ Step mod_ oracle Stops σ ins
      (BindsTo Rel φ h st.nextTmp st.nextJpUid σ st1.nextTmp ty o (Exactly v h)) := by
  by_cases hc : op = .copy
  · subst hc
    rcases args with _ | ⟨a, _ | ⟨_, _⟩⟩
    · simp [opOK] at hok
    rotate_left
    · simp [lowerPrimOp] at hl
    cases ha : st.lookupVar? a with
    | none => simp [lowerPrimOp, ha] at hl
    | some pa =>
      obtain ⟨tA, oa⟩ := pa
      simp [lowerPrimOp, ha] at hl
      obtain ⟨rfl, rfl, rfl⟩ := hl
      obtain ⟨v', h1, h2, h3, h4⟩ := hE a _ _ ha
      simp [h1] at hargs; subst hargs
      simp [evalPrimOp] at hev
      obtain ⟨-, rfl⟩ := hev
      exact ⟨oa, lineB_bind _ _ _ _, .pure σ (fun _ => rfl) ⟨φ, _, h, ⟨rfl, rfl⟩, .refl hR, h2, h3, h4⟩⟩
  · obtain ⟨hsc, ⟨sr, rfl⟩, o, hB, hre⟩ := op_restrict hok hc hl
    obtain ⟨T, O, hTO⟩ := restrict_vars st args hsc
    obtain ⟨st2, hl2, hB2, hnt⟩ := hre T O fun a ha => by rw [hTO, ite_eq_left ha]
    have hJ : EnvLLJ (reVar st T O) env σ := by
      intro x tx ox hx
      rw [hTO] at hx
      split at hx
      · rename_i hm
        obtain ⟨s, o', hs⟩ := hsc x hm
        rw [hs] at hx; cases hx
        obtain ⟨v', h1, h2, h3, -⟩ := hE x _ _ hs
        exact ⟨v', h1, h2.1, h2.2, h3⟩
      · cases hx
    have hfr := lowerPrimOp_freshAbove hok hl
    refine ⟨o, hB, ?_⟩
    have hrun := (op_stepJ hok hl2).2.2.2.2.2.2.2.2
    have hget : ∀ R : RunCall, ∃ σ', execInstrsBy R σ ins = .inr σ' ∧ EnvLLJ st2 (env.bind d v) σ' :=
      fun R => hrun R env σ h vals v hJ hargs hev
    obtain ⟨σ', h1, h2⟩ := hget (Calls mod_ oracle 0)
    have hall : ∀ R : RunCall, execInstrsBy R σ ins = .inr σ' := by
      intro R
      rw [← h1]
      exact execInstrsBy_congr_fresh hfr σ
    have hag : AgreeBelow st.nextTmp st.nextJpUid σ σ' :=
      execInstrsBy_preserves_frame (R := Calls mod_ oracle 0) (nt := st.nextTmp) (nj := st.nextJpUid)
        (Pσ := AgreeBelow st.nextTmp st.nextJpUid σ)
        ⟨fun _ _ h => h, fun _ _ h => h, fun τ r lv hf hp => AgreeBelow.trans hp (agree_bind hf τ.mem)
          (Nat.le_refl _) (Nat.le_refl _)⟩ ins hfr (fun _ _ => rfl) h1
    obtain ⟨v', e1, e2, e3, e4⟩ := h2 d (.scalar sr) o (by rw [hB2.lookup]; simp)
    simp [lookup_bind] at e1; subst e1
    refine .pure σ' hall ⟨φ, _, h, ⟨rfl, rfl⟩, ⟨⟨by rw [mem_unchanged hfr h1]; exact hR, Nat.le_refl _, fun _ _ => rfl⟩, hag⟩,
      ⟨e2, e3⟩, ?_, ?_⟩
    · rw [hnt, hB2.nj] at e4; exact e4
    · rintro a rfl; simp [ValLL] at e2

/-! ## Operations on objects -/

theorem shim_name {f : String} (hf : f.startsWith "lean_native_rt_" = true) (hM : NoShimFns mod_) :
    mod_.fns.find? (fun g => g.name == f) = none := hM f hf

theorem getScalar_llvm {s sym w} (h : ctorGetScalarShim? s = some (sym, w)) : sym.startsWith "llvm." = false := by
  cases s <;> simp [ctorGetScalarShim?] at h <;> (obtain ⟨rfl, rfl⟩ := h; simp)

theorem setScalar_llvm {s sym w} (h : ctorSetScalarShim? s = some (sym, w)) : sym.startsWith "llvm." = false := by
  cases s <;> simp [ctorSetScalarShim?] at h <;> (obtain ⟨rfl, rfl⟩ := h; simp)

theorem call_lt (st : LowerState) {k : Nat} (s : String) (hk : 0 < k) {d : VarId} {ty : LNIRType} {o : Operand} :
    st.nextTmp < ((({ st with nextTmp := st.nextTmp + k } : LowerState).needExtern s).bindVar d ty o).nextTmp :=
  Nat.lt_of_lt_of_le (by simp; omega) (lineN_ext ({ st with nextTmp := st.nextTmp + k } : LowerState) s).nt

theorem call_le (st : LowerState) (k : Nat) (s : String) {d : VarId} {ty : LNIRType} {o : Operand} :
    st.nextTmp + k ≤ ((({ st with nextTmp := st.nextTmp + k } : LowerState).needExtern s).bindVar d ty o).nextTmp :=
  (lineN_ext ({ st with nextTmp := st.nextTmp + k } : LowerState) s).nt

theorem BindsTo.after {φ h nt nj σ σ1 nt1 ty op Q σ' φ1 h1} (hB : BindsTo Rel φ1 h1 nt nj σ1 nt1 ty op Q σ')
    (m : Moved Rel φ h nt nj σ φ1 h1 σ1) : BindsTo Rel φ h nt nj σ nt1 ty op Q σ' := by
  obtain ⟨φ', v, h', q, m', r⟩ := hB
  exact ⟨φ', v, h', q, m.trans m' (Nat.le_refl _) (Nat.le_refl _), r⟩

theorem Moved.bind {φ h nt nj σ φ' h' σ' r lv} (m : Moved Rel φ h nt nj σ φ' h' σ')
    (ha : AgreeBelow nt nj σ' (bindReg σ' r lv)) : Moved Rel φ h nt nj σ φ' h' (bindReg σ' r lv) :=
  ⟨⟨m.rel, m.next, m.keep⟩, AgreeBelow.trans m.agree ha (Nat.le_refl _) (Nat.le_refl _)⟩

theorem EnvR.typed {φ na nt nj L env σ x ty op} (hE : EnvR φ na nt nj L env σ) (hx : L x = some (ty, op)) (t : LLVMType) :
    evalTypedOperand σ t op = evalOperand σ op := by
  obtain ⟨_, _, _, h, _⟩ := hE x _ _ hx
  exact evalTypedOperand_of_opOldJ σ t h

theorem below1 {n : Nat} {v : Val} (h : ∀ a, v = .ptr a → a < n) : ValsBelow n [v] := by
  intro x hx a ha; simp at hx; subst hx; exact h a ha

theorem below2 {n : Nat} {v w : Val} (h : ∀ a, v = .ptr a → a < n) (h' : ∀ a, w = .ptr a → a < n) : ValsBelow n [v, w] := by
  intro x hx a ha
  simp at hx
  rcases hx with rfl | rfl
  · exact h a ha
  · exact h' a ha

theorem vrel_i32 (φ : AddrMap) {n : Nat} (hn : n < 2 ^ 31) :
    VRel φ (.scalar .i32) (.word .i32 (BitVec.ofNat 64 n)) (.bits .i32 (BitVec.ofNat 32 n)) ∧
      (BitVec.ofNat 64 n).toNat = n := by
  have h1 : (BitVec.ofNat 64 n).toNat = n := by simp; omega
  refine ⟨⟨⟨rfl, by rw [h1]; rfl⟩, ?_⟩, h1⟩
  have h := Nat.and_two_pow_sub_one_eq_mod (n % 2 ^ 64) 32
  simp only [Nat.reducePow, Nat.reduceSub] at h
  apply BitVec.eq_of_toNat_eq
  simp [ScalarTy.clamp, ScalarTy.mask64, BitVec.toNat_and, h]
  omega

theorem trunc_clamp {s : ScalarTy} (hs : s.bits ≤ 32) (n : Nat) :
    (BitVec.ofNat 64 n).truncate (intWidthOfScalar s).bits =
      BitVec.ofNat (intWidthOfScalar s).bits (s.clamp (BitVec.ofNat 64 n)).toNat := by
  have h8 := Nat.and_two_pow_sub_one_eq_mod (n % 2 ^ 64) 8
  have h1 := Nat.and_two_pow_sub_one_eq_mod (n % 2 ^ 64) 1
  have h16 := Nat.and_two_pow_sub_one_eq_mod (n % 2 ^ 64) 16
  have h32 := Nat.and_two_pow_sub_one_eq_mod (n % 2 ^ 64) 32
  simp only [Nat.reducePow, Nat.reduceSub] at h1 h8 h16 h32
  cases s <;> simp [ScalarTy.bits] at hs <;> apply BitVec.eq_of_toNat_eq <;>
    simp [ScalarTy.clamp, ScalarTy.mask64, BitVec.toNat_and, intWidthOfScalar, IntWidth.bits, h1, h8, h16, h32]

theorem clamp_i64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.and_two_pow_sub_one_eq_mod x.toNat 64
  simp only [Nat.reducePow, Nat.reduceSub] at h
  simp [ScalarTy.clamp, ScalarTy.mask64, BitVec.toNat_and, h]
  omega

theorem zext_word {s : ScalarTy} (hs : s.bits ≤ 32) (a : BitVec 64) (ha : s.clamp a = a) :
    (BitVec.ofNat (intWidthOfScalar s).bits a.toNat).setWidth 64 = a ∧ a.toNat < 2 ^ 32 := by
  have h8 := Nat.and_two_pow_sub_one_eq_mod a.toNat 8
  have h1 := Nat.and_two_pow_sub_one_eq_mod a.toNat 1
  have h16 := Nat.and_two_pow_sub_one_eq_mod a.toNat 16
  have h32 := Nat.and_two_pow_sub_one_eq_mod a.toNat 32
  simp only [Nat.reducePow, Nat.reduceSub] at h1 h8 h16 h32
  have hc := congrArg BitVec.toNat ha
  cases s <;> simp [ScalarTy.bits] at hs <;>
    simp [ScalarTy.clamp, ScalarTy.mask64, BitVec.toNat_and, h1, h8, h16, h32] at hc <;>
    refine ⟨BitVec.eq_of_toNat_eq ?_, by omega⟩ <;>
    simp [intWidthOfScalar, IntWidth.bits] <;> omega

variable {sig : String → Option (List LLVMType × LNIRType)}
  {ext : String → List Val → Heap → (Val → Heap → Prop) → Prop}

theorem obj_op_step (L : RtLaws oracle Stops Safe Rel sig ext) (hM : NoShimFns mod_)
    {st : LowerState} {d ty op args ins st1 φ h env σ vals v} (hok : objOpOK op args = true)
    (hl : lowerPrimOp st d ty op args = some (ins, st1))
    (hE : EnvR φ h.nextAddr st.nextTmp st.nextJpUid st.lookupVar? env σ) (hR : Rel φ h σ.mem)
    (hargs : args.mapM env.lookup? = some vals) (hev : evalPrimOp op vals h = some v) (hrd : ReadsCtor op vals h) :
    ∃ o, LineB st st1 d ty o ∧ Step mod_ oracle Stops σ ins
      (BindsTo Rel φ h st.nextTmp st.nextJpUid σ st1.nextTmp ty o (Exactly v h)) := by
  have hvar : ∀ {nj : Nat} r, RegBelowJ st.nextTmp nj r → varReg d st.nextTmp ≠ r := fun _ hr => varReg_freshJ hr d
  rcases args with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> cases op <;> simp [objOpOK] at hok
  case projObj i =>
    obtain ⟨oa, ha, rfl, hi, rfl, rfl⟩ := lowerPrimOp_projObj hl
    refine ⟨_, lineB_call st 1 "lean_native_rt_ctor_get" d .obj (.reg (varReg d st.nextTmp)), ?_⟩
    obtain ⟨va, h1, h2, h3, h4⟩ := hE a _ _ ha
    simp [h1] at hargs; subst hargs
    obtain ⟨hi1, hi2⟩ := vrel_i32 φ hi
    exact obeys_step (tys := [.obj, .scalar .i32]) (vals := [va, .word .i32 (BitVec.ofNat 64 i)])
      (lvs := [_, _]) L.get (by simp)
      (shim_name (by simp) hM) hR rfl ⟨h2, hi1, trivial⟩ (by simp [hE.typed ha]; rfl) (below2 h4 (by simp))
      ⟨va, _, v, rfl, hrd va (by simp), by rw [hi2]; exact hev, rfl, rfl⟩ rfl hvar (opOld_var _ (call_lt st _ (by omega)))
  case projScalar i s =>
    obtain ⟨oa, sym, w, ha, rfl, hi, hsh, rfl, rfl⟩ := lowerPrimOp_projScalar hl
    refine ⟨_, lineB_call st 1 sym d (.scalar s) (.reg (varReg d st.nextTmp)), ?_⟩
    obtain ⟨va, h1, h2, h3, h4⟩ := hE a _ _ ha
    simp [h1] at hargs; subst hargs
    obtain ⟨hi1, hi2⟩ := vrel_i32 φ hi
    have hp := ctorGetScalarShim_prefix hsh
    exact obeys_step (tys := [.obj, .scalar .i32]) (vals := [va, .word .i32 (BitVec.ofNat 64 i)])
      (lvs := [_, _]) (L.getScalar s sym w hsh) (getScalar_llvm hsh)
      (shim_name hp hM) hR rfl ⟨h2, hi1, trivial⟩ (by simp [hE.typed ha]; rfl) (below2 h4 (by simp))
      ⟨va, _, v, rfl, hrd va (by simp), by rw [hi2]; exact hok, by rw [hi2]; exact hev, rfl, rfl⟩ rfl hvar
      (opOld_var _ (call_lt st _ (by omega)))
  case ctorTag =>
    obtain ⟨oa, ha, rfl, rfl, rfl⟩ := lowerPrimOp_ctorTag hl
    refine ⟨_, lineB_call st 1 "lean_native_rt_obj_tag" d (.scalar .i32) (.reg (varReg d st.nextTmp)), ?_⟩
    obtain ⟨va, h1, h2, h3, h4⟩ := hE a _ _ ha
    simp [h1] at hargs; subst hargs
    exact obeys_step (tys := [.obj]) (vals := [va]) (lvs := [_]) L.tag (by simp) (shim_name (by simp) hM) hR rfl
      ⟨h2, trivial⟩ (by simp [hE.typed ha]) (below1 h4) ⟨v, hev, rfl, rfl⟩ rfl hvar
      (opOld_var _ (call_lt st _ (by omega)))
  case isShared =>
    obtain ⟨oa, ha, rfl, rfl, rfl⟩ := lowerPrimOp_isShared hl
    refine ⟨_, lineB_call st 2 "lean_native_rt_is_exclusive_obj" d (.scalar .i8) (.reg (tmpReg (st.nextTmp + 1))), ?_⟩
    obtain ⟨va, h1, h2, h3, h4⟩ := hE a _ _ ha
    simp [h1] at hargs; subst hargs
    obtain ⟨b, rfl, hb⟩ : ∃ b, v = .word .i8 b ∧ (b = 0#64 ∨ b = 1#64) := by
      cases va <;> simp [evalPrimOp] at hev
      · exact ⟨_, hev.symm, Or.inr rfl⟩
      · obtain ⟨o, -, rfl⟩ := hev
        refine ⟨_, rfl, ?_⟩
        split <;> simp
    refine Step.cons ((obeys_step (nt := st.nextTmp) (nj := st.nextJpUid) (nt1 := st.nextTmp + 1) (tys := [.obj]) (vals := [va]) (lvs := [_])
      (Q := Exactly (.word .i8 (b ^^^ 1#64)) h) L.exclusive (by simp)
      (shim_name (by simp) hM) hR rfl ⟨h2, trivial⟩ (by simp [hE.typed ha]) (below1 h4) ⟨va, b, rfl, hev, rfl, rfl⟩ rfl
      (fun _ hr => tmpReg_freshJ hr) (opOld_tmp (by omega))).mono ?_)
    rintro σ1 ⟨φ1, _, _, ⟨rfl, rfl⟩, m, hv, -, -⟩
    refine .pure (bindReg σ1 (tmpReg (st.nextTmp + 1)) (.bits .i8 (BitVec.ofNat 8 b.toNat))) (fun R => ?_)
      ⟨φ1, _, _, ⟨rfl, rfl⟩, m.bind (agree_tmp (by omega) _), ?_, opOld_tmp (call_le st 2 _), by simp⟩
    · have hv' := hv.1.2
      simp only [execInstrsBy, stepInstrBy, hv']
      rcases hb with rfl | rfl <;> rfl
    · rw [eval_bindReg_self]
      exact ⟨⟨rfl, rfl⟩, by rcases hb with rfl | rfl <;> rfl⟩
  case box s =>
    by_cases hs : s = .i32
    · subst hs
      obtain ⟨oa, ha, rfl, rfl, rfl⟩ := lowerPrimOp_box32 hl
      refine ⟨_, lineB_call st 1 "lean_native_rt_box_uint32" d .obj (.reg (varReg d st.nextTmp)), ?_⟩
      obtain ⟨va, h1, h2, h3, h4⟩ := hE a _ _ ha
      simp [h1] at hargs; subst hargs
      exact obeys_step (tys := [.scalar .i32]) (vals := [va]) (lvs := [_]) L.box32 (by simp) (shim_name (by simp) hM) hR rfl
        ⟨h2, trivial⟩ (by simp [hE.typed ha]) (below1 h4) ⟨v, hev, rfl, rfl⟩ rfl hvar
        (opOld_var _ (call_lt st _ (by omega)))
    · obtain ⟨oa, ha, rfl, hw, rfl, rfl⟩ := lowerPrimOp_boxS hs hl
      refine ⟨_, lineB_call st 2 "lean_native_rt_box" d .obj (.reg (varReg d st.nextTmp)), ?_⟩
      obtain ⟨va, h1, h2, h3, h4⟩ := hE a _ _ ha
      simp [h1] at hargs; subst hargs
      obtain ⟨x, rfl, hx⟩ := valLL_scalar h2.1
      have hN : s.clamp x = x := h2.2
      simp [evalPrimOp, hw] at hev; subst hev
      obtain ⟨hz, hlt⟩ := zext_word hw x hN
      refine Step.cons (.pure (bindReg σ (tmpReg (st.nextTmp + 1)) (.bits .i64 x)) (fun R => ?_) ?_)
      · simp only [execInstrsBy, stepInstrBy, hx]
        cases s <;> simp [ScalarTy.bits] at hw hs <;>
          exact congrArg (fun y => Sum.inr (bindReg σ (tmpReg (st.nextTmp + 1)) (.bits .i64 y))) hz
      · have m : Moved Rel φ h st.nextTmp st.nextJpUid σ φ h (bindReg σ (tmpReg (st.nextTmp + 1)) (.bits .i64 x)) :=
          (Moved.refl hR).bind (agree_tmp (by omega) _)
        refine Step.mono (P := BindsTo Rel φ h st.nextTmp st.nextJpUid (bindReg σ (tmpReg (st.nextTmp + 1)) (.bits .i64 x))
          ((({ st with nextTmp := st.nextTmp + 2 } : LowerState).needExtern "lean_native_rt_box").bindVar d .obj
            (.reg (varReg d st.nextTmp))).nextTmp .obj (.reg (varReg d st.nextTmp)) (Exactly (.imm x.toNat) h))
          (obeys_step (nt := st.nextTmp) (nj := st.nextJpUid) (tys := [.scalar .i64]) (vals := [.word .i64 x])
          (lvs := [.bits .i64 x]) (Q := Exactly (.imm x.toNat) h) L.box (by simp)
          (shim_name (by simp) hM) m.rel rfl ⟨⟨⟨rfl, by simp [intWidthOfScalar, IntWidth.bits]⟩, ?_⟩, trivial⟩ ?_
          (below1 (by simp)) ⟨x, rfl, by omega, rfl, rfl⟩ rfl hvar
          (opOld_var _ (call_lt st (k := 2) _ (by omega)))) fun _ hB => ?_
        · exact clamp_i64 x
        · simp [evalTypedOperand, evalOperand, lookupReg, bindReg]
        · rw [hN]; exact hB.after m
  case unbox s =>
    by_cases hs : s = .i32
    · subst hs
      obtain ⟨oa, ha, rfl, rfl, rfl⟩ := lowerPrimOp_unbox32 hl
      refine ⟨_, lineB_call st 1 "lean_native_rt_unbox_uint32" d (.scalar .i32) (.reg (varReg d st.nextTmp)), ?_⟩
      obtain ⟨va, h1, h2, h3, h4⟩ := hE a _ _ ha
      simp [h1] at hargs; subst hargs
      exact obeys_step (tys := [.obj]) (vals := [va]) (lvs := [_]) L.unbox32 (by simp) (shim_name (by simp) hM) hR rfl
        ⟨h2, trivial⟩ (by simp [hE.typed ha]) (below1 h4) ⟨v, hev, rfl, rfl⟩ rfl hvar
        (opOld_var _ (call_lt st _ (by omega)))
    · obtain ⟨oa, ha, rfl, hw, rfl, rfl⟩ := lowerPrimOp_unboxS hs hl
      refine ⟨_, lineB_call st 2 "lean_native_rt_unbox" d (.scalar s) (.reg (varReg d st.nextTmp)), ?_⟩
      obtain ⟨va, h1, h2, h3, h4⟩ := hE a _ _ ha
      simp [h1] at hargs; subst hargs
      cases va with
      | imm n =>
        simp [evalPrimOp, hw] at hev; subst hev
        refine Step.cons ((obeys_step (nt := st.nextTmp) (nj := st.nextJpUid) (nt1 := st.nextTmp + 2) (tys := [.obj]) (vals := [.imm n]) (lvs := [_])
          (Q := Exactly (.word .i64 (BitVec.ofNat 64 n)) h) L.unbox (by simp)
          (shim_name (by simp) hM) hR rfl ⟨h2, trivial⟩ (by simp [hE.typed ha]) (below1 h4) ⟨n, rfl, rfl, rfl⟩ rfl
          (below_later (Nat.le_succ _) (Nat.le_refl _) fun _ hr => tmpReg_freshJ hr) (opOld_tmp (by omega))).mono ?_)
        rintro σ1 ⟨φ1, _, _, ⟨rfl, rfl⟩, m, hv, -, -⟩
        refine .pure (bindReg σ1 (varReg d st.nextTmp) (.bits (intWidthOfScalar s)
            ((BitVec.ofNat 64 n).truncate (intWidthOfScalar s).bits))) (fun R => ?_)
          ⟨φ1, _, _, ⟨rfl, rfl⟩, m.bind (agree_var d (Nat.le_refl _) _), ?_,
            opOld_var _ (call_lt st (k := 2) _ (by omega)), by simp⟩
        · have hv' := hv.1.2
          simp only [execInstrsBy, stepInstrBy, hv']
          cases s <;> simp [ScalarTy.bits] at hw hs <;> simp [intWidthOfScalar, IntWidth.bits] <;>
            refine congrArg (fun y => bindReg σ1 (varReg d st.nextTmp) (.bits _ y)) (BitVec.eq_of_toNat_eq ?_) <;> simp <;> omega
        · rw [eval_bindReg_self]
          exact ⟨⟨rfl, by rw [trunc_clamp hw]⟩, by simp [ValNorm, clamp_idem]⟩
      | _ => simp [evalPrimOp] at hev
  case trunc s1 s =>
    cases s1 <;> simp at hok
    obtain ⟨oa, ha, rfl, hcase⟩ := lowerPrimOp_trunc64 hl
    obtain ⟨va, h1, h2, h3, h4⟩ := hE a _ _ ha
    simp [h1] at hargs; subst hargs
    obtain ⟨x, rfl, hx⟩ := valLL_scalar h2.1
    replace hx : evalOperand σ oa = .bits .i64 x := by
      rw [hx]; exact congrArg (LLVMVal.bits .i64) (BitVec.setWidth_eq x)
    have hv : v = .word s (s.clamp x) := by
      cases s <;> simpa [evalPrimOp, ScalarTy.bits] using hev.symm
    subst hv
    split at hcase
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hcase
      refine ⟨_, (lineN_tmp st 1).bind (lineB_bind _ _ _ _), ?_⟩
      refine .pure (bindReg σ (varReg d st.nextTmp) (.bits (intWidthOfScalar s) (x.truncate (intWidthOfScalar s).bits)))
        (fun R => ?_) ⟨φ, _, _, ⟨rfl, rfl⟩, (Moved.refl hR).bind (agree_var d (Nat.le_refl _) _), ?_,
          opOld_var _ (Nat.lt_succ_self _), by simp⟩
      · simp only [execInstrsBy, stepInstrBy, hx]
        cases s <;> simp [ScalarTy.bits] at hw <;> simp [intWidthOfScalar, IntWidth.bits]
      · rw [eval_bindReg_self]
        have := trunc_clamp hw x.toNat
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
        exact ⟨⟨rfl, by rw [this, BitVec.ofNat_toNat]⟩, by simp [ValNorm, clamp_idem]⟩
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hcase
      refine ⟨_, lineB_bind _ _ _ _, .pure σ (fun _ => rfl) ⟨φ, _, _, ⟨rfl, rfl⟩, .refl hR, ?_, h3, by simp⟩⟩
      have hc : s.clamp x = x := by cases s <;> simp [ScalarTy.bits] at hw <;> exact clamp_i64 x
      rw [hc]
      cases s <;> simp [ScalarTy.bits] at hw <;> exact ⟨⟨rfl, h2.1.2⟩, hc⟩

/-! ## Reference counts -/

/-- `m` calls of `inc` or `dec` do what one LNIR0 instruction with count `m` does. -/
theorem rc_step (L : RtLaws oracle Stops Safe Rel sig ext) (hM : NoShimFns mod_) (inc : Bool) {nt nj : Nat} {op : Operand}
    {v : Val} (ho : OpOldJ nt nj op) : ∀ (m : Nat) {φ : AddrMap} {h h1 : Heap} {σ : ExecState}, Rel φ h σ.mem →
    ValRel φ v (evalOperand σ op) → (∀ a, v = .ptr a → a < h.nextAddr) →
    (if inc then incSteps v m h else decSteps v m h) = some h1 →
    (∀ j h', j ≤ m → (if inc then incSteps v j h else decSteps v j h) = some h' → Safe h') →
    Step mod_ oracle Stops σ
      (List.replicate m (rcInstr (if inc then "lean_native_rt_inc" else "lean_native_rt_dec") op))
      fun σ' => ∃ φ', Moved Rel φ h nt nj σ φ' h1 σ'
  | 0, φ, h, h1, σ, hR, _, _, hs, _ => by
    have : h = h1 := by cases inc <;> simpa [incSteps, decSteps] using hs
    subst this
    exact .pure σ (fun _ => rfl) ⟨φ, .refl hR⟩
  | m + 1, φ, h, h1, σ, hR, hv, hp, hs, hS => by
    obtain ⟨h2, e1, e2⟩ : ∃ h2, (if inc then heapRcInc h v 1 else heapRcDec h v 1) = some h2 ∧
        (if inc then incSteps v m h2 else decSteps v m h2) = some h1 := by
      cases inc <;> simp [incSteps, decSteps, Option.bind_eq_some_iff] at hs ⊢ <;> exact hs
    have hS' : ∀ j h', j ≤ m → (if inc then incSteps v j h2 else decSteps v j h2) = some h' → Safe h' := fun j h' hj he =>
      hS (j + 1) h' (Nat.succ_le_succ hj) (by cases inc <;> simp at e1 he <;> simp [incSteps, decSteps, e1, he])
    have hO : Obeys oracle Stops Rel (if inc then "lean_native_rt_inc" else "lean_native_rt_dec") [.ptr 0] .unit
        fun vs h Q => ∃ v h', vs = [v] ∧ (if inc then heapRcInc h v 1 else heapRcDec h v 1) = some h' ∧ Safe h' ∧ Q .unit h' := by
      cases inc
      · exact L.dec
      · exact L.inc
    rw [List.replicate_succ]
    refine Step.cons ((obeys_stepV (nt := nt) (nj := nj) (tys := [.obj]) (vals := [v]) (lvs := [_]) (Q := fun _ h' => h' = h2) hO
      (by cases inc <;> simp) (by cases inc <;> exact shim_name (by simp) hM) hR rfl ⟨hv, trivial⟩
      (by simp [evalTypedOperand_of_opOldJ σ _ ho]) (below1 hp) ⟨v, h2, rfl, e1, hS' 0 h2 (Nat.zero_le _) (by cases inc <;> rfl), rfl⟩).mono ?_)
    rintro σ1 ⟨φ1, _, _, rfl, m1, -⟩
    refine (rc_step L hM inc ho m m1.rel ?_ (fun a ha => Nat.lt_of_lt_of_le (hp a ha) m1.next) e2 hS').mono ?_
    · rw [evalOperand_agreeBelow ho m1.agree]; exact vrel_agree (ty := .obj) m1.keep hp hv
    · rintro σ2 ⟨φ2, m2⟩; exact ⟨φ2, m1.trans m2 (Nat.le_refl _) (Nat.le_refl _)⟩

/-! ## Allocation -/

/-- The lists have the same length and `R` holds position by position. -/
def Pairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Pairs R as bs
  | _, _ => False

theorem Pairs.append {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β} {as' bs'}, Pairs R as bs →
    Pairs R as' bs' → Pairs R (as ++ as') (bs ++ bs')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, h, h' => ⟨h.1, h.2.append h'⟩

theorem writes_step (hM : NoShimFns mod_) : ∀ (ws : List (GlobalSym × List LLVMVal)) (ins : List LLVMInstr) {σ : ExecState}
    {P : ByteMem → Prop}, CallsThen oracle Stops ws σ.mem P →
    Pairs (fun w i => ∃ ty args, i = LLVMInstr.call none ty w.1 args ∧ w.1.startsWith "llvm." = false ∧
      w.1.startsWith "lean_native_rt_" = true ∧
      ∀ m, args.map (fun p => evalTypedOperand { σ with mem := m } p.1 p.2) = w.2) ws ins →
    Step mod_ oracle Stops σ ins fun σ' => ∃ m, σ' = { σ with mem := m } ∧ P m
  | [], [], σ, P, h, _ =>
     .pure σ (fun _ => rfl) ⟨σ.mem, rfl, h⟩
  | [], _ :: _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, h => h.elim
  | w :: ws, _ :: _, σ, P, h, ⟨⟨ty, args, hi, h1, h2, h3⟩, hr⟩ => by
    subst hi
    refine Step.cons ((call_stepV h1 (hM _ h2) (h3 σ.mem) h).mono ?_)
    rintro σ' ⟨er, hp, rfl⟩
    exact (writes_step hM ws _ (σ := { σ with mem := er.mem }) hp hr).mono fun _ hq => hq

theorem mapM_vals {φ na nt nj L env σ} (hE : EnvR φ na nt nj L env σ) : ∀ (objs : List VarId) (ops : List Operand) vals,
    ops.length = objs.length → (∀ (i : Nat) (v : VarId), objs[i]? = some v → ∃ op, ops[i]? = some op ∧ L v = some (.obj, op)) →
    objs.mapM env.lookup? = some vals →
    TysO φ (vals.map fun _ => .obj) vals (ops.map (evalOperand σ)) ∧ ValsBelow na vals ∧ vals.length = objs.length ∧
      ∀ op ∈ ops, OpOldJ nt nj op
  | [], [], vals, _, _, h => by simp at h; subst h; exact ⟨trivial, fun _ h => by simp at h, rfl, by simp⟩
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | x :: xs, o :: os, vals, hl, hi, h => by
    obtain ⟨op, h0, hx⟩ := hi 0 x rfl
    simp at h0; subst h0
    obtain ⟨v, h1, h2, h3, h4⟩ := hE x _ _ hx
    cases hr : xs.mapM env.lookup? with
    | none => simp [List.mapM_cons, h1, hr] at h
    | some vs =>
      simp [List.mapM_cons, h1, hr] at h; subst h
      obtain ⟨a1, a2, a3, a4⟩ := mapM_vals hE xs os vs (by simpa using hl) (fun i v hv => hi (i + 1) v (by simpa using hv)) hr
      refine ⟨⟨h2, a1⟩, ?_, by simp [a3], ?_⟩
      · intro w hw a ha
        rcases List.mem_cons.1 hw with rfl | hw
        · exact h4 a ha
        · exact a2 w hw a ha
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact h3
        · exact a4 w hw

theorem evalJ_with {nt nj n op} {σ : ExecState} {d : RegName} {lv : LLVMVal} {m : ByteMem} (ho : OpOldJ nt nj op) (hn : nt ≤ n)
    {dv : VarId} (hd : d = varReg dv n) (t : LLVMType) (m' : ByteMem) :
    evalTypedOperand { bindReg { σ with mem := m } d lv with mem := m' } t op = evalOperand σ op := by
  subst hd
  rw [evalTypedOperand_of_opOldJ _ t ho]
  exact evalOperand_agreeBelow ho (σ1 := σ) (fun r hr => agree_var (nj := nj) dv hn m r hr)

theorem scWrites_ins {φ na nt nj L env} {σ : ExecState} (hE : EnvR φ na nt nj L env σ) (d : VarId) (p : BitVec 64) (m : ByteMem) :
    ∀ (scs : List (VarId × ScalarTy)) (scR : List (Operand × ScalarTy × String × IntWidth)) (ps : List (ScalarTy × BitVec 64)) (c : Nat),
    scR.length = scs.length → (∀ (i : Nat) (v : VarId) (s : ScalarTy), scs[i]? = some (v, s) →
        ∃ op sym w, scR[i]? = some (op, s, sym, w) ∧ L v = some (.scalar s, op) ∧ ctorSetScalarShim? s = some (sym, w)) →
    scs.mapM (scPair env) = some ps →
    Pairs (fun w i => ∃ ty args, i = LLVMInstr.call none ty w.1 args ∧ w.1.startsWith "llvm." = false ∧
      w.1.startsWith "lean_native_rt_" = true ∧
      ∀ m', args.map (fun q => evalTypedOperand
        { bindReg { σ with mem := m } (varReg d nt) (.ptr p) with mem := m' } q.1 q.2) = w.2)
      (scWrites p c ps) (scEmit (varReg d nt) c scR) ∧ (∀ x ∈ ps, (ctorSetScalarShim? x.1).isSome) ∧ ps.map (·.1) = scs.map (·.2)
  | [], [], ps, _, _, _, h => by simp at h; subst h; exact ⟨trivial, by simp, rfl⟩
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl
  | (x, s) :: xs, r :: rs, ps, c, hl, hi, h => by
    obtain ⟨op, sym, w, h0, hx, hsh⟩ := hi 0 x s rfl
    simp at h0; subst h0
    cases hy : scPair env (x, s) with
    | none => simp [List.mapM_cons, hy] at h
    | some y =>
    cases hr : xs.mapM (scPair env) with
    | none => simp [List.mapM_cons, hy, hr] at h
    | some ys =>
      simp [List.mapM_cons, hy, hr] at h; subst h
      obtain ⟨bv, h1, rfl⟩ := scPair_spec hy
      obtain ⟨v, h1', h2, h3, -⟩ := hE x _ _ hx
      rw [h1] at h1'; cases h1'
      obtain ⟨a1, a2, a3⟩ := scWrites_ins hE d p m xs rs ys (c + s.byteSize) (by simpa using hl)
        (fun i v s hv => hi (i + 1) v s (by simpa using hv)) hr
      have hw : w = intWidthOfScalar s := by cases s <;> simp [ctorSetScalarShim?] at hsh <;> exact hsh.2.symm
      refine ⟨?_, by simpa [hsh] using a2, by simp [a3]⟩
      simp only [scWrites, hsh, scEmit, List.cons_append, List.nil_append]
      refine ⟨⟨_, _, rfl, setScalar_llvm hsh, ctorSetScalarShim_prefix hsh, fun m' => ?_⟩, a1⟩
      have e := evalJ_with (σ := σ) (lv := .ptr p) (m := m) h3 (Nat.le_refl nt) (dv := d) rfl (.int w) m'
      have hc : s.clamp bv = bv := h2.2
      subst hw
      simp only [List.map_cons, List.map_nil]
      rw [e, h2.1.2, hc]
      simp [evalTypedOperand, evalOperand, lookupReg, bindReg]

theorem csets_ins {nt nj : Nat} {σ : ExecState} (d : VarId) (p : BitVec 64) (m : ByteMem) : ∀ (ops : List Operand) (k : Nat),
    (∀ op ∈ ops, OpOldJ nt nj op) →
    Pairs (fun w i => ∃ ty args, i = LLVMInstr.call none ty w.1 args ∧ w.1.startsWith "llvm." = false ∧
      w.1.startsWith "lean_native_rt_" = true ∧
      ∀ m', args.map (fun q => evalTypedOperand
        { bindReg { σ with mem := m } (varReg d nt) (.ptr p) with mem := m' } q.1 q.2) = w.2)
      (((ops.map (evalOperand σ)).zipIdx k).map fun x =>
        ("lean_native_rt_ctor_set", [.ptr p, .bits .i32 (BitVec.ofNat 32 x.2), x.1]))
      ((ops.zipIdx k).map (csetInstr (varReg d nt)))
  | [], _, _ => trivial
  | o :: os, k, h => by
    simp only [List.map_cons, List.zipIdx_cons]
    refine ⟨⟨_, _, rfl, by simp, by simp, fun m' => ?_⟩, csets_ins d p m os (k + 1) fun op hop => h op (List.mem_cons_of_mem _ hop)⟩
    have e := evalJ_with (σ := σ) (lv := .ptr p) (m := m) (h o (by simp)) (Nat.le_refl nt) (dv := d) rfl (.ptr 0) m'
    simp only [List.map, e]
    simp [evalTypedOperand, evalOperand, lookupReg, bindReg]

/-- The calls of one allocation, with or without a cell to reuse. -/
theorem ctor_step (L : RtLaws oracle Stops Safe Rel sig ext) (hM : NoShimFns mod_) {st : LowerState} {slot? : Option (VarId × Operand)}
    {d : VarId} {tag : Nat} {objs : List VarId} {scs : List (VarId × ScalarTy)} {ins : List LLVMInstr} {st1 : LowerState}
    {φ h env σ objVals scVals sv? v h1}
    (hl : emitCtorInitSeq { st with nextTmp := st.nextTmp + 1 } (slot?.map (·.2)) (varReg d st.nextTmp) tag objs scs = some (ins, st1))
    (htag : tag < 244) (hsz : scs.foldl (fun acc x => acc + x.2.byteSize) 0 < 1024) (hal : scAligned (objs.length * 8) (scs.map (·.2)) = true)
    (hE : EnvR φ h.nextAddr st.nextTmp st.nextJpUid st.lookupVar? env σ) (hR : Rel φ h σ.mem)
    (hslot : ∀ s ∈ slot?, st.lookupVar? s.1 = some (.obj, s.2)) (hsc : ∀ s ∈ sv?, CtorObj h s) (hsv : slot?.map (fun s => env.lookup? s.1) = sv?.map some)
    (hobjs : objs.mapM env.lookup? = some objVals) (hscs : scs.mapM (scPair env) = some scVals)
    (hev : ctorSem h sv? tag objVals scVals = some (v, h1)) (hS : Safe h1) :
    Step mod_ oracle Stops σ ins
      (BindsTo Rel φ h st.nextTmp st.nextJpUid σ (st1.bindVar d .obj (.reg (varReg d st.nextTmp))).nextTmp .obj
        (.reg (varReg d st.nextTmp)) (Exactly v h1)) := by
  obtain ⟨hN, -, hlen, objOps, scR, ⟨ho1, ho2⟩, ⟨hs1, hs2⟩, rfl⟩ := ctorSeq_shape hl
  have hlk : ∀ x, ({ st with nextTmp := st.nextTmp + 1 } : LowerState).lookupVar? x = st.lookupVar? x := fun _ => rfl
  simp only [hlk] at ho2 hs2
  obtain ⟨t1, t2, t3, t4⟩ := mapM_vals hE objs objOps objVals ho1 ho2 hobjs
  have hby := scPairs_bytes hscs
  have hw := fun p m => scWrites_ins hE d p m scs scR scVals (objs.length * 8) hs1 hs2 hscs
  have hlt : st.nextTmp < st1.nextTmp := hN.nt
  obtain ⟨slv?, hslv, hsl1, hsl2, hfst⟩ : ∃ slv? : Option (Val × LLVMVal), slv?.map (·.1) = sv? ∧
      (∀ s ∈ slv?, ValRel φ s.1 s.2 ∧ ValsBelow h.nextAddr [s.1] ∧ CtorObj h s.1) ∧ slv?.map (·.2) = slot?.map (fun s => evalOperand σ s.2) ∧
      ∃ args, ctorCall (slot?.map (·.2)) (varReg d st.nextTmp) tag objs.length (scBytes scVals) =
        .call (some (varReg d st.nextTmp)) (.ptr 0) (ctorFirst (slv?.map (·.2)) tag objVals.length (scBytes scVals)).1 args ∧
        args.map (fun p => evalTypedOperand σ p.1 p.2) = (ctorFirst (slv?.map (·.2)) tag objVals.length (scBytes scVals)).2 := by
    cases slot? with
    | none =>
      cases sv? with
      | some _ => simp at hsv
      | none =>
        refine ⟨none, rfl, by simp, rfl, _, rfl, ?_⟩
        simp [ctorFirst, evalTypedOperand, evalOperand, t3]
    | some s =>
      cases sv? with
      | none => simp at hsv
      | some sv =>
        simp at hsv
        have hsx := hslot s (by simp)
        obtain ⟨v', a1, a2, a3, a4⟩ := hE s.1 _ _ hsx
        rw [hsv] at a1; cases a1
        refine ⟨some (sv, evalOperand σ s.2), rfl, ?_, rfl, _, rfl, ?_⟩
        · intro s hs; simp at hs; subst hs; exact ⟨a2, below1 a4, hsc _ rfl⟩
        · simp only [ctorFirst, Option.map, List.map, hE.typed hsx, t3]; rfl
  obtain ⟨args, hcall, hargs⟩ := hfst
  subst hslv
  rw [← hby, hcall]
  have hA := L.ctor φ h σ.mem slv? tag objVals (objOps.map (evalOperand σ)) scVals v h1 hR htag (by omega) (by omega)
    (hw 0 σ.mem).2.1 (by rw [t3, (hw 0 σ.mem).2.2]; exact hal) t1 t2 hsl1 hev hS
  have hnm : (ctorFirst (slv?.map (·.2)) tag objVals.length (scBytes scVals)).1.startsWith "llvm." = false ∧
      (ctorFirst (slv?.map (·.2)) tag objVals.length (scBytes scVals)).1.startsWith "lean_native_rt_" = true := by
    cases slv? <;> simp [ctorFirst]
  refine Step.cons ((call_step hnm.1 (hM _ hnm.2) hargs hA fun er h => ⟨_, h.choose_spec.1⟩).mono ?_)
  rintro σ1 ⟨er, lv, ⟨p, hd, hthen⟩, hlv, rfl⟩
  rw [hd] at hlv; cases hlv
  have hlo : (objOps.map (evalOperand σ)).length * 8 = objs.length * 8 := by simp [ho1]
  have hall := Pairs.append (csets_ins (σ := σ) d p er.mem objOps 0 t4) (hw p er.mem).1
  refine (writes_step hM _ _ hthen (by rw [ctorWrites, hlo]; exact hall)).mono ?_
  rintro σ' ⟨m, rfl, φ', hAf, hb, hvr⟩
  refine ⟨φ', v, h1, ⟨rfl, rfl⟩, ⟨⟨hAf.rel, hAf.next, hAf.keep⟩, ?_⟩, ?_, opOld_var _ hlt, hb⟩
  · exact fun r hr => agree_var (nj := st.nextJpUid) d (Nat.le_refl _) er.mem r hr
  · have : evalOperand { bindReg { σ with mem := er.mem } (varReg d st.nextTmp) (.ptr p) with mem := m }
        (.reg (varReg d st.nextTmp)) = .ptr p := by simp [evalOperand, lookupReg, bindReg]
    rw [this]; exact hvr

end LeanNative.Proofs.Lowering.RtSim
