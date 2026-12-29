import LeanNative.Proofs.Lowering.RtBlocks
import LeanNative.Proofs.Lowering.ObjUnbox8

/-!
# Code that calls the runtime: the checked fragment and its lowering (`RtCode`)

`rtCode S ret Γ Δ c` decides whether `c` is in the fragment whose emitted code is proved: words, objects,
reference counts, allocation, join points, `cases`, and calls. A call goes to a function of the module (`S.loc`)
or to a declared function (`S.ext`), with exactly the declared types. The `lower_*` lemmas read off what lowering
emits for each instruction, and `rtCode_cfgOK` gives the block structure of the whole fragment.
-/

namespace LeanNative.Proofs.Lowering.RtSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Semantics LeanNative.Backend.TargetIR LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Backend.RuntimeAbi LeanNative.Proofs.Lowering.ObjRel

/-- Signatures of the callees: `loc` for functions of the module, `ext` for declared functions. -/
structure Sigs where
  loc : String → Option (List LNIRType × LNIRType)
  ext : String → Option (List LLVMType × LNIRType)

/-- Types of the variables in scope, newest first. -/
abbrev TyEnv := List (VarId × LNIRType)

/-- Parameter types of the join points in scope. -/
abbrev JPTys := List (JoinPointId × List LNIRType)

def tyOf (Γ : TyEnv) (x : VarId) : Option LNIRType := (Γ.find? (·.1 == x)).map (·.2)

/-- The one-argument operations on objects, boxing, and the conversion of an `i64` to a type that is not wider, which
`RangeSpec` puts in for `unbox` and `uint64_of_nat`. The offset of a scalar read is a multiple of its width: C does not
define the other reads. -/
def objOpOK : PrimOp → List VarId → Bool
  | .projScalar off s, [_] => decide (off % s.byteSize = 0)
  | .projObj _, [_] | .box _, [_] | .unbox _, [_] | .ctorTag, [_] | .isShared, [_] => true
  | .trunc .i64 _, [_] => true
  | _, _ => false

/-- A call of `f` with argument types `tys` and result type `ty` matches its signature. -/
def callOK (S : Sigs) (f : String) (tys : List (Option LNIRType)) (ty : LNIRType) : Bool :=
  !f.startsWith "llvm." &&
    match S.loc f with
    | some (ptys, rty) => (lookupRuntimeShim? f).isNone && !f.startsWith "lean_native_rt_" &&
        decide (tys = ptys.map some) && decide (rty = ty)
    | none => match S.ext f with
      | some (ltys, rty) => decide (tys.map (·.map llvmTypeOfLNIR) = ltys.map some) && decide (rty = ty)
      | none => false

/-- Tag alternatives without binders whose bodies satisfy `p`. -/
def oAlts (p : Code → Bool) : List (Alt Code) → Bool
  | [] => true
  | .ctorAlt _ [] [] b :: r => p b && oAlts p r
  | _ :: _ => false

mutual
/-- The checked fragment. `Γ` types the variables, `Δ` the join points, `ret` is the result type. -/
def rtCode (S : Sigs) (ret : LNIRType) : TyEnv → JPTys → Code → Bool
  | Γ, _, .ret x => decide (tyOf Γ x = some ret)
  | _, _, .unreachable => true
  | Γ, Δ, .letLit d ty _ k => rtCode S ret ((d, ty) :: Γ) Δ k
  | Γ, Δ, .letOp d ty op args k => (opOK op args || objOpOK op args) && rtCode S ret ((d, ty) :: Γ) Δ k
  | Γ, Δ, .alloc d tag objs scs k =>
      decide (tag < 244) && decide (scs.foldl (fun acc x => acc + x.2.byteSize) 0 < 1024) &&
        scAligned (objs.length * 8) (scs.map (·.2)) && rtCode S ret ((d, .obj) :: Γ) Δ k
  | Γ, Δ, .reuse d _ tag objs scs k =>
      decide (tag < 244) && decide (scs.foldl (fun acc x => acc + x.2.byteSize) 0 < 1024) &&
        scAligned (objs.length * 8) (scs.map (·.2)) && rtCode S ret ((d, .obj) :: Γ) Δ k
  | Γ, Δ, .rcInc _ _ k => rtCode S ret Γ Δ k
  | Γ, Δ, .rcDec _ _ k => rtCode S ret Γ Δ k
  | Γ, Δ, .call d ty f args k => callOK S f (args.map (tyOf Γ)) ty && rtCode S ret ((d, ty) :: Γ) Δ k
  | Γ, Δ, .cases x alts none =>
      match tyOf Γ x with
      | some (.scalar _) => rtWAlts S ret Γ Δ alts
      | some .obj => !alts.isEmpty && rtOAlts S ret Γ Δ alts
      | _ => false
  | Γ, Δ, .cases x alts (some c) =>
      match tyOf Γ x with
      | some (.scalar _) => rtWAlts S ret Γ Δ alts && rtCode S ret Γ Δ c
      | _ => false
  | Γ, Δ, .jp id ps body k =>
      rtCode S ret (ps.foldl (fun g p => (p.id, p.ty) :: g) Γ)
          ((id, ps.map (·.ty)) :: Δ.filter (·.1 != id)) body &&
        rtCode S ret Γ ((id, ps.map (·.ty)) :: Δ.filter (·.1 != id)) k
  | Γ, Δ, .jmp id args =>
      match Δ.find? (·.1 == id) with
      | some (_, ptys) => decide (args.map (tyOf Γ) = ptys.map some)
      | none => false
  | _, _, .guard _ _ _ => false

def rtWAlts (S : Sigs) (ret : LNIRType) : TyEnv → JPTys → List (Alt Code) → Bool
  | _, _, [] => true
  | Γ, Δ, .litAlt (.word _ _) b :: r => rtCode S ret Γ Δ b && rtWAlts S ret Γ Δ r
  | _, _, _ :: _ => false

def rtOAlts (S : Sigs) (ret : LNIRType) : TyEnv → JPTys → List (Alt Code) → Bool
  | _, _, [] => true
  | Γ, Δ, .ctorAlt _ [] [] b :: r => rtCode S ret Γ Δ b && rtOAlts S ret Γ Δ r
  | _, _, _ :: _ => false
end

theorem rtWAlts_w {S ret Γ Δ} : ∀ alts, rtWAlts S ret Γ Δ alts = wAlts (rtCode S ret Γ Δ) alts
  | [] => by simp [rtWAlts, wAlts]
  | .litAlt (.word _ _) b :: r => by simp [rtWAlts, wAlts, rtWAlts_w r]
  | .litAlt (.imm _) _ :: _ => by simp [rtWAlts, wAlts]
  | .litAlt .unit _ :: _ => by simp [rtWAlts, wAlts]
  | .ctorAlt .. :: _ => by simp [rtWAlts, wAlts]

theorem rtOAlts_o {S ret Γ Δ} : ∀ alts, rtOAlts S ret Γ Δ alts = oAlts (rtCode S ret Γ Δ) alts
  | [] => by simp [rtOAlts, oAlts]
  | .ctorAlt _ [] [] b :: r => by simp [rtOAlts, oAlts, rtOAlts_o r]
  | .ctorAlt _ [] (_ :: _) _ :: _ => by simp [rtOAlts, oAlts]
  | .ctorAlt _ (_ :: _) _ _ :: _ => by simp [rtOAlts, oAlts]
  | .litAlt _ _ :: _ => by simp [rtOAlts, oAlts]

/-! ## Straight-line steps of the lowering state -/

/-- `st1` differs from `st` only in variables, declarations and a larger register counter. -/
structure Line (st st1 : LowerState) : Prop where
  nt : st.nextTmp ≤ st1.nextTmp
  blk : st1.blocks = st.blocks
  jps : st1.allJps = st.allJps
  nb : st1.nextBlk = st.nextBlk
  nj : st1.nextJpUid = st.nextJpUid
  ls : st1.localSigs = st.localSigs
  es : st1.externSigs = st.externSigs
  act : st1.activeJps = st.activeJps

/-- A step that binds no variable. -/
structure LineN (st st1 : LowerState) : Prop extends Line st st1 where
  tys : st1.varTys = st.varTys
  ops : st1.varOps = st.varOps

/-- A step that binds `d : ty` to `op`. -/
structure LineB (st st1 : LowerState) (d : VarId) (ty : LNIRType) (op : Operand) : Prop extends Line st st1 where
  tys : st1.varTys = (d, ty) :: st.varTys
  ops : st1.varOps = (d, op) :: st.varOps

theorem LineB.lookup {st st1 d ty op} (h : LineB st st1 d ty op) (x : VarId) :
    st1.lookupVar? x = if x = d then some (ty, op) else st.lookupVar? x := by
  rw [← lookupVar_bindVar]
  simp only [LowerState.lookupVar?, h.tys, h.ops, LowerState.bindVar]

theorem LineN.lookup {st st1} (h : LineN st st1) (x : VarId) : st1.lookupVar? x = st.lookupVar? x := by
  simp only [LowerState.lookupVar?, h.tys, h.ops]

theorem lineB_bind (st : LowerState) (d : VarId) (ty : LNIRType) (o : Operand) :
    LineB st (st.bindVar d ty o) d ty o := by
  constructor <;> first | constructor | skip
  all_goals first | rfl | exact Nat.le_refl _

theorem lineN_ext (st : LowerState) (s : String) : LineN st (st.needExtern s) := by
  unfold LowerState.needExtern
  split <;> (constructor <;> first | constructor | skip) <;> first | rfl | exact Nat.le_refl _

theorem lineN_tmp (st : LowerState) (k : Nat) : LineN st { st with nextTmp := st.nextTmp + k } := by
  constructor <;> first | constructor | skip
  all_goals first | rfl | exact Nat.le_add_right _ _

theorem Line.trans {a b c : LowerState} (h : Line a b) (g : Line b c) : Line a c :=
  ⟨Nat.le_trans h.nt g.nt, g.blk.trans h.blk, g.jps.trans h.jps, g.nb.trans h.nb, g.nj.trans h.nj,
    g.ls.trans h.ls, g.es.trans h.es, g.act.trans h.act⟩

theorem LineN.trans {a b c : LowerState} (h : LineN a b) (g : LineN b c) : LineN a c :=
  ⟨h.toLine.trans g.toLine, g.tys.trans h.tys, g.ops.trans h.ops⟩

theorem LineN.bind {a b c : LowerState} {d ty o} (h : LineN a b) (g : LineB b c d ty o) : LineB a c d ty o :=
  ⟨h.toLine.trans g.toLine, by rw [g.tys, h.tys], by rw [g.ops, h.ops]⟩

theorem lineB_call (st : LowerState) (k : Nat) (s : String) (d : VarId) (ty : LNIRType) (o : Operand) :
    LineB st ((({ st with nextTmp := st.nextTmp + k } : LowerState).needExtern s).bindVar d ty o) d ty o :=
  ((lineN_tmp st k).trans (lineN_ext _ s)).bind (lineB_bind _ d ty o)

theorem Line.step {F : Code → Prop} {lbl acc ins} {st st1 st' : LowerState} (h : Line st st1)
    (hs : StepG F lbl (acc ++ ins) st1 st') : StepG F lbl acc st st' :=
  StepG.of_sameJps h.nt h.blk h.jps h.nb h.nj h.ls h.es hs

theorem Line.step0 {F : Code → Prop} {lbl acc} {st st1 st' : LowerState} (h : Line st st1)
    (hs : StepG F lbl acc st1 st') : StepG F lbl acc st st' :=
  h.step (ins := []) (by simpa using hs)

theorem Line.tbl {F : Code → Prop} {st st1 : LowerState} (h : Line st st1) (ht : JPTblG F st) : JPTblG F st1 := by
  unfold JPTblG
  rw [h.jps, h.nj]
  exact ht

/-! ## What lowering emits for each instruction -/

theorem lower_letLit {rt n lbl acc st d ty lit k st'}
    (h : lowerCodeCFG rt (n + 1) lbl [] acc st (.letLit d ty lit k) = some st') :
    (∃ s bv, lit = .word s bv ∧ ty = .scalar s ∧
      lowerCodeCFG rt n lbl [] acc (st.bindVar d ty (constWordOp s bv)) k = some st') ∨
    (lit = .unit ∧ ty = .unit ∧ lowerCodeCFG rt n lbl [] acc (st.bindVar d ty (.constInt .i8 0)) k = some st') ∨
    (∃ t, lit = .imm t ∧ ty = .obj ∧ t < 2 ^ 31 ∧
      lowerCodeCFG rt n lbl [] (acc ++ [.call (some (varReg d st.nextTmp)) (.ptr 0) "lean_native_rt_box"
          [(.int .i64, .constInt .i64 (BitVec.ofNat 64 t))]])
        ((({ st with nextTmp := st.nextTmp + 1 } : LowerState).needExtern "lean_native_rt_box").bindVar d ty
          (.reg (varReg d st.nextTmp))) k = some st') := by
  cases lit with
  | word s bv =>
    by_cases hty : ty = .scalar s
    · subst hty; simp [lowerCodeCFG] at h; exact Or.inl ⟨s, bv, rfl, rfl, h⟩
    · simp [lowerCodeCFG, hty] at h
  | unit =>
    by_cases hty : ty = .unit
    · subst hty; simp [lowerCodeCFG] at h; exact Or.inr (Or.inl ⟨rfl, rfl, h⟩)
    · simp [lowerCodeCFG, hty] at h
  | imm t =>
    have hv : validateRuntimeShimCall "lean_native_rt_box" [.int .i64] (.ptr 0) = true := by decide
    by_cases hty : ty = .obj
    · by_cases ht : 2 ^ 31 ≤ t
      · simp only [lowerCodeCFG] at h
        rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr ht)] at h
        cases h
      · subst hty
        have hc : (LNIRType.obj != LNIRType.obj || decide (t ≥ 2 ^ 31)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨by decide, ht⟩
        simp only [lowerCodeCFG, hc] at h
        simp [emitRtCall, hv, LowerState.freshVarReg] at h
        exact Or.inr (Or.inr ⟨t, rfl, rfl, by omega, h⟩)
    · simp [lowerCodeCFG, hty] at h

theorem lower_letOp {rt n lbl acc st d ty op args k st'}
    (h : lowerCodeCFG rt (n + 1) lbl [] acc st (.letOp d ty op args k) = some st') :
    ∃ ins st1, lowerPrimOp st d ty op args = some (ins, st1) ∧
      lowerCodeCFG rt n lbl [] (acc ++ ins) st1 k = some st' := by
  cases hp : lowerPrimOp st d ty op args with
  | none => simp [lowerCodeCFG, hp] at h
  | some p => obtain ⟨ins, st1⟩ := p; simp [lowerCodeCFG, hp] at h; exact ⟨ins, st1, rfl, h⟩

/-- The one instruction of `rcInc` / `rcDec` on an object. -/
def rcInstr (sym : String) (op : Operand) : LLVMInstr := .call none .void sym [(.ptr 0, op)]

theorem lower_rc {rt n lbl acc st x m k st'} (inc : Bool)
    (h : lowerCodeCFG rt (n + 1) lbl [] acc st (if inc then .rcInc x m k else .rcDec x m k) = some st') :
    ∃ ty op st1, st.lookupVar? x = some (ty, op) ∧ LineN st st1 ∧
      lowerCodeCFG rt n lbl [] (acc ++ if ty = .obj then
        List.replicate m (rcInstr (if inc then "lean_native_rt_inc" else "lean_native_rt_dec") op) else [])
        st1 k = some st' := by
  have hi : validateRuntimeShimCall "lean_native_rt_inc" [.ptr 0] .void = true := by decide
  have hd : validateRuntimeShimCall "lean_native_rt_dec" [.ptr 0] .void = true := by decide
  cases hx : st.lookupVar? x with
  | none => cases inc <;> simp [lowerCodeCFG, hx] at h
  | some p =>
    obtain ⟨ty, op⟩ := p
    have h0 : LineN st st := by constructor <;> first | constructor | skip
                                all_goals first | rfl | exact Nat.le_refl _
    cases ty with
    | obj =>
      by_cases hm : m = 0
      · subst hm
        cases inc <;> simp [lowerCodeCFG, hx] at h <;> exact ⟨_, _, st, rfl, h0, by simpa using h⟩
      · cases inc <;> simp [lowerCodeCFG, hx, hm, emitRtCall, hi, hd] at h <;>
          exact ⟨_, _, _, rfl, lineN_ext st _, by simpa [rcInstr] using h⟩
    | scalar s => cases inc <;> simp [lowerCodeCFG, hx] at h <;> exact ⟨_, _, st, rfl, h0, by simpa using h⟩
    | unit => cases inc <;> simp [lowerCodeCFG, hx] at h <;> exact ⟨_, _, st, rfl, h0, by simpa using h⟩

/-- The callee is a `void` runtime function whose result is ignored. -/
def voidShim (f : String) (ty : LNIRType) : Bool := ty == .unit && (lookupRuntimeShim? f).any (·.retTy == .void)

theorem lower_call {rt n lbl acc st d ty f args k st'}
    (h : lowerCodeCFG rt (n + 1) lbl [] acc st (.call d ty f args k) = some st') :
    ∃ ps, args.mapM (argPairOf st) = some ps ∧
    ((voidShim f ty = true ∧ ∃ st1, LineB st st1 d .unit (.constInt .i8 0) ∧
        lowerCodeCFG rt n lbl [] (acc ++ [.call none .void f ps]) st1 k = some st') ∨
     (voidShim f ty = false ∧ ∃ st1, LineB st st1 d ty (.reg (varReg d st.nextTmp)) ∧ st.nextTmp < st1.nextTmp ∧
        lowerCodeCFG rt n lbl [] (acc ++ [.call (some (varReg d st.nextTmp)) (llvmTypeOfLNIR ty) f ps]) st1 k =
          some st')) := by
  simp only [lowerCodeCFG, bind, Option.bind] at h
  split at h
  · simp at h
  rename_i ps hap
  refine ⟨ps, hap, ?_⟩
  split at h
  · rename_i hv
    left
    refine ⟨hv, ?_⟩
    simp only [emitRtCall] at h
    split at h
    · cases h
    rename_i x heq
    split at heq
    · cases heq
      exact ⟨_, (lineN_ext st f).bind (lineB_bind _ _ _ _), h⟩
    · cases heq
  · rename_i hv
    right
    refine ⟨by simpa [voidShim] using hv, ?_⟩
    have hB := lineB_call st 1 f d ty (.reg (varReg d st.nextTmp))
    have hB0 := (lineN_tmp st 1).bind (lineB_bind _ d ty (.reg (varReg d st.nextTmp)))
    have hlt : st.nextTmp < ((({ st with nextTmp := st.nextTmp + 1 } : LowerState).needExtern f).bindVar d ty
        (.reg (varReg d st.nextTmp))).nextTmp := by
      have h3 := (needExtern_bindVar ({ st with nextTmp := st.nextTmp + 1 } : LowerState) f d ty
        (.reg (varReg d st.nextTmp))).2.2.1
      rw [h3]; exact Nat.lt_succ_self _
    split at h
    · simp only [emitRtCall] at h
      split at h
      · cases h
      rename_i x heq
      split at heq
      · cases heq; exact ⟨_, hB, hlt, h⟩
      · cases heq
    · simp only at h
      split at h
      · split at h
        · exact ⟨_, hB0, Nat.lt_succ_self _, h⟩
        · cases h
      · split at h
        · split at h
          · exact ⟨_, hB, hlt, h⟩
          · cases h
        · cases h

/-! ### Operations on objects -/

theorem lowerPrimOp_boxS {st : LowerState} {d : VarId} {ty : LNIRType} {s : ScalarTy} {a : VarId}
    {ins : List LLVMInstr} {st1 : LowerState} (hs : s ≠ .i32) (h : lowerPrimOp st d ty (.box s) [a] = some (ins, st1)) :
    ∃ oa, st.lookupVar? a = some (.scalar s, oa) ∧ ty = .obj ∧ s.bits ≤ 32 ∧
      ins = [.zext (tmpReg (st.nextTmp + 1)) (intWidthOfScalar s) oa .i64,
        .call (some (varReg d st.nextTmp)) (.ptr 0) "lean_native_rt_box" [(.int .i64, .reg (tmpReg (st.nextTmp + 1)))]] ∧
      st1 = (({ st with nextTmp := st.nextTmp + 2 } : LowerState).needExtern "lean_native_rt_box").bindVar d
        .obj (.reg (varReg d st.nextTmp)) := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at h
  | some p =>
    obtain ⟨tA, oa⟩ := p
    have hv : validateRuntimeShimCall "lean_native_rt_box" [.int .i64] (.ptr 0) = true := by decide
    cases tA with
    | scalar s' =>
      cases ty <;> cases s <;> cases s' <;> simp [lowerPrimOp, ha, emitRtCall, hv, LowerState.freshVarReg,
        LowerState.freshTmp, intWidthOfScalar, ScalarTy.bits] at h hs ⊢ <;>
        (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
    | _ => cases ty <;> simp [lowerPrimOp, ha] at h

theorem lowerPrimOp_unboxS {st : LowerState} {d : VarId} {ty : LNIRType} {s : ScalarTy} {a : VarId}
    {ins : List LLVMInstr} {st1 : LowerState} (hs : s ≠ .i32) (h : lowerPrimOp st d ty (.unbox s) [a] = some (ins, st1)) :
    ∃ oa, st.lookupVar? a = some (.obj, oa) ∧ ty = .scalar s ∧ s.bits ≤ 32 ∧
      ins = [.call (some (tmpReg (st.nextTmp + 1))) (.int .i64) "lean_native_rt_unbox" [(.ptr 0, oa)],
        .trunc (varReg d st.nextTmp) .i64 (.reg (tmpReg (st.nextTmp + 1))) (intWidthOfScalar s)] ∧
      st1 = (({ st with nextTmp := st.nextTmp + 2 } : LowerState).needExtern "lean_native_rt_unbox").bindVar d
        (.scalar s) (.reg (varReg d st.nextTmp)) := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at h
  | some p =>
    obtain ⟨tA, oa⟩ := p
    have hv : validateRuntimeShimCall "lean_native_rt_unbox" [.ptr 0] (.int .i64) = true := by decide
    cases tA with
    | obj =>
      cases ty with
      | scalar s' => cases s <;> cases s' <;> simp [lowerPrimOp, ha, emitRtCall, hv, LowerState.freshVarReg,
          LowerState.freshTmp, intWidthOfScalar, ScalarTy.bits] at h hs ⊢ <;>
          (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | _ => simp [lowerPrimOp, ha] at h
    | _ => cases ty <;> simp [lowerPrimOp, ha] at h

theorem lowerPrimOp_ctorTag {st : LowerState} {d : VarId} {ty : LNIRType} {a : VarId}
    {ins : List LLVMInstr} {st1 : LowerState} (h : lowerPrimOp st d ty .ctorTag [a] = some (ins, st1)) :
    ∃ oa, st.lookupVar? a = some (.obj, oa) ∧ ty = .scalar .i32 ∧
      ins = [.call (some (varReg d st.nextTmp)) (.int .i32) "lean_native_rt_obj_tag" [(.ptr 0, oa)]] ∧
      st1 = (({ st with nextTmp := st.nextTmp + 1 } : LowerState).needExtern "lean_native_rt_obj_tag").bindVar d
        (.scalar .i32) (.reg (varReg d st.nextTmp)) := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at h
  | some p =>
    obtain ⟨tA, oa⟩ := p
    have hv : validateRuntimeShimCall "lean_native_rt_obj_tag" [.ptr 0] (.int .i32) = true := by decide
    cases tA with
    | obj =>
      cases ty with
      | scalar s' => cases s' <;> simp [lowerPrimOp, ha, emitRtCall, hv, LowerState.freshVarReg] at h ⊢ <;>
          (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | _ => simp [lowerPrimOp, ha] at h
    | _ => cases ty <;> simp [lowerPrimOp, ha] at h

theorem lowerPrimOp_isShared {st : LowerState} {d : VarId} {ty : LNIRType} {a : VarId}
    {ins : List LLVMInstr} {st1 : LowerState} (h : lowerPrimOp st d ty .isShared [a] = some (ins, st1)) :
    ∃ oa, st.lookupVar? a = some (.obj, oa) ∧ ty = .scalar .i8 ∧
      ins = [.call (some (tmpReg st.nextTmp)) (.int .i8) "lean_native_rt_is_exclusive_obj" [(.ptr 0, oa)],
        .xor (tmpReg (st.nextTmp + 1)) .i8 (.reg (tmpReg st.nextTmp)) (.constInt .i8 1)] ∧
      st1 = (({ st with nextTmp := st.nextTmp + 2 } : LowerState).needExtern "lean_native_rt_is_exclusive_obj").bindVar d
        (.scalar .i8) (.reg (tmpReg (st.nextTmp + 1))) := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at h
  | some p =>
    obtain ⟨tA, oa⟩ := p
    have hv : validateRuntimeShimCall "lean_native_rt_is_exclusive_obj" [.ptr 0] (.int .i8) = true := by decide
    cases tA with
    | obj =>
      cases ty with
      | scalar s' => cases s' <;> simp [lowerPrimOp, ha, emitRtCall, hv, LowerState.freshTmp] at h ⊢ <;>
          (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | _ => simp [lowerPrimOp, ha] at h
    | _ => cases ty <;> simp [lowerPrimOp, ha] at h

/-- The conversion of an `i64`: one instruction if the result is narrower, none if it has the same width. -/
theorem lowerPrimOp_trunc64 {st : LowerState} {d : VarId} {ty : LNIRType} {s : ScalarTy} {a : VarId}
    {ins : List LLVMInstr} {st1 : LowerState} (h : lowerPrimOp st d ty (.trunc .i64 s) [a] = some (ins, st1)) :
    ∃ oa, st.lookupVar? a = some (.scalar .i64, oa) ∧ ty = .scalar s ∧
      if s.bits ≤ 32 then ins = [.trunc (varReg d st.nextTmp) .i64 oa (intWidthOfScalar s)] ∧
        st1 = ({ st with nextTmp := st.nextTmp + 1 } : LowerState).bindVar d (.scalar s) (.reg (varReg d st.nextTmp))
      else ins = [] ∧ st1 = st.bindVar d (.scalar s) oa := by
  cases ha : st.lookupVar? a with
  | none => simp [lowerPrimOp, ha] at h
  | some p =>
    obtain ⟨tA, oa⟩ := p
    cases tA with
    | scalar s' =>
      cases ty with
      | scalar t => cases s <;> cases s' <;> cases t <;> simp [lowerPrimOp, ha, LowerState.freshVarReg, intWidthOfScalar,
          ScalarTy.bits, IntWidth.bits] at h ⊢ <;> (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | _ => simp [lowerPrimOp, ha] at h
    | _ => cases ty <;> simp [lowerPrimOp, ha] at h

/-- An object operation binds its destination and changes nothing else in the lowering state. -/
theorem objOp_line {st d ty op args ins st1} (hok : objOpOK op args = true)
    (hl : lowerPrimOp st d ty op args = some (ins, st1)) : ∃ o, LineB st st1 d ty o := by
  rcases args with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> cases op <;> simp [objOpOK] at hok
  case box s =>
    by_cases hs : s = .i32
    · subst hs; obtain ⟨_, -, rfl, -, rfl⟩ := lowerPrimOp_box32 hl; exact ⟨_, lineB_call st 1 _ _ _ _⟩
    · obtain ⟨_, -, rfl, -, -, rfl⟩ := lowerPrimOp_boxS hs hl; exact ⟨_, lineB_call st 2 _ _ _ _⟩
  case unbox s =>
    by_cases hs : s = .i32
    · subst hs; obtain ⟨_, -, rfl, -, rfl⟩ := lowerPrimOp_unbox32 hl; exact ⟨_, lineB_call st 1 _ _ _ _⟩
    · obtain ⟨_, -, rfl, -, -, rfl⟩ := lowerPrimOp_unboxS hs hl; exact ⟨_, lineB_call st 2 _ _ _ _⟩
  case projObj => obtain ⟨_, -, rfl, -, -, rfl⟩ := lowerPrimOp_projObj hl; exact ⟨_, lineB_call st 1 _ _ _ _⟩
  case projScalar =>
    obtain ⟨_, _, _, -, rfl, -, -, -, rfl⟩ := lowerPrimOp_projScalar hl; exact ⟨_, lineB_call st 1 _ _ _ _⟩
  case trunc s1 s =>
    cases s1 <;> simp at hok
    obtain ⟨_, -, rfl, h⟩ := lowerPrimOp_trunc64 hl
    split at h
    · obtain ⟨-, rfl⟩ := h; exact ⟨_, (lineN_tmp st 1).bind (lineB_bind _ _ _ _)⟩
    · obtain ⟨-, rfl⟩ := h; exact ⟨_, lineB_bind _ _ _ _⟩
  case ctorTag => obtain ⟨_, -, rfl, -, rfl⟩ := lowerPrimOp_ctorTag hl; exact ⟨_, lineB_call st 1 _ _ _ _⟩
  case isShared => obtain ⟨_, -, rfl, -, rfl⟩ := lowerPrimOp_isShared hl; exact ⟨_, lineB_call st 2 _ _ _ _⟩

/-! ### Allocation -/

/-- The first instruction of an allocation, with or without a cell to reuse. -/
def ctorCall (slot? : Option Operand) (d : RegName) (tag k sz : Nat) : LLVMInstr :=
  match slot? with
  | none => allocInstr d tag k sz
  | some s => .call (some d) (.ptr 0) "lean_native_rt_reuse_or_alloc_ctor"
      [(.ptr 0, s), (.int .i32, .constInt .i32 (BitVec.ofNat 32 tag)), (.int .i32, .constInt .i32 (BitVec.ofNat 32 k)),
        (.int .i32, .constInt .i32 (BitVec.ofNat 32 sz))]

theorem lineN_foldl {α β : Type} (step : α → LowerState × β → LowerState × β)
    (hs : ∀ x s, LineN s.1 (step x s).1) : ∀ (l : List α) (b : LowerState × β),
    LineN b.1 (l.foldl (fun s x => step x s) b).1
  | [], b => lineN_tmp b.1 0
  | x :: l, b => (hs x b).trans (lineN_foldl step hs l (step x b))

/-- `emitCtorInitSeq_shape` with an optional cell to reuse. -/
theorem ctorSeq_shape {st : LowerState} {slot? : Option Operand} {d : RegName} {tag : Nat} {objs : List VarId}
    {scs : List (VarId × ScalarTy)} {ins : List LLVMInstr} {st' : LowerState}
    (h : emitCtorInitSeq st slot? d tag objs scs = some (ins, st')) :
    LineN st st' ∧ tag < 245 ∧ objs.length < 256 ∧
    ∃ (objOps : List Operand) (scR : List (Operand × ScalarTy × String × IntWidth)),
      (objOps.length = objs.length ∧ ∀ (i : Nat) (v : VarId), objs[i]? = some v →
        ∃ op, objOps[i]? = some op ∧ st.lookupVar? v = some (.obj, op)) ∧
      (scR.length = scs.length ∧ ∀ (i : Nat) (v : VarId) (s : ScalarTy), scs[i]? = some (v, s) →
        ∃ op sym w, scR[i]? = some (op, s, sym, w) ∧ st.lookupVar? v = some (.scalar s, op) ∧
          ctorSetScalarShim? s = some (sym, w)) ∧
      ins = ctorCall slot? d tag objs.length (scs.foldl (fun acc x => acc + x.2.byteSize) 0) ::
        (objOps.zipIdx.map (csetInstr d) ++ scEmit d (objs.length * 8) scR) := by
  by_cases ht : tag ≥ 245
  · simp [emitCtorInitSeq, ht] at h
  by_cases hlen : objs.length ≥ 256
  · simp [emitCtorInitSeq, ht, hlen] at h
  cases slot? with
  | none =>
    simp only [emitCtorInitSeq, ht, hlen, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨objOps, hobj, scR, hsc, ⟨ai, st1⟩, hai, r1, hr1, r2, hr2, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hl1, ho1⟩ := mapM_opt_spec _ _ _ hobj
    obtain ⟨hl2, ho2⟩ := mapM_opt_spec _ _ _ hsc
    have e1 := forIn_opt_yield (fun x s => (s.1.needExtern "lean_native_rt_ctor_set", s.2 ++ [csetInstr d x])) _
      (fun x s r hb => by
        simp only [emitRtCall] at hb
        split at hb
        · simp only [Option.bind_some, pure, Option.some.injEq] at hb; exact hb.symm
        · cases hb) _ _ _ hr1
    have e2 := forIn_opt_yield (fun x (s : LowerState × List LLVMInstr × Nat) => (s.1.needExtern x.2.2.1,
          s.2.1 ++ [.call none .void x.2.2.1 [(.ptr 0, .reg d), (.int .i32, .constInt .i32 (BitVec.ofNat 32 s.2.2)),
            (.int x.2.2.2, x.1)]], s.2.2 + x.2.1.byteSize)) _
      (fun x s r hb => by
        simp only [emitRtCall] at hb
        split at hb
        · simp only [Option.bind_some, pure, Option.some.injEq] at hb; exact hb.symm
        · cases hb) _ _ _ hr2
    have hai' : ai = ctorCall none d tag objOps.length (scs.foldl (fun acc x => acc + x.2.byteSize) 0) ∧
        LineN st st1 := by
      simp only [emitRtCall] at hai
      split at hai
      · simp only [Option.some.injEq, Prod.mk.injEq] at hai
        exact ⟨hai.1.symm, hai.2 ▸ lineN_ext st _⟩
      · cases hai
    have hins1 : r1.2 = ai :: objOps.zipIdx.map (csetInstr d) := by
      rw [e1, foldl_cset]; rfl
    have hst : LineN st r2.1 := by
      have g1 := lineN_foldl (fun (x : Operand × Nat) (s : LowerState × List LLVMInstr) =>
        (s.1.needExtern "lean_native_rt_ctor_set", s.2 ++ [csetInstr d x])) (fun x s => lineN_ext _ _)
        objOps.zipIdx (st1, [ai])
      have g2 := lineN_foldl (fun (x : Operand × ScalarTy × String × IntWidth) (s : LowerState × List LLVMInstr × Nat) =>
        (s.1.needExtern x.2.2.1,
          s.2.1 ++ [.call none .void x.2.2.1 [(.ptr 0, .reg d), (.int .i32, .constInt .i32 (BitVec.ofNat 32 s.2.2)),
            (.int x.2.2.2, x.1)]], s.2.2 + x.2.1.byteSize)) (fun x s => lineN_ext _ _)
        scR (r1.1, r1.2, objOps.length * 8)
      rw [← e1] at g1
      rw [← e2] at g2
      exact (hai'.2.trans g1).trans g2
    refine ⟨hst, by omega, by omega, objOps, scR, ⟨hl1, fun i v hv => ?_⟩, ⟨hl2, fun i v s hv => ?_⟩, ?_⟩
    · obtain ⟨op, hop, hf⟩ := ho1 i v hv
      refine ⟨op, hop, ?_⟩
      simp only [Option.bind_eq_some_iff] at hf
      obtain ⟨⟨ty, op'⟩, hl, hif⟩ := hf
      split at hif
      · rename_i hty
        simp only [Option.some.injEq] at hif; subst hif
        have : ty = .obj := lnir_beq hty
        subst this; exact hl
      · cases hif
    · obtain ⟨y, hy, hf⟩ := ho2 i (v, s) hv
      simp only [Option.bind_eq_some_iff] at hf
      obtain ⟨⟨ty, op⟩, hl, ⟨sym, w⟩, hsh, hif⟩ := hf
      split at hif
      · rename_i hty
        simp only [Option.some.injEq] at hif; subst hif
        have : ty = .scalar s := lnir_beq hty
        subst this
        exact ⟨op, sym, w, hy, hl, hsh⟩
      · cases hif
    · rw [e2, foldl_sc]
      simp only [hins1, hai'.1, hl1, List.cons_append]
  | some sl =>
    simp only [emitCtorInitSeq, ht, hlen, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨objOps, hobj, scR, hsc, ⟨ai, st1⟩, hai, r1, hr1, r2, hr2, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hl1, ho1⟩ := mapM_opt_spec _ _ _ hobj
    obtain ⟨hl2, ho2⟩ := mapM_opt_spec _ _ _ hsc
    have e1 := forIn_opt_yield (fun x s => (s.1.needExtern "lean_native_rt_ctor_set", s.2 ++ [csetInstr d x])) _
      (fun x s r hb => by
        simp only [emitRtCall] at hb
        split at hb
        · simp only [Option.bind_some, pure, Option.some.injEq] at hb; exact hb.symm
        · cases hb) _ _ _ hr1
    have e2 := forIn_opt_yield (fun x (s : LowerState × List LLVMInstr × Nat) => (s.1.needExtern x.2.2.1,
          s.2.1 ++ [.call none .void x.2.2.1 [(.ptr 0, .reg d), (.int .i32, .constInt .i32 (BitVec.ofNat 32 s.2.2)),
            (.int x.2.2.2, x.1)]], s.2.2 + x.2.1.byteSize)) _
      (fun x s r hb => by
        simp only [emitRtCall] at hb
        split at hb
        · simp only [Option.bind_some, pure, Option.some.injEq] at hb; exact hb.symm
        · cases hb) _ _ _ hr2
    have hai' : ai = ctorCall (some sl) d tag objOps.length (scs.foldl (fun acc x => acc + x.2.byteSize) 0) ∧
        LineN st st1 := by
      simp only [emitRtCall] at hai
      split at hai
      · simp only [Option.some.injEq, Prod.mk.injEq] at hai
        exact ⟨hai.1.symm, hai.2 ▸ lineN_ext st _⟩
      · cases hai
    have hins1 : r1.2 = ai :: objOps.zipIdx.map (csetInstr d) := by
      rw [e1, foldl_cset]; rfl
    have hst : LineN st r2.1 := by
      have g1 := lineN_foldl (fun (x : Operand × Nat) (s : LowerState × List LLVMInstr) =>
        (s.1.needExtern "lean_native_rt_ctor_set", s.2 ++ [csetInstr d x])) (fun x s => lineN_ext _ _)
        objOps.zipIdx (st1, [ai])
      have g2 := lineN_foldl (fun (x : Operand × ScalarTy × String × IntWidth) (s : LowerState × List LLVMInstr × Nat) =>
        (s.1.needExtern x.2.2.1,
          s.2.1 ++ [.call none .void x.2.2.1 [(.ptr 0, .reg d), (.int .i32, .constInt .i32 (BitVec.ofNat 32 s.2.2)),
            (.int x.2.2.2, x.1)]], s.2.2 + x.2.1.byteSize)) (fun x s => lineN_ext _ _)
        scR (r1.1, r1.2, objOps.length * 8)
      rw [← e1] at g1
      rw [← e2] at g2
      exact (hai'.2.trans g1).trans g2
    refine ⟨hst, by omega, by omega, objOps, scR, ⟨hl1, fun i v hv => ?_⟩, ⟨hl2, fun i v s hv => ?_⟩, ?_⟩
    · obtain ⟨op, hop, hf⟩ := ho1 i v hv
      refine ⟨op, hop, ?_⟩
      simp only [Option.bind_eq_some_iff] at hf
      obtain ⟨⟨ty, op'⟩, hl, hif⟩ := hf
      split at hif
      · rename_i hty
        simp only [Option.some.injEq] at hif; subst hif
        have : ty = .obj := lnir_beq hty
        subst this; exact hl
      · cases hif
    · obtain ⟨y, hy, hf⟩ := ho2 i (v, s) hv
      simp only [Option.bind_eq_some_iff] at hf
      obtain ⟨⟨ty, op⟩, hl, ⟨sym, w⟩, hsh, hif⟩ := hf
      split at hif
      · rename_i hty
        simp only [Option.some.injEq] at hif; subst hif
        have : ty = .scalar s := lnir_beq hty
        subst this
        exact ⟨op, sym, w, hy, hl, hsh⟩
      · cases hif
    · rw [e2, foldl_sc]
      simp only [hins1, hai'.1, hl1, List.cons_append]

theorem lower_alloc {rt n lbl acc st d tag objs scs k st'}
    (h : lowerCodeCFG rt (n + 1) lbl [] acc st (.alloc d tag objs scs k) = some st') :
    ∃ ins st1, emitCtorInitSeq { st with nextTmp := st.nextTmp + 1 } none (varReg d st.nextTmp) tag objs scs =
        some (ins, st1) ∧
      lowerCodeCFG rt n lbl [] (acc ++ ins) (st1.bindVar d .obj (.reg (varReg d st.nextTmp))) k = some st' := by
  simp only [lowerCodeCFG, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ins, st1⟩, h1, h2⟩ := h
  exact ⟨ins, st1, h1, h2⟩

theorem lower_reuse {rt n lbl acc st d x tag objs scs k st'}
    (h : lowerCodeCFG rt (n + 1) lbl [] acc st (.reuse d x tag objs scs k) = some st') :
    ∃ op ins st1, st.lookupVar? x = some (.obj, op) ∧
      emitCtorInitSeq { st with nextTmp := st.nextTmp + 1 } (some op) (varReg d st.nextTmp) tag objs scs =
        some (ins, st1) ∧
      lowerCodeCFG rt n lbl [] (acc ++ ins) (st1.bindVar d .obj (.reg (varReg d st.nextTmp))) k = some st' := by
  cases hx : st.lookupVar? x with
  | none => simp [lowerCodeCFG, hx] at h
  | some p =>
    obtain ⟨ty, op⟩ := p
    cases ty with
    | obj =>
      simp only [lowerCodeCFG, hx, bind, Option.bind_some] at h
      rw [ite_eq_right (by decide)] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨ins, st1⟩, h1, h2⟩ := h
      exact ⟨op, ins, st1, rfl, h1, h2⟩
    | scalar s => cases s <;> simp [lowerCodeCFG, hx] at h
    | unit => simp [lowerCodeCFG, hx] at h

theorem ctorSeq_lineB {st : LowerState} {slot? d tag objs scs ins st1}
    (h : emitCtorInitSeq { st with nextTmp := st.nextTmp + 1 } slot? (varReg d st.nextTmp) tag objs scs = some (ins, st1)) :
    LineB st (st1.bindVar d .obj (.reg (varReg d st.nextTmp))) d .obj (.reg (varReg d st.nextTmp)) ∧
      st.nextTmp < st1.nextTmp :=
  have hN := (ctorSeq_shape h).1
  ⟨((lineN_tmp st 1).trans hN).bind (lineB_bind _ _ _ _), hN.nt⟩

/-! ### Branches -/

/-- The four instructions in front of the tag tests of an object `cases`. -/
def objPre (o : Operand) (n : Nat) : List LLVMInstr :=
  [.call (some (tmpReg n)) (.int .i8) "lean_native_rt_is_scalar" [(.ptr 0, o)],
   .icmp (tmpReg (n + 1)) .ne (.int .i8) (.reg (tmpReg n)) (.constInt .i8 0),
   .icmp (tmpReg (n + 2)) .eq (.int .i8) (.reg (tmpReg n)) (.constInt .i8 0),
   .call (some (tmpReg (n + 3))) (.int .i32) "lean_native_rt_obj_tag" [(.ptr 0, o)]]

theorem lower_casesO {rt n lbl acc st x alts d? st' o} (hx : st.lookupVar? x = some (.obj, o))
    (h : lowerCodeCFG rt (n + 1) lbl [] acc st (.cases x alts d?) = some st') :
    ∃ st1, LineN st st1 ∧ st.nextTmp + 4 ≤ st1.nextTmp ∧
      lowerCodeCFG.emitObjAlts rt d? o st.varTys st.varOps st.activeJps (tmpReg (st.nextTmp + 1))
        (tmpReg (st.nextTmp + 2)) (tmpReg (st.nextTmp + 3)) n lbl [] (acc ++ objPre o st.nextTmp) st1 alts = some st' := by
  have h1 : validateRuntimeShimCall "lean_native_rt_is_scalar" [.ptr 0] (.int .i8) = true := by decide
  have h2 : validateRuntimeShimCall "lean_native_rt_obj_tag" [.ptr 0] (.int .i32) = true := by decide
  simp [lowerCodeCFG, hx, emitRtCall, h1, h2, LowerState.freshTmp] at h
  have hN := (lineN_ext ({ st with nextTmp := st.nextTmp + 1 + 1 + 1 + 1 } : LowerState) "lean_native_rt_is_scalar").trans
    (lineN_ext _ "lean_native_rt_obj_tag")
  exact ⟨_, (lineN_tmp st 4).trans hN, hN.nt, h⟩

theorem lower_casesW {rt n lbl acc st x alts d? st' s o} (hx : st.lookupVar? x = some (.scalar s, o))
    (h : lowerCodeCFG rt (n + 1) lbl [] acc st (.cases x alts d?) = some st') :
    lowerCodeCFG.emitScalarAlts rt d? o st.varTys st.varOps st.activeJps s (intWidthOfScalar s) n lbl [] acc st alts =
      some st' := by
  simpa [lowerCodeCFG, hx] using h

theorem lookupVar_ty {st : LowerState} {x ty o} (h : st.lookupVar? x = some (ty, o)) : tyOf st.varTys x = some ty := by
  unfold LowerState.lookupVar? at h
  split at h
  · rename_i h1 h2; cases h; simp [tyOf, h1]
  · cases h

/-- The state after a comparison block has been added. -/
def cmpSt (st : LowerState) (b : LLVMBlock) (sv : TyEnv) (so : List (VarId × Operand)) (sj : List (JoinPointId × Nat)) :
    LowerState :=
  { st with nextTmp := st.nextTmp + 1, nextBlk := st.nextBlk + 2, blocks := st.blocks ++ [b],
            varTys := sv, varOps := so, activeJps := sj }

/-- The block that compares `o` with `c` and branches to the two next labels. -/
def cmpBlk (st : LowerState) (lbl : String) (ins : List LLVMInstr) (ty : LLVMType) (o c : Operand) : LLVMBlock :=
  { label := lbl, phis := [], body := ins ++ [.icmp (tmpReg st.nextTmp) .eq ty o c],
    term := .condBr (.reg (tmpReg st.nextTmp)) (blkLabel st.nextBlk) (blkLabel (st.nextBlk + 1)) }

theorem emitW_cons {rt d? o sv so sj s w rf lbl ins cur l b more st'}
    (h : lowerCodeCFG.emitScalarAlts rt d? o sv so sj s w (rf + 1) lbl [] ins cur (.litAlt l b :: more) = some st') :
    ∃ bv s5, l = .word s bv ∧
      lowerCodeCFG rt rf (blkLabel cur.nextBlk) [] []
        (cmpSt cur (cmpBlk cur lbl ins (.int w) o (constWordOp s bv)) sv so sj) b = some s5 ∧
      lowerCodeCFG.emitScalarAlts rt d? o sv so sj s w rf (blkLabel (cur.nextBlk + 1)) [] [] s5 more = some st' := by
  cases l with
  | imm => simp [lowerCodeCFG.emitScalarAlts] at h
  | unit => simp [lowerCodeCFG.emitScalarAlts] at h
  | word s' bv =>
    by_cases hs : s' = s
    · subst hs
      simp [lowerCodeCFG.emitScalarAlts] at h
      obtain ⟨s5, h5, h6⟩ := Option.bind_eq_some_iff.1 h
      exact ⟨bv, s5, rfl, h5, h6⟩
    · simp [lowerCodeCFG.emitScalarAlts, hs] at h

theorem emitO_cons {rt d? o sv so sj r1 r2 r3 rf lbl ins cur tg b more st'}
    (h : lowerCodeCFG.emitObjAlts rt d? o sv so sj r1 r2 r3 (rf + 1) lbl [] ins cur (.ctorAlt tg [] [] b :: more) =
      some st') :
    ∃ s5, tg < 245 ∧
      lowerCodeCFG rt rf (blkLabel cur.nextBlk) [] []
        (cmpSt cur (cmpBlk cur lbl ins (.int .i32) (.reg r3) (.constInt .i32 (BitVec.ofNat 32 tg))) sv so sj) b = some s5 ∧
      lowerCodeCFG.emitObjAlts rt d? o sv so sj r1 r2 r3 rf (blkLabel (cur.nextBlk + 1)) [] [] s5 more = some st' := by
  by_cases ht : tg ≥ 245
  · simp [lowerCodeCFG.emitObjAlts, ht] at h
  · simp [lowerCodeCFG.emitObjAlts, ht] at h
    obtain ⟨s5, h5, h6⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨s5, by omega, h5, h6⟩

/-! ## Block structure of the fragment -/

theorem StepG.leaf {F : Code → Prop} {st : LowerState} (htbl : JPTblG F st) {b : LLVMBlock} (hph : b.phis = []) :
    StepG F b.label b.body st (st.addBlock b) :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl, htbl,
    fun info hi => ⟨info, hi, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
    fun info' hi' hu => absurd (find_uid_of_mem htbl.1 hi').2 (Nat.not_lt.2 hu),
    [b], rfl, by simpa using hph, fun _ => LP_one _ _ _, fun _ => ⟨[], by simp [LowerState.addBlock], List.nil_sublist _⟩,
    b, [], [], rfl, rfl, by simp⟩

/-- A comparison block, the hit branch, then the rest. -/
theorem StepG.cmp {F : Code → Prop} {lbl ins ty o c sv so sj} {cur s5 st' : LowerState}
    (h5 : StepG F (blkLabel cur.nextBlk) [] (cmpSt cur (cmpBlk cur lbl ins ty o c) sv so sj) s5)
    (h6 : StepG F (blkLabel (cur.nextBlk + 1)) [] s5 st') : StepG F lbl ins cur st' :=
  StepG.branch2 (st1 := { cur with nextTmp := cur.nextTmp + 1 })
    (s4 := cmpSt cur (cmpBlk cur lbl ins ty o c) sv so sj) (s5 := s5) (s6 := s5) (cmpBlk cur lbl ins ty o c) rfl rfl rfl
    (Nat.le_succ _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) rfl rfl
    h5 rfl rfl rfl rfl (Nat.le_refl _) rfl rfl h6

theorem cmpSt_tbl {F : Code → Prop} {cur b sv so sj} (h : JPTblG F cur) : JPTblG F (cmpSt cur b sv so sj) := h

theorem StepG.tbl {F : Code → Prop} {lbl acc st st'} (h : StepG F lbl acc st st') : JPTblG F st' := h.2.2.2.2.2.1

/-- The class of checked code, for some types in scope. -/
def RtF (S : Sigs) (ret : LNIRType) (c : Code) : Prop := ∃ Γ Δ, rtCode S ret Γ Δ c = true

theorem wAlts_cfg {F : Code → Prop} {p : Code → Bool} {rt N} (hpF : ∀ c, p c = true → F c)
    (HS : ∀ rf < N, ∀ lbl acc st c st', JPTblG F st → F c →
      lowerCodeCFG rt rf lbl [] acc st c = some st' → StepG F lbl acc st st')
    {d? : Option Code} (hd : ∀ c, d? = some c → F c) {o sv so sj s w} :
    ∀ alts rem lbl ins cur st', rem ≤ N → JPTblG F cur → wAlts p alts = true →
      lowerCodeCFG.emitScalarAlts rt d? o sv so sj s w rem lbl [] ins cur alts = some st' →
      StepG F lbl ins cur st' := by
  intro alts
  induction alts with
  | nil =>
    intro rem lbl ins cur st' hr htbl _ hl
    rcases rem with _ | rf
    · simp [lowerCodeCFG.emitScalarAlts] at hl
    · cases hdd : d? with
      | none =>
        simp [lowerCodeCFG.emitScalarAlts, hdd] at hl
        subst hl
        exact StepG.leaf htbl (b := { label := lbl, phis := [], body := ins, term := .unreachable }) rfl
      | some dc =>
        simp only [lowerCodeCFG.emitScalarAlts, hdd] at hl
        have hs := HS rf (by omega) lbl ins { cur with varTys := sv, varOps := so, activeJps := sj } dc st'
          htbl (hd dc hdd) hl
        exact StepG.of_sameJps (st1 := { cur with varTys := sv, varOps := so, activeJps := sj }) (ins := []) (Nat.le_refl _) rfl rfl rfl rfl rfl rfl (by simpa using hs)
  | cons alt more ih =>
    intro rem lbl ins cur st' hr htbl ht hl
    rcases rem with _ | rf
    · simp [lowerCodeCFG.emitScalarAlts] at hl
    · cases alt with
      | ctorAlt => simp [wAlts] at ht
      | litAlt l b =>
        obtain ⟨bv, s5, rfl, h5, h6⟩ := emitW_cons hl
        simp only [wAlts, Bool.and_eq_true] at ht
        have hs5 := HS rf (by omega) _ [] _ b s5 (cmpSt_tbl htbl) (hpF b ht.1) h5
        exact StepG.cmp hs5 (ih rf _ [] s5 st' (by omega) hs5.tbl ht.2 h6)

theorem oAlts_cfg {F : Code → Prop} {p : Code → Bool} {rt N} (hpF : ∀ c, p c = true → F c)
    (HS : ∀ rf < N, ∀ lbl acc st c st', JPTblG F st → F c →
      lowerCodeCFG rt rf lbl [] acc st c = some st' → StepG F lbl acc st st')
    {d? : Option Code} (hd : ∀ c, d? = some c → F c) {o sv so sj r1 r2 r3} :
    ∀ alts rem lbl ins cur st', rem ≤ N → JPTblG F cur → oAlts p alts = true →
      lowerCodeCFG.emitObjAlts rt d? o sv so sj r1 r2 r3 rem lbl [] ins cur alts = some st' →
      StepG F lbl ins cur st' := by
  intro alts
  induction alts with
  | nil =>
    intro rem lbl ins cur st' hr htbl _ hl
    rcases rem with _ | rf
    · simp [lowerCodeCFG.emitObjAlts] at hl
    · cases hdd : d? with
      | none =>
        simp [lowerCodeCFG.emitObjAlts, hdd] at hl
        subst hl
        exact StepG.leaf htbl (b := { label := lbl, phis := [], body := ins, term := .unreachable }) rfl
      | some dc =>
        simp only [lowerCodeCFG.emitObjAlts, hdd] at hl
        have hs := HS rf (by omega) lbl ins { cur with varTys := sv, varOps := so, activeJps := sj } dc st'
          htbl (hd dc hdd) hl
        exact StepG.of_sameJps (st1 := { cur with varTys := sv, varOps := so, activeJps := sj }) (ins := []) (Nat.le_refl _) rfl rfl rfl rfl rfl rfl (by simpa using hs)
  | cons alt more ih =>
    intro rem lbl ins cur st' hr htbl ht hl
    rcases rem with _ | rf
    · simp [lowerCodeCFG.emitObjAlts] at hl
    · cases alt with
      | litAlt => simp [oAlts] at ht
      | ctorAlt tg ob sb b =>
      cases ob <;> cases sb <;> try (simp [oAlts] at ht; done)
      obtain ⟨s5, -, h5, h6⟩ := emitO_cons hl
      simp only [oAlts, Bool.and_eq_true] at ht
      have hs5 := HS rf (by omega) _ [] _ b s5 (cmpSt_tbl htbl) (hpF b ht.1) h5
      exact StepG.cmp hs5 (ih rf _ [] s5 st' (by omega) hs5.tbl ht.2 h6)

theorem rtCode_cases {S ret Γ Δ x alts d?} (h : rtCode S ret Γ Δ (.cases x alts d?) = true) :
    (∃ s, tyOf Γ x = some (.scalar s) ∧ wAlts (rtCode S ret Γ Δ) alts = true ∧
      ∀ c, d? = some c → rtCode S ret Γ Δ c = true) ∨
    (tyOf Γ x = some .obj ∧ alts ≠ [] ∧ oAlts (rtCode S ret Γ Δ) alts = true ∧ d? = none) := by
  cases d? with
  | none =>
    simp only [rtCode] at h
    split at h
    · rename_i s hs; exact Or.inl ⟨s, hs, by rw [← rtWAlts_w]; exact h, by simp⟩
    · rename_i hs
      simp only [Bool.and_eq_true] at h
      exact Or.inr ⟨hs, by rintro rfl; simp at h, by rw [← rtOAlts_o]; exact h.2, rfl⟩
    · cases h
  | some c =>
    simp only [rtCode] at h
    split at h
    · rename_i s hs
      simp only [Bool.and_eq_true] at h
      exact Or.inl ⟨s, hs, by rw [← rtWAlts_w]; exact h.1, fun c' h' => by cases h'; exact h.2⟩
    · cases h

/-- **Block structure.** Lowering a piece of the fragment appends blocks with unique labels, the first of
which starts with the pending instructions, and records one incoming edge per jump. -/
theorem rtCode_cfgOK (S : Sigs) (ret : LNIRType) (rt : LLVMType) : CfgOK (RtF S ret) rt := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel IH =>
    rcases fuel with _ | n
    · intro lbl acc st c st' _ _ hl; simp [lowerCodeCFG] at hl
    have ih := IH n (Nat.lt_succ_self n)
    have IH' : ∀ rf < n, ∀ lbl acc st c st', JPTblG (RtF S ret) st → RtF S ret c →
        lowerCodeCFG rt rf lbl [] acc st c = some st' → StepG (RtF S ret) lbl acc st st' :=
      fun rf hrf => IH rf (by omega)
    intro lbl acc st c st' htbl ⟨Γ, Δ, hc⟩ hl
    cases c
    case ret x =>
      cases hxv : st.lookupVar? x with
      | none => simp [lowerCodeCFG, hxv] at hl
      | some p =>
        obtain ⟨ty, op⟩ := p
        simp [lowerCodeCFG, hxv] at hl
        obtain ⟨-, rfl⟩ := hl
        exact StepG.leaf htbl (b := { label := lbl, phis := [], body := acc, term := .ret (some (rt, op)) }) rfl
    case unreachable =>
      simp [lowerCodeCFG] at hl
      subst hl
      exact StepG.leaf htbl (b := { label := lbl, phis := [], body := acc, term := .unreachable }) rfl
    case letLit d ty lit k =>
      simp only [rtCode] at hc
      rcases lower_letLit hl with ⟨s, bv, -, -, h⟩ | ⟨-, -, h⟩ | ⟨t, -, -, -, h⟩
      · exact (lineB_bind st d ty _).step0 (ih _ _ (st.bindVar _ _ _) _ _ htbl ⟨_, _, hc⟩ h)
      · exact (lineB_bind st d ty _).step0 (ih _ _ (st.bindVar _ _ _) _ _ htbl ⟨_, _, hc⟩ h)
      · have hB := lineB_call st 1 "lean_native_rt_box" d ty (.reg (varReg d st.nextTmp))
        exact hB.step (ih _ _ _ _ _ (hB.tbl htbl) ⟨_, _, hc⟩ h)
    case letOp d ty op args k =>
      simp only [rtCode, Bool.and_eq_true, Bool.or_eq_true] at hc
      obtain ⟨ins, st1, hp, h⟩ := lower_letOp hl
      have hL : Line st st1 := by
        rcases hc.1 with ho | ho
        · obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, -⟩ := op_stepJ ho hp
          exact ⟨s1, s2, s3, s7, s8, s4, s5, s6⟩
        · obtain ⟨o, hB⟩ := objOp_line ho hp; exact hB.toLine
      exact hL.step (ih _ _ _ _ _ (hL.tbl htbl) ⟨_, _, hc.2⟩ h)
    case alloc d tag objs scs k =>
      simp only [rtCode, Bool.and_eq_true] at hc
      obtain ⟨ins, st1, he, h⟩ := lower_alloc hl
      have hB := (ctorSeq_lineB he).1
      exact hB.step (ih _ _ _ _ _ (hB.tbl htbl) ⟨_, _, hc.2⟩ h)
    case reuse d x tag objs scs k =>
      simp only [rtCode, Bool.and_eq_true] at hc
      obtain ⟨op, ins, st1, -, he, h⟩ := lower_reuse hl
      have hB := (ctorSeq_lineB he).1
      exact hB.step (ih _ _ _ _ _ (hB.tbl htbl) ⟨_, _, hc.2⟩ h)
    case rcInc x m k =>
      simp only [rtCode] at hc
      obtain ⟨ty, op, st1, -, hN, h⟩ := lower_rc true (by simpa using hl)
      exact hN.step (ih _ _ _ _ _ (hN.tbl htbl) ⟨_, _, hc⟩ h)
    case rcDec x m k =>
      simp only [rtCode] at hc
      obtain ⟨ty, op, st1, -, hN, h⟩ := lower_rc false (by simpa using hl)
      exact hN.step (ih _ _ _ _ _ (hN.tbl htbl) ⟨_, _, hc⟩ h)
    case call d ty f args k =>
      simp only [rtCode, Bool.and_eq_true] at hc
      obtain ⟨ps, -, ⟨-, st1, hB, h⟩ | ⟨-, st1, hB, -, h⟩⟩ := lower_call hl
      · exact hB.step (ih _ _ _ _ _ (hB.tbl htbl) ⟨_, _, hc.2⟩ h)
      · exact hB.step (ih _ _ _ _ _ (hB.tbl htbl) ⟨_, _, hc.2⟩ h)
    case cases x alts d? =>
      cases hx : st.lookupVar? x with
      | none => simp [lowerCodeCFG, hx] at hl
      | some p =>
        obtain ⟨ty, o⟩ := p
        have hcls : ∀ c, rtCode S ret Γ Δ c = true → RtF S ret c := fun c h => ⟨_, _, h⟩
        cases ty with
        | unit => simp [lowerCodeCFG, hx] at hl
        | scalar s =>
          have hl' := lower_casesW hx hl
          rcases rtCode_cases hc with ⟨_, -, hw, hd⟩ | ⟨-, hne, ho, rfl⟩
          · exact wAlts_cfg hcls IH' (fun c h => hcls c (hd c h)) alts n lbl acc st st' (Nat.le_refl _) htbl hw hl'
          · rcases alts with _ | ⟨a, more⟩
            · exact absurd rfl hne
            rcases n with _ | m
            · simp [lowerCodeCFG.emitScalarAlts] at hl'
            cases a with
            | litAlt => simp [oAlts] at ho
            | ctorAlt => simp [lowerCodeCFG.emitScalarAlts] at hl'
        | obj =>
          obtain ⟨st1, hN, -, hl'⟩ := lower_casesO hx hl
          rcases rtCode_cases hc with ⟨_, -, hw, hd⟩ | ⟨-, -, ho, rfl⟩
          · rcases alts with _ | ⟨a, more⟩
            · exact hN.step (oAlts_cfg hcls IH' (fun c h => hcls c (hd c h)) [] n lbl _ st1 st' (Nat.le_refl _)
                (hN.tbl htbl) rfl hl')
            rcases n with _ | m
            · simp [lowerCodeCFG.emitObjAlts] at hl'
            rcases a with _ | ⟨l, b⟩
            · simp [wAlts] at hw
            cases l <;> first | (simp [wAlts] at hw; done) | (simp [lowerCodeCFG.emitObjAlts] at hl'; done)
          · exact hN.step (oAlts_cfg hcls IH' (by simp) alts n lbl _ st1 st' (Nat.le_refl _)
              (hN.tbl htbl) ho hl')
    case jp id ps body k =>
      simp only [rtCode, Bool.and_eq_true] at hc
      simp only [lowerCodeCFG, bind, Option.bind] at hl
      cases hr : st.registerJP id ps body with
      | none => simp [hr] at hl
      | some st1 =>
        simp only [hr] at hl
        obtain ⟨htbl1, hnt1, hb1, hnb1, hnj1, hls1, hes1, hold1, hnew1, hinc1⟩ :=
          registerJP_step htbl ⟨_, _, hc.1⟩ hr
        obtain ⟨t2, nb2, nj2, ls2, es2, htbl2, hold2, hnew2, X, hX, hph, hLP, hinc2, hfst⟩ :=
          ih lbl acc st1 k st' htbl1 ⟨_, _, hc.2⟩ hl
        refine ⟨hnt1 ▸ t2, hnb1 ▸ nb2, by omega, ls2.trans hls1, es2.trans hes1, htbl2,
          ?_, ?_, X, hb1 ▸ hX, hph, hnb1 ▸ hLP, ?_, hfst⟩
        · intro info hi
          obtain ⟨i1, hi1, hc1, he1⟩ := hold1 info hi
          obtain ⟨i2, hi2, hc2, he2⟩ := hold2 i1 hi1
          exact ⟨i2, hi2, hc2.trans hc1, he2.trans he1⟩
        · intro info' hi' hu
          by_cases hmid : st1.nextJpUid ≤ info'.uid
          · exact hnew2 info' hi' hmid
          · have hlt : info'.uid < st1.nextJpUid := Nat.not_le.1 hmid
            have hmem1 : info'.uid ∈ st1.allJps.map (·.uid) := by
              rw [htbl1.1]; exact List.mem_range.2 hlt
            obtain ⟨i1, hi1, huid1⟩ := List.mem_map.1 hmem1
            obtain ⟨i2, hi2, hc2, he2⟩ := hold2 i1 hi1
            have heq : i2 = info' := eq_of_mem_uid htbl2.1 hi2 hi' (hc2.1.trans huid1)
            subst heq
            rw [he2]
            exact hnew1 i1 hi1 (by omega)
        · intro u
          obtain ⟨Δ, e, s⟩ := hinc2 u
          rw [hinc1 u] at e
          exact ⟨Δ, e, s⟩
    case jmp id args =>
      simp only [lowerCodeCFG, bind, Option.bind] at hl
      cases hr : st.recordJump id lbl args with
      | none => simp [hr] at hl
      | some pair =>
        obtain ⟨targetLbl, st1⟩ := pair
        simp only [hr, Option.some.injEq] at hl
        subst hl
        exact recordJump_step htbl hr
    case guard => simp [rtCode] at hc

end LeanNative.Proofs.Lowering.RtSim
