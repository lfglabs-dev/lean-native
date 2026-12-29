import LeanNative.IR.Types
import LeanNative.IR.LNIR0

/-!
# Certified Poison-Safe Bounded-DAG & Multi-Arg Join Branchless `select` Conversion
(`LeanNative.Transform.SelectConvert`)

Converts bounded (`≤ 4` total division-free scalar instructions per arm), speculatively total
scalar diamonds in `LNIR0.Code` — both read-only `Code.guard` diamonds and exhaustive `Code.cases`
literal switches returning `.ret` or jumping to an arbitrary-arity join point
`.jmp id [v₁, …, vₘ]` (passing identical `.obj`/`.unit`/scalar arguments straight through while
selecting across differing scalar arguments) — into straight-line branchless `PrimOp.select`
sequences (`cmov` / `csel`).

Safety & profitability discipline:
1. **Guaranteed-word typing (`TyEnv`)**: only speculates operands proven to hold `.word s _` in
   `VarEnv` from dominating `letLit`, `letOp`, or `GuardCond` evaluations (plus intra-arm fresh
   DAG steps), preventing speculative type/unbound traps on dead arms under `OmniEval` (`wpAdm`,
   zero extra admission clauses).
2. **Hardware & LLVM poison/UB gate (`SpecRhs`, `maxArmSteps = 4`)**: admits bounded (`≤ 4` steps
   per arm) total integer ALU/bitwise/shift (`TotalBinOp`), unary (`TotalUnaOp`), comparison
   (`TotalCmpOp`), width-cast (`TotalCastOp`), and nested `PrimOp.select` operations while
   strictly excluding high-latency / LLVM-UB integer division (`udiv`, `urem`, `sdiv`, `srem`),
   heap/RC mutations, and calls.
-/

namespace LeanNative.Transform.SelectConvert

open LeanNative.IR
open LeanNative.IR.LNIR0

/-- Maximum number of speculative scalar `letLit`/`letOp` instructions extracted per branch arm. -/
def maxArmSteps : Nat := 4

/-- Maximum join-point argument arity accepted for multi-argument `.jmp` select conversion. -/
def maxJmpArgs : Nat := 16

/-- Environment mapping `VarId`s guaranteed to hold a runtime `Val.word s _` to their `ScalarTy`. -/
abbrev TyEnv := List (VarId × ScalarTy)

def lookupTy? (tenv : TyEnv) (x : VarId) : Option ScalarTy :=
  (tenv.find? (·.1 == x)).map Prod.snd

def eraseTy (tenv : TyEnv) (x : VarId) : TyEnv :=
  tenv.filter (·.1 != x)

def bindTy (tenv : TyEnv) (x : VarId) (s : ScalarTy) : TyEnv :=
  (x, s) :: eraseTy tenv x

/-- Exact output `ScalarTy` when `evalPrimOp op args h = some v` succeeds. -/
def opOutScalar? (tenv : TyEnv) (op : PrimOp) (args : List VarId) : Option ScalarTy :=
  match op, args with
  | .copy, [src] => lookupTy? tenv src
  | .add s, _ | .sub s, _ | .mul s, _
  | .udiv s, _ | .urem s, _ | .sdiv s, _ | .srem s, _
  | .band s, _ | .bor s, _ | .bxor s, _
  | .shl s, _ | .lshr s, _ | .ashr s, _
  | .not s, _ | .neg s, _ | .select s, _
  | .unbox s, _ | .projScalar _ s, _ => some s
  | .zext _ s2, _ | .sext _ s2, _ | .trunc _ s2, _ => some s2
  | .eq _, _ | .ne _, _ | .ult _, _ | .ule _, _ | .slt _, _ | .sle _, _ => some .i1
  | .ctorTag, _ => some .i32
  | .isShared, _ => some .i8
  | .copy, _ | .box _, _ | .projObj _, _ | .fnAddr _, _ => none

def sameWidthBinTy? : PrimOp → Option ScalarTy
  | .add s | .sub s | .mul s
  | .udiv s | .urem s | .sdiv s | .srem s
  | .band s | .bor s | .bxor s
  | .shl s | .lshr s | .ashr s
  | .eq s | .ne s | .ult s | .ule s | .slt s | .sle s => some s
  | _ => none

def unaInputTy? : PrimOp → Option ScalarTy
  | .not s | .neg s | .zext s _ | .sext s _ | .trunc s _ | .box s => some s
  | _ => none

/-- Input `ScalarTy` facts implied whenever `evalPrimOp op args h = some v` succeeds. -/
def learnOpInputTys (tenv : TyEnv) (op : PrimOp) (args : List VarId) : TyEnv :=
  match sameWidthBinTy? op, args with
  | some s, [a, b] => bindTy (bindTy tenv a s) b s
  | _, _ =>
    match unaInputTy? op, args with
    | some s, [a] => bindTy tenv a s
    | _, _ =>
      match op, args with
      | .select s, [_, t, e] => bindTy (bindTy tenv t s) e s
      | _, _ => tenv

def stepOpTys (tenv : TyEnv) (dst : VarId) (op : PrimOp) (args : List VarId) : TyEnv :=
  let t1 := learnOpInputTys tenv op args
  match opOutScalar? t1 op args with
  | some s => bindTy t1 dst s
  | none => eraseTy t1 dst

/-- Word-type facts implied whenever `evalGuard cond env h = some b` succeeds. -/
def learnGuardTys (tenv : TyEnv) : GuardCond → TyEnv
  | .wordEq s a b => bindTy (bindTy tenv a s) b s
  | .wordUlt s a b => bindTy (bindTy tenv a s) b s
  | .nonZero s v => bindTy tenv v s
  | .conj g1 g2 => learnGuardTys (learnGuardTys tenv g1) g2
  | .constBool _ | .varTrue _ | .hasTag _ _ | .isUniqueObj _ | .ptrDisjoint _ _ => tenv

/-- Hardware-profitable, division-free total binary ALU/bitwise/shift operators. -/
inductive TotalBinOp where
  | add | sub | mul | band | bor | bxor | shl | lshr | ashr
  deriving Repr, DecidableEq, Inhabited, BEq

def TotalBinOp.toPrim (op : TotalBinOp) (s : ScalarTy) : PrimOp :=
  match op with
  | .add => .add s
  | .sub => .sub s
  | .mul => .mul s
  | .band => .band s
  | .bor => .bor s
  | .bxor => .bxor s
  | .shl => .shl s
  | .lshr => .lshr s
  | .ashr => .ashr s

def matchTotalBin? : PrimOp → Option (TotalBinOp × ScalarTy)
  | .add s => some (.add, s)
  | .sub s => some (.sub, s)
  | .mul s => some (.mul, s)
  | .band s => some (.band, s)
  | .bor s => some (.bor, s)
  | .bxor s => some (.bxor, s)
  | .shl s => some (.shl, s)
  | .lshr s => some (.lshr, s)
  | .ashr s => some (.ashr, s)
  | _ => none

/-- Total unary scalar operators. -/
inductive TotalUnaOp where
  | copy | not | neg
  deriving Repr, DecidableEq, Inhabited, BEq

def TotalUnaOp.toPrim (op : TotalUnaOp) (s : ScalarTy) : PrimOp :=
  match op with
  | .copy => .copy
  | .not => .not s
  | .neg => .neg s

/-- Total integer comparison operators producing `.i1`. -/
inductive TotalCmpOp where
  | eq | ne | ult | ule | slt | sle
  deriving Repr, DecidableEq, Inhabited, BEq

def TotalCmpOp.toPrim (op : TotalCmpOp) (s : ScalarTy) : PrimOp :=
  match op with
  | .eq => .eq s
  | .ne => .ne s
  | .ult => .ult s
  | .ule => .ule s
  | .slt => .slt s
  | .sle => .sle s

def matchTotalCmp? : PrimOp → Option (TotalCmpOp × ScalarTy)
  | .eq s => some (.eq, s)
  | .ne s => some (.ne, s)
  | .ult s => some (.ult, s)
  | .ule s => some (.ule, s)
  | .slt s => some (.slt, s)
  | .sle s => some (.sle, s)
  | _ => none

/-- Total integer width-cast operators. -/
inductive TotalCastOp where
  | zext | sext | trunc
  deriving Repr, DecidableEq, Inhabited, BEq

def TotalCastOp.toPrim (op : TotalCastOp) (sIn sOut : ScalarTy) : PrimOp :=
  match op with
  | .zext => .zext sIn sOut
  | .sext => .sext sIn sOut
  | .trunc => .trunc sIn sOut

def TotalCastOp.validWidths (op : TotalCastOp) (sIn sOut : ScalarTy) : Bool :=
  match op with
  | .zext => decide (sIn.bits ≤ sOut.bits)
  | .sext => decide (sIn.bits ≤ sOut.bits)
  | .trunc => decide (sOut.bits ≤ sIn.bits)

def matchTotalCast? : PrimOp → Option (TotalCastOp × ScalarTy × ScalarTy)
  | .zext s1 s2 => some (.zext, s1, s2)
  | .sext s1 s2 => some (.sext, s1, s2)
  | .trunc s1 s2 => some (.trunc, s1, s2)
  | _ => none

/-- Right-hand side of one speculatively total scalar DAG step. -/
inductive SpecRhs where
  | lit  (bv : BitVec 64)
  | bin  (op : TotalBinOp) (a b : VarId)
  | una  (op : TotalUnaOp) (a : VarId)
  | cmp  (op : TotalCmpOp) (sIn : ScalarTy) (a b : VarId)
  | cast (op : TotalCastOp) (sIn : ScalarTy) (a : VarId)
  | sel  (sCond : ScalarTy) (c t e : VarId)
  deriving Repr, DecidableEq, Inhabited, BEq

/-- One fresh-renamed speculative scalar step binding `dst : .scalar ty`. -/
structure SpecStep where
  dst : VarId
  ty  : ScalarTy
  rhs : SpecRhs
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Terminal merge outcome of an extracted speculative arm (with operands already resolved through `ρ`). -/
inductive ArmOut where
  | ret (ty : ScalarTy) (v : VarId)
  | jmp (id : JoinPointId) (args : List VarId)
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Extracted bounded pure-DAG arm: `steps` (in execution order), post-step `TyEnv`, next fresh `VarId`, and `out`. -/
structure SpecArm where
  steps   : List SpecStep
  tenvEnd : TyEnv
  nvEnd   : VarId
  out     : ArmOut
  deriving Repr, DecidableEq, Inhabited, BEq

/-- Resolve an arm variable through the intra-arm fresh-renaming map `ρ`. -/
def resolveVar (ρ : List (VarId × VarId)) (x : VarId) : VarId :=
  match ρ.find? (·.1 == x) with
  | some (_, y) => y
  | none => x

/-- Extract a single total division-free `SpecRhs` producing `.scalar sOut` from already-resolved `args`. -/
def extractStepRhs? (tenv : TyEnv) (sOut : ScalarTy) (op : PrimOp) (args : List VarId) : Option SpecRhs :=
  match matchTotalBin? op, args with
  | some (bop, sb), [a, b] =>
    if sOut == sb && lookupTy? tenv a == some sOut && lookupTy? tenv b == some sOut then
      some (.bin bop a b)
    else none
  | _, _ =>
    match matchTotalCmp? op, args with
    | some (cop, sc), [a, b] =>
      if sOut == .i1 && lookupTy? tenv a == some sc && lookupTy? tenv b == some sc then
        some (.cmp cop sc a b)
      else none
    | _, _ =>
      match matchTotalCast? op, args with
      | some (kop, s1, s2), [a] =>
        if sOut == s2 && kop.validWidths s1 s2 && lookupTy? tenv a == some s1 then
          some (.cast kop s1 a)
        else none
      | _, _ =>
        match op, args with
        | .copy, [a] =>
          if lookupTy? tenv a == some sOut then some (.una .copy a) else none
        | .not su, [a] =>
          if sOut == su && lookupTy? tenv a == some sOut then some (.una .not a) else none
        | .neg su, [a] =>
          if sOut == su && lookupTy? tenv a == some sOut then some (.una .neg a) else none
        | .select ss, [c, t, e] =>
          match lookupTy? tenv c with
          | some sc =>
            if sOut == ss && lookupTy? tenv t == some sOut && lookupTy? tenv e == some sOut then
              some (.sel sc c t e)
            else none
          | none => none
        | _, _ => none

/-- Walk up to `fuel` (`≤ maxArmSteps`) pure total scalar `letLit`/`letOp` bindings ending in `.ret` or `.jmp`,
    requiring all original arm variable IDs to lie strictly below `nv0` (the fresh-variable watermark). -/
def extractDagArm? (nv0 : VarId) : Nat → TyEnv → List (VarId × VarId) → VarId → Code → Option SpecArm
  | _, tenv, ρ, nv, .ret rawV =>
    if decide (rawV < nv0) then do
      let v := resolveVar ρ rawV
      let s ← lookupTy? tenv v
      some { steps := [], tenvEnd := tenv, nvEnd := nv, out := .ret s v }
    else none
  | _, tenv, ρ, nv, .jmp id rawArgs =>
    if !rawArgs.isEmpty && decide (rawArgs.length ≤ maxJmpArgs) && rawArgs.all (fun x => decide (x < nv0)) then
      some { steps := [], tenvEnd := tenv, nvEnd := nv, out := .jmp id (rawArgs.map (resolveVar ρ)) }
    else none
  | fuel + 1, tenv, ρ, nv, .letLit dst (.scalar s) (.word s' bv) k =>
    if decide (dst < nv0) && s == s' then
      let step : SpecStep := { dst := nv, ty := s, rhs := .lit (s.clamp bv) }
      let tenv' := bindTy tenv nv s
      let ρ' := (dst, nv) :: ρ
      match extractDagArm? nv0 fuel tenv' ρ' (nv + 1) k with
      | some sub => some { sub with steps := step :: sub.steps }
      | none => none
    else none
  | fuel + 1, tenv, ρ, nv, .letOp dst (.scalar sOut) op rawArgs k =>
    if decide (dst < nv0) && rawArgs.all (fun x => decide (x < nv0)) then do
      let args := rawArgs.map (resolveVar ρ)
      let rhs ← extractStepRhs? tenv sOut op args
      let step : SpecStep := { dst := nv, ty := sOut, rhs := rhs }
      let tenv' := bindTy tenv nv sOut
      let ρ' := (dst, nv) :: ρ
      let sub ← extractDagArm? nv0 fuel tenv' ρ' (nv + 1) k
      some { sub with steps := step :: sub.steps }
    else none
  | _, _, _, _, _ => none

def extractSpecArm? (tenv : TyEnv) (nv0 nvStart : VarId) (c : Code) : Option SpecArm :=
  extractDagArm? nv0 maxArmSteps tenv [] nvStart c

def emitSpecStep (st : SpecStep) (k : Code) : Code :=
  match st.rhs with
  | .lit bv => .letLit st.dst (.scalar st.ty) (.word st.ty (st.ty.clamp bv)) k
  | .bin bop a b => .letOp st.dst (.scalar st.ty) (bop.toPrim st.ty) [a, b] k
  | .una uop a => .letOp st.dst (.scalar st.ty) (uop.toPrim st.ty) [a] k
  | .cmp cop sIn a b => .letOp st.dst (.scalar .i1) (cop.toPrim sIn) [a, b] k
  | .cast kop sIn a => .letOp st.dst (.scalar st.ty) (kop.toPrim sIn st.ty) [a] k
  | .sel _ c t e => .letOp st.dst (.scalar st.ty) (.select st.ty) [c, t, e] k

def wrapSpecSteps : List SpecStep → Code → Code
  | [], k => k
  | st :: rest, k => emitSpecStep st (wrapSpecSteps rest k)

/-- Emit chained `.select` bindings for differing scalar `.jmp` arguments while passing identical
    arguments (`vT == vF`, including `.obj` pointers, `.unit`, and loop-invariant scalars) straight through. -/
def emitJmpMerge? (id : JoinPointId) (cVar : VarId) (tT tF : TyEnv) :
    VarId → List VarId → List VarId → List VarId → Option (Code × VarId)
  | nv, [], [], acc => some (.jmp id acc.reverse, nv)
  | nv, vT :: rsT, vF :: rsF, acc =>
    if vT == vF then
      emitJmpMerge? id cVar tT tF nv rsT rsF (vT :: acc)
    else do
      let sT ← lookupTy? tT vT
      let sF ← lookupTy? tF vF
      if sT == sF then
        let (k, nv') ← emitJmpMerge? id cVar tT tF (nv + 1) rsT rsF (nv :: acc)
        some (.letOp nv (.scalar sT) (.select sT) [cVar, vT, vF] k, nv')
      else none
  | _, _, _, _ => none

/-- Emit the merged `.ret` or multi-argument `.jmp` continuation for `(armT, armF)` under condition `cVar`. -/
def emitArmMerge? (cVar : VarId) (nv : VarId) (armT armF : SpecArm) : Option (Code × VarId) :=
  match armT.out, armF.out with
  | .ret sT vT, .ret sF vF =>
    if sT == sF then
      some (.letOp nv (.scalar sT) (.select sT) [cVar, vT, vF] (.ret nv), nv + 1)
    else none
  | .jmp idT vsT, .jmp idF vsF =>
    if idT == idF && vsT.length == vsF.length then
      emitJmpMerge? idT cVar armT.tenvEnd armF.tenvEnd nv vsT vsF []
    else none
  | _, _ => none

/-- Scalar condition materialization descriptor for `GuardCond`. -/
inductive MatCond where
  | constBool (b : Bool)
  | varWord (v : VarId)
  | eqWord (s : ScalarTy) (a b : VarId)
  | ultWord (s : ScalarTy) (a b : VarId)
  | nonZeroWord (s : ScalarTy) (v : VarId)
  deriving Repr, DecidableEq, Inhabited, BEq

def materializeGuardCond? (tenv : TyEnv) : GuardCond → Option MatCond
  | .constBool b => some (.constBool b)
  | .varTrue v =>
    if (lookupTy? tenv v).isSome then some (.varWord v) else none
  | .wordEq s a b => some (.eqWord s a b)
  | .wordUlt s a b => some (.ultWord s a b)
  | .nonZero s v => some (.nonZeroWord s v)
  | .hasTag .. | .isUniqueObj .. | .ptrDisjoint .. | .conj .. => none

def condOutVar (mc : MatCond) (nv : VarId) : VarId × VarId :=
  match mc with
  | .varWord v => (v, nv)
  | .constBool _ | .eqWord .. | .ultWord .. => (nv, nv + 1)
  | .nonZeroWord .. => (nv + 1, nv + 2)

def wrapMatCond (mc : MatCond) (nv : VarId) (k : Code) : Code :=
  match mc with
  | .varWord _ => k
  | .constBool b =>
    .letLit nv (.scalar .i1) (.word .i1 (if b then 1#64 else 0#64)) k
  | .eqWord s a b =>
    .letOp nv (.scalar .i1) (.eq s) [a, b] k
  | .ultWord s a b =>
    .letOp nv (.scalar .i1) (.ult s) [a, b] k
  | .nonZeroWord s v =>
    .letLit nv (.scalar s) (.word s 0#64)
      (.letOp (nv + 1) (.scalar .i1) (.ne s) [v, nv] k)

/-- Convert a diamond `Code.guard` with bounded speculatively total arms into branchless `.select`. -/
def tryGuardSelect? (tG : TyEnv) (nv : VarId) (cond : GuardCond) (f' r' : Code) :
    Option (Code × VarId) := do
  let mc ← materializeGuardCond? tG cond
  let armT ← extractSpecArm? tG nv nv f'
  let armF ← extractSpecArm? tG nv armT.nvEnd r'
  let (cVar, nv3) := condOutVar mc armF.nvEnd
  let (mergeCode, nv4) ← emitArmMerge? cVar nv3 armT armF
  let body :=
    wrapSpecSteps armT.steps <|
      wrapSpecSteps armF.steps <|
        wrapMatCond mc armF.nvEnd mergeCode
  some (body, nv4)

/-- Convert a diamond `Code.cases` over a proven scalar scrutinee into branchless `.select`. -/
def tryCasesSelect? (tenv : TyEnv) (nv : VarId) (scrut : VarId)
    (alts' : List (Alt Code)) (def' : Option Code) : Option (Code × VarId) :=
  match alts', def' with
  | [.litAlt (.word sc litBv) armM], some armD => do
    let sScrut ← lookupTy? tenv scrut
    if sScrut != sc then none
    else
      let aM ← extractSpecArm? tenv nv nv armM
      let aD ← extractSpecArm? tenv nv aM.nvEnd armD
      let litVar := aD.nvEnd
      let cmpVar := litVar + 1
      let (mergeCode, nvEnd) ← emitArmMerge? cmpVar (litVar + 2) aM aD
      let body :=
        wrapSpecSteps aM.steps <|
          wrapSpecSteps aD.steps <|
            .letLit litVar (.scalar sc) (.word sc (sc.clamp litBv)) <|
              .letOp cmpVar (.scalar .i1) (.eq sc) [scrut, litVar] mergeCode
      some (body, nvEnd)
  | [.litAlt (.word sc1 b1) arm1, .litAlt (.word sc2 b2) arm2], none => do
    let sScrut ← lookupTy? tenv scrut
    if sScrut != sc1 || sc1 != sc2 then none
    else if sc1.clamp b1 == 1#64 && sc1.clamp b2 == 0#64 then
      let a1 ← extractSpecArm? tenv nv nv arm1
      let a0 ← extractSpecArm? tenv nv a1.nvEnd arm2
      let (mergeCode, nvEnd) ← emitArmMerge? scrut a0.nvEnd a1 a0
      let body := wrapSpecSteps a1.steps (wrapSpecSteps a0.steps mergeCode)
      some (body, nvEnd)
    else if sc1.clamp b1 == 0#64 && sc1.clamp b2 == 1#64 then
      let a1 ← extractSpecArm? tenv nv nv arm2
      let a0 ← extractSpecArm? tenv nv a1.nvEnd arm1
      let (mergeCode, nvEnd) ← emitArmMerge? scrut a0.nvEnd a1 a0
      let body := wrapSpecSteps a1.steps (wrapSpecSteps a0.steps mergeCode)
      some (body, nvEnd)
    else none
  | _, _ => none

mutual

def convertAlt (tenv : TyEnv) (nv : VarId) : Alt Code → Alt Code × VarId
  | .ctorAlt tag ob sb body =>
    let tenv' := (ob ++ sb.map Prod.fst).foldl eraseTy tenv
    let (b', nv') := convertCode tenv' nv body
    (.ctorAlt tag ob sb b', nv')
  | .litAlt l body =>
    let (b', nv') := convertCode tenv nv body
    (.litAlt l b', nv')

def convertAltList (tenv : TyEnv) (nv : VarId) : List (Alt Code) → List (Alt Code) × VarId
  | [] => ([], nv)
  | a :: rest =>
    let (a', nv1) := convertAlt tenv nv a
    let (r', nv2) := convertAltList tenv nv1 rest
    (a' :: r', nv2)

def convertOpt (tenv : TyEnv) (nv : VarId) : Option Code → Option Code × VarId
  | none => (none, nv)
  | some d =>
    let (d', nv') := convertCode tenv nv d
    (some d', nv')

/-- Recursive branchless `select` conversion pass over `LNIR0.Code`. -/
def convertCode (tenv : TyEnv) (nv : VarId) : Code → Code × VarId
  | .letLit dst ty (.word s bv) k =>
    let (k', nv') := convertCode (bindTy tenv dst s) nv k
    (.letLit dst ty (.word s bv) k', nv')
  | .letLit dst ty lit k =>
    let (k', nv') := convertCode (eraseTy tenv dst) nv k
    (.letLit dst ty lit k', nv')
  | .letOp dst ty op args k =>
    let (k', nv') := convertCode (stepOpTys tenv dst op args) nv k
    (.letOp dst ty op args k', nv')
  | .alloc dst tag objs scs k =>
    let (k', nv') := convertCode (eraseTy tenv dst) nv k
    (.alloc dst tag objs scs k', nv')
  | .reuse dst slot tag objs scs k =>
    let (k', nv') := convertCode (eraseTy (eraseTy tenv slot) dst) nv k
    (.reuse dst slot tag objs scs k', nv')
  | .rcInc src n k =>
    let (k', nv') := convertCode tenv nv k
    (.rcInc src n k', nv')
  | .rcDec src n k =>
    let (k', nv') := convertCode tenv nv k
    (.rcDec src n k', nv')
  | .call dst ty fn args k =>
    let (k', nv') := convertCode (eraseTy tenv dst) nv k
    (.call dst ty fn args k', nv')
  | .cases scrut alts def? =>
    let (alts', nv1) := convertAltList tenv nv alts
    let (def', nv2) := convertOpt tenv nv1 def?
    match tryCasesSelect? tenv nv2 scrut alts' def' with
    | some (selCode, nv3) => (selCode, nv3)
    | none => (.cases scrut alts' def', nv2)
  | .jp id params body k =>
    let tBody := params.foldl (fun acc p => eraseTy acc p.id) tenv
    let (b', nv1) := convertCode tBody nv body
    let (k', nv2) := convertCode tenv nv1 k
    (.jp id params b' k', nv2)
  | .jmp id args => (.jmp id args, nv)
  | .guard cond fast ref =>
    let tG := learnGuardTys tenv cond
    let (f', nv1) := convertCode tG nv fast
    let (r', nv2) := convertCode tG nv1 ref
    match tryGuardSelect? tG nv2 cond f' r' with
    | some (selCode, nv3) => (selCode, nv3)
    | none => (.guard cond f' r', nv2)
  | .ret src => (.ret src, nv)
  | .unreachable => (.unreachable, nv)

end

def runDecl (d : Decl) : Decl :=
  let (body', _) := convertCode [] (d.maxVar + 1) d.body
  { d with body := body' }

def runModule (m : Module) : Module :=
  { m with decls := m.decls.map runDecl }

end LeanNative.Transform.SelectConvert
