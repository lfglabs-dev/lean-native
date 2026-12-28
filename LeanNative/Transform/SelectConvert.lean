import LeanNative.IR.Types
import LeanNative.IR.LNIR0

/-!
# Certified Poison-Safe & Cost-Gated Branchless `select` Conversion (`LeanNative.Transform.SelectConvert`)

Converts short, speculatively total, single-cycle scalar diamonds in `LNIR0.Code` — both
read-only `Code.guard` diamonds and exhaustive `Code.cases` literal switches returning `.ret` or
jumping to a single-parameter join point `.jmp id [v]` — into straight-line branchless
`PrimOp.select` sequences (`cmov` / `csel`).

Safety & profitability discipline:
1. **Guaranteed-word typing (`TyEnv`)**: only speculates operands proven to hold `.word s _` in
   `VarEnv` from dominating `letLit`, `letOp`, or `GuardCond` evaluations, preventing speculative
   type/unbound traps on dead arms under `OmniEval` (`wpAdm`, zero extra admission clauses).
2. **Hardware & LLVM poison/UB gate (`TotalBinOp`, `TotalUnaOp`)**: admits single-cycle total
   integer ALU/bitwise/shift operations (`≤ 1` speculative op per arm) while strictly excluding
   high-latency / LLVM-UB integer division (`udiv`, `urem`, `sdiv`, `srem`), heap/RC mutations,
   and calls.
-/

namespace LeanNative.Transform.SelectConvert

open LeanNative.IR
open LeanNative.IR.LNIR0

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

/-- Input `ScalarTy` facts implied whenever `evalPrimOp op args h = some v` succeeds. -/
def learnOpInputTys (tenv : TyEnv) (op : PrimOp) (args : List VarId) : TyEnv :=
  match sameWidthBinTy? op, args with
  | some s, [a, b] => bindTy (bindTy tenv a s) b s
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

/-- Diamond merge continuation: function return or single-value scalar join-point jump. -/
inductive ArmTerm where
  | ret
  | jmp (id : JoinPointId)
  deriving Repr, DecidableEq, Inhabited, BEq

def ArmTerm.emit : ArmTerm → VarId → Code
  | .ret, v => .ret v
  | .jmp id, v => .jmp id [v]

def extractTerm? : Code → Option (ArmTerm × VarId)
  | .ret v => some (.ret, v)
  | .jmp id [v] => some (.jmp id, v)
  | _ => none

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

/-- Speculatively total scalar expression (cost `≤ 1` ALU instruction). -/
inductive SpecExpr where
  | var (v : VarId)
  | lit (bv : BitVec 64)
  | bin (op : TotalBinOp) (a b : VarId)
  | una (op : TotalUnaOp) (a : VarId)
  deriving Repr, DecidableEq, Inhabited, BEq

structure SpecArm where
  ty   : ScalarTy
  expr : SpecExpr
  term : ArmTerm
  deriving Repr, DecidableEq, Inhabited, BEq

def extractOpExpr? (tenv : TyEnv) (s : ScalarTy) (op : PrimOp) (args : List VarId) : Option SpecExpr :=
  match matchTotalBin? op, args with
  | some (bop, sb), [a, b] =>
    if s == sb && lookupTy? tenv a == some s && lookupTy? tenv b == some s then
      some (.bin bop a b)
    else none
  | none, [a] =>
    match op with
    | .copy =>
      if lookupTy? tenv a == some s then some (.una .copy a) else none
    | .not su =>
      if s == su && lookupTy? tenv a == some s then some (.una .not a) else none
    | .neg su =>
      if s == su && lookupTy? tenv a == some s then some (.una .neg a) else none
    | _ => none
  | _, _ => none

/-- Recognize a short (`≤ 1` pure total ALU op) branch arm whose inputs are proven `.word s _`. -/
def extractSpecArm? (tenv : TyEnv) : Code → Option SpecArm
  | .ret v => do
    let s ← lookupTy? tenv v
    some { ty := s, expr := .var v, term := .ret }
  | .jmp id [v] => do
    let s ← lookupTy? tenv v
    some { ty := s, expr := .var v, term := .jmp id }
  | .letLit dst (.scalar s) (.word s' bv) k => do
    let (term, outV) ← extractTerm? k
    if s == s' && outV == dst then
      some { ty := s, expr := .lit (s.clamp bv), term := term }
    else
      none
  | .letOp dst (.scalar s) op args k => do
    let (term, outV) ← extractTerm? k
    if outV != dst then none
    else
      let expr ← extractOpExpr? tenv s op args
      some { ty := s, expr := expr, term := term }
  | _ => none

def specOutVar (e : SpecExpr) (nv : VarId) : VarId × VarId :=
  match e with
  | .var v => (v, nv)
  | .lit _ | .bin .. | .una .. => (nv, nv + 1)

def wrapSpecExpr (s : ScalarTy) (e : SpecExpr) (nv : VarId) (k : Code) : Code :=
  match e with
  | .var _ => k
  | .lit bv => .letLit nv (.scalar s) (.word s (s.clamp bv)) k
  | .bin bop a b => .letOp nv (.scalar s) (bop.toPrim s) [a, b] k
  | .una uop a => .letOp nv (.scalar s) (uop.toPrim s) [a] k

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

/-- Convert a diamond `Code.guard` with speculatively total arms into branchless `.select`. -/
def tryGuardSelect? (tG : TyEnv) (nv : VarId) (cond : GuardCond) (f' r' : Code) :
    Option (Code × VarId) := do
  let mc ← materializeGuardCond? tG cond
  let armT ← extractSpecArm? tG f'
  let armF ← extractSpecArm? tG r'
  if armT.ty == armF.ty && armT.term == armF.term then
    let s := armT.ty
    let (vT, nv1) := specOutVar armT.expr nv
    let (vF, nv2) := specOutVar armF.expr nv1
    let (cVar, nv3) := condOutVar mc nv2
    let selVar := nv3
    let body :=
      wrapSpecExpr s armT.expr nv <|
        wrapSpecExpr s armF.expr nv1 <|
          wrapMatCond mc nv2 <|
            .letOp selVar (.scalar s) (.select s) [cVar, vT, vF] (armT.term.emit selVar)
    some (body, selVar + 1)
  else
    none

/-- Convert a diamond `Code.cases` over a proven scalar scrutinee into branchless `.select`. -/
def tryCasesSelect? (tenv : TyEnv) (nv : VarId) (scrut : VarId)
    (alts' : List (Alt Code)) (def' : Option Code) : Option (Code × VarId) :=
  match alts', def' with
  | [.litAlt (.word sc litBv) armM], some armD => do
    let sScrut ← lookupTy? tenv scrut
    if sScrut != sc then none
    else
      let aM ← extractSpecArm? tenv armM
      let aD ← extractSpecArm? tenv armD
      if aM.ty == aD.ty && aM.term == aD.term then
        let s := aM.ty
        let (vM, nv1) := specOutVar aM.expr nv
        let (vD, nv2) := specOutVar aD.expr nv1
        let litVar := nv2
        let cmpVar := nv2 + 1
        let selVar := nv2 + 2
        let body :=
          wrapSpecExpr s aM.expr nv <|
            wrapSpecExpr s aD.expr nv1 <|
              .letLit litVar (.scalar sc) (.word sc (sc.clamp litBv)) <|
                .letOp cmpVar (.scalar .i1) (.eq sc) [scrut, litVar] <|
                  .letOp selVar (.scalar s) (.select s) [cmpVar, vM, vD] (aM.term.emit selVar)
        some (body, selVar + 1)
      else
        none
  | [.litAlt (.word sc1 b1) arm1, .litAlt (.word sc2 b2) arm2], none => do
    let sScrut ← lookupTy? tenv scrut
    if sScrut != sc1 || sc1 != sc2 then none
    else if sc1.clamp b1 == 1#64 && sc1.clamp b2 == 0#64 then
      let a1 ← extractSpecArm? tenv arm1
      let a0 ← extractSpecArm? tenv arm2
      if a1.ty == a0.ty && a1.term == a0.term then
        let s := a1.ty
        let (v1, nv1) := specOutVar a1.expr nv
        let (v0, nv2) := specOutVar a0.expr nv1
        let selVar := nv2
        let body :=
          wrapSpecExpr s a1.expr nv <|
            wrapSpecExpr s a0.expr nv1 <|
              .letOp selVar (.scalar s) (.select s) [scrut, v1, v0] (a1.term.emit selVar)
        some (body, selVar + 1)
      else none
    else if sc1.clamp b1 == 0#64 && sc1.clamp b2 == 1#64 then
      let a0 ← extractSpecArm? tenv arm1
      let a1 ← extractSpecArm? tenv arm2
      if a1.ty == a0.ty && a1.term == a0.term then
        let s := a1.ty
        let (v1, nv1) := specOutVar a1.expr nv
        let (v0, nv2) := specOutVar a0.expr nv1
        let selVar := nv2
        let body :=
          wrapSpecExpr s a1.expr nv <|
            wrapSpecExpr s a0.expr nv1 <|
              .letOp selVar (.scalar s) (.select s) [scrut, v1, v0] (a1.term.emit selVar)
        some (body, selVar + 1)
      else none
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
