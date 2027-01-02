import LeanNative.Driver.FoldFusion
import LeanNative.Driver.DivisorFold
import LeanNative.Driver.SegmentScan
import LeanNative.Driver.DivisorLaws
import LeanNative.Driver.ButterflyLaws
import LeanNative.Driver.TreeWalk
import LeanNative.Driver.Carried
import LeanNative.Driver.Silent

/-! # Fast `O(n log n)` dyadic parity butterfly in place of `O(n^2)` Walsh-Hadamard / parity inner-product scans

Recognizes `O(n^2)` dyadic parity transforms over `UInt32`, `UInt64`, `Int32`, `Int64`, and `Int` written via
`n.fold ... out.push`, `Array.ofFn`, or `(Array.range n).map`, whose `[0, n)` inner fold accumulates
`if parity (i.toUInt64 &&& j.toUInt64) then acc - elem j else acc + elem j` (including commuted `j &&& i`,
commuted `elem + acc`, negated `!parity` / `parity == false` guards, and user-defined 64-bit XOR-fold parity helpers).

When `n = 2^k` (`1 ≤ n ≤ 2^30`), `ButterflyLaws.fastTransform` computes the exact result in `O(n log n)` stages in-place;
for non-powers of two (or `n = 0`), it falls back to `ButterflyLaws.slowTransform` so the theorem holds universally for every `n : Nat`.
Nothing here is trusted: Lean's kernel checks every generated `@f = @f._fused` theorem in the program's environment. -/

namespace LeanNative.Driver.ParityButterfly
open Lean Meta FoldFusion

def laws : String := carried% [
  ButterflyLaws.lawful_opsU32, ButterflyLaws.lawful_opsU64,
  ButterflyLaws.lawful_opsI32, ButterflyLaws.lawful_opsI64, ButterflyLaws.lawful_opsInt,
  ButterflyLaws.par64Bne_eq_par64, ButterflyLaws.u64_and_comm,
  ButterflyLaws.signedStep_not, ButterflyLaws.signedStep_beq_false,
  ButterflyLaws.ofFn_eq_fold_push, ButterflyLaws.array_range_map_eq_fold_push,
  ButterflyLaws.fold_to_fastTransform,
  DivisorLaws.comm_u32_add, DivisorLaws.comm_u64_add,
  DivisorLaws.comm_i32_add, DivisorLaws.comm_i64_add, DivisorLaws.comm_int_add]

/-- Supported element group types and their `(tag, lawful, comm_add)` constants. -/
def groupInfo? (tyConst : Name) : Option (String × Name × Name) :=
  if tyConst == ``UInt32 then some ("UInt32", ``ButterflyLaws.lawful_opsU32, ``DivisorLaws.comm_u32_add)
  else if tyConst == ``UInt64 then some ("UInt64", ``ButterflyLaws.lawful_opsU64, ``DivisorLaws.comm_u64_add)
  else if tyConst == ``Int32 then some ("Int32", ``ButterflyLaws.lawful_opsI32, ``DivisorLaws.comm_i32_add)
  else if tyConst == ``Int64 then some ("Int64", ``ButterflyLaws.lawful_opsI64, ``DivisorLaws.comm_i64_add)
  else if tyConst == ``Int then some ("Int", ``ButterflyLaws.lawful_opsInt, ``DivisorLaws.comm_int_add)
  else none

/-- Build `(zero, addFn, subFn)` matching `ButterflyLaws.lawful_ops*` (`(0 : α)`, `(fun x y : α => x + y)`, `(fun x y : α => x - y)`). -/
def mkGroupFns (tyExpr : Expr) : MetaM (Expr × Expr × Expr) := do
  let zero ← mkNumeral tyExpr 0
  let addFn ← withLocalDeclD `x1 tyExpr fun x1 =>
    withLocalDeclD `x2 tyExpr fun x2 => do
      mkLambdaFVars #[x1, x2] (← mkAppM ``HAdd.hAdd #[x1, x2])
  let subFn ← withLocalDeclD `x1 tyExpr fun x1 =>
    withLocalDeclD `x2 tyExpr fun x2 => do
      mkLambdaFVars #[x1, x2] (← mkAppM ``HSub.hSub #[x1, x2])
  return (zero, addFn, subFn)

def addArgs? (e : Expr) : Option (Expr × Expr) :=
  let t := e.consumeMData
  if t.isAppOfArity ``HAdd.hAdd 6 then some (t.getAppArgs[4]!, t.getAppArgs[5]!)
  else if t.isAppOfArity ``Add.add 4 then some (t.getAppArgs[2]!, t.getAppArgs[3]!)
  else none

def subArgs? (e : Expr) : Option (Expr × Expr) :=
  let t := e.consumeMData
  if t.isAppOfArity ``HSub.hSub 6 then some (t.getAppArgs[4]!, t.getAppArgs[5]!)
  else if t.isAppOfArity ``Sub.sub 4 then some (t.getAppArgs[2]!, t.getAppArgs[3]!)
  else none

/-- Extract `(elemTy, n, cap, outerStep3, rawStepFn, bridgePf?)` where `e` equals `n.fold outerStep3 (Array.emptyWithCapacity cap)`. -/
def outerArrayBuild? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr × Expr × Option Expr)) := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``Nat.fold, #[arrTy, n, step, init]) =>
    let arrTyWhnf ← whnfR arrTy
    unless arrTyWhnf.isAppOfArity ``Array 1 do return none
    let elemTy := arrTyWhnf.appArg!
    let initC := init.consumeMData
    let cap? : Option Expr :=
      if initC.isAppOfArity ``Array.emptyWithCapacity 2 then some initC.appArg!
      else if initC.isAppOfArity ``Array.mkEmpty 2 then some initC.appArg!
      else none
    let some cap := cap? | return none
    return some (elemTy, n, cap, step, step, none)
  | (``Array.ofFn, #[elemTy, n, g]) =>
    let u ← getDecLevel elemTy
    let pf := mkAppN (.const (Carried.here ``ButterflyLaws.ofFn_eq_fold_push) [u]) #[elemTy, n, g]
    let arrTy ← mkAppM ``Array #[elemTy]
    let step ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      withLocalDeclD `hi (← mkAppM ``LT.lt #[i, n]) fun hi =>
      withLocalDeclD `a arrTy fun a => do
        let finVal ← mkAppM ``Fin.mk #[i, hi]
        let pushed ← mkAppM ``Array.push #[a, (mkApp g finVal).headBeta]
        mkLambdaFVars #[i, hi, a] pushed
    return some (elemTy, n, n, step, g, some pf)
  | (``Array.map, #[inTy, elemTy, g, rng]) =>
    let (``Array.range, #[n]) := rng.consumeMData.getAppFnArgs | return none
    unless ← isDefEq inTy (mkConst ``Nat) do return none
    let u ← getDecLevel elemTy
    let pf := mkAppN (.const (Carried.here ``ButterflyLaws.array_range_map_eq_fold_push) [u]) #[elemTy, n, g]
    let arrTy ← mkAppM ``Array #[elemTy]
    let step ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      withLocalDeclD `hi (← mkAppM ``LT.lt #[i, n]) fun hi =>
      withLocalDeclD `a arrTy fun a => do
        let pushed ← mkAppM ``Array.push #[a, (mkApp g i).headBeta]
        mkLambdaFVars #[i, hi, a] pushed
    return some (elemTy, n, n, step, g, some pf)
  | _ => return none

/-- Beta-apply `fnBody` to `args` only if every unused lambda parameter receives an erased or fixed-cost scalar argument. -/
def safeBetaFixed? (fnBody : Expr) (args : List Expr) : MetaM (Option Expr) := do
  match args with
  | [] => return some fnBody
  | a :: rest =>
    match fnBody.consumeMData with
    | .lam _ _ b _ =>
      if !b.hasLooseBVar 0 then
        unless (← DivisorFold.isErased a) || (← DivisorFold.onlyFixedScalarOps a) do
          return none
      safeBetaFixed? (b.instantiate1 a) rest
    | other => return some (mkAppN other (a :: rest).toArray)

/-- Bounded unfolding of non-recursive user scalar/parity helpers (`parity x`) that validates every intermediate `let`
    and every unused parameter via `onlyFixedScalarOps`. -/
def unfoldFixedHelper? (e : Expr) (fuel : Nat := 6) : MetaM (Option Expr) := do
  let fuel + 1 := fuel | return some e
  let t := e.consumeMData
  if let .letE _ _ val body _ := t then
    unless ← DivisorFold.onlyFixedScalarOps val do return none
    return ← unfoldFixedHelper? (body.instantiate1 val) fuel
  let .const fn us := t.getAppFn | return some t
  let env ← getEnv
  if Silent.toolchain env fn || fn == Carried.here ``ButterflyLaws.par64 ||
     fn == Carried.here ``ButterflyLaws.par64Bne || (← isRecursiveDefinition fn) then
    return some t
  let some (.defnInfo info) := env.find? fn | return some t
  let some appBody ← safeBetaFixed? (info.value.instantiateLevelParams info.levelParams us) t.getAppArgs.toList
    | return none
  unfoldFixedHelper? appBody fuel

/-- Match a Boolean condition `condProp` as `par64 (i.toUInt64 &&& j.toUInt64) = true` (or negated) and construct an equality
    proof `ite condProp dec brTrue brFalse = signedStep addFn subFn (par64 (i.toUInt64 &&& j.toUInt64)) acc elem`! -/
def matchParityStep? (elemTy commAddLaw : Name) (addFn subFn i j acc : Expr)
    (condProp decInst brTrue brFalse : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let tyExpr := mkConst elemTy
  let i64 ← mkAppM ``Nat.toUInt64 #[i]
  let j64 ← mkAppM ``Nat.toUInt64 #[j]
  let ijAnd ← mkAppM ``HAnd.hAnd #[i64, j64]
  let jiAnd ← mkAppM ``HAnd.hAnd #[j64, i64]
  let parTarget := mkApp (mkConst (Carried.here ``ButterflyLaws.par64)) ijAnd
  -- Unwrap `bExpr = Bool.true` or `bExpr = Bool.false`:
  unless condProp.consumeMData.eq?.isSome do return none
  let (bRaw, negated0) : (Expr × Bool) ← (do
    if let some (_, lhs, rhs) := condProp.consumeMData.eq? then
      if rhs.consumeMData.isConstOf ``Bool.true then return (lhs.consumeMData, false)
      if rhs.consumeMData.isConstOf ``Bool.false then return (lhs.consumeMData, true)
    return (condProp.consumeMData, false))
  -- Unwrap `!b` or `b == false` or `b == true`:
  let (bCore, modeTag) : (Expr × Nat) :=
    if !negated0 && bRaw.isAppOfArity ``Bool.not 1 then (bRaw.appArg!.consumeMData, 1)
    else if !negated0 && bRaw.isAppOfArity ``BEq.beq 4 && bRaw.getAppArgs[3]!.consumeMData.isConstOf ``Bool.false then
      (bRaw.getAppArgs[2]!.consumeMData, 2)
    else if negated0 then (bRaw, 2)
    else (bRaw, 0)
  -- Match `bCore` against `par64 arg` or `par64Bne arg` (validating fixed-cost scalar structure BEFORE `isDefEq`!):
  let arg? : Option (Expr × Bool × Bool) ← (do
    if bCore.isApp && bCore.getAppNumArgs == 1 then
      let arg := bCore.appArg!.consumeMData
      unless ← DivisorFold.onlyFixedScalarOps arg do return none
      let some bUnf ← unfoldFixedHelper? bCore | return none
      unless bUnf.isAppOfArity (Carried.here ``ButterflyLaws.par64) 1 ||
             bUnf.isAppOfArity (Carried.here ``ButterflyLaws.par64Bne) 1 ||
             (← DivisorFold.onlyFixedScalarOps bUnf) do
        return none
      let isIJ ← isDefEq arg ijAnd
      let isJI ← if isIJ then pure false else isDefEq arg jiAnd
      if isIJ || isJI then
        let p64Arg := mkApp (mkConst (Carried.here ``ButterflyLaws.par64)) arg
        if ← isDefEq bUnf p64Arg then return some (arg, isJI, false)
        let pBneArg := mkApp (mkConst (Carried.here ``ButterflyLaws.par64Bne)) arg
        if ← isDefEq bUnf pBneArg then return some (arg, isJI, true)
    return none)
  let some (andArg, commAnd, usedBne) := arg? | return none
  let rec checkParBoolExpr (bE : Expr) (fuel : Nat) : MetaM Bool := do
    let fuel + 1 := fuel | return false
    if ← DivisorFold.onlyFixedScalarOps bE then return true
    let bc := bE.consumeMData
    if bc.isAppOfArity ``Bool.not 1 then return ← checkParBoolExpr bc.appArg! fuel
    if bc.isAppOfArity ``BEq.beq 4 then
      return (← DivisorFold.onlyFixedScalarOps bc.getAppArgs[1]!) &&
             (← checkParBoolExpr bc.getAppArgs[2]! fuel) &&
             (← checkParBoolExpr bc.getAppArgs[3]! fuel)
    let some u ← unfoldFixedHelper? bc | return false
    return ← DivisorFold.onlyFixedScalarOps u
  let decOk ← (do
    if ← DivisorFold.onlyFixedScalarOps decInst then return true
    let dClean := decInst.consumeMData
    if dClean.isAppOfArity ``instDecidableEqBool 2 then
      return (← checkParBoolExpr dClean.getAppArgs[0]! 6) && (← checkParBoolExpr dClean.getAppArgs[1]! 6)
    return false)
  unless decOk do return none
  -- Determine which branch is subtract (`par = true`) and which is add (`par = false`):
  let (subBr, addBr) := if modeTag == 0 then (brTrue, brFalse) else (brFalse, brTrue)
  unless (← DivisorFold.onlyFixedScalarOps subBr) && (← DivisorFold.onlyFixedScalarOps addBr) do return none
  let some (subL, subR) := subArgs? subBr | return none
  unless subL == acc && !subR.containsFVar acc.fvarId! do return none
  let elem := subR
  let some (addL, addR) := addArgs? addBr | return none
  unless (← DivisorFold.onlyFixedScalarOps addL) && (← DivisorFold.onlyFixedScalarOps addR) do return none
  let addCommPf? : Option Expr ← (do
    if addL == acc then
      if ← isDefEq addR elem then return some (← mkEqRefl addBr)
    if addR == acc then
      if ← isDefEq addL elem then
        return some (mkApp2 (mkConst (Carried.here commAddLaw)) elem acc)
    return none)
  let some addPf := addCommPf? | return none
  -- Assemble kernel proof `ite condProp decInst brTrue brFalse = signedStep addFn subFn parTarget acc elem`:
  let lhsIte := mkAppN (.const ``ite [1]) #[tyExpr, condProp, decInst, brTrue, brFalse]
  let rhsGoal := mkAppN (.const (Carried.here ``ButterflyLaws.signedStep) [0]) #[tyExpr, addFn, subFn, parTarget, acc, elem]
  -- Step 1: normalize `addBr` to `G.add acc elem` (which is definitionally `acc + elem`):
  let normAddBr ← mkAppM ``HAdd.hAdd #[acc, elem]
  let normSubBr ← mkAppM ``HSub.hSub #[acc, elem]
  let brFixedIte :=
    if modeTag == 0 then mkAppN (.const ``ite [1]) #[tyExpr, condProp, decInst, normSubBr, normAddBr]
    else mkAppN (.const ``ite [1]) #[tyExpr, condProp, decInst, normAddBr, normSubBr]
  let pf1 ←
    if ← isDefEq lhsIte brFixedIte then mkExpectedTypeHint (← mkEqRefl lhsIte) (← mkEq lhsIte brFixedIte)
    else do
      let fam ← withLocalDeclD `ab tyExpr fun ab => do
        let t := if modeTag == 0 then mkAppN (.const ``ite [1]) #[tyExpr, condProp, decInst, normSubBr, ab]
                 else mkAppN (.const ``ite [1]) #[tyExpr, condProp, decInst, ab, normSubBr]
        mkLambdaFVars #[ab] t
      mkExpectedTypeHint (← mkCongrArg fam addPf) (← mkEq lhsIte brFixedIte)
  -- Step 2: bridge `bCore` to `par64 ijAnd`:
  let parAtArg := mkApp (mkConst (Carried.here ``ButterflyLaws.par64)) andArg
  let bCoreToParArg : Expr ←
    if usedBne then pure (mkApp (mkConst (Carried.here ``ButterflyLaws.par64Bne_eq_par64)) andArg)
    else mkExpectedTypeHint (← mkEqRefl parAtArg) (← mkEq bCore parAtArg)
  let parArgToTarget : Expr ←
    if commAnd then
      let hc := mkApp2 (mkConst (Carried.here ``ButterflyLaws.u64_and_comm)) j64 i64
      mkCongrArg (mkConst (Carried.here ``ButterflyLaws.par64)) hc
    else mkEqRefl parTarget
  let bCoreEq ← mkEqTrans bCoreToParArg parArgToTarget
  -- Step 3: construct `brFixedIte = signedStep G parTarget acc elem`:
  let mkMidIte (b : Expr) : MetaM Expr := do
    if modeTag == 1 then
      mkAppM ``ite #[← mkEq (mkApp (mkConst ``Bool.not) b) (mkConst ``Bool.true), normAddBr, normSubBr]
    else if modeTag == 2 then
      let bEqF ← mkAppM ``BEq.beq #[b, mkConst ``Bool.false]
      mkAppM ``ite #[← mkEq bEqF (mkConst ``Bool.true), normAddBr, normSubBr]
    else
      mkAppM ``ite #[← mkEq b (mkConst ``Bool.true), normSubBr, normAddBr]
  let famB ← withLocalDeclD `bv (mkConst ``Bool) fun bv => do mkLambdaFVars #[bv] (← mkMidIte bv)
  let midAtBCore ← mkMidIte bCore
  let midAtTarget ← mkMidIte parTarget
  if !(← isDefEq brFixedIte midAtBCore) then return none
  let pf2 ← mkExpectedTypeHint (← mkCongrArg famB bCoreEq) (← mkEq brFixedIte midAtTarget)
  let pf3 : Expr ←
    if modeTag == 1 then
      pure (mkAppN (.const (Carried.here ``ButterflyLaws.signedStep_not) [0]) #[tyExpr, addFn, subFn, parTarget, acc, elem])
    else if modeTag == 2 then
      pure (mkAppN (.const (Carried.here ``ButterflyLaws.signedStep_beq_false) [0]) #[tyExpr, addFn, subFn, parTarget, acc, elem])
    else
      mkExpectedTypeHint (← mkEqRefl rhsGoal) (← mkEq midAtTarget rhsGoal)
  let totalPf ← mkExpectedTypeHint (← mkEqTrans pf1 (← mkEqTrans pf2 pf3)) (← mkEq lhsIte rhsGoal)
  return some (elem, totalPf)

/-- Recognize and prove an `O(n log n)` dyadic parity butterfly transform for `e`. -/
def butterfly? (mode : TreeWalk.Mode) (rules : Rules) (log : IO.Ref Log) (e : Expr) : MetaM (Option Hit) := do
  unless e.hasFVar && !e.hasLevelParam do return none
  let some (elemTy, n, cap, outerStep3, rawStepFn, bridgePf?) ← outerArrayBuild? e | return none
  let .const tyConst _ ← whnfR elemTy | return none
  let some (tyTag, lawfulConst, commAddConst) := groupInfo? tyConst | return none
  let container := if n.isAppOfArity ``Array.size 2 then n.appArg!
    else if n.isAppOfArity ``ByteArray.size 1 then n.appArg!
    else n
  unless ← isAtom container do return none
  let arrElemTy ← mkAppM ``Array #[elemTy]
  -- Quick pre-filter: outer step must push an inner `Nat.fold` over `n`:
  let looksLikeButterfly ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    withLocalDeclD `hi (← mkAppM ``LT.lt #[i, n]) fun hi =>
    withLocalDeclD `out arrElemTy fun out => do
      let some peeled ← SegmentScan.peelFixedLets (mkAppN outerStep3 #[i, hi, out]).headBeta | return false
      let body := peeled.consumeMData
      unless body.isAppOfArity ``Array.push 3 && body.getAppArgs[1]! == out do return false
      let inner := body.getAppArgs[2]!.consumeMData
      let (``Nat.fold, #[_, bnd, _, _]) := inner.getAppFnArgs | return false
      unless ← DivisorFold.onlyFixedScalarOps bnd do return false
      isDefEq bnd n
  unless looksLikeButterfly do return none
  let refuse (why : String) : MetaM (Option Hit) := do
    log.modify fun l => { l with left := s!"parity-butterfly: {why}" :: l.left }
    return none
  unless (← getEnv).contains (Carried.here ``ButterflyLaws.fold_to_fastTransform) do Carried.add laws
  let given := #[container]
  let mut loop := e
  for a in given.reverse do loop := .lam `a (← inferType a) (← kabstract loop a) .default
  loop ← instantiateMVars loop
  let whole ← mkLambdaFVars (((← getLCtx).sortFVarsByContextOrder (collectFVars {} loop).fvarIds).map mkFVar) loop
  if let .apart f loops := mode then
    unless loops.contains whole do return none
    let new := mkAppN (← TreeWalk.alone (← TreeWalk.fresh (f ++ `_loop)) loop) given
    return some { rule := "apart", parts := [], new, proof := ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e new) }
  if let some why ← rules.still? e then return ← refuse why
  unless ← DivisorFold.onlyFixedScalarOps cap do
    return ← refuse "initial array capacity is not a fixed-cost scalar expression"
  unless ← DivisorFold.stepClosureAtomicArgs rawStepFn do
    return ← refuse "outer step closure precomputes a non-atomic argument once before the loop"
  let tyExpr := mkConst tyConst
  let (zeroExpr, addFn, subFn) ← mkGroupFns tyExpr
  let arrTyExpr ← mkAppM ``Array #[tyExpr]
  let parsed : Except String (Expr × Expr) ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    withLocalDeclD `hi (← mkAppM ``LT.lt #[i, n]) fun hi =>
    withLocalDeclD `out arrTyExpr fun out => do
      let rawOuter := (mkAppN outerStep3 #[i, hi, out]).headBeta
      unless ← DivisorFold.allLetsFixed rawOuter do
        return .error "outer step binds a non-fixed expression"
      let some peeledOuter ← SegmentScan.peelFixedLets rawOuter
        | return .error "outer step binds a non-fixed expression"
      let outerBody := peeledOuter.consumeMData
      unless outerBody.isAppOfArity ``Array.push 3 && outerBody.getAppArgs[1]! == out do
        return .error "outer step is not `out.push (...)`"
      let innerFold := outerBody.getAppArgs[2]!.consumeMData
      let (``Nat.fold, #[innerTy, innerBnd, innerStep3, innerInit]) := innerFold.getAppFnArgs
        | return .error "pushed value is not `Nat.fold`"
      unless ← DivisorFold.onlyFixedScalarOps innerBnd do
        return .error "inner fold bound does not match outer length"
      unless ← isDefEq innerTy tyExpr do
        return .error "inner fold bound does not match outer length"
      unless ← isDefEq innerBnd n do
        return .error "inner fold bound does not match outer length"
      unless ← DivisorFold.onlyFixedScalarOps innerInit do
        return .error "inner fold initial value is not `0`"
      unless ← isDefEq innerInit zeroExpr do
        return .error "inner fold initial value is not `0`"
      unless ← DivisorFold.stepClosureAtomicArgs innerStep3 do
        return .error "inner step closure precomputes a non-atomic argument once before the loop"
      let innerRes : Except String (Expr × Expr) ← withLocalDeclD `j (mkConst ``Nat) fun j => do
        withLocalDeclD `hj (← mkAppM ``LT.lt #[j, n]) fun hj =>
        withLocalDeclD `acc tyExpr fun acc => do
          let rawInner := (mkAppN innerStep3 #[j, hj, acc]).headBeta
          let some choiceRes ← opened rules (·.isAppOfArity ``ite 5) (lets := #[]) (e := rawInner) fun lets choice => do
            for l in lets do
              if let some val ← l.fvarId!.getValue? then
                unless ← DivisorFold.onlyFixedScalarOps val do return none
            unless ← DivisorFold.allLetsFixed choice do return none
            let #[_, condProp, decInst, brTrue, brFalse] := choice.getAppArgs | return none
            return some (← inlined lets condProp, ← inlined lets decInst, ← inlined lets brTrue, ← inlined lets brFalse)
            | return Except.error "inner step is not a fixed-cost conditional parity step"
          let (condInl, decInl, trueInl, falseInl) := choiceRes
          let some (elemBody, stepEq) ← matchParityStep? tyConst commAddConst addFn subFn i j acc condInl decInl trueInl falseInl
            | return .error "inner step is not `if parity (i &&& j) then acc - elem else acc + elem`"
          if elemBody.containsFVar i.fvarId! || elemBody.containsFVar hi.fvarId! ||
             elemBody.containsFVar out.fvarId! || elemBody.containsFVar acc.fvarId! then
            return .error "element projection depends on outer row index or accumulator"
          unless ← DivisorFold.onlyFixedScalarOps elemBody do
            return .error "element projection is not a fixed-cost scalar step"
          let elemFn ← mkLambdaFVars #[j, hj] elemBody
          let i64 ← mkAppM ``Nat.toUInt64 #[i]
          let j64 ← mkAppM ``Nat.toUInt64 #[j]
          let ijAnd ← mkAppM ``HAnd.hAnd #[i64, j64]
          let parTarget := mkApp (mkConst (Carried.here ``ButterflyLaws.par64)) ijAnd
          let canonInnerStepBody :=
            mkAppN (.const (Carried.here ``ButterflyLaws.signedStep) [0]) #[tyExpr, addFn, subFn, parTarget, acc, (mkApp2 elemFn j hj).headBeta]
          let stepEqChecked ← mkExpectedTypeHint stepEq (← mkEq rawInner canonInnerStepBody)
          let pAcc ← mkAppM ``funext #[← mkLambdaFVars #[acc] stepEqChecked]
          let pHj ← mkAppM ``funext #[← mkLambdaFVars #[hj] pAcc]
          let pJ ← mkAppM ``funext #[← mkLambdaFVars #[j] pHj]
          return .ok (elemFn, pJ)
      match innerRes with
      | .error why => return .error why
      | .ok (elemFn, innerFunEq) =>
        let famPush ← withLocalDeclD `st (← inferType innerStep3) fun st => do
          let fld := mkAppN (.const ``Nat.fold [0]) #[tyExpr, n, st, zeroExpr]
          mkLambdaFVars #[st] (← mkAppM ``Array.push #[out, fld])
        let outerEq ← mkCongrArg famPush innerFunEq
        return .ok (elemFn, ← mkLambdaFVars #[i, hi, out] outerEq)
  match parsed with
  | .error why => return ← refuse why
  | .ok (elemFn, houter) =>
    Carried.compileInline ``ButterflyLaws.fastTransform
    let lawfulExpr := mkConst (Carried.here lawfulConst)
    let new := mkAppN (.const (Carried.here ``ButterflyLaws.fastTransform) [0]) #[tyExpr, zeroExpr, addFn, subFn, n, elemFn]
    let mainPf := mkAppN (.const (Carried.here ``ButterflyLaws.fold_to_fastTransform) [0])
      #[tyExpr, zeroExpr, addFn, subFn, lawfulExpr, n, cap, elemFn, outerStep3, houter]
    let fullPf ← match bridgePf? with
      | none => pure mainPf
      | some bpf => mkEqTrans bpf mainPf
    if let .walk loops := mode then loops.modify (·.push whole)
    return some {
      rule := "parity-butterfly"
      parts := [tyTag]
      new
      proof := ← mkExpectedTypeHint fullPf (← mkEq e new)
    }

def rewrite (mode : TreeWalk.Mode) (rules : Rules) (body : Expr) : MetaM Result := do
  let r ← everywhere (butterfly? mode rules) (← IO.mkRef 0) body body
  if r.found.isEmpty then return { r with new := body, proof := ← mkEqRefl body } else return r

end LeanNative.Driver.ParityButterfly
