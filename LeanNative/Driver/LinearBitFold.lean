import LeanNative.Driver.FoldFusion
import LeanNative.Driver.DivisorFold
import LeanNative.Driver.SegmentScan
import LeanNative.Driver.DivisorLaws
import LeanNative.Driver.Gf2FoldLaws
import LeanNative.Driver.TreeWalk
import LeanNative.Driver.Carried
import LeanNative.Driver.Silent

/-! # Slicing-by-8 `O(n / 8)` GF(2) polynomial byte folds in place of `8n`-step bit-by-bit loops

Recognizes bytewise reflected GF(2) linear shift-register folds (such as CRC-32C `0x82f63b78`, IEEE CRC-32 `0xedb88320`,
or caller-supplied polynomial parameters `P : UInt32`) over `ByteArray`, `Array UInt8`, `List UInt8`, and `Nat.fold`:

`n.fold (fun i hi c => Nat.fold 8 (fun _ _ x => if x &&& 1 == 1 then (x >>> 1) ^^^ P else x >>> 1) (c ^^^ b_i)) c0`

including non-recursive byte-step helpers (`crcByte c a[i]`), commuted XOR operands (`b_i ^^^ c`, `P ^^^ (x >>> 1)`),
and `(x &&& 1) != 0` / `(x &&& 1) == 0` / `1 == (x &&& 1)` bit tests.
For `n < 4096`, `Gf2FoldLaws.fastFold32` runs the bytewise loop with zero table setup; for `n ≥ 4096`, it builds the
`8 × 256` (`2048`-entry, 8 KiB L1-resident) slicing table once and processes 8 bytes per iteration in parallel.
Nothing here is trusted: Lean's kernel checks every generated `@f = @f._fused` theorem in the program's environment. -/

namespace LeanNative.Driver.LinearBitFold
open Lean Meta FoldFusion

def laws : String := carried% [
  Gf2FoldLaws.bitStep32_bne0, Gf2FoldLaws.bitStep32_eq_zero, Gf2FoldLaws.bitStep32_one_eq,
  Gf2FoldLaws.byteArray_foldl_eq_fold, Gf2FoldLaws.array_foldl_eq_fold, Gf2FoldLaws.list_toArray_foldl_eq_fold,
  Gf2FoldLaws.fold_to_fastFold32,
  DivisorLaws.comm_u32_xor]

def xorArgs? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  let t := e.consumeMData
  if t.isAppOfArity ``HXor.hXor 6 then
    let inst := t.getAppArgs[3]!
    if !inst.hasFVar && inst.getUsedConstants.all (Silent.toolchain env ·) then
      return some (t.getAppArgs[4]!, t.getAppArgs[5]!)
  else if t.isAppOfArity ``XorOp.xor 4 then
    let inst := t.getAppArgs[1]!
    if !inst.hasFVar && inst.getUsedConstants.all (Silent.toolchain env ·) then
      return some (t.getAppArgs[2]!, t.getAppArgs[3]!)
  return none

def andArgs? (e : Expr) : Option (Expr × Expr) :=
  let t := e.consumeMData
  if t.isAppOfArity ``HAnd.hAnd 6 then some (t.getAppArgs[4]!, t.getAppArgs[5]!)
  else if t.isAppOfArity ``AndOp.and 4 then some (t.getAppArgs[2]!, t.getAppArgs[3]!)
  else none

def shrArgs? (e : Expr) : Option (Expr × Expr) :=
  let t := e.consumeMData
  if t.isAppOfArity ``HShiftRight.hShiftRight 6 then some (t.getAppArgs[4]!, t.getAppArgs[5]!)
  else if t.isAppOfArity ``ShiftRight.shiftRight 4 then some (t.getAppArgs[2]!, t.getAppArgs[3]!)
  else none

/-- Beta-apply `fnBody` to `args`, rejecting unused lambda parameters that receive non-scalar work when `checkLets = true`. -/
def safeBetaByte? (fnBody : Expr) (args : List Expr) (checkLets : Bool) : MetaM (Option Expr) := do
  match args with
  | [] => return some fnBody
  | a :: rest =>
    match fnBody.consumeMData with
    | .lam _ _ b _ =>
      if checkLets && !b.hasLooseBVar 0 then
        unless (← DivisorFold.isErased a) || (← DivisorFold.onlyFixedScalarOps a) do
          return none
      safeBetaByte? (b.instantiate1 a) rest checkLets
    | other => return some (mkAppN other (a :: rest).toArray)

/-- Bounded structural unfolding of non-recursive user byte-step helpers (such as `crcByte c b`);
    when `checkLets = true`, validates every intermediate `let` binding and unused parameter via `onlyFixedScalarOps`! -/
def unfoldByteHelper? (e : Expr) (fuel : Nat := 8) (checkLets : Bool := true) : MetaM (Option Expr) := do
  let fuel + 1 := fuel | return some e
  let t := e.consumeMData
  if let .letE _ _ val body _ := t then
    if checkLets then
      unless ← DivisorFold.onlyFixedScalarOps val do return none
    return ← unfoldByteHelper? (body.instantiate1 val) fuel checkLets
  let .const fn us := t.getAppFn | return some t
  let env ← getEnv
  if Silent.toolchain env fn || (← isRecursiveDefinition fn) then return some t
  let some (.defnInfo info) := env.find? fn | return some t
  let some appBody ← safeBetaByte? (info.value.instantiateLevelParams info.levelParams us) t.getAppArgs.toList checkLets
    | return none
  unfoldByteHelper? appBody fuel checkLets

/-- Build `@GetElem.getElem collTy Nat elemTy validFn inst coll i hi` via explicit `synthInstance`
    so outParam `?valid` never remains unassigned during kernel lambda construction. -/
def mkGetElemNatLt (collTy elemTy sizeFnName : Name) (collTyExpr elemTyExpr coll i hi : Expr) : MetaM Expr := do
  let uColl ← getDecLevel collTyExpr
  let uElem ← getDecLevel elemTyExpr
  let validFn ← withLocalDeclD `xs collTyExpr fun xs =>
    withLocalDeclD `idx (mkConst ``Nat) fun idx => do
      let sz ← mkAppM sizeFnName #[xs]
      mkLambdaFVars #[xs, idx] (← mkAppM ``LT.lt #[idx, sz])
  let _ := (collTy, elemTy)
  let cls := mkAppN (.const ``GetElem [uColl, 0, uElem]) #[collTyExpr, mkConst ``Nat, elemTyExpr, validFn]
  let inst ← synthInstance cls
  return mkAppN (.const ``GetElem.getElem [uColl, 0, uElem]) #[collTyExpr, mkConst ``Nat, elemTyExpr, validFn, inst, coll, i, hi]

/-- Extract `(n, step3, rawStepFn, c0, bridgePf?)` where `e : UInt32` equals `n.fold step3 c0`. -/
def outerByteFold32? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr × Option Expr)) := do
  let e := e.consumeMData
  let u32 := mkConst ``UInt32
  let u8 := mkConst ``UInt8
  match e.getAppFnArgs with
  | (``Nat.fold, #[accTy, n, step, c0]) =>
    unless ← isDefEq accTy u32 do return none
    -- Skip small constant folds (`Nat.fold 8`): only rewrite dynamic or `>= 4096` outer byte folds!
    if let some litN := n.nat? then
      if litN < 4096 then return none
    return some (n, step, step, c0, none)
  | (``ByteArray.foldl, #[accTy, f, c0, ba, start, stop]) =>
    unless ← isDefEq accTy u32 do return none
    let baSz ← mkAppM ``ByteArray.size #[ba]
    unless (← DivisorFold.onlyFixedScalarOps start) && (← DivisorFold.onlyFixedScalarOps stop) do return none
    unless (← isDefEq start (mkNatLit 0)) && (← isDefEq stop baSz) do return none
    let pf := mkAppN (.const (Carried.here ``Gf2FoldLaws.byteArray_foldl_eq_fold) []) #[u32, f, c0, ba]
    let step ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      withLocalDeclD `hi (← mkAppM ``LT.lt #[i, baSz]) fun hi =>
      withLocalDeclD `c u32 fun c => do
        let bi ← mkGetElemNatLt ``ByteArray ``UInt8 ``ByteArray.size (mkConst ``ByteArray) u8 ba i hi
        mkLambdaFVars #[i, hi, c] (mkApp2 f c bi).headBeta
    return some (baSz, step, f, c0, some pf)
  | (``Array.foldl, #[elemTy, accTy, f, c0, a, start, stop]) =>
    unless (← isDefEq elemTy u8) && (← isDefEq accTy u32) do return none
    let aSz ← mkAppM ``Array.size #[a]
    unless (← DivisorFold.onlyFixedScalarOps start) && (← DivisorFold.onlyFixedScalarOps stop) do return none
    unless (← isDefEq start (mkNatLit 0)) && (← isDefEq stop aSz) do return none
    let pf := mkAppN (.const (Carried.here ``Gf2FoldLaws.array_foldl_eq_fold) []) #[u8, u32, f, c0, a]
    let arrTy ← mkAppM ``Array #[u8]
    let step ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      withLocalDeclD `hi (← mkAppM ``LT.lt #[i, aSz]) fun hi =>
      withLocalDeclD `c u32 fun c => do
        let bi ← mkGetElemNatLt ``Array ``UInt8 ``Array.size arrTy u8 a i hi
        mkLambdaFVars #[i, hi, c] (mkApp2 f c bi).headBeta
    return some (aSz, step, f, c0, some pf)
  | (``List.foldl, #[accTy, elemTy, f, c0, l]) =>
    unless (← isDefEq elemTy u8) && (← isDefEq accTy u32) do return none
    let pf := mkAppN (.const (Carried.here ``Gf2FoldLaws.list_toArray_foldl_eq_fold) []) #[u32, f, c0, l]
    let baTy := mkConst ``ByteArray
    let ba := mkAppN (.const ``List.foldl [0, 0]) #[baTy, u8, mkConst ``ByteArray.push, mkConst ``ByteArray.empty, l]
    let baSz ← mkAppM ``ByteArray.size #[ba]
    let step ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      withLocalDeclD `hi (← mkAppM ``LT.lt #[i, baSz]) fun hi =>
      withLocalDeclD `c u32 fun c => do
        let bi ← mkGetElemNatLt ``ByteArray ``UInt8 ``ByteArray.size baTy u8 ba i hi
        mkLambdaFVars #[i, hi, c] (mkApp2 f c bi).headBeta
    return some (baSz, step, f, c0, some pf)
  | _ => return none

/-- Match one inner bit step `bitBody` against `Gf2FoldLaws.bitStep32 P x` and return `(P, proof : bitBody = bitStep32 P x)`. -/
def matchBitStep32? (x : Expr) (condProp decInst brTrue brFalse : Expr) : MetaM (Option (Expr × Expr)) := do
  let u32 := mkConst ``UInt32
  let one32 ← mkNumeral u32 1
  let zero32 ← mkNumeral u32 0
  let xAnd1 ← mkAppM ``HAnd.hAnd #[x, one32]
  let xShr1 ← mkAppM ``HShiftRight.hShiftRight #[x, one32]
  -- Classify condition mode:
  -- 0: `(x &&& 1) == 1`
  -- 1: `(x &&& 1) != 0`
  -- 2: `(x &&& 1) == 0` (branches swapped!)
  -- 3: `1 == (x &&& 1)`
  let bRaw : Expr := match condProp.consumeMData.eq? with
    | some (_, l, r) => if r.consumeMData.isConstOf ``Bool.true then l.consumeMData else condProp.consumeMData
    | none => condProp.consumeMData
  unless (← DivisorFold.onlyFixedScalarOps condProp) && (← DivisorFold.onlyFixedScalarOps decInst) do return none
  let mode? : Option Nat ← (do
    if bRaw.isAppOfArity ``BEq.beq 4 then
      let l := bRaw.getAppArgs[2]!.consumeMData
      let r := bRaw.getAppArgs[3]!.consumeMData
      if (← isDefEq l xAnd1) && (← isDefEq r one32) then return some 0
      if (← isDefEq l xAnd1) && (← isDefEq r zero32) then return some 2
      if (← isDefEq l one32) && (← isDefEq r xAnd1) then return some 3
    if bRaw.isAppOfArity ``bne 4 then
      let l := bRaw.getAppArgs[2]!.consumeMData
      let r := bRaw.getAppArgs[3]!.consumeMData
      if (← isDefEq l xAnd1) && (← isDefEq r zero32) then return some 1
    return none)
  let some mode := mode? | return none
  let (xorBr, plainBr) := if mode == 2 then (brFalse, brTrue) else (brTrue, brFalse)
  unless ← DivisorFold.onlyFixedScalarOps plainBr do return none
  unless ← isDefEq plainBr xShr1 do return none
  unless ← DivisorFold.onlyFixedScalarOps xorBr do return none
  let some (xl, xr) ← xorArgs? xorBr | return none
  let polyAndComm? : Option (Expr × Option Expr) ← (do
    if !xr.containsFVar x.fvarId! then
      if ← DivisorFold.onlyFixedScalarOps xl then
        if ← isDefEq xl xShr1 then
          return some (xr, none)
    if !xl.containsFVar x.fvarId! then
      if ← DivisorFold.onlyFixedScalarOps xr then
        if ← isDefEq xr xShr1 then
          return some (xl, some (mkApp2 (mkConst (Carried.here ``DivisorLaws.comm_u32_xor)) xl xShr1))
    return none)
  let some (poly, commPf?) := polyAndComm? | return none
  unless ← isAtom poly do return none
  if let .const pFn _ := poly.consumeMData then
    if let some (.defnInfo pInfo) := (← getEnv).find? pFn then
      unless ← DivisorFold.onlyFixedScalarOps pInfo.value do return none
  let lhsIte := mkAppN (.const ``ite [1]) #[u32, condProp, decInst, brTrue, brFalse]
  let rhsGoal := mkApp2 (mkConst (Carried.here ``Gf2FoldLaws.bitStep32)) poly x
  let canonXor ← mkAppM ``HXor.hXor #[xShr1, poly]
  let normIte :=
    if mode == 2 then mkAppN (.const ``ite [1]) #[u32, condProp, decInst, xShr1, canonXor]
    else mkAppN (.const ``ite [1]) #[u32, condProp, decInst, canonXor, xShr1]
  let pf1 ← match commPf? with
    | none => mkExpectedTypeHint (← mkEqRefl lhsIte) (← mkEq lhsIte normIte)
    | some cpf => do
      let fam ← withLocalDeclD `xb u32 fun xb => do
        let t := if mode == 2 then mkAppN (.const ``ite [1]) #[u32, condProp, decInst, xShr1, xb]
                 else mkAppN (.const ``ite [1]) #[u32, condProp, decInst, xb, xShr1]
        mkLambdaFVars #[xb] t
      mkExpectedTypeHint (← mkCongrArg fam cpf) (← mkEq lhsIte normIte)
  let pf2 : Expr ← match mode with
    | 1 => pure (mkApp2 (mkConst (Carried.here ``Gf2FoldLaws.bitStep32_bne0)) poly x)
    | 2 => pure (mkApp2 (mkConst (Carried.here ``Gf2FoldLaws.bitStep32_eq_zero)) poly x)
    | 3 => pure (mkApp2 (mkConst (Carried.here ``Gf2FoldLaws.bitStep32_one_eq)) poly x)
    | _ => mkExpectedTypeHint (← mkEqRefl rhsGoal) (← mkEq normIte rhsGoal)
  let full ← mkExpectedTypeHint (← mkEqTrans pf1 pf2) (← mkEq lhsIte rhsGoal)
  return some (poly, full)

/-- Recognize and prove a Slicing-by-8 `O(n / 8)` GF(2) byte fold for `e`. -/
def linearBitFold? (mode : TreeWalk.Mode) (rules : Rules) (log : IO.Ref Log) (e : Expr) : MetaM (Option Hit) := do
  unless e.hasFVar && !e.hasLevelParam do return none
  let some (n, step3, rawStepFn, c0, bridgePf?) ← outerByteFold32? e | return none
  let listToBa? : Option Expr :=
    if e.consumeMData.isAppOfArity ``List.foldl 5 && n.isAppOfArity ``ByteArray.size 1 then some n.appArg!
    else none
  let container := if n.isAppOfArity ``ByteArray.size 1 then
      let ba := n.appArg!
      if ba.isAppOfArity ``List.foldl 5 then ba.getAppArgs[4]! else ba
    else if n.isAppOfArity ``Array.size 2 then n.appArg!
    else n
  unless ← isAtom container do return none
  let u32 := mkConst ``UInt32
  -- Quick pre-filter: unfolding one non-recursive byte helper in `step3` must reveal `Nat.fold 8`:
  let looksLikeBitFold ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    withLocalDeclD `hi (← mkAppM ``LT.lt #[i, n]) fun hi =>
    withLocalDeclD `c u32 fun c => do
      let some body ← unfoldByteHelper? (mkAppN step3 #[i, hi, c]).headBeta (checkLets := false) | return false
      let (``Nat.fold, #[innerTy, bnd, _, _]) := body.consumeMData.getAppFnArgs | return false
      return (← isDefEq innerTy u32) && bnd.nat? == some 8
  unless looksLikeBitFold do return none
  let refuse (why : String) : MetaM (Option Hit) := do
    log.modify fun l => { l with left := s!"linear-bit-fold: {why}" :: l.left }
    return none
  unless (← getEnv).contains (Carried.here ``Gf2FoldLaws.fold_to_fastFold32) do Carried.add laws
  let given := if TreeWalk.isKnown (← getEnv) c0 then #[container] else #[container, c0]
  let mut loop := e
  for a in given.reverse do loop := .lam `a (← inferType a) (← kabstract loop a) .default
  loop ← instantiateMVars loop
  let whole ← mkLambdaFVars (((← getLCtx).sortFVarsByContextOrder (collectFVars {} loop).fvarIds).map mkFVar) loop
  if let .apart f loops := mode then
    unless loops.contains whole do return none
    let new := mkAppN (← TreeWalk.alone (← TreeWalk.fresh (f ++ `_loop)) loop) given
    return some { rule := "apart", parts := [], new, proof := ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e new) }
  if let some why ← rules.still? e then return ← refuse why
  unless (← isAtom c0) || (← DivisorFold.onlyFixedScalarOps c0) do
    return ← refuse "initial accumulator is not an atomic or fixed-cost scalar value"
  unless ← DivisorFold.stepClosureAtomicArgs rawStepFn do
    return ← refuse "outer step closure precomputes a non-atomic argument once before the loop"
  let parsed : Except String (Expr × Expr × Expr) ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    withLocalDeclD `hi (← mkAppM ``LT.lt #[i, n]) fun hi =>
    withLocalDeclD `c u32 fun c => do
      let rawOuter := (mkAppN step3 #[i, hi, c]).headBeta
      unless ← DivisorFold.allLetsFixed rawOuter do
        return .error "byte projection is not a fixed-cost scalar step"
      let some unf ← unfoldByteHelper? rawOuter
        | return .error "byte projection is not a fixed-cost scalar step"
      unless ← DivisorFold.allLetsFixed unf do
        return .error "byte projection is not a fixed-cost scalar step"
      let (``Nat.fold, #[innerTy, bnd, bitStep3, bitInit]) := unf.consumeMData.getAppFnArgs
        | return .error "byte step is not `Nat.fold 8`"
      unless (← isDefEq innerTy u32) && bnd.nat? == some 8 do
        return .error "inner fold is not 8 rounds over `UInt32`"
      unless ← DivisorFold.stepClosureAtomicArgs bitStep3 do
        return .error "inner bit step closure precomputes a non-atomic argument"
      -- Match `bitInit` as `c ^^^ bExpr.toUInt32` (or `bExpr.toUInt32 ^^^ c`):
      let some (initL, initR) ← xorArgs? bitInit
        | return .error "initial state of 8-bit fold is not `c ^^^ byte.toUInt32`"
      let extractByte? (e : Expr) : MetaM (Option Expr) := do
        let t := e.consumeMData
        if t.isAppOfArity ``UInt8.toUInt32 1 then return some t.appArg!
        return none
      let byteAndInitPf? : Option (Expr × Expr) ← (do
        if initL == c && !initR.containsFVar c.fvarId! then
          if let some bE ← extractByte? initR then
            return some (bE, ← mkEqRefl bitInit)
        if initR == c && !initL.containsFVar c.fvarId! then
          if let some bE ← extractByte? initL then
            let b32 ← mkAppM ``UInt8.toUInt32 #[bE]
            return some (bE, mkApp2 (mkConst (Carried.here ``DivisorLaws.comm_u32_xor)) b32 c)
        return none)
      let some (byteBody, initXorPf) := byteAndInitPf?
        | return .error "initial XOR does not combine accumulator with `UInt8.toUInt32`"
      let fixedByteOk ← match listToBa? with
        | none => DivisorFold.onlyFixedScalarOps byteBody
        | some baExpr =>
          withLocalDeclD `ba (← inferType baExpr) fun bfv => do
            let bodyAbst := SegmentScan.replaceExact byteBody baExpr bfv
            DivisorFold.onlyFixedScalarOps bodyAbst
      unless fixedByteOk do
        return .error "byte projection is not a fixed-cost scalar step"
      if byteBody.containsFVar c.fvarId! then
        return .error "byte projection depends on accumulator"
      let elemFn ← mkLambdaFVars #[i, hi] byteBody
      -- Match 1-bit step `bitStep3`:
      let bitMatched : Except String (Expr × Expr) ← withLocalDeclD `r (mkConst ``Nat) fun r => do
        withLocalDeclD `hr (← mkAppM ``LT.lt #[r, mkNatLit 8]) fun hr =>
        withLocalDeclD `x u32 fun x => do
          let rawBit := (mkAppN bitStep3 #[r, hr, x]).headBeta
          let some choiceRes ← opened rules (·.isAppOfArity ``ite 5) (lets := #[]) (e := rawBit) fun lets choice => do
            for l in lets do
              if let some val ← l.fvarId!.getValue? then
                unless ← DivisorFold.onlyFixedScalarOps val do return none
            unless ← DivisorFold.allLetsFixed choice do return none
            let #[_, condProp, decInst, brTrue, brFalse] := choice.getAppArgs | return none
            return some (← inlined lets condProp, ← inlined lets decInst, ← inlined lets brTrue, ← inlined lets brFalse)
            | return Except.error "bit step is not a fixed-cost conditional shift-XOR"
          let (condInl, decInl, trueInl, falseInl) := choiceRes
          if condInl.containsFVar r.fvarId! || trueInl.containsFVar r.fvarId! || falseInl.containsFVar r.fvarId! ||
             condInl.containsFVar i.fvarId! || trueInl.containsFVar i.fvarId! || falseInl.containsFVar i.fvarId! ||
             condInl.containsFVar c.fvarId! || trueInl.containsFVar c.fvarId! || falseInl.containsFVar c.fvarId! then
            return .error "bit step depends on round or outer loop variables"
          let some (poly, bitPf) ← matchBitStep32? x condInl decInl trueInl falseInl
            | return .error "bit step is not `if x &&& 1 == 1 then (x >>> 1) ^^^ P else x >>> 1`"
          let canonBit := mkApp2 (mkConst (Carried.here ``Gf2FoldLaws.bitStep32)) poly x
          let bitPfChecked ← mkExpectedTypeHint bitPf (← mkEq rawBit canonBit)
          let pX ← mkAppM ``funext #[← mkLambdaFVars #[x] bitPfChecked]
          let pHr ← mkAppM ``funext #[← mkLambdaFVars #[hr] pX]
          let pR ← mkAppM ``funext #[← mkLambdaFVars #[r] pHr]
          return .ok (poly, pR)
      match bitMatched with
      | .error why => return .error why
      | .ok (poly, bitStepFunEq) =>
        let famFold ← withLocalDeclD `st (← inferType bitStep3) fun st =>
          withLocalDeclD `ini u32 fun ini =>
            mkLambdaFVars #[st, ini] (mkAppN (.const ``Nat.fold [0]) #[u32, mkNatLit 8, st, ini])
        let p1 ← mkCongrArg famFold bitStepFunEq
        let p2 ← mkCongr p1 initXorPf
        let targetByteStep := mkApp3 (mkConst (Carried.here ``Gf2FoldLaws.byteStep32)) poly c (mkApp2 elemFn i hi).headBeta
        let stepEqChecked ← mkExpectedTypeHint p2 (← mkEq rawOuter targetByteStep)
        return .ok (poly, elemFn, ← mkLambdaFVars #[i, hi, c] stepEqChecked)
  match parsed with
  | .error why => return ← refuse why
  | .ok (poly, elemFn, hstep) =>
    Carried.compileInline ``Gf2FoldLaws.fastFold32
    let new ← match listToBa? with
      | none => pure (mkAppN (.const (Carried.here ``Gf2FoldLaws.fastFold32) []) #[poly, n, elemFn, c0])
      | some baExpr =>
        let baTy ← inferType baExpr
        withLocalDeclD `ba baTy fun bfv => do
          let baSz ← mkAppM ``ByteArray.size #[bfv]
          let elemForBa := (← kabstract elemFn baExpr).instantiate1 bfv
          let call := mkAppN (.const (Carried.here ``Gf2FoldLaws.fastFold32) []) #[poly, baSz, elemForBa, c0]
          return .letE `ba baTy baExpr (call.abstract #[bfv]) false
    let mainPf := mkAppN (.const (Carried.here ``Gf2FoldLaws.fold_to_fastFold32) [])
      #[poly, n, elemFn, c0, step3, hstep]
    let fullPf ← match bridgePf? with
      | none => pure mainPf
      | some bpf => mkEqTrans bpf mainPf
    if let .walk loops := mode then loops.modify (·.push whole)
    return some {
      rule := "linear-bit-fold"
      parts := ["UInt32-slice8"]
      new
      proof := ← mkExpectedTypeHint fullPf (← mkEq e new)
    }

def rewrite (mode : TreeWalk.Mode) (rules : Rules) (body : Expr) : MetaM Result := do
  let r ← everywhere (linearBitFold? mode rules) (← IO.mkRef 0) body body
  if r.found.isEmpty then return { r with new := body, proof := ← mkEqRefl body } else return r

end LeanNative.Driver.LinearBitFold
