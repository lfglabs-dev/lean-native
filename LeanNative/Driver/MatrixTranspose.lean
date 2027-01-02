import LeanNative.Driver.FoldFusion
import LeanNative.Driver.DivisorFold
import LeanNative.Driver.SegmentScan
import LeanNative.Driver.DivisorLaws
import LeanNative.Driver.MatrixTransposeLaws
import LeanNative.Driver.TreeWalk
import LeanNative.Driver.Carried
import LeanNative.Driver.Silent

/-! # Unit-stride transposed `O(M · N · K)` inner-product / matrix multiplication with bounds-check elimination

Recognizes general 3-level row-major matrix multiplication (`M × K` by `K × N`, including square `N × N`) over
`UInt32`, `UInt64`, `Int32`, `Int64`, `Nat`, and `Int`:

`M.fold (fun i _ out => N.fold (fun j _ out => out.push (K.fold (fun k _ acc => acc + A[i * K + k]! * B[k * N + j]!) 0)) out) (Array.emptyWithCapacity cap)`

When `4 ≤ M ∧ 4 ≤ K ∧ 4 ≤ N ∧ M * K ≤ A.size ∧ K * N ≤ B.size` (checked once in `O(1)` before the loop),
`MatrixTransposeLaws.fastInBoundsMatMul` transposes `B` once in `O(N · K)` into a unit-stride buffer `BT[j * K + k]`
and executes the `O(M · N · K)` inner dot products with sequential `+1`-stride in-bounds loads (zero `!` bounds checks,
zero inner-loop `k * N` multiplications, and zero unamortized transpose work when `M < 4`, `K < 4`, or `N < 4`). Because additions and multiplications preserve exact evaluation order, the rewrite
is sound even for IEEE-754 `Float` and `Float32`. Nothing here is trusted: Lean's kernel checks every generated
`@f = @f._fused` theorem in the program's environment. -/

namespace LeanNative.Driver.MatrixTranspose
open Lean Meta FoldFusion

def laws : String := carried% [
  MatrixTransposeLaws.guarded_fold_to_fastInBoundsMatMul,
  DivisorLaws.comm_u32_add, DivisorLaws.comm_u64_add,
  DivisorLaws.comm_i32_add, DivisorLaws.comm_i64_add,
  DivisorLaws.comm_nat_add, DivisorLaws.comm_int_add,
  DivisorLaws.comm_u32_mul, DivisorLaws.comm_u64_mul,
  MatrixTransposeLaws.comm_i32_mul, MatrixTransposeLaws.comm_i64_mul,
  DivisorLaws.comm_nat_mul, DivisorLaws.comm_int_mul]

/-- Supported `Silent`-clean element types `(tag, commAdd?, commMul?)`. -/
def elemInfo? (tyConst : Name) : Option (String × Option Name × Option Name) :=
  if tyConst == ``UInt32 then some ("UInt32", some ``DivisorLaws.comm_u32_add, some ``DivisorLaws.comm_u32_mul)
  else if tyConst == ``UInt64 then some ("UInt64", some ``DivisorLaws.comm_u64_add, some ``DivisorLaws.comm_u64_mul)
  else if tyConst == ``Int32 then some ("Int32", some ``DivisorLaws.comm_i32_add, some ``MatrixTransposeLaws.comm_i32_mul)
  else if tyConst == ``Int64 then some ("Int64", some ``DivisorLaws.comm_i64_add, some ``MatrixTransposeLaws.comm_i64_mul)
  else if tyConst == ``Nat then some ("Nat", some ``DivisorLaws.comm_nat_add, some ``DivisorLaws.comm_nat_mul)
  else if tyConst == ``Int then some ("Int", some ``DivisorLaws.comm_int_add, some ``DivisorLaws.comm_int_mul)
  else none

/-- Synthesize the global default toolchain instance for `cls` in an empty local context (ignoring all local `letI`/`haveI` bindings)
    and verify that `inst` is alpha-identical (`Expr.eqv`, zero `isDefEq` reduction) to that canonical `Init`/`Std` instance! -/
def isCanonicalToolchainInst (cls inst : Expr) : MetaM Bool := do
  let instClean := inst.consumeMData
  if instClean.hasFVar || instClean.hasLooseBVars then return false
  let .const hd _ := instClean.getAppFn | return false
  let env ← getEnv
  unless Silent.toolchain env hd && hd != ``Inhabited.mk && hd != ``GetElem?.mk &&
         hd != ``HAdd.mk && hd != ``Add.mk && hd != ``HMul.mk && hd != ``Mul.mk do
    return false
  let canon? ← withLCtx {} #[] do
    try some <$> synthInstance cls catch _ => pure none
  let some canon := canon? | return false
  unless Expr.eqv instClean canon.consumeMData do return false
  return (← Silent.still? [] instClean).isNone

/-- True when `inst` is alpha-identical (`Expr.eqv`) to the pure global `Inhabited elemTy` instance in an empty local context. -/
def isCanonicalInhabited (elemTy inst : Expr) : MetaM Bool := do
  let .const tyC _ ← whnfR elemTy | return false
  if (elemInfo? tyC).isNone then return false
  let cls ← mkAppM ``Inhabited #[mkConst tyC]
  isCanonicalToolchainInst cls inst

/-- True when `(elemTy, validFn, getInst, inhInst)` in `GetElem?.getElem! arrTy Nat elemTy validFn getInst inhInst coll idx`
    are syntactically `@Array.instGetElem?NatLtSize elemTy` and the canonical global `Inhabited elemTy` instance
    (never `GetElem?.mk`, `Inhabited.mk`, `letI`, or `@panic`). -/
def isCanonicalArrayGetElemBang (elemTy validFn getInst inhInst : Expr) : MetaM Bool := do
  let .const tyC _ ← whnfR elemTy | return false
  if (elemInfo? tyC).isNone then return false
  unless ← isCanonicalInhabited (mkConst tyC) inhInst do return false
  unless getInst.consumeMData == mkApp (.const ``Array.instGetElem?NatLtSize [0]) (mkConst tyC) do return false
  let arrTy ← mkAppM ``Array #[mkConst tyC]
  let wantValid ← withLocalDeclD `xs arrTy fun xs =>
    withLocalDeclD `i (mkConst ``Nat) fun i => do
      let sz ← mkAppM ``Array.size #[xs]
      mkLambdaFVars #[xs, i] (← mkAppM ``LT.lt #[i, sz])
  return Expr.eqv validFn.consumeMData wantValid.consumeMData

def addArgs? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let t := e.consumeMData
  if t.isAppOfArity ``HAdd.hAdd 6 then
    let args := t.getAppArgs
    let cls ← mkAppM ``HAdd #[args[0]!, args[1]!, args[2]!]
    if (← isCanonicalToolchainInst cls args[3]!) && (← DivisorFold.onlyFixedScalarOps args[3]!) then
      return some (args[4]!, args[5]!)
  else if t.isAppOfArity ``Add.add 4 then
    let args := t.getAppArgs
    let cls ← mkAppM ``Add #[args[0]!]
    if (← isCanonicalToolchainInst cls args[1]!) && (← DivisorFold.onlyFixedScalarOps args[1]!) then
      return some (args[2]!, args[3]!)
  return none

def mulArgs? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let t := e.consumeMData
  if t.isAppOfArity ``HMul.hMul 6 then
    let args := t.getAppArgs
    let cls ← mkAppM ``HMul #[args[0]!, args[1]!, args[2]!]
    if (← isCanonicalToolchainInst cls args[3]!) && (← DivisorFold.onlyFixedScalarOps args[3]!) then
      return some (args[4]!, args[5]!)
  else if t.isAppOfArity ``Mul.mul 4 then
    let args := t.getAppArgs
    let cls ← mkAppM ``Mul #[args[0]!]
    if (← isCanonicalToolchainInst cls args[1]!) && (← DivisorFold.onlyFixedScalarOps args[1]!) then
      return some (args[2]!, args[3]!)
  return none

/-- Match `a[idx]!` (`GetElem?.getElem!`) on an `Array elemTy` with exact canonical global toolchain instances and return `(arr, idx)`. -/
def getBangArrayArgs? (elemTy : Expr) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let t := e.consumeMData
  if t.isAppOfArity ``GetElem?.getElem! 8 then
    let args := t.getAppArgs
    let arrTy ← mkAppM ``Array #[elemTy]
    if ← isCanonicalArrayGetElemBang elemTy args[3]! args[4]! args[5]! then
      if (← isDefEq args[0]! arrTy) && (← isDefEq args[1]! (mkConst ``Nat)) && (← isDefEq args[2]! elemTy) then
        return some (args[6]!, args[7]!)
  if t.isAppOfArity ``Array.get!Internal 4 then
    let args := t.getAppArgs
    if ← isCanonicalInhabited elemTy args[1]! then
      if ← isDefEq args[0]! elemTy then
        return some (args[2]!, args[3]!)
  return none

/-- Match `idx` against `row * stride + col` (or `col + row * stride`), returning `(stride, idxEqProof)` where
    `idxEqProof : idx = row * stride + col`. -/
def matchRowMajorIdx? (row col idx : Expr) : MetaM (Option (Expr × Expr)) := do
  unless ← DivisorFold.onlyFixedScalarOps idx do return none
  let some (l, r) ← addArgs? idx | return none
  -- Case 1: `(row * stride) + col`
  if r == col then
    if let some (ml, mr) ← mulArgs? l then
      if ml == row && !mr.containsFVar row.fvarId! && !mr.containsFVar col.fvarId! then
        let canon ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[row, mr], col]
        if ← isDefEq idx canon then
          return some (mr, ← mkExpectedTypeHint (← mkEqRefl canon) (← mkEq idx canon))
  -- Case 2: `col + (row * stride)`
  if l == col then
    if let some (ml, mr) ← mulArgs? r then
      if ml == row && !mr.containsFVar row.fvarId! && !mr.containsFVar col.fvarId! then
        let rowMul ← mkAppM ``HMul.hMul #[row, mr]
        let canon ← mkAppM ``HAdd.hAdd #[rowMul, col]
        let pf := mkApp2 (mkConst (Carried.here ``DivisorLaws.comm_nat_add)) col rowMul
        if ← isDefEq (← inferType pf) (← mkEq idx canon) then
          return some (mr, pf)
  return none

def mkRingFns (tyExpr : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let zero ← mkNumeral tyExpr 0
  let inhInst ← synthInstance (mkApp (.const ``Inhabited [1]) tyExpr)
  let addFn ← withLocalDeclD `x1 tyExpr fun x1 =>
    withLocalDeclD `x2 tyExpr fun x2 => do
      mkLambdaFVars #[x1, x2] (← mkAppM ``HAdd.hAdd #[x1, x2])
  let mulFn ← withLocalDeclD `x1 tyExpr fun x1 =>
    withLocalDeclD `x2 tyExpr fun x2 => do
      mkLambdaFVars #[x1, x2] (← mkAppM ``HMul.hMul #[x1, x2])
  return (zero, inhInst, addFn, mulFn)

/-- Build canonical `arr[idx]!` matching `MatrixTransposeLaws.slowMatMul`. -/
def mkArrayGetBang (tyExpr inhInst arr idx : Expr) : MetaM Expr := do
  let arrTy ← mkAppM ``Array #[tyExpr]
  let validFn ← withLocalDeclD `xs arrTy fun xs =>
    withLocalDeclD `i (mkConst ``Nat) fun i => do
      let sz ← mkAppM ``Array.size #[xs]
      mkLambdaFVars #[xs, i] (← mkAppM ``LT.lt #[i, sz])
  let cls := mkAppN (.const ``GetElem? [0, 0, 0]) #[arrTy, mkConst ``Nat, tyExpr, validFn]
  let inst ← synthInstance cls
  return mkAppN (.const ``GetElem?.getElem! [0, 0, 0]) #[arrTy, mkConst ``Nat, tyExpr, validFn, inst, inhInst, arr, idx]

/-- Structurally replace `GetElem?.getElem! ... inst inh coll idx` and `Array.get!Internal elemTy inh coll idx` with `(coll, idx)`
    ONLY when `inst` and `inh` are syntactically identical (`==`) to the global canonical `Array` `GetElem?` and `Inhabited` instances
    and `Silent`-clean (leaving any `GetElem?.mk`, `Inhabited.mk`, `letI`, or `@panic` untouched so `Silent.still?` rejects it). -/
def scrubGetBang (e : Expr) (fuel : Nat := 128) : MetaM Expr := do
  let fuel + 1 := fuel | return e
  let t := e.consumeMData
  if t.isAppOfArity ``GetElem?.getElem! 8 then
    let args := t.getAppArgs
    if ← isCanonicalArrayGetElemBang args[2]! args[3]! args[4]! args[5]! then
      return ← mkAppM ``Prod.mk #[← scrubGetBang args[6]! fuel, ← scrubGetBang args[7]! fuel]
    return t
  if t.isAppOfArity ``Array.get!Internal 4 then
    let args := t.getAppArgs
    if ← isCanonicalInhabited args[0]! args[1]! then
      return ← mkAppM ``Prod.mk #[← scrubGetBang args[2]! fuel, ← scrubGetBang args[3]! fuel]
    return t
  match t with
  | .app f a => return .app (← scrubGetBang f fuel) (← scrubGetBang a fuel)
  | .lam x ty b bi =>
    withLocalDecl x bi (← scrubGetBang ty fuel) fun fv => do
      mkLambdaFVars #[fv] (← scrubGetBang (b.instantiate1 fv) fuel)
  | .letE x ty v b nd =>
    let ty' ← scrubGetBang ty fuel
    let v' ← scrubGetBang v fuel
    withLocalDeclD x ty' fun fv => do
      let b' ← scrubGetBang (b.instantiate1 fv) fuel
      return .letE x ty' v' (b'.abstract #[fv]) nd
  | .proj nm i s => return .proj nm i (← scrubGetBang s fuel)
  | _ => return t

/-- Recognize and prove a unit-stride transposed `O(M · N · K)` matrix multiplication for `e`. -/
def matrixTranspose? (mode : TreeWalk.Mode) (rules : Rules) (log : IO.Ref Log) (e : Expr) : MetaM (Option Hit) := do
  if (← getLCtx).any (fun d => d.userName.eraseMacroScopes == `_mt_oob) then return none
  unless e.hasFVar && !e.hasLevelParam do return none
  let (``Nat.fold, #[arrTyRaw, mDim, outerStep3, initExpr]) := e.consumeMData.getAppFnArgs | return none
  let arrTy ← whnfR arrTyRaw
  unless arrTy.isAppOfArity ``Array 1 do return none
  let elemTy := arrTy.appArg!
  let .const tyConst _ ← whnfR elemTy | return none
  let some (tyTag, commAdd?, commMul?) := elemInfo? tyConst | return none
  let initC := initExpr.consumeMData
  let cap? : Option Expr :=
    if initC.isAppOfArity ``Array.emptyWithCapacity 2 then some initC.appArg!
    else if initC.isAppOfArity ``Array.mkEmpty 2 then some initC.appArg!
    else none
  let some cap := cap? | return none
  unless ← isAtom mDim do return none
  let tyExpr := mkConst tyConst
  let arrTyExpr ← mkAppM ``Array #[tyExpr]
  -- Quick pre-filter: outer `Nat.fold` body must be an inner `Nat.fold` pushing a 3rd `Nat.fold`!
  let looksLikeMatMul ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    withLocalDeclD `hi (← mkAppM ``LT.lt #[i, mDim]) fun hi =>
    withLocalDeclD `out arrTyExpr fun out => do
      let raw1 := (mkAppN outerStep3 #[i, hi, out]).headBeta
      let some p1 ← SegmentScan.peelFixedLets raw1 | return false
      let (``Nat.fold, #[midTy, nDim, midStep3, midInit]) := p1.consumeMData.getAppFnArgs | return false
      unless (← isDefEq midTy arrTyExpr) && midInit.consumeMData == out do return false
      withLocalDeclD `j (mkConst ``Nat) fun j => do
        withLocalDeclD `hj (← mkAppM ``LT.lt #[j, nDim]) fun hj =>
        withLocalDeclD `out2 arrTyExpr fun out2 => do
          let raw2 := (mkAppN midStep3 #[j, hj, out2]).headBeta
          let some p2 ← SegmentScan.peelFixedLets raw2 | return false
          let b2 := p2.consumeMData
          unless b2.isAppOfArity ``Array.push 3 && b2.getAppArgs[1]! == out2 do return false
          return b2.getAppArgs[2]!.consumeMData.isAppOfArity ``Nat.fold 4
  unless looksLikeMatMul do return none
  let refuse (why : String) : MetaM (Option Hit) := do
    log.modify fun l => { l with left := s!"matrix-transpose: {why}" :: l.left }
    return none
  unless (← getEnv).contains (Carried.here ``MatrixTransposeLaws.guarded_fold_to_fastInBoundsMatMul) do Carried.add laws
  -- Observational panic preservation: inside `e`, `allLetsFixed` forbids `Array.get!Internal` in every `let` binding, so the
  -- ONLY `!` indexing calls in `e` are the two canonical dot-product reads `A[i * K + k]!` and `B[k * N + j]!`.
  -- When `M * K ≤ A.size ∧ K * N ≤ B.size`, `i < M ∧ k < K ⇒ i * K + k < A.size` and `k < K ∧ j < N ⇒ k * N + j < B.size`,
  -- so neither `e` nor `fastInBoundsMatMul` can ever panic. When `¬ (M * K ≤ A.size ∧ K * N ≤ B.size)`, the `else` branch of
  -- `guarded_fold_to_fastInBoundsMatMul` executes `e` itself verbatim at the exact same control-flow point (`Silent.sameApart`).
  -- Surrounding expressions outside `e` in the enclosing function are checked with `scrubMatched` (without `scrubGetBang`).
  let _ := rules
  if let some why ← Silent.still? [``Array.emptyWithCapacity, ``Array.push] (← scrubGetBang e) then return ← refuse why
  unless ← DivisorFold.onlyFixedScalarOps cap do
    return ← refuse "initial array capacity is not a fixed-cost scalar expression"
  unless ← DivisorFold.stepClosureAtomicArgs outerStep3 do
    return ← refuse "outer row step closure precomputes a non-atomic argument"
  let (zeroExpr, inhInst, addFn, mulFn) ← mkRingFns tyExpr
  let parsed : Except String (Expr × Expr × Expr × Expr × Expr) ←
    withLocalDeclD `i (mkConst ``Nat) fun i => do
    withLocalDeclD `hi (← mkAppM ``LT.lt #[i, mDim]) fun hi =>
    withLocalDeclD `out arrTyExpr fun out => do
      let raw1 := (mkAppN outerStep3 #[i, hi, out]).headBeta
      unless ← SegmentScan.allLetsFixed raw1 do return .error "outer row step binds a non-fixed expression"
      let some p1 ← SegmentScan.peelFixedLets raw1 | return .error "outer row step binds a non-fixed expression"
      let (``Nat.fold, #[_, nDim, midStep3, midInit]) := p1.consumeMData.getAppFnArgs
        | return .error "outer row step is not `N.fold`"
      if nDim.containsFVar i.fvarId! || nDim.containsFVar hi.fvarId! || nDim.containsFVar out.fvarId! then
        return .error "column bound depends on row state"
      unless ← isAtom nDim do return .error "column bound is not an atomic value"
      unless midInit.consumeMData == out do return .error "column fold does not thread output array"
      unless ← DivisorFold.stepClosureAtomicArgs midStep3 do
        return .error "column step closure precomputes a non-atomic argument"
      let midParsed : Except String (Expr × Expr × Expr × Expr) ←
        withLocalDeclD `j (mkConst ``Nat) fun j => do
        withLocalDeclD `hj (← mkAppM ``LT.lt #[j, nDim]) fun hj =>
        withLocalDeclD `out2 arrTyExpr fun out2 => do
          let raw2 := (mkAppN midStep3 #[j, hj, out2]).headBeta
          unless ← SegmentScan.allLetsFixed raw2 do return .error "column step binds a non-fixed expression"
          let some p2 ← SegmentScan.peelFixedLets raw2 | return .error "column step binds a non-fixed expression"
          let b2 := p2.consumeMData
          unless b2.isAppOfArity ``Array.push 3 && b2.getAppArgs[1]! == out2 do
            return .error "column step is not `out.push (...)`"
          let (``Nat.fold, #[kTy, kDim, innerStep3, innerInit]) := b2.getAppArgs[2]!.consumeMData.getAppFnArgs
            | return .error "pushed element is not `K.fold`"
          unless ← isDefEq kTy tyExpr do return .error "inner accumulator type mismatch"
          if kDim.containsFVar i.fvarId! || kDim.containsFVar hi.fvarId! || kDim.containsFVar out.fvarId! ||
             kDim.containsFVar j.fvarId! || kDim.containsFVar hj.fvarId! || kDim.containsFVar out2.fvarId! then
            return .error "inner reduction bound depends on loop indices"
          unless ← isAtom kDim do return .error "inner reduction bound is not an atomic value"
          unless ← DivisorFold.onlyFixedScalarOps innerInit do
            return .error "inner dot-product initial value is not `0`"
          unless ← isDefEq innerInit zeroExpr do
            return .error "inner dot-product initial value is not `0`"
          unless ← DivisorFold.stepClosureAtomicArgs innerStep3 do
            return .error "inner dot-product closure precomputes a non-atomic argument"
          let innerParsed : Except String (Expr × Expr × Expr) ←
            withLocalDeclD `k (mkConst ``Nat) fun k => do
            withLocalDeclD `hk (← mkAppM ``LT.lt #[k, kDim]) fun hk =>
            withLocalDeclD `acc tyExpr fun acc => do
              let raw3 := (mkAppN innerStep3 #[k, hk, acc]).headBeta
              unless ← SegmentScan.allLetsFixed raw3 do return .error "inner step binds a non-fixed expression"
              let some p3 ← SegmentScan.peelFixedLets raw3 | return .error "inner step binds a non-fixed expression"
              let b3 := SegmentScan.zetaAll p3
              let some (addL, addR) ← addArgs? b3 | return .error "inner step is not `acc + a * b`"
              let prodAndAddPf? : Option (Expr × Option Expr) ← (do
                if addL == acc && !addR.containsFVar acc.fvarId! then return some (addR, none)
                if addR == acc && !addL.containsFVar acc.fvarId! then
                  if let some cLaw := commAdd? then
                    return some (addL, some (mkApp2 (mkConst (Carried.here cLaw)) addL acc))
                return none)
              let some (prodExpr, addCommPf?) := prodAndAddPf?
                | return .error "inner addition does not accumulate into `acc`"
              let some (mulL, mulR) ← mulArgs? prodExpr
                | return .error "inner increment is not a product `A[...] * B[...]`"
              let some (arr1, idx1) ← getBangArrayArgs? tyExpr mulL
                | return .error "left factor is not `Array` indexing `a[...]`"
              let some (arr2, idx2) ← getBangArrayArgs? tyExpr mulR
                | return .error "right factor is not `Array` indexing `b[...]`"
              -- Match `(arr1[i * K + k]!, arr2[k * N + j]!)` or commuted `(arr1[k * N + j]!, arr2[i * K + k]!)`:
              let matchDirect? : Option (Expr × Expr × Expr × Expr × Option Expr) ← (do
                if let some (stA, pfA) ← matchRowMajorIdx? i k idx1 then
                  if ← isDefEq stA kDim then
                    if let some (stB, pfB) ← matchRowMajorIdx? k j idx2 then
                      if ← isDefEq stB nDim then
                        return some (arr1, arr2, pfA, pfB, none)
                if let some cMul := commMul? then
                  if let some (stA, pfA) ← matchRowMajorIdx? i k idx2 then
                    if ← isDefEq stA kDim then
                      if let some (stB, pfB) ← matchRowMajorIdx? k j idx1 then
                        if ← isDefEq stB nDim then
                          return some (arr2, arr1, pfA, pfB, some (mkApp2 (mkConst (Carried.here cMul)) mulL mulR))
                return none)
              let some (matA, matB, idxAPf, idxBPf, mulCommPf?) := matchDirect?
                | return .error "matrix indices are not row-major `(i * K + k, k * N + j)`"
              for arr in [matA, matB] do
                if arr.containsFVar i.fvarId! || arr.containsFVar hi.fvarId! || arr.containsFVar out.fvarId! ||
                   arr.containsFVar j.fvarId! || arr.containsFVar hj.fvarId! || arr.containsFVar out2.fvarId! ||
                   arr.containsFVar k.fvarId! || arr.containsFVar hk.fvarId! || arr.containsFVar acc.fvarId! then
                  return .error "matrix operand depends on loop variables"
                unless ← isAtom arr do return .error "matrix operand is not an atomic value"
              let canonIdxA ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[i, kDim], k]
              let canonIdxB ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[k, nDim], j]
              let canonGetA ← mkArrayGetBang tyExpr inhInst matA canonIdxA
              let canonGetB ← mkArrayGetBang tyExpr inhInst matB canonIdxB
              let canonBody := (mkApp2 addFn acc (mkApp2 mulFn canonGetA canonGetB).headBeta).headBeta
              -- Build equality proof `raw3 = canonBody`:
              let stepPf : Expr ←
                if ← isDefEq raw3 canonBody then
                  mkExpectedTypeHint (← mkEqRefl canonBody) (← mkEq raw3 canonBody)
                else do
                  let famGetA ← withLocalDeclD `ix (mkConst ``Nat) fun ix => do
                    mkLambdaFVars #[ix] (← mkArrayGetBang tyExpr inhInst matA ix)
                  let famGetB ← withLocalDeclD `ix (mkConst ``Nat) fun ix => do
                    mkLambdaFVars #[ix] (← mkArrayGetBang tyExpr inhInst matB ix)
                  let eqGetA ← mkCongrArg famGetA idxAPf
                  let eqGetB ← mkCongrArg famGetB idxBPf
                  let famMul ← withLocalDeclD `u tyExpr fun u =>
                    withLocalDeclD `v tyExpr fun v =>
                      mkLambdaFVars #[u, v] (mkApp2 mulFn u v).headBeta
                  let pMulIdx ← mkCongr (← mkCongrArg famMul eqGetA) eqGetB
                  let prodToCanon ← match mulCommPf? with
                    | none => pure pMulIdx
                    | some cm => mkEqTrans cm pMulIdx
                  let famAdd ← withLocalDeclD `pr tyExpr fun pr =>
                    mkLambdaFVars #[pr] (mkApp2 addFn acc pr).headBeta
                  let pAddProd ← mkCongrArg famAdd prodToCanon
                  let total ← match addCommPf? with
                    | none => pure pAddProd
                    | some ca => mkEqTrans ca pAddProd
                  mkExpectedTypeHint total (← mkEq raw3 canonBody)
              let pAcc ← mkAppM ``funext #[← mkLambdaFVars #[acc] stepPf]
              let pHk ← mkAppM ``funext #[← mkLambdaFVars #[hk] pAcc]
              let pK ← mkAppM ``funext #[← mkLambdaFVars #[k] pHk]
              return .ok (matA, matB, pK)
          match innerParsed with
          | .error why => return .error why
          | .ok (matA, matB, innerFunEq) =>
            let famPushFold ← withLocalDeclD `st (← inferType innerStep3) fun st => do
              let kFld := mkAppN (.const ``Nat.fold [0]) #[tyExpr, kDim, st, zeroExpr]
              mkLambdaFVars #[st] (← mkAppM ``Array.push #[out2, kFld])
            let pushEq ← mkCongrArg famPushFold innerFunEq
            let pOut2 ← mkAppM ``funext #[← mkLambdaFVars #[out2] pushEq]
            let pHj ← mkAppM ``funext #[← mkLambdaFVars #[hj] pOut2]
            let pJ ← mkAppM ``funext #[← mkLambdaFVars #[j] pHj]
            return .ok (kDim, matA, matB, pJ)
      match midParsed with
      | .error why => return .error why
      | .ok (kDim, matA, matB, midFunEq) =>
        let famMidFold ← withLocalDeclD `mst (← inferType midStep3) fun mst =>
          mkLambdaFVars #[mst] (mkAppN (.const ``Nat.fold [0]) #[arrTyExpr, nDim, mst, out])
        let outerBodyEq ← mkCongrArg famMidFold midFunEq
        return .ok (kDim, nDim, matA, matB, ← mkLambdaFVars #[i, hi, out] outerBodyEq)
  match parsed with
  | .error why => return ← refuse why
  | .ok (kDim, nDim, matA, matB, houter) =>
    let given := #[mDim, kDim, nDim, matA, matB]
    let mut loop := e
    for a in given.reverse do loop := .lam `a (← inferType a) (← kabstract loop a) .default
    loop ← instantiateMVars loop
    let whole ← mkLambdaFVars (((← getLCtx).sortFVarsByContextOrder (collectFVars {} loop).fvarIds).map mkFVar) loop
    if let .apart f loops := mode then
      unless loops.contains whole do return none
      let new := mkAppN (← TreeWalk.alone (← TreeWalk.fresh (f ++ `_loop)) loop) given
      return some { rule := "apart", parts := [], new, proof := ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e new) }
    Carried.compileInline ``MatrixTransposeLaws.buildTranspose
    Carried.compileInline ``MatrixTransposeLaws.fastInBoundsMatMul
    let pf := mkAppN (.const (Carried.here ``MatrixTransposeLaws.guarded_fold_to_fastInBoundsMatMul) [0])
      #[tyExpr, inhInst, zeroExpr, addFn, mulFn, mDim, kDim, nDim, cap, matA, matB, outerStep3, houter]
    let some (_, _, new) := (← inferType pf).eq? | return ← refuse "internal proof type mismatch"
    if let .walk loops := mode then loops.modify (·.push whole)
    return some {
      rule := "matrix-transpose"
      parts := [tyTag]
      new
      proof := ← mkExpectedTypeHint pf (← mkEq e new)
    }

/-- Replace only verified `matrixTranspose?` loop expressions (or their `guarded_fold_to_fastInBoundsMatMul` `dite` `else` fallback)
    inside `body` using bounded structural recursion (failing closed by returning `e` untouched if fuel runs out) so `SourceRewrite`
    can run `Silent.still?` with zero `Array.get!Internal` exemptions on all surrounding code. -/
def scrubMatched (rules : Rules) (e : Expr) (fuel : Nat := 128) : MetaM Expr := do
  let fuel + 1 := fuel | return e
  let log ← IO.mkRef ({} : Log)
  let dummyLoops ← IO.mkRef #[]
  let t := e.consumeMData
  if !t.hasLooseBVars then
    if (← matrixTranspose? (.walk dummyLoops) rules log t).isSome then
      return ← scrubGetBang t fuel
    if t.isAppOfArity ``dite 5 then
      let #[_arrTy, cProp, _dec, tLam, fLam] := t.getAppArgs | return t
      let isFastThen ← withLocalDeclD `h cProp fun h => do
        return ((mkApp tLam h).headBeta).consumeMData.isAppOf (Carried.here ``MatrixTransposeLaws.fastInBoundsMatMul)
      if isFastThen then
        let scrubbedElse? ← withLocalDeclD `hn (mkApp (mkConst ``Not) cProp) fun hn => do
          let fBody := (mkApp fLam hn).headBeta
          if (← matrixTranspose? (.walk dummyLoops) rules log fBody).isSome then
            return some (← mkLambdaFVars #[hn] (← scrubGetBang fBody fuel))
          return none
        if let some scrubbedElse := scrubbedElse? then
          return ← mkAppM ``Prod.mk #[tLam, scrubbedElse]
  match t with
  | .app f a => return .app (← scrubMatched rules f fuel) (← scrubMatched rules a fuel)
  | .lam x ty b bi =>
    withLocalDecl x bi (← scrubMatched rules ty fuel) fun fv => do
      mkLambdaFVars #[fv] (← scrubMatched rules (b.instantiate1 fv) fuel)
  | .letE x ty v b nd =>
    let ty' ← scrubMatched rules ty fuel
    let v' ← scrubMatched rules v fuel
    withLocalDeclD x ty' fun fv => do
      let b' ← scrubMatched rules (b.instantiate1 fv) fuel
      return .letE x ty' v' (b'.abstract #[fv]) nd
  | .proj nm i s => return .proj nm i (← scrubMatched rules s fuel)
  | _ => return t

def rewrite (mode : TreeWalk.Mode) (rules : Rules) (body : Expr) : MetaM Result := do
  let r ← everywhere (matrixTranspose? mode rules) (← IO.mkRef 0) body body
  if r.found.isEmpty then return { r with new := body, proof := ← mkEqRefl body } else return r

end LeanNative.Driver.MatrixTranspose
