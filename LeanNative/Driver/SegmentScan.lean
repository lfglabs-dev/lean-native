import LeanNative.Driver.FoldFusion
import LeanNative.Driver.DivisorFold
import LeanNative.Driver.SegmentLaws
import LeanNative.Driver.DivisorLaws
import LeanNative.Driver.TreeWalk
import LeanNative.Driver.Carried
import LeanNative.Driver.Silent

/-! # One-pass `O(n)` Kadane segment scan in place of `O(n^2)` suffix / subarray folds

Recognizes `O(n^2)` contiguous-segment maximum (and `Int` minimum) scans written either with a recursive suffix helper
(`bestFrom a i 0 best` over `i = 0 … n - 1`) or as nested `Nat.fold` / `List.range` / `Array.range` suffix folds, over
`Int64` or `Int` accumulators.

* For `Int` accumulators, `SegmentLaws` proves unconditional equivalence with 1-pass Kadane for all lengths, signs and
  initial bounds `b0` (including empty inputs and all-negative inputs).
* For `Int64` accumulators whose per-element projection widens a narrow integer (`Int32`, `Int16`, `Int8`, `UInt32`,
  `UInt16`, `UInt8`), `SegmentLaws.fastBoundedMaxI64` guards `n <= 2^31 - 1` in `O(1)` with **zero pre-scan** and runs a
  single Kadane pass.
* For general fixed-cost `Int64` projections (`Array Int64`), `SegmentLaws.fastGeneralMaxI64` verifies `absSumFitsI64` in
  one branchless pass and falls back cleanly to exact modular `Int64` wraparound if `2^63` can be exceeded.

Nothing here is trusted: Lean's kernel checks every generated `@f = @f._fused` theorem in the program's environment. -/

namespace LeanNative.Driver.SegmentScan
open Lean Meta FoldFusion

def laws : String := carried% [
  SegmentLaws.list_range_eq_fold, SegmentLaws.array_range_eq_fold,
  SegmentLaws.int32_toInt64_bounded, SegmentLaws.int16_toInt64_bounded, SegmentLaws.int8_toInt64_bounded,
  SegmentLaws.uint32_toInt64_bounded, SegmentLaws.uint16_toInt64_bounded, SegmentLaws.uint8_toInt64_bounded,
  SegmentLaws.pickMaxI64_gt, SegmentLaws.pickMaxI64_lt_swap,
  SegmentLaws.pickMaxI64_ge, SegmentLaws.pickMaxI64_le, SegmentLaws.pickMaxI64_le_swap,
  SegmentLaws.pickMaxInt_gt, SegmentLaws.pickMaxInt_lt_swap,
  SegmentLaws.pickMaxInt_ge, SegmentLaws.pickMaxInt_le, SegmentLaws.pickMaxInt_le_swap,
  SegmentLaws.pickMaxInt_max, SegmentLaws.pickMaxInt_max_swap,
  SegmentLaws.pickMinInt_gt, SegmentLaws.pickMinInt_gt_swap,
  SegmentLaws.pickMinInt_le, SegmentLaws.pickMinInt_ge_swap,
  SegmentLaws.pickMinInt_min, SegmentLaws.pickMinInt_min_swap,
  SegmentLaws.worker_to_bounded_max_i64, SegmentLaws.worker_to_general_max_i64,
  SegmentLaws.worker_to_max_int, SegmentLaws.worker_to_min_int,
  SegmentLaws.nested_to_bounded_max_i64, SegmentLaws.nested_to_general_max_i64, SegmentLaws.nested_to_max_int,
  DivisorLaws.one_add_nat, DivisorLaws.comm_i64_add, DivisorLaws.comm_int_add]

/-- Constants that `SegmentScan` may introduce into a rewritten definition. -/
def added : List Name := [
  ``Nat.fold, ``Nat.add, ``Nat.sub, ``Nat.decLe,
  ``Int64.add, ``Int64.neg, ``Int64.lt, ``Int64.decLt, ``Int64.toUInt64,
  ``UInt64.add, ``UInt64.sub, ``UInt64.le, ``UInt64.decLe,
  ``Int.add, ``Int.lt, ``Int.decLt,
  ``ite, ``dite, ``Prod.mk, ``Prod.fst, ``Prod.snd]

inductive AccKind where
  | i64Max
  | intMax
  | intMin
  deriving BEq

def AccKind.ty : AccKind → Expr
  | .i64Max => mkConst ``Int64
  | .intMax | .intMin => mkConst ``Int

def AccKind.zero : AccKind → MetaM Expr
  | .i64Max => mkNumeral (mkConst ``Int64) 0
  | .intMax | .intMin => mkNumeral (mkConst ``Int) 0

def AccKind.label : AccKind → String
  | .i64Max => "Int64-max"
  | .intMax => "Int-max"
  | .intMin => "Int-min"

/-- Extract `(accTy, n, step3, rawStepFn, b0, bridgePf?)` where `step3 : (i : Nat) → i < n → accTy → accTy`
    and `rawStepFn` is the original un-wrapped step closure passed by the source program. -/
def outerFold? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr × Expr × Option Expr)) := do
  match e.getAppFnArgs, (whole? e).map (·.getAppArgs) with
  | (``Nat.fold, #[accTy, n, step, b0]), _ =>
    return some (accTy, n, step, step, b0, none)
  | (``List.foldl, #[accTy, _, f, b0, r]), _ =>
    unless r.isAppOfArity ``List.range 1 do return none
    let n := r.appArg!
    let u ← getDecLevel accTy
    let step3 ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      withLocalDeclD `hi (← mkAppM ``LT.lt #[i, n]) fun hi =>
      withLocalDeclD `b accTy fun b =>
        mkLambdaFVars #[i, hi, b] (mkApp2 f b i).headBeta
    let pf := mkAppN (.const (Carried.here ``SegmentLaws.list_range_eq_fold) [u]) #[accTy, n, f, b0]
    return some (accTy, n, step3, f, b0, some pf)
  | (``Array.foldl, _), some #[_, accTy, f, b0, r] =>
    unless r.isAppOfArity ``Array.range 1 do return none
    let n := r.appArg!
    let u ← getDecLevel accTy
    let step3 ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      withLocalDeclD `hi (← mkAppM ``LT.lt #[i, n]) fun hi =>
      withLocalDeclD `b accTy fun b =>
        mkLambdaFVars #[i, hi, b] (mkApp2 f b i).headBeta
    let pf := mkAppN (.const (Carried.here ``SegmentLaws.array_range_eq_fold) [u]) #[accTy, n, f, b0]
    return some (accTy, n, step3, f, b0, some pf)
  | _, _ => return none

/-- Peel top-level `.letE` bindings ONLY (without descending into subexpressions!), validating every peeled `let` value with `onlyFixedScalarOps`. -/
def peelFixedLets (e : Expr) (fuel : Nat := 32) : MetaM (Option Expr) := do
  let fuel + 1 := fuel | return none
  let t := (← instantiateMVars e).consumeMData
  match t with
  | .letE _ _ val body _ =>
    unless ← DivisorFold.onlyFixedScalarOps val do return none
    peelFixedLets (body.instantiate1 val) fuel
  | _ => return some t

/-- Check that EVERY `.letE` binding and EVERY literal beta-redex argument anywhere inside `e`
    has a fixed-cost scalar value (`DivisorFold.onlyFixedScalarOps`) before `zetaAll` or `isDefEq` normalization. -/
def allLetsFixed (e : Expr) (fuel : Nat := 64) : MetaM Bool :=
  DivisorFold.allLetsFixed e fuel

/-- Zeta-reduce top-level and nested `let` bindings (`let x := v; b` is definitionally equal to `b[x := v]` in Lean's kernel). -/
def zetaAll (e : Expr) (fuel : Nat := 32) : Expr :=
  match fuel with
  | 0 => e
  | fuel + 1 =>
    let e := e.consumeMData
    match e with
    | .letE _ _ v b _ => zetaAll (b.instantiate1 v) fuel
    | .app f a => .app (zetaAll f fuel) (zetaAll a fuel)
    | .lam n t b bi => .lam n (zetaAll t fuel) (zetaAll b fuel) bi
    | _ => e

/-- Syntactically replace every subterm byte-equal to `target` with `repl`, INCLUDING inside erased types/proofs
    (never calling `isDefEq` or delta-unfolding helpers!). -/
def replaceExact (e target repl : Expr) (fuel : Nat := 64) : Expr :=
  match fuel with
  | 0 => e
  | fuel + 1 =>
    let t := e.consumeMData
    if t == target then repl
    else match t with
      | .app f a => .app (replaceExact f target repl fuel) (replaceExact a target repl fuel)
      | .lam nm ty b bi => .lam nm (replaceExact ty target repl fuel) (replaceExact b target repl fuel) bi
      | .forallE nm ty b bi => .forallE nm (replaceExact ty target repl fuel) (replaceExact b target repl fuel) bi
      | .letE nm ty v b nd => .letE nm (replaceExact ty target repl fuel) (replaceExact v target repl fuel) (replaceExact b target repl fuel) nd
      | .proj nm idx s => .proj nm idx (replaceExact s target repl fuel)
      | _ => t

/-- Match `pickBody` over `(x, b : accTy)` against max/min idioms, returning `(AccKind, pickFn, hpick)`. -/
def matchPick? (accTyConst : Name) (x b pickBody : Expr) : MetaM (Option (AccKind × Expr × Expr)) := do
  unless ← DivisorFold.onlyFixedScalarOps pickBody do return none
  let pickFn ← mkLambdaFVars #[x, b] pickBody
  let tryLaw (kind : AccKind) (law : Name) (expected : Expr) : MetaM (Option (AccKind × Expr × Expr)) := do
    if ← isDefEq pickBody expected then
      let hpick ← mkLambdaFVars #[x, b] (mkApp2 (mkConst (Carried.here law)) x b)
      return some (kind, pickFn, hpick)
    return none
  let tryDefEq (kind : AccKind) (defName : Name) (expected : Expr) : MetaM (Option (AccKind × Expr × Expr)) := do
    if ← isDefEq pickBody expected then
      let rhs := mkApp2 (mkConst (Carried.here defName)) x b
      let hpick ← mkLambdaFVars #[x, b] (← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq pickBody rhs))
      return some (kind, pickFn, hpick)
    return none
  let body := pickBody.consumeMData
  if accTyConst == ``Int64 then
    if body.isAppOfArity ``ite 5 then
      let #[_, cProp, _, tBr, fBr] := body.getAppArgs | return none
      if tBr == x && fBr == b then
        if cProp.isAppOfArity ``GT.gt 4 && cProp.getAppArgs[2]! == x && cProp.getAppArgs[3]! == b then
          return some (.i64Max, pickFn, ← mkLambdaFVars #[x, b] (mkApp2 (mkConst (Carried.here ``SegmentLaws.pickMaxI64_gt)) x b))
        if cProp.isAppOfArity ``LT.lt 4 && cProp.getAppArgs[2]! == b && cProp.getAppArgs[3]! == x then
          let pBody := mkApp2 (mkConst (Carried.here ``SegmentLaws.pickMaxI64)) x b
          return some (.i64Max, pickFn, ← mkLambdaFVars #[x, b] (← mkExpectedTypeHint (← mkEqRefl pBody) (← mkEq pickBody pBody)))
        if cProp.isAppOfArity ``GE.ge 4 && cProp.getAppArgs[2]! == x && cProp.getAppArgs[3]! == b then
          return some (.i64Max, pickFn, ← mkLambdaFVars #[x, b] (mkApp2 (mkConst (Carried.here ``SegmentLaws.pickMaxI64_ge)) x b))
        if cProp.isAppOfArity ``LE.le 4 && cProp.getAppArgs[2]! == b && cProp.getAppArgs[3]! == x then
          return some (.i64Max, pickFn, ← mkLambdaFVars #[x, b] (mkApp2 (mkConst (Carried.here ``SegmentLaws.pickMaxI64_le)) x b))
      if tBr == b && fBr == x then
        if cProp.isAppOfArity ``LT.lt 4 && cProp.getAppArgs[2]! == x && cProp.getAppArgs[3]! == b then
          return some (.i64Max, pickFn, ← mkLambdaFVars #[x, b] (mkApp2 (mkConst (Carried.here ``SegmentLaws.pickMaxI64_lt_swap)) x b))
        if cProp.isAppOfArity ``LE.le 4 && cProp.getAppArgs[2]! == x && cProp.getAppArgs[3]! == b then
          return some (.i64Max, pickFn, ← mkLambdaFVars #[x, b] (mkApp2 (mkConst (Carried.here ``SegmentLaws.pickMaxI64_le_swap)) x b))
    return none
  if accTyConst == ``Int then
    if body.isAppOfArity ``Max.max 4 then
      let #[_, _, l, r] := body.getAppArgs | return none
      if l == x && r == b then
        return some (.intMax, pickFn, ← mkLambdaFVars #[x, b] (mkApp2 (mkConst (Carried.here ``SegmentLaws.pickMaxInt_max)) x b))
      if l == b && r == x then
        return some (.intMax, pickFn, ← mkLambdaFVars #[x, b] (mkApp2 (mkConst (Carried.here ``SegmentLaws.pickMaxInt_max_swap)) x b))
    if body.isAppOfArity ``Min.min 4 then
      let #[_, _, l, r] := body.getAppArgs | return none
      if l == x && r == b then
        return some (.intMin, pickFn, ← mkLambdaFVars #[x, b] (mkApp2 (mkConst (Carried.here ``SegmentLaws.pickMinInt_min)) x b))
      if l == b && r == x then
        return some (.intMin, pickFn, ← mkLambdaFVars #[x, b] (mkApp2 (mkConst (Carried.here ``SegmentLaws.pickMinInt_min_swap)) x b))
    if body.isAppOfArity ``ite 5 then
      let #[_, cProp, _, tBr, fBr] := body.getAppArgs | return none
      if tBr == x && fBr == b then
        if cProp.isAppOfArity ``GT.gt 4 && cProp.getAppArgs[2]! == x && cProp.getAppArgs[3]! == b then
          return ← tryLaw .intMax ``SegmentLaws.pickMaxInt_gt (← mkAppM ``ite #[← mkAppM ``GT.gt #[x, b], x, b])
        if cProp.isAppOfArity ``LT.lt 4 && cProp.getAppArgs[2]! == b && cProp.getAppArgs[3]! == x then
          return ← tryDefEq .intMax ``SegmentLaws.pickMaxInt (← mkAppM ``ite #[← mkAppM ``LT.lt #[b, x], x, b])
        if cProp.isAppOfArity ``GE.ge 4 && cProp.getAppArgs[2]! == x && cProp.getAppArgs[3]! == b then
          return ← tryLaw .intMax ``SegmentLaws.pickMaxInt_ge (← mkAppM ``ite #[← mkAppM ``GE.ge #[x, b], x, b])
        if cProp.isAppOfArity ``LE.le 4 && cProp.getAppArgs[2]! == b && cProp.getAppArgs[3]! == x then
          return ← tryLaw .intMax ``SegmentLaws.pickMaxInt_le (← mkAppM ``ite #[← mkAppM ``LE.le #[b, x], x, b])
        if cProp.isAppOfArity ``LT.lt 4 && cProp.getAppArgs[2]! == x && cProp.getAppArgs[3]! == b then
          return ← tryDefEq .intMin ``SegmentLaws.pickMinInt (← mkAppM ``ite #[← mkAppM ``LT.lt #[x, b], x, b])
        if cProp.isAppOfArity ``GT.gt 4 && cProp.getAppArgs[2]! == b && cProp.getAppArgs[3]! == x then
          return ← tryLaw .intMin ``SegmentLaws.pickMinInt_gt (← mkAppM ``ite #[← mkAppM ``GT.gt #[b, x], x, b])
        if cProp.isAppOfArity ``LE.le 4 && cProp.getAppArgs[2]! == x && cProp.getAppArgs[3]! == b then
          return ← tryLaw .intMin ``SegmentLaws.pickMinInt_le (← mkAppM ``ite #[← mkAppM ``LE.le #[x, b], x, b])
      if tBr == b && fBr == x then
        if cProp.isAppOfArity ``LT.lt 4 && cProp.getAppArgs[2]! == x && cProp.getAppArgs[3]! == b then
          return ← tryLaw .intMax ``SegmentLaws.pickMaxInt_lt_swap (← mkAppM ``ite #[← mkAppM ``LT.lt #[x, b], b, x])
        if cProp.isAppOfArity ``LE.le 4 && cProp.getAppArgs[2]! == x && cProp.getAppArgs[3]! == b then
          return ← tryLaw .intMax ``SegmentLaws.pickMaxInt_le_swap (← mkAppM ``ite #[← mkAppM ``LE.le #[x, b], b, x])
        if cProp.isAppOfArity ``GT.gt 4 && cProp.getAppArgs[2]! == x && cProp.getAppArgs[3]! == b then
          return ← tryLaw .intMin ``SegmentLaws.pickMinInt_gt_swap (← mkAppM ``ite #[← mkAppM ``GT.gt #[x, b], b, x])
        if cProp.isAppOfArity ``GE.ge 4 && cProp.getAppArgs[2]! == x && cProp.getAppArgs[3]! == b then
          return ← tryLaw .intMin ``SegmentLaws.pickMinInt_ge_swap (← mkAppM ``ite #[← mkAppM ``GE.ge #[x, b], b, x])
  return none

/-- Extract `(lhs, rhs)` of `+` on `Int64` or `Int`. -/
def addArgs? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Int64.add, #[a, b]) | (``Int.add, #[a, b]) => some (a, b)
  | _ => none

/-- Check if `elem : (k : Nat) → k < n → Int64` statically widens a narrow integer (`Int32`/`Int16`/`Int8`/`UInt32`/`UInt16`/`UInt8`),
    returning `hbnd` for zero-prescan `fastBoundedMaxI64`. -/
def narrowBoundProof? (n elemFn : Expr) : MetaM (Option Expr) := do
  withLocalDeclD `k (mkConst ``Nat) fun k => do
    withLocalDeclD `hk (← mkAppM ``LT.lt #[k, n]) fun hk => do
      let body := (mkApp2 elemFn k hk).headBeta.consumeMData
      let mk (law : Name) (sub : Expr) : MetaM (Option Expr) :=
        return some (← mkLambdaFVars #[k, hk] (mkApp (mkConst (Carried.here law)) sub))
      match body.getAppFnArgs with
      | (``Int32.toInt64, #[sub]) => mk ``SegmentLaws.int32_toInt64_bounded sub
      | (``Int16.toInt64, #[sub]) => mk ``SegmentLaws.int16_toInt64_bounded sub
      | (``Int8.toInt64, #[sub]) => mk ``SegmentLaws.int8_toInt64_bounded sub
      | (``UInt64.toInt64, #[u]) =>
        match u.consumeMData.getAppFnArgs with
        | (``UInt32.toUInt64, #[sub]) => mk ``SegmentLaws.uint32_toInt64_bounded sub
        | (``UInt16.toUInt64, #[sub]) => mk ``SegmentLaws.uint16_toInt64_bounded sub
        | (``UInt8.toUInt64, #[sub]) => mk ``SegmentLaws.uint8_toInt64_bounded sub
        | _ => return none
      | _ => return none

/-- True when `elemFn = fun k hk => body` uses only positive `O(1)` fixed-cost toolchain scalar/array-read operations
    (modulo the already-atomic `container` expression when `container` is e.g. a non-class structure projection `x.arr`). -/
def onlyFixedToolchainOps (container n elemFn : Expr) : MetaM Bool := do
  withLocalDeclD `cFv (← inferType container) fun cFv =>
  withLocalDeclD `k (mkConst ``Nat) fun k => do
    withLocalDeclD `hk (← mkAppM ``LT.lt #[k, n]) fun hk =>
      DivisorFold.onlyFixedScalarOps (replaceExact (mkApp2 elemFn k hk).headBeta container cFv)

/-- Try recognizing Shape 1 (recursive suffix helper `bestFrom`) inside `outerStep`. -/
def tryRecursiveWorker? (accTyConst : Name) (container n step3 rawStepFn b0 : Expr) (bridgePf? : Option Expr) :
    MetaM (Except String (Option (String × Expr × Expr × Expr × Bool))) := do
  unless ← DivisorFold.stepClosureAtomicArgs rawStepFn do
    return .error "outer step closure precomputes a non-atomic argument once before the loop"
  let accTy := mkConst accTyConst
  let env ← getEnv
  withLocalDeclD `i (mkConst ``Nat) fun i => do
    withLocalDeclD `hi (← mkAppM ``LT.lt #[i, n]) fun hi =>
    withLocalDeclD `best accTy fun best => do
      let rawOuter := (mkAppN step3 #[i, hi, best]).headBeta
      let call := (zetaAll rawOuter).consumeMData
      let .const workerName workerLvls := call.getAppFn | return .ok none
      if Silent.toolchain env workerName || !(← isRecursiveDefinition workerName) then return .ok none
      unless ← allLetsFixed rawOuter do
        return .error s!"{workerName}: outer step binds a non-fixed expression"
      let args := call.getAppArgs
      let some idxJ := args.idxOf? i | return .error s!"{workerName}: outer index is not passed directly"
      let some idxB := args.idxOf? best | return .error s!"{workerName}: outer accumulator is not passed directly"
      if idxJ == idxB then return .error s!"{workerName}: ambiguous arguments"
      let zeroExpr : Expr ← if accTyConst == ``Int64 then mkNumeral accTy 0 else mkNumeral accTy 0
      -- `R8-2`: First identify `idxS` (the running-sum argument initialized to `0 : accTy`), THEN validate EVERY remaining
      -- extra argument independently of parameter order (never `break`ing out of extra-argument validation!).
      let mut idxS? : Option Nat := none
      for k in [:args.size] do
        if k != idxJ && k != idxB && idxS?.isNone then
          if ← isDefEq (← inferType args[k]!) accTy then
            if ← DivisorFold.onlyFixedScalarOps args[k]! then
              if ← isDefEq args[k]! zeroExpr then
                idxS? := some k
      let some idxS := idxS? | return .error s!"{workerName}: running sum does not start at 0"
      for k in [:args.size] do
        if k != idxJ && k != idxB && k != idxS then
          if args[k]!.containsFVar i.fvarId! || args[k]!.containsFVar hi.fvarId! || args[k]!.containsFVar best.fvarId! then
            return .error s!"{workerName}: non-invariant extra argument"
          else if !(← isAtom args[k]!) then
            return .error s!"{workerName}: extra argument is not a value"
      let some eqns ← getEqnsFor? workerName | return .error s!"{workerName}: equation theorem unavailable"
      let some eq1 := eqns[0]? | return .error s!"{workerName}: no unfolding equation"
      let mkArgs (jv sv bv : Expr) : Array Expr :=
        (Array.range args.size).map fun k =>
          if k == idxJ then jv else if k == idxS then sv else if k == idxB then bv else args[k]!
      let workerFn ← withLocalDeclD `j (mkConst ``Nat) fun j =>
        withLocalDeclD `s accTy fun s =>
        withLocalDeclD `b accTy fun b =>
          mkLambdaFVars #[j, s, b] (mkAppN (.const workerName workerLvls) (mkArgs j s b))
      -- Inspect `eq1` instantiated at `(j, s, b)`:
      withLocalDeclD `j (mkConst ``Nat) fun j =>
        withLocalDeclD `s accTy fun s =>
        withLocalDeclD `b accTy fun b => do
          let eqApp := mkAppN (.const eq1 workerLvls) (mkArgs j s b)
          let eqTy ← inferType eqApp
          let some (_, _, rhsRaw) := eqTy.eq? | return .error s!"{workerName}: unfolding theorem is not an equality"
          let some rhsPeeled ← peelFixedLets rhsRaw | return .error s!"{workerName}: worker binds a non-fixed expression"
          let rhs := zetaAll rhsPeeled
          -- Match `dite _ (j < n) dec (fun h => recCall) (fun _ => b)` or `ite _ (j < n) dec recCall b`,
          -- preserving the UN-ZETA-REDUCED branch `tLamRaw`/`tBrRaw` from `rhsPeeled`!
          let parsedBranch : Except String (Bool × Expr × (Expr → Expr) × (Expr → Expr) × Expr) ← (do
            if rhsPeeled.isAppOfArity ``dite 5 then
              let #[_, cProp, dec, tLamRaw, fLamRaw] := rhsPeeled.getAppArgs | pure (.error s!"{workerName}: malformed dite")
              let cPropFixed ← (do
                withLocalDeclD `cFv (← inferType container) fun cFv => do
                  let propOk ← cProp.consumeMData.getAppArgs.allM fun a => DivisorFold.onlyFixedScalarOps (replaceExact a container cFv)
                  let decOk ← DivisorFold.onlyFixedScalarOps (replaceExact dec container cFv)
                  return propOk && decOk)
              if !cPropFixed || !(← isDefEq cProp (← mkAppM ``LT.lt #[j, n])) then
                pure (.error s!"{workerName}: guard is not `j < n`")
              else
                let badElse ← withLocalDeclD `hn (mkApp (mkConst ``Not) cProp) fun hn => do
                  let fRaw := (mkApp fLamRaw hn).headBeta
                  unless ← allLetsFixed fRaw do return true
                  let some fPeeled ← peelFixedLets fRaw | return true
                  return (zetaAll fPeeled).containsFVar hn.fvarId! || !((zetaAll fPeeled) == b)
                if badElse then pure (.error s!"{workerName}: base branch does not return `best`")
                else pure (.ok (true, dec, fun (h : Expr) => (mkApp tLamRaw h).headBeta, fun (h : Expr) => zetaAll (mkApp tLamRaw h).headBeta, cProp))
            else if rhsPeeled.isAppOfArity ``ite 5 then
              let #[_, cProp, dec, tBrRaw, fBrRaw] := rhsPeeled.getAppArgs | pure (.error s!"{workerName}: malformed ite")
              let cPropFixed ← (do
                withLocalDeclD `cFv (← inferType container) fun cFv => do
                  let propOk ← cProp.consumeMData.getAppArgs.allM fun a => DivisorFold.onlyFixedScalarOps (replaceExact a container cFv)
                  let decOk ← DivisorFold.onlyFixedScalarOps (replaceExact dec container cFv)
                  return propOk && decOk)
              if !cPropFixed || !(← isDefEq cProp (← mkAppM ``LT.lt #[j, n])) then
                pure (.error s!"{workerName}: guard is not `j < n`")
              else
                unless ← allLetsFixed fBrRaw do return (.error s!"{workerName}: base branch binds a non-fixed expression")
                let some fPeeled ← peelFixedLets fBrRaw | return (.error s!"{workerName}: base branch binds a non-fixed expression")
                if !(fPeeled == b) then
                  pure (.error s!"{workerName}: base branch does not return `best`")
                else pure (.ok (false, dec, fun (_ : Expr) => tBrRaw, fun (_ : Expr) => zetaAll tBrRaw, cProp))
            else pure (.error s!"{workerName}: body is not guarded by `j < n`") : MetaM (Except String (Bool × Expr × (Expr → Expr) × (Expr → Expr) × Expr)))
          -- Also inspect `workerName`'s raw un-simplified source body (via `workerName._unary` / `env.find? workerName`)
          -- because `getEqnsFor?` (`eq_1`) strips unused `let _w := ...` bindings during equation generation!
          let workerRawLetsOk : Bool ← (do
            let checkDeclLets (nm : Name) : MetaM Bool := do
              let some (.defnInfo di) := env.find? nm | return true
              -- Walk all `.letE` bindings anywhere inside `di.value`, rejecting any non-scalar `let` value
              -- except WellFounded.fix boilerplate:
              let rec walkLets (t : Expr) (fuel : Nat) : MetaM Bool := do
                let fuel + 1 := fuel | return false
                let t := (← instantiateMVars t).consumeMData
                match t with
                | .letE x ty val body _ =>
                  let isWfInternal := x.hasMacroScopes &&
                    (val.consumeMData.isLambda || val.getUsedConstants.any (·.getRoot == `WellFounded) ||
                     val.getUsedConstants.contains nm)
                  if isWfInternal then
                    unless ← walkLets val fuel do return false
                  else
                    unless ← DivisorFold.onlyFixedScalarOps val do return false
                  withLocalDeclD x ty fun fv => walkLets (body.instantiate1 fv) fuel
                | .lam x ty body bi =>
                  withLocalDecl x bi ty fun fv => walkLets (body.instantiate1 fv) fuel
                | .app f a => return (← walkLets f fuel) && (← walkLets a fuel)
                | .mdata _ s | .proj _ _ s => walkLets s fuel
                | _ => return true
              walkLets di.value 64
            return (← checkDeclLets workerName) && (← checkDeclLets (workerName ++ `_unary)))
          match parsedBranch with
          | .error why => return .error why
          | .ok (_isDite, _dec, mkRawThen, mkThenBody, ltProp) =>
            withLocalDeclD `hj ltProp fun hj => do
              let rawThenOk := workerRawLetsOk && (← peelFixedLets (mkRawThen hj)).isSome && (← allLetsFixed (mkRawThen hj))
              let recCall := mkThenBody hj
              unless recCall.getAppFn == .const workerName workerLvls && recCall.getAppNumArgs == args.size do
                return .error s!"{workerName}: step branch is not a tail call to itself"
              let rArgs := recCall.getAppArgs
              for k in [:args.size] do
                if k != idxJ && k != idxS && k != idxB then
                  unless rArgs[k]! == args[k]! do
                    return .error s!"{workerName}: invariant argument changes across recursion"
              let jNext := rArgs[idxJ]!
              unless ← DivisorFold.onlyFixedScalarOps jNext do
                return .error s!"{workerName}: index step is not a fixed-cost scalar step"
              let jp1 ← mkAppM ``HAdd.hAdd #[j, mkNatLit 1]
              let onePj ← mkAppM ``HAdd.hAdd #[mkNatLit 1, j]
              let jComm? ←
                if ← isDefEq jNext jp1 then pure (some none)
                else if ← isDefEq jNext onePj then
                  pure (some (some (mkApp (mkConst (Carried.here ``DivisorLaws.one_add_nat)) j)))
                else pure none
              let some jFix? := jComm? | return .error s!"{workerName}: index does not advance by `j + 1`"
              let sNext := rArgs[idxS]!
              let some (addL, addR) := addArgs? sNext | return .error s!"{workerName}: running sum is not `s + elem`"
              let commLaw := if accTyConst == ``Int64 then ``DivisorLaws.comm_i64_add else ``DivisorLaws.comm_int_add
              let elemAndFix? ←
                if addL == s && !addR.containsFVar s.fvarId! && !addR.containsFVar b.fvarId! then
                  pure (some (addR, none))
                else if addR == s && !addL.containsFVar s.fvarId! && !addL.containsFVar b.fvarId! then
                  pure (some (addL, some (mkApp2 (mkConst (Carried.here commLaw)) addL s)))
                else pure none
              let some (elemBody, sFix?) := elemAndFix? | return .error s!"{workerName}: step increment depends on accumulator"
              if elemBody.containsFVar i.fvarId! || elemBody.containsFVar hi.fvarId! || elemBody.containsFVar best.fvarId! then
                return .error s!"{workerName}: element depends on outer variables"
              let bNext := rArgs[idxB]!
              -- Validate `bNext` mod `elemBody` BEFORE any abstraction (while keeping `elemBody`'s own `Silent.still?` check order for `n4`),
              -- and replace `sNext` syntactically via `replaceExact` (never `kabstract`'s `isDefEq` unfolding!):
              let bNextFixedModElem ← withLocalDeclD `elFv accTy fun elFv =>
                DivisorFold.onlyFixedScalarOps (replaceExact bNext elemBody elFv)
              unless bNextFixedModElem do
                return .error s!"{workerName}: accumulator update is not `max`/`min` with running sum"
              let some (kind, pickFn, hpick) ←
                  withLocalDeclD `x accTy fun x => do
                    let pBody := replaceExact bNext sNext x
                    unless ← DivisorFold.onlyFixedScalarOps pBody do return none
                    if pBody.containsFVar j.fvarId! || pBody.containsFVar hj.fvarId! || pBody.containsFVar s.fvarId! then
                      return none
                    matchPick? accTyConst x b pBody
                | return .error s!"{workerName}: accumulator update is not `max`/`min` with running sum"
              let elemFn ← mkLambdaFVars #[j, hj] elemBody
              let sCanon ← mkAppM ``HAdd.hAdd #[s, (mkApp2 elemFn j hj).headBeta]
              let bCanon := (mkApp2 pickFn sCanon b).headBeta
              let recCanon := (mkAppN workerFn #[jp1, sCanon, bCanon]).headBeta
              -- Prove `recCall = recCanon` inside `hj`:
              let mut recPf ← mkEqRefl recCall
              if jFix?.isSome || sFix?.isSome then
                let jPf ← match jFix? with | some p => pure p | none => mkEqRefl jp1
                let sPf ← match sFix? with | some p => pure p | none => mkEqRefl sCanon
                let fam ← withLocalDeclD `jv (mkConst ``Nat) fun jv =>
                  withLocalDeclD `sv accTy fun sv =>
                    mkLambdaFVars #[jv, sv] (mkAppN workerFn #[jv, sv, replaceExact bNext sNext sv]).headBeta
                let p1 ← mkCongrArg fam jPf
                let p2 ← mkCongr p1 sPf
                recPf ← mkExpectedTypeHint p2 (← mkEq recCall recCanon)
              let targetDite ← withLocalDeclD `h ltProp fun h => do
                let thenBr ← mkLambdaFVars #[h] (recCanon.replaceFVar hj h)
                let elseBr ← withLocalDeclD `hn (mkApp (mkConst ``Not) ltProp) fun hn => mkLambdaFVars #[hn] b
                mkAppOptM ``dite #[some accTy, some ltProp, none, some thenBr, some elseBr]
              -- Build `stepEq : worker j s b = targetDite`:
              let stepEq ←
                if ← isDefEq rhsRaw targetDite then
                  mkExpectedTypeHint eqApp (← mkEq (mkAppN workerFn #[j, s, b]).headBeta targetDite)
                else do
                  -- Bridge `dite` then-branch using `funext` on `recPf`:
                  let #[_, _, decInst, tLam, fLam] := rhs.getAppArgs | return .error s!"{workerName}: non-defeq ite guard"
                  let hfun ← mkAppM ``funext #[← mkLambdaFVars #[hj] recPf]
                  let diteCongr ← withLocalDeclD `tl (← inferType tLam) fun tl => do
                    let d := mkAppN (.const ``dite [1]) #[accTy, ltProp, decInst, tl, fLam]
                    mkCongrArg (← mkLambdaFVars #[tl] d) hfun
                  mkExpectedTypeHint (← mkEqTrans eqApp diteCongr) (← mkEq (mkAppN workerFn #[j, s, b]).headBeta targetDite)
              let hstep ← mkLambdaFVars #[j, s, b] stepEq
              let houter ← mkLambdaFVars #[i, hi, best]
                (← mkExpectedTypeHint (← mkEqRefl rawOuter) (← mkEq rawOuter (mkAppN workerFn #[i, zeroExpr, best]).headBeta))
              -- Select target theorem and fast definition:
              match kind with
              | .i64Max =>
                if let some hbnd ← narrowBoundProof? n elemFn then
                  Carried.compileInline ``SegmentLaws.fastBoundedMaxI64
                  let new := mkAppN (.const (Carried.here ``SegmentLaws.fastBoundedMaxI64) []) #[n, elemFn, b0]
                  let pf := mkAppN (.const (Carried.here ``SegmentLaws.worker_to_bounded_max_i64) [])
                    #[n, elemFn, workerFn, pickFn, hpick, hstep, hbnd, b0, step3, houter]
                  let full ← match bridgePf? with | none => pure pf | some b => mkEqTrans b pf
                  return .ok (some ("Int64-bounded", elemFn, new, full, rawThenOk))
                else
                  Carried.compileInline ``SegmentLaws.fastGeneralMaxI64
                  let new := mkAppN (.const (Carried.here ``SegmentLaws.fastGeneralMaxI64) []) #[n, elemFn, b0]
                  let pf := mkAppN (.const (Carried.here ``SegmentLaws.worker_to_general_max_i64) [])
                    #[n, elemFn, workerFn, pickFn, hpick, hstep, b0, step3, houter]
                  let full ← match bridgePf? with | none => pure pf | some b => mkEqTrans b pf
                  return .ok (some ("Int64-checked", elemFn, new, full, rawThenOk))
              | .intMax =>
                Carried.compileInline ``SegmentLaws.kadaneMaxIntDep
                let new := mkAppN (.const (Carried.here ``SegmentLaws.kadaneMaxIntDep) []) #[n, elemFn, b0]
                let pf := mkAppN (.const (Carried.here ``SegmentLaws.worker_to_max_int) [])
                  #[n, elemFn, workerFn, pickFn, hpick, hstep, b0, step3, houter]
                let full ← match bridgePf? with | none => pure pf | some b => mkEqTrans b pf
                return .ok (some ("Int-max", elemFn, new, full, rawThenOk))
              | .intMin =>
                Carried.compileInline ``SegmentLaws.kadaneMinIntDep
                let new := mkAppN (.const (Carried.here ``SegmentLaws.kadaneMinIntDep) []) #[n, elemFn, b0]
                let pf := mkAppN (.const (Carried.here ``SegmentLaws.worker_to_min_int) [])
                  #[n, elemFn, workerFn, pickFn, hpick, hstep, b0, step3, houter]
                let full ← match bridgePf? with | none => pure pf | some b => mkEqTrans b pf
                return .ok (some ("Int-min", elemFn, new, full, rawThenOk))

/-- Try recognizing Shape 2 (non-recursive nested `(n - i).fold` suffix scan) inside `outerStep`. -/
def tryNestedFold? (accTyConst : Name) (container n step3 rawStepFn b0 : Expr) (bridgePf? : Option Expr) :
    MetaM (Except String (Option (String × Expr × Expr × Expr × Bool))) := do
  unless ← DivisorFold.stepClosureAtomicArgs rawStepFn do
    return .error "outer step closure precomputes a non-atomic argument once before the loop"
  let accTy := mkConst accTyConst
  let pairTy ← mkAppM ``Prod #[accTy, accTy]
  let zeroExpr ← mkNumeral accTy 0
  withLocalDeclD `i (mkConst ``Nat) fun i => do
    withLocalDeclD `hi (← mkAppM ``LT.lt #[i, n]) fun hi =>
    withLocalDeclD `best accTy fun best => do
      let rawOuter := (mkAppN step3 #[i, hi, best]).headBeta
      -- Peel ONLY outer `let`s (never `zetaAll`!) so `innerStep` preserves all original inner `let` bindings!
      let some peeledOuter ← peelFixedLets rawOuter | return .error "nested outer step binds a non-fixed expression"
      let body := peeledOuter.consumeMData
      -- Expect `(innerFold).2` (`Prod.snd`), peeling any `let`s directly inside `(...).2`:
      let innerRaw? : Option Expr :=
        if body.isProj && body.projIdx! == 1 then some body.projExpr!.consumeMData
        else if body.isAppOfArity ``Prod.snd 3 then some body.appArg!.consumeMData
        else none
      let some innerRaw := innerRaw? | return .ok none
      let some innerFold ← peelFixedLets innerRaw | return .error "nested fold projection binds a non-fixed expression"
      let (``Nat.fold, #[innerTy, innerBound, innerStepRaw, innerInit]) := innerFold.getAppFnArgs | return .ok none
      unless ← isDefEq innerTy pairTy do return .ok none
      let innerBoundFixed ← (do
        withLocalDeclD `cFv (← inferType container) fun cFv =>
          DivisorFold.onlyFixedScalarOps (replaceExact innerBound container cFv))
      unless (← allLetsFixed innerBound) && innerBoundFixed do
        return .error "nested segment fold bound binds a non-fixed expression"
      let nSubI ← mkAppM ``HSub.hSub #[n, i]
      unless ← isDefEq innerBound nSubI do return .error "nested segment fold bound is not `n - i`"
      unless (← allLetsFixed innerInit) && (← DivisorFold.onlyFixedScalarOps innerInit) do
        return .error "nested segment fold initial state binds a non-fixed expression"
      let initWant ← mkAppM ``Prod.mk #[zeroExpr, best]
      unless ← isDefEq innerInit initWant do return .error "nested segment fold initial state is not `(0, best)`"
      withLocalDeclD `d (mkConst ``Nat) fun d => do
        withLocalDeclD `hd (← mkAppM ``LT.lt #[d, nSubI]) fun hd =>
        withLocalDeclD `p pairTy fun p => do
          let p1 ← mkAppM ``Prod.fst #[p]
          let innerAppRaw := (mkAppN innerStepRaw #[d, hd, p]).headBeta
          unless ← DivisorFold.stepClosureAtomicArgs innerStepRaw do
            return .error "nested inner step closure precomputes a non-atomic argument"
          unless ← allLetsFixed innerAppRaw do
            return .error "element projection is not a fixed-cost scalar step"
          let some innerPeeled ← peelFixedLets innerAppRaw
            | return .error "element projection is not a fixed-cost scalar step"
          let rawInner := zetaAll innerPeeled
          unless rawInner.isAppOfArity ``Prod.mk 4 do return .error "nested segment step does not build `(s, best)`"
          let sNext := rawInner.getAppArgs[2]!
          let bNext := rawInner.getAppArgs[3]!
          let fixedModContainer (ex : Expr) : MetaM Bool := do
            withLocalDeclD `cFv (← inferType container) fun cFv =>
              DivisorFold.onlyFixedScalarOps (replaceExact ex container cFv)
          unless (← fixedModContainer sNext) && (← fixedModContainer bNext) do
            return .error "element projection is not a fixed-cost scalar step"
          let some (addL, addR) := addArgs? sNext | return .error "nested running sum is not `p.1 + elem`"
          if addR.containsFVar p.fvarId! then
            return .error "nested increment depends on loop state"
          unless ← DivisorFold.onlyFixedScalarOps addL do
            return .error "nested increment depends on loop state"
          unless ← isDefEq addL p1 do
            return .error "nested increment depends on loop state"
          let iPlusD ← mkAppM ``HAdd.hAdd #[i, d]
          -- Abstract `i + d` (and any proof of `i + d < n`) into `(k : Nat) (hk : k < n)`:
          let elemFn? ← withLocalDeclD `k (mkConst ``Nat) fun k => do
            withLocalDeclD `hk (← mkAppM ``LT.lt #[k, n]) fun hk => do
              let candPfTy ← mkAppM ``LT.lt #[iPlusD, n]
              let rec substIdx (t : Expr) (fuel : Nat) : MetaM Expr := do
                let fuel + 1 := fuel | return t
                let t ← instantiateMVars t
                if t == iPlusD then return k
                if !t.hasLooseBVars then
                  if ← isProof t then
                    if ← isDefEq (← inferType t) candPfTy then return hk
                match t with
                | .app f a => return .app (← substIdx f fuel) (← substIdx a fuel)
                | .proj nm idx s => return .proj nm idx (← substIdx s fuel)
                | .mdata md s => return .mdata md (← substIdx s fuel)
                | _ => return t
              let replaced ← instantiateMVars (← substIdx addR 24)
              if replaced.containsFVar i.fvarId! || replaced.containsFVar hi.fvarId! ||
                 replaced.containsFVar d.fvarId! || replaced.containsFVar hd.fvarId! ||
                 replaced.containsFVar best.fvarId! || replaced.containsFVar p.fvarId! then
                return none
              return some (← mkLambdaFVars #[k, hk] replaced)
          let some elemFn := elemFn? | return .error "nested element does not index at `i + d`"
          let matchProj1 (t : Expr) : Bool :=
            (t.isProj && t.projIdx! == 0 && t.projExpr!.consumeMData == p) ||
            (t.isAppOfArity ``Prod.fst 3 && t.appArg!.consumeMData == p)
          let matchProj2 (t : Expr) : Bool :=
            (t.isProj && t.projIdx! == 1 && t.projExpr!.consumeMData == p) ||
            (t.isAppOfArity ``Prod.snd 3 && t.appArg!.consumeMData == p)
          let rec replaceProj2 (t : Expr) (repl : Expr) (fuel : Nat) : Expr :=
            match fuel with
            | 0 => t
            | fuel + 1 =>
              let c := t.consumeMData
              if matchProj2 c then repl
              else match c with
                | .app f a => .app (replaceProj2 f repl fuel) (replaceProj2 a repl fuel)
                | .lam nm ty bd bi => .lam nm (replaceProj2 ty repl fuel) (replaceProj2 bd repl fuel) bi
                | .letE nm ty v bd nd => .letE nm (replaceProj2 ty repl fuel) (replaceProj2 v repl fuel) (replaceProj2 bd repl fuel) nd
                | .proj nm idx s => .proj nm idx (replaceProj2 s repl fuel)
                | _ => c
          unless matchProj1 addL.consumeMData do
            return .error "nested increment depends on loop state"
          let some (kind, pickFn, hpick) ←
              withLocalDeclD `x accTy fun x =>
              withLocalDeclD `b accTy fun b => do
                let pBody1 := replaceExact bNext sNext x
                let pBody := replaceProj2 pBody1 b 64
                unless ← DivisorFold.onlyFixedScalarOps pBody do return none
                if pBody.containsFVar d.fvarId! || pBody.containsFVar hd.fvarId! ||
                   pBody.containsFVar i.fvarId! || pBody.containsFVar p.fvarId! then
                  return none
                matchPick? accTyConst x b pBody
            | return .error "nested accumulator update is not `max` with running sum"
          if kind == .intMin then return .error "nested Int minimum fold not supported"
          let hbnd? ← if kind == .i64Max then narrowBoundProof? n elemFn else pure none
          let lawName := match kind, hbnd? with
            | .i64Max, some _ => ``SegmentLaws.nested_to_bounded_max_i64
            | .i64Max, none => ``SegmentLaws.nested_to_general_max_i64
            | _, _ => ``SegmentLaws.nested_to_max_int
          let lawConst := mkConst (Carried.here lawName) []
          let preArgs : Array Expr := match kind, hbnd? with
            | .i64Max, some hbnd => #[n, elemFn, pickFn, hpick, hbnd, b0, step3]
            | .i64Max, none => #[n, elemFn, pickFn, hpick, b0, step3]
            | _, _ => #[n, elemFn, pickFn, hpick, b0, step3]
          let partialApp := mkAppN lawConst preArgs
          let .forallE _ houterTy _ _ ← whnf (← inferType partialApp) | return .error "unexpected nested law signature"
          let houter? ← forallTelescope houterTy fun xs goalEq => do
            let some (_, lhs, rhs) := goalEq.eq? | return none
            if ← isDefEq lhs rhs then
              return some (← mkLambdaFVars xs (← mkExpectedTypeHint (← mkEqRefl lhs) goalEq))
            -- Also try pointwise `funext` over the inner `Nat.fold` step `(d, hd, p)`:
            let lhsZ := (zetaAll lhs).consumeMData
            let rhsZ := (zetaAll rhs).consumeMData
            let innerL? := if lhsZ.isProj && lhsZ.projIdx! == 1 then some lhsZ.projExpr!
              else if lhsZ.isAppOfArity ``Prod.snd 3 then some lhsZ.appArg! else none
            let innerR? := if rhsZ.isProj && rhsZ.projIdx! == 1 then some rhsZ.projExpr!
              else if rhsZ.isAppOfArity ``Prod.snd 3 then some rhsZ.appArg! else none
            if let (some il, some ir) := (innerL?, innerR?) then
              let (``Nat.fold, #[_, bndL, stL, inL]) := il.consumeMData.getAppFnArgs | return none
              let (``Nat.fold, #[_, bndR, stR, inR]) := ir.consumeMData.getAppFnArgs | return none
              if (← isDefEq bndL bndR) && (← isDefEq inL inR) then
                let eqSt? ← withLocalDeclD `d1 (mkConst ``Nat) fun d1 => do
                  withLocalDeclD `hd1 (← mkAppM ``LT.lt #[d1, bndL]) fun hd1 =>
                  withLocalDeclD `p1 pairTy fun p1 => do
                    let appL := (mkAppN stL #[d1, hd1, p1]).headBeta
                    let appR := (mkAppN stR #[d1, hd1, p1]).headBeta
                    if ← isDefEq appL appR then
                      let p0 ← mkExpectedTypeHint (← mkEqRefl appL) (← mkEq appL appR)
                      let pP ← mkAppM ``funext #[← mkLambdaFVars #[p1] p0]
                      let pH ← mkAppM ``funext #[← mkLambdaFVars #[hd1] pP]
                      let pD ← mkAppM ``funext #[← mkLambdaFVars #[d1] pH]
                      return some pD
                    return none
                if let some eqSt := eqSt? then
                  let fam ← withLocalDeclD `st (← inferType stL) fun st => do
                    let fld := mkAppN (.const ``Nat.fold [0]) #[pairTy, bndL, st, inL]
                    mkLambdaFVars #[st] (← mkAppM ``Prod.snd #[fld])
                  let fullEq ← mkExpectedTypeHint (← mkCongrArg fam eqSt) goalEq
                  return some (← mkLambdaFVars xs fullEq)
            return none
          let some houter := houter? | return .error "nested segment step is not definitionally canonical"
          let pf := mkApp partialApp houter
          let (tag, fastConst) := match kind, hbnd? with
            | .i64Max, some _ => ("Int64-nested-bounded", ``SegmentLaws.fastBoundedMaxI64)
            | .i64Max, none => ("Int64-nested-checked", ``SegmentLaws.fastGeneralMaxI64)
            | _, _ => ("Int-nested-max", ``SegmentLaws.kadaneMaxIntDep)
          Carried.compileInline fastConst
          let new := mkAppN (.const (Carried.here fastConst) []) #[n, elemFn, b0]
          let full ← match bridgePf? with | none => pure pf | some b => mkEqTrans b pf
          return .ok (some (tag, elemFn, new, full, true))

/-- Recognize and prove a 1-pass `O(n)` Kadane segment scan for `e`. -/
def segment? (mode : TreeWalk.Mode) (rules : Rules) (log : IO.Ref Log) (e : Expr) : MetaM (Option Hit) := do
  unless e.hasFVar && !e.hasLevelParam do return none
  let some (accTy, n, step3, rawStepFn, b0, bridgePf?) ← outerFold? e | return none
  let .const accConst _ ← whnfR accTy | return none
  unless accConst == ``Int64 || accConst == ``Int do return none
  let container := if n.isAppOfArity ``Array.size 2 then n.appArg!
    else if n.isAppOfArity ``ByteArray.size 1 then n.appArg!
    else if n.isAppOfArity ``List.length 2 then n.appArg!
    else n
  unless ← isAtom container do return none
  let refuse (why : String) : MetaM (Option Hit) := do
    log.modify fun l => { l with left := s!"segment-scan: {why}" :: l.left }
    return none
  unless (← getEnv).contains (Carried.here ``SegmentLaws.worker_to_bounded_max_i64) do Carried.add laws
  let given := if TreeWalk.isKnown (← getEnv) b0 then #[container] else #[container, b0]
  let mut loop := e
  for a in given.reverse do
    loop ← withLocalDeclD `aFv (← inferType a) fun aFv =>
      mkLambdaFVars #[aFv] (replaceExact loop a aFv 128)
  loop ← instantiateMVars loop
  let whole ← mkLambdaFVars (((← getLCtx).sortFVarsByContextOrder (collectFVars {} loop).fvarIds).map mkFVar) loop
  if let .apart f loops := mode then
    unless loops.contains whole do return none
    let new := mkAppN (← TreeWalk.alone (← TreeWalk.fresh (f ++ `_loop)) loop) given
    return some { rule := "apart", parts := [], new, proof := ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e new) }
  let candidate ← match ← tryRecursiveWorker? accConst container n step3 rawStepFn b0 bridgePf? with
    | .ok (some hit) => pure (.ok (some hit))
    | .error e1 =>
      match ← tryNestedFold? accConst container n step3 rawStepFn b0 bridgePf? with
      | .ok (some hit) => pure (.ok (some hit))
      | _ => pure (.error e1)
    | .ok none => tryNestedFold? accConst container n step3 rawStepFn b0 bridgePf?
  match candidate with
  | .error why => return ← refuse why
  | .ok none => return none
  | .ok (some (tag, elemFn, new, fullPf, letsOk)) =>
    if let some why ← rules.still? e then return ← refuse why
    unless ← DivisorFold.onlyFixedScalarOps b0 do
      return ← refuse "initial accumulator is not a fixed-cost scalar expression"
    unless letsOk && (← onlyFixedToolchainOps container n elemFn) do
      return ← refuse "element projection is not a fixed-cost scalar step"
    if let .walk loops := mode then loops.modify (·.push whole)
    return some {
      rule := "segment-scan"
      parts := [tag]
      new
      proof := ← mkExpectedTypeHint fullPf (← mkEq e new)
    }

def rewrite (mode : TreeWalk.Mode) (rules : Rules) (body : Expr) : MetaM Result := do
  let r ← everywhere (segment? mode rules) (← IO.mkRef 0) body body
  if r.found.isEmpty then return { r with new := body, proof := ← mkEqRefl body } else return r

end LeanNative.Driver.SegmentScan
