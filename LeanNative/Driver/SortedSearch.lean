import LeanNative.Driver.FoldFusion
import LeanNative.Driver.DivisorFold
import LeanNative.Driver.SegmentScan
import LeanNative.Driver.SortedSearchLaws
import LeanNative.Driver.TreeWalk
import LeanNative.Driver.Carried
import LeanNative.Driver.Silent

/-! # Proof-guided `O(log n)` binary search in place of `O(n)` monotone threshold linear scans

Recognizes recursive linear threshold scans (`firstGE` / `lowerBound` / `upperBound`) starting at index `0`:

`def firstGE (a : Array α) (q : α) (i : Nat) : Nat := if h : i < a.size then if a[i] ≥ q then i else firstGE a q (i + 1) else a.size`

over `UInt32`, `UInt64`, `Int32`, `Int64`, `Nat`, and `Int` whenever an in-scope hypothesis or structure projection
in the local context proves adjacent sortedness `∀ i (h : i + 1 < a.size), a[i] ≤ a[i + 1]`.
When no sortedness proof is in scope, the scan is silently left untouched (zero runtime overhead on unsorted arrays).
When a proof is in scope, `SortedSearchLaws.worker_eq_fastFirst` replaces the `O(n)` scan with `O(log n)` non-recursive
binary search (`SortedSearchLaws.fastFirst`) and Lean's kernel checks the resulting `@f = @f._fused` equation. -/

namespace LeanNative.Driver.SortedSearch
open Lean Meta FoldFusion

def laws : String := carried% [
  SortedSearchLaws.worker_eq_fastFirst,
  SortedSearchLaws.ite_eq_ite_decide,
  SortedSearchLaws.mono_lower_u32, SortedSearchLaws.mono_upper_u32,
  SortedSearchLaws.mono_lower_u64, SortedSearchLaws.mono_upper_u64,
  SortedSearchLaws.mono_lower_i32, SortedSearchLaws.mono_upper_i32,
  SortedSearchLaws.mono_lower_i64, SortedSearchLaws.mono_upper_i64,
  SortedSearchLaws.mono_lower_nat, SortedSearchLaws.mono_upper_nat,
  SortedSearchLaws.mono_lower_int, SortedSearchLaws.mono_upper_int,
  DivisorLaws.one_add_nat]

/-- Supported ordered scalar types `(tag, monoLowerLaw, monoUpperLaw)`. -/
def ordInfo? (tyConst : Name) : Option (String × Name × Name) :=
  if tyConst == ``UInt32 then some ("UInt32", ``SortedSearchLaws.mono_lower_u32, ``SortedSearchLaws.mono_upper_u32)
  else if tyConst == ``UInt64 then some ("UInt64", ``SortedSearchLaws.mono_lower_u64, ``SortedSearchLaws.mono_upper_u64)
  else if tyConst == ``Int32 then some ("Int32", ``SortedSearchLaws.mono_lower_i32, ``SortedSearchLaws.mono_upper_i32)
  else if tyConst == ``Int64 then some ("Int64", ``SortedSearchLaws.mono_lower_i64, ``SortedSearchLaws.mono_upper_i64)
  else if tyConst == ``Nat then some ("Nat", ``SortedSearchLaws.mono_lower_nat, ``SortedSearchLaws.mono_upper_nat)
  else if tyConst == ``Int then some ("Int", ``SortedSearchLaws.mono_lower_int, ``SortedSearchLaws.mono_upper_int)
  else none

/-- True when `e` is an atomic value or a chain of non-class structure field projections of an atomic value (`x.keys`). -/
def isAtomOrProj (e : Expr) (fuel : Nat := 16) : MetaM Bool := do
  let fuel + 1 := fuel | return false
  let t := e.consumeMData
  if ← isAtom t then return true
  if let .proj _ _ s := t then return ← isAtomOrProj s fuel
  if let .const c _ := t.getAppFn then
    if let some p := (← getEnv).getProjectionFnInfo? c then
      if !p.fromClass && t.getAppNumArgs == p.numParams + 1 then
        return ← isAtomOrProj t.appArg! fuel
  return false

/-- Build `@GetElem.getElem (Array elemTy) Nat elemTy validFn inst arr i hi`. -/
def mkArrayGetElem (elemTy arr i hi : Expr) : MetaM Expr := do
  let arrTy ← mkAppM ``Array #[elemTy]
  let validFn ← withLocalDeclD `xs arrTy fun xs =>
    withLocalDeclD `idx (mkConst ``Nat) fun idx => do
      let sz ← mkAppM ``Array.size #[xs]
      mkLambdaFVars #[xs, idx] (← mkAppM ``LT.lt #[idx, sz])
  let cls := mkAppN (.const ``GetElem [0, 0, 0]) #[arrTy, mkConst ``Nat, elemTy, validFn]
  let inst ← synthInstance cls
  return mkAppN (.const ``GetElem.getElem [0, 0, 0]) #[arrTy, mkConst ``Nat, elemTy, validFn, inst, arr, i, hi]

/-- Search the local context (and single-step structure projections of local variables) for an in-scope proof of
    `∀ (i : Nat) (h : i + 1 < arr.size), arr[i] ≤ arr[i + 1]`. -/
def findSortedProof? (elemTy arr : Expr) : MetaM (Option Expr) := do
  let aSz ← mkAppM ``Array.size #[arr]
  let wantTy ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    let ip1 ← mkAppM ``HAdd.hAdd #[i, mkNatLit 1]
    let hTy ← mkAppM ``LT.lt #[ip1, aSz]
    withLocalDeclD `h hTy fun h => do
      let hi := mkApp3 (mkConst ``Nat.lt_of_succ_lt) i aSz h
      let ai ← mkArrayGetElem elemTy arr i hi
      let aip1 ← mkArrayGetElem elemTy arr ip1 h
      let leProp ← mkAppM ``LE.le #[ai, aip1]
      mkForallFVars #[i, h] leProp
  let tryCand (cand : Expr) : MetaM (Option Expr) := do
    if cand.hasLooseBVars then return none
    let ok ← try
      let cTy ← inferType cand
      if !cTy.consumeMData.isForall then pure false
      else if ← isProof cand then
        isDefEq cTy wantTy
      else pure false
    catch _ => pure false
    if ok then return some (← mkExpectedTypeHint cand wantTy) else return none
  let env ← getEnv
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let fv := mkFVar ldecl.fvarId
    if let some pf ← tryCand fv then return some pf
    let tyWhnf ← whnfR ldecl.type
    if let .const structName _ := tyWhnf.getAppFn then
      if let some sInfo := getStructureInfo? env structName then
        for fName in sInfo.fieldNames do
          let proj? ← try some <$> mkProjection fv fName catch _ => pure none
          if let some proj := proj? then
            if let some pf ← tryCand proj then return some pf
  return none

/-- Recognize and prove an `O(log n)` binary search for a recursive threshold scan `e` starting at `0`. -/
def sortedSearch? (mode : TreeWalk.Mode) (rules : Rules) (log : IO.Ref Log) (e : Expr) : MetaM (Option Hit) := do
  unless e.hasFVar && !e.hasLevelParam do return none
  let t := e.consumeMData
  let .const workerName workerLvls := t.getAppFn | return none
  let env ← getEnv
  if Silent.toolchain env workerName || !(← isRecursiveDefinition workerName) then return none
  unless ← isDefEq (← inferType t) (mkConst ``Nat) do return none
  let args := t.getAppArgs
  -- Locate the starting index argument `0 : Nat`:
  let mut idxI? : Option Nat := none
  for k in [:args.size] do
    if ← isDefEq (← inferType args[k]!) (mkConst ``Nat) then
      if ← DivisorFold.onlyFixedScalarOps args[k]! then
        if args[k]!.consumeMData.nat? == some 0 || (← isDefEq args[k]! (mkNatLit 0)) then
          idxI? := some k
  let some idxI := idxI? | return none
  for k in [:args.size] do
    if k != idxI then
      unless ← isAtomOrProj args[k]! do return none
  let some eqns ← getEqnsFor? workerName | return none
  let some eq1 := eqns[0]? | return none
  let mkArgs (jv : Expr) : Array Expr :=
    (Array.range args.size).map fun k => if k == idxI then jv else args[k]!
  -- Inspect `eq1` instantiated at `j : Nat` to see if `workerName` is a threshold scan over `arr : Array α`
  -- AND whether a sortedness proof for `arr` is in scope (if not, return `none` silently!):
  let inspected? : Option (Name × String × Name × Expr × Expr × Bool × Expr) ←
    withLocalDeclD `j (mkConst ``Nat) fun j => do
      let eqApp := mkAppN (.const eq1 workerLvls) (mkArgs j)
      let eqTy ← inferType eqApp
      let some (_, _, rhsRaw) := eqTy.eq? | return none
      let some rhsPeeled ← SegmentScan.peelFixedLets rhsRaw | return none
      unless rhsPeeled.isAppOfArity ``dite 5 do return none
      let #[_, cProp, _, _, _] := rhsPeeled.getAppArgs | return none
      let (``LT.lt, #[_, _, jLhs, szRhs]) := cProp.consumeMData.getAppFnArgs | return none
      unless jLhs.consumeMData == j && szRhs.consumeMData.isAppOfArity ``Array.size 2 do return none
      let elemTy := szRhs.consumeMData.getAppArgs[0]!
      let arr := szRhs.consumeMData.getAppArgs[1]!
      let .const tyConst _ ← whnfR elemTy | return none
      let some (tyTag, monoLower, monoUpper) := ordInfo? tyConst | return none
      if arr.containsFVar j.fvarId! then return none
      unless ← isAtomOrProj arr do return none
      -- Require an in-scope sortedness proof for `arr`!
      let some hadj ← findSortedProof? (mkConst tyConst) arr | return none
      return some (tyConst, tyTag, monoLower, monoUpper |> mkConst, arr, true, hadj)
  let some (tyConst, tyTag, monoLowerName, _unused, arr, _, hadj) := inspected? | return none
  let some (_, _, monoUpperName) := ordInfo? tyConst | return none
  let refuse (why : String) : MetaM (Option Hit) := do
    log.modify fun l => { l with left := s!"sorted-search: {why}" :: l.left }
    return none
  unless (← getEnv).contains (Carried.here ``SortedSearchLaws.worker_eq_fastFirst) do Carried.add laws
  if let some why ← rules.still? e then return ← refuse why
  -- Check raw `.letE` bindings in `workerName` / `workerName._unary`:
  let workerRawLetsOk : Bool ← (do
    let checkDeclLets (nm : Name) : MetaM Bool := do
      let some (.defnInfo di) := env.find? nm | return true
      let rec walkLets (ex : Expr) (fuel : Nat) : MetaM Bool := do
        let fuel + 1 := fuel | return false
        let ex := (← instantiateMVars ex).consumeMData
        match ex with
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
  unless workerRawLetsOk do return ← refuse "worker binds a non-fixed expression"
  let tyExpr := mkConst tyConst
  let aSz ← mkAppM ``Array.size #[arr]
  let elemFn ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    withLocalDeclD `hi (← mkAppM ``LT.lt #[i, aSz]) fun hi => do
      mkLambdaFVars #[i, hi] (← mkArrayGetElem tyExpr arr i hi)
  let workerFn ← withLocalDeclD `i (mkConst ``Nat) fun i =>
    mkLambdaFVars #[i] (mkAppN (.const workerName workerLvls) (mkArgs i))
  let fixedModArr (ex : Expr) : MetaM Bool := do
    withLocalDeclD `arrFv (← inferType arr) fun afv => do
      DivisorFold.onlyFixedScalarOps (SegmentScan.replaceExact ex arr afv)
  -- Parse `eq1` and build `hw : ∀ i, workerFn i = if h : i < a.size then (if P (a[i]'h) then i else workerFn (i + 1)) else a.size`:
  let parsed : Except String (Bool × Expr × Expr × Expr) ←
    withLocalDeclD `j (mkConst ``Nat) fun j => do
      let eqApp := mkAppN (.const eq1 workerLvls) (mkArgs j)
      let eqTy ← inferType eqApp
      let some (_, _, rhsRaw) := eqTy.eq? | return .error "unfolding theorem is not an equality"
      unless ← SegmentScan.allLetsFixed rhsRaw do return .error "worker binds a non-fixed expression"
      let some rhsPeeled ← SegmentScan.peelFixedLets rhsRaw | return .error "worker binds a non-fixed expression"
      unless rhsPeeled.isAppOfArity ``dite 5 do return .error "worker is not guarded by `i < a.size`"
      let #[_, cProp, decOuter, tLamRaw, fLamRaw] := rhsPeeled.getAppArgs | return .error "malformed dite"
      unless (← cProp.consumeMData.getAppArgs.allM fixedModArr) && (← fixedModArr decOuter) do
        return .error "guard is not `i < a.size`"
      unless ← isDefEq cProp (← mkAppM ``LT.lt #[j, aSz]) do return .error "guard is not `i < a.size`"
      let baseOk ← withLocalDeclD `hn (mkApp (mkConst ``Not) cProp) fun hn => do
        let fBody := SegmentScan.zetaAll ((mkApp fLamRaw hn).headBeta)
        if fBody.containsFVar hn.fvarId! then return false
        unless ← fixedModArr fBody do return false
        isDefEq fBody aSz
      unless baseOk do return .error "out-of-bounds base branch does not return `a.size`"
      let innerRes : Except String (Bool × Expr × Expr × Expr) ←
        withLocalDeclD `hj cProp fun hj => do
          let thenRaw := (mkApp tLamRaw hj).headBeta
          unless ← SegmentScan.allLetsFixed thenRaw do return .error "step branch binds a non-fixed expression"
          let some thenPeeled ← SegmentScan.peelFixedLets thenRaw | return .error "step branch binds a non-fixed expression"
          let thenZ := SegmentScan.zetaAll thenPeeled
          unless thenZ.isAppOfArity ``ite 5 do return .error "step branch is not `if cmp then i else w (i + 1)`"
          let #[_, cmpProp, _decCmp, brTrue, brFalse] := thenZ.getAppArgs | return .error "malformed inner ite"
          unless ← fixedModArr _decCmp do return .error "comparison instance does not match canonical scalar order"
          unless brTrue == j do return .error "true branch does not return current index `i`"
          unless brFalse.getAppFn == .const workerName workerLvls && brFalse.getAppNumArgs == args.size do
            return .error "false branch is not a recursive call"
          let rArgs := brFalse.getAppArgs
          for k in [:args.size] do
            if k != idxI then
              unless rArgs[k]! == args[k]! do return .error "invariant worker argument changes across recursion"
          let jNext := rArgs[idxI]!
          unless ← DivisorFold.onlyFixedScalarOps jNext do
            return .error "recursive index does not advance by `i + 1`"
          let jp1 ← mkAppM ``HAdd.hAdd #[j, mkNatLit 1]
          let onePj ← mkAppM ``HAdd.hAdd #[mkNatLit 1, j]
          let jComm? ←
            if ← isDefEq jNext jp1 then pure (some none)
            else if ← isDefEq jNext onePj then
              pure (some (some (mkApp (mkConst (Carried.here ``DivisorLaws.one_add_nat)) j)))
            else pure none
          let some jFix? := jComm? | return .error "recursive index does not advance by `i + 1`"
          let aj ← mkArrayGetElem tyExpr arr j hj
          -- Match `cmpProp` against `q ≤ a[j]` / `a[j] ≥ q` (lower bound) or `q < a[j]` / `a[j] > q` (upper bound):
          let matchedCmp? : Option (Bool × Expr) ← (do
            let cp := cmpProp.consumeMData
            if cp.isAppOfArity ``GE.ge 4 then
              let l := cp.getAppArgs[2]!; let r := cp.getAppArgs[3]!
              if !r.containsFVar j.fvarId! && !r.containsFVar hj.fvarId! then
                if ← fixedModArr l then
                  if ← isDefEq l aj then return some (false, r)
            if cp.isAppOfArity ``LE.le 4 then
              let l := cp.getAppArgs[2]!; let r := cp.getAppArgs[3]!
              if !l.containsFVar j.fvarId! && !l.containsFVar hj.fvarId! then
                if ← fixedModArr r then
                  if ← isDefEq r aj then return some (false, l)
            if cp.isAppOfArity ``GT.gt 4 then
              let l := cp.getAppArgs[2]!; let r := cp.getAppArgs[3]!
              if !r.containsFVar j.fvarId! && !r.containsFVar hj.fvarId! then
                if ← fixedModArr l then
                  if ← isDefEq l aj then return some (true, r)
            if cp.isAppOfArity ``LT.lt 4 then
              let l := cp.getAppArgs[2]!; let r := cp.getAppArgs[3]!
              if !l.containsFVar j.fvarId! && !l.containsFVar hj.fvarId! then
                if ← fixedModArr r then
                  if ← isDefEq r aj then return some (true, l)
            return none)
          let some (isUpper, qExpr) := matchedCmp?
            | return .error "threshold test is not `a[i] ≥ q` (`q ≤ a[i]`) or `a[i] > q` (`q < a[i]`)"
          unless ← isAtomOrProj qExpr do
            return .error "query threshold is not an atomic value"
          let predFn ← withLocalDeclD `x tyExpr fun x => do
            let prop ← if isUpper then mkAppM ``LT.lt #[qExpr, x] else mkAppM ``LE.le #[qExpr, x]
            let decP ← synthInstance (mkApp (mkConst ``Decidable) prop)
            let bTerm := mkApp2 (mkConst ``Decidable.decide) prop decP
            mkLambdaFVars #[x] bTerm
          let pAtAj := (mkApp predFn aj).headBeta
          let condBoolEq ← mkEq pAtAj (mkConst ``Bool.true)
          let decBoolEq ← synthInstance (mkApp (mkConst ``Decidable) condBoolEq)
          let recAtJp1 := (mkApp workerFn jp1).headBeta
          let targetThen := mkAppN (.const ``ite [1]) #[mkConst ``Nat, condBoolEq, decBoolEq, j, recAtJp1]
          -- Note: for `Decidable P`, `if P then j else w (j + 1)` and `if decide P = true then j else w (j + 1)`
          -- are NOT always definitionally equal (`ite` cases on `Decidable P` vs `Decidable (decide P = true)`),
          -- so prove `thenRaw = targetThen` via `Decidable.rec` / `by_cases` congruence!
          let propGoal ← if isUpper then mkAppM ``LT.lt #[qExpr, aj] else mkAppM ``LE.le #[qExpr, aj]
          unless ← isDefEq cmpProp propGoal do return .error "comparison instance does not match canonical scalar order"
          let decGoal ← synthInstance (mkApp (mkConst ``Decidable) propGoal)
          let decCmp := thenZ.getAppArgs[2]!
          let recFixPf : Expr ← match jFix? with
            | none => mkEqRefl brFalse
            | some jpf =>
              let famW ← withLocalDeclD `idxN (mkConst ``Nat) fun idxN =>
                mkLambdaFVars #[idxN] (mkApp workerFn idxN).headBeta
              mkCongrArg famW jpf
          let pfJ ←
            if jFix?.isNone then mkEqRefl thenZ
            else
              let famIte ← withLocalDeclD `fb (mkConst ``Nat) fun fb =>
                mkLambdaFVars #[fb] (mkAppN (.const ``ite [1]) #[mkConst ``Nat, cmpProp, decCmp, j, fb])
              mkCongrArg famIte recFixPf
          let hpq ← mkExpectedTypeHint (← mkEqRefl propGoal) (← mkEq cmpProp propGoal)
          let pfDec := mkAppN (.const (Carried.here ``SortedSearchLaws.ite_eq_ite_decide) [0])
            #[mkConst ``Nat, cmpProp, propGoal, hpq, decCmp, decGoal, j, recAtJp1]
          let thenEq ← mkExpectedTypeHint (← mkEqTrans pfJ pfDec) (← mkEq thenRaw targetThen)
          return .ok (isUpper, qExpr, predFn, ← mkLambdaFVars #[hj] thenEq)
      match innerRes with
      | .error why => return .error why
      | .ok (isUpper, qExpr, predFn, hThenLam) =>
        let targetThenLam ← withLocalDeclD `hj cProp fun hj => do
          let aj := (mkApp2 elemFn j hj).headBeta
          let pAtAj := (mkApp predFn aj).headBeta
          let condBoolEq ← mkEq pAtAj (mkConst ``Bool.true)
          let decBoolEq ← synthInstance (mkApp (mkConst ``Decidable) condBoolEq)
          let jp1 ← mkAppM ``HAdd.hAdd #[j, mkNatLit 1]
          let recAtJp1 := (mkApp workerFn jp1).headBeta
          mkLambdaFVars #[hj] (mkAppN (.const ``ite [1]) #[mkConst ``Nat, condBoolEq, decBoolEq, j, recAtJp1])
        let targetElseLam ← withLocalDeclD `hn (mkApp (mkConst ``Not) cProp) fun hn =>
          mkLambdaFVars #[hn] aSz
        let thenFunEq ← mkAppM ``funext #[hThenLam]
        let famDite ← withLocalDeclD `tl (← inferType targetThenLam) fun tl =>
          mkLambdaFVars #[tl] (mkAppN (.const ``dite [1]) #[mkConst ``Nat, cProp, decOuter, tl, targetElseLam])
        let diteEq ← mkCongrArg famDite thenFunEq
        let targetDite := mkAppN (.const ``dite [1]) #[mkConst ``Nat, cProp, decOuter, targetThenLam, targetElseLam]
        let fullStepEq ← mkExpectedTypeHint (← mkEqTrans eqApp diteEq) (← mkEq (mkApp workerFn j).headBeta targetDite)
        return .ok (isUpper, qExpr, predFn, ← mkLambdaFVars #[j] fullStepEq)
  match parsed with
  | .error why => return ← refuse why
  | .ok (isUpper, qExpr, predFn, hw) =>
    let given := args
    let rec mkEta (idx : Nat) (acc : Array Expr) : MetaM Expr := do
      if h : idx < args.size then
        withLocalDeclD ((`a).appendIndexAfter idx) (← inferType args[idx]) fun fv =>
          mkEta (idx + 1) (acc.push fv)
      else
        mkLambdaFVars acc (mkAppN (.const workerName workerLvls) acc)
    let loop ← instantiateMVars (← mkEta 0 #[])
    let whole ← mkLambdaFVars (((← getLCtx).sortFVarsByContextOrder (collectFVars {} loop).fvarIds).map mkFVar) loop
    if let .apart f loops := mode then
      unless loops.contains whole do return none
      let new := mkAppN (← TreeWalk.alone (← TreeWalk.fresh (f ++ `_loop)) loop) given
      return some { rule := "apart", parts := [], new, proof := ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e new) }
    Carried.compileInline ``SortedSearchLaws.fastFirst
    let monoLaw := if isUpper then monoUpperName else monoLowerName
    let hmono := mkApp3 (mkConst (Carried.here monoLaw)) arr hadj qExpr
    let new := mkAppN (.const (Carried.here ``SortedSearchLaws.fastFirst) [0]) #[tyExpr, aSz, elemFn, predFn]
    let pf0 := mkAppN (.const (Carried.here ``SortedSearchLaws.worker_eq_fastFirst) [0])
      #[tyExpr, aSz, elemFn, predFn, hmono, workerFn, hw]
    if let .walk loops := mode then loops.modify (·.push whole)
    return some {
      rule := "sorted-search"
      parts := [tyTag, if isUpper then "upper" else "lower"]
      new
      proof := ← mkExpectedTypeHint pf0 (← mkEq e new)
    }

def rewrite (mode : TreeWalk.Mode) (rules : Rules) (body : Expr) : MetaM Result := do
  let r ← everywhere (sortedSearch? mode rules) (← IO.mkRef 0) body body
  if r.found.isEmpty then return { r with new := body, proof := ← mkEqRefl body } else return r

end LeanNative.Driver.SortedSearch
