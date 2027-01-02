import LeanNative.Driver.FoldFusion
import LeanNative.Driver.DivisorFold
import LeanNative.Driver.VectorLaws
import LeanNative.Driver.TreeWalk
import LeanNative.Driver.Carried
import LeanNative.Driver.Silent

/-! # Scalar replacement (register promotion) of fixed-size `Vector α K` (`1 ≤ K ≤ 16`) round pipelines

Ordinary Lean code over small fixed-size vectors (`Vector UInt32 16` in ChaCha20, `Vector UInt64 4`/`8`, `Vector Int32 K`, etc.)
builds `#v[e_0, …, e_{K-1}]` (`Vector.mk [e_0, …].toArray rfl`), indexes `v[i]` (`Nat` or `Fin K`), updates `v.set i val`,
iterates `Nat.fold C (fun _ _ s => round s) s` (`C ≤ 24`), and combines states with `Vector.zipWith op u v`.
Without scalar replacement, every `Vector.set` executes a dynamic RC / COW check and heap array operation, keeping the `K`
words in a boxed `lean_array_object` across all round steps.

`VectorScalarize` evaluates fixed-size `Vector α K` (`1 ≤ K ≤ 16`, total unrolled scalar updates `≤ 1024`) symbolically
into `K` SSA-bound scalar expressions wrapped in `@[inline] def VectorLaws.slet`, emitting a single terminal `#v[r_0, …, r_{K-1}]`
literal at the end (or eliminating the `Vector` allocation completely when projected down to a scalar!).
Using `VectorLaws.slet` + `slet_congr` + `slet_push` + `vec_set_slet`, every scalar update is bound once without expression
duplication or kernel `whnf` blowup, and Lean's kernel checks the resulting `@f = @f._fused` equation directly. -/

namespace LeanNative.Driver.VectorScalarize
open Lean Meta FoldFusion

def laws : String := carried% [
  VectorLaws.slet, VectorLaws.slet_bind, VectorLaws.slet_congr, VectorLaws.slet_push,
  VectorLaws.eval_let_vec, VectorLaws.vec_get_nat, VectorLaws.vec_get_fin,
  VectorLaws.vec_set_list, VectorLaws.vec_set_slet, VectorLaws.vec_zipWith_list,
  VectorLaws.fold_peel_front, VectorLaws.fold_zero_eq, VectorLaws.fold_const_ignore_proof]

/-- A symbolically scalarized `Vector α K` together with an optional chain of outer `slet` scalar bindings:
    `mkTerm` represents `slet v_1 (fun x_1 => ... (Vector.mk [e_0, ..., e_{K-1}].toArray rfl))`. -/
structure SymVec where
  elemTy : Expr
  uElem : Level
  k : Nat
  /-- Build `(vecExpr, elems)` under all accumulated `slet` binders, or manipulate via continuation! -/
  term : Expr

/-- Extract `(elemTy, uElem, k)` when `ty` reduces to `Vector elemTy k` with `1 ≤ k ≤ 16`. -/
def fixedVecType? (ty : Expr) : MetaM (Option (Expr × Level × Nat)) := do
  let t ← whnfR ty
  let (``Vector, #[elemTy, nExpr]) := t.getAppFnArgs | return none
  let nWhnf ← whnf nExpr
  let some k := nWhnf.rawNatLit? | return none
  unless 1 ≤ k && k ≤ 16 do return none
  -- Restrict element type to unboxable scalar types or small value types:
  let .const c _ ← whnfR elemTy | return none
  unless [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize,
          ``Int8, ``Int16, ``Int32, ``Int64, ``ISize, ``Bool, ``Float].contains c do
    return none
  let u ← getDecLevel elemTy
  return some (elemTy, u, k)

/-- Build a Lean `List elemTy` expression `[e_0, ..., e_{k-1}]`. -/
def mkListLit (u : Level) (elemTy : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (init := mkApp (.const ``List.nil [u]) elemTy) fun x acc =>
    mkApp3 (.const ``List.cons [u]) elemTy x acc

/-- Build `Vector.mk ([e_0, ..., e_{k-1}].toArray) (Eq.refl k)`! -/
def mkCanonicalVec (u : Level) (elemTy : Expr) (k : Nat) (xs : Array Expr) : Expr :=
  let lst := mkListLit u elemTy xs
  let arr := mkApp2 (.const ``List.toArray [u]) elemTy lst
  let kExpr := mkNatLit k
  let hsz := mkApp2 (.const ``Eq.refl [1]) (mkConst ``Nat) kExpr
  mkApp4 (.const ``Vector.mk [u]) elemTy kExpr arr hsz

/-- Parse `e` as `Vector.mk ([e_0, ..., e_{k-1}].toArray) hsz`, returning `(xs, hsz)` when `xs.size == k`. -/
def parseCanonicalVec? (k : Nat) (e : Expr) : Option (Array Expr × Expr) := Id.run do
  let t := e.consumeMData
  let (``Vector.mk, #[_, _, arr, hsz]) := t.getAppFnArgs | return none
  let (``List.toArray, #[_, lst]) := arr.consumeMData.getAppFnArgs | return none
  let mut cur := lst.consumeMData
  let mut out : Array Expr := #[]
  for _ in [:k + 1] do
    if cur.isAppOfArity ``List.nil 1 then
      return if out.size == k then some (out, hsz) else none
    else if cur.isAppOfArity ``List.cons 3 then
      out := out.push cur.getAppArgs[1]!
      cur := cur.getAppArgs[2]!.consumeMData
    else
      return none
  return none

/-- Extract concrete index `0 ≤ idx < k` from either `(idx : Nat)` or `(⟨idx, _⟩ : Fin k)` or `(OfNat.ofNat idx : Fin k)`,
    verifying fixed-cost structure before any `whnf` reduction. -/
def concreteIndex? (k : Nat) (idxExpr : Expr) : MetaM (Option Nat) := do
  let env ← getEnv
  if idxExpr.hasFVar then return none
  unless idxExpr.getUsedConstants.all (fun c => Silent.toolchain env c || (env.find? c).any (· matches .thmInfo _)) do
    return none
  let idxStructureOk ← (do
    if ← DivisorFold.onlyFixedScalarOps idxExpr then return true
    -- Also allow closed `@OfNat.ofNat (Fin k) lit Fin.instOfNat` numerals whose type parameter is `Fin k`:
    let ic0 := idxExpr.consumeMData
    let ic := if ic0.isAppOfArity ``Fin.val 2 then ic0.getAppArgs[1]!.consumeMData else ic0
    if ic.isAppOfArity ``OfNat.ofNat 3 then
      return ic.getAppArgs[1]!.consumeMData.rawNatLit?.isSome && (← Silent.still? [] ic).isNone
    if ic.isAppOfArity ``Fin.mk 3 then
      return (← DivisorFold.onlyFixedScalarOps ic.getAppArgs[1]!) && (← Silent.still? [] ic).isNone
    return false)
  unless idxStructureOk do
    return none
  let t ← whnf idxExpr
  if let some n := t.rawNatLit? then
    return if n < k then some n else none
  if t.isAppOfArity ``Fin.mk 3 then
    let v ← whnf t.getAppArgs[1]!
    if let some n := v.rawNatLit? then
      return if n < k then some n else none
  return none

/-- True when `v` is already an SSA scalar variable or verified closed toolchain numeral literal (needing no `slet` / `let` wrapper). -/
def isTrivialVecElem (v : Expr) : MetaM Bool := do
  let c := v.consumeMData
  if c.isFVar || c.rawNatLit?.isSome then return true
  if c.hasFVar || c.hasLooseBVars then return false
  let env ← getEnv
  if c.isAppOfArity ``OfNat.ofNat 3 && c.getAppArgs[1]!.consumeMData.rawNatLit?.isSome then
    let constsOk := c.getUsedConstants.all fun nm =>
      Silent.toolchain env nm || (env.find? nm).any (· matches .thmInfo _)
    return constsOk && (← Silent.still? [] c).isNone
  if c.isAppOfArity ``Fin.mk 3 && c.getAppArgs[1]!.consumeMData.rawNatLit?.isSome then
    return (← DivisorFold.onlyFixedScalarOps c.getAppArgs[0]!)
  return false

/-- Beta-apply `fnBody` to `args` safely: erased arguments, atomic variables, and verified closed toolchain literals
    are substituted directly, while non-trivial fixed-size `Vector` or fixed-cost scalar arguments are bound once via `.letE`
    (never duplicating, dropping, or sinking non-trivial argument expressions into closures or loops). -/
def safeBetaVec? (fnBody : Expr) (args : List Expr) : MetaM (Option Expr) := do
  match args with
  | [] => return some fnBody
  | a :: rest =>
    match fnBody.consumeMData with
    | .lam nm ty b _ =>
      if (← DivisorFold.isErased a) || (← isAtom a) || (← isTrivialVecElem a) then
        safeBetaVec? (b.instantiate1 a) rest
      else
        let argOk ← (do
          if (← fixedVecType? (← inferType a)).isSome then return true
          DivisorFold.onlyFixedScalarOps a)
        unless argOk do return none
        withLocalDeclD nm ty fun fv => do
          let some sub ← safeBetaVec? (b.instantiate1 fv) rest | return none
          return some (Expr.letE nm ty a (sub.abstract #[fv]) false)
    | other => return some (mkAppN other (a :: rest).toArray)

/-- Bounded non-recursive user helper unfolding (e.g., `initial`, `quarter`, `doubleRound`, `rotl`, `keyByte`), zero `partial`.
    Respects `@[noinline]`, and when `requireFixedBody = true` (in `normScalar`) unfolds only fixed-cost scalar helpers (never loops). -/
def unfoldUserNonRec? (e : Expr) (requireFixedBody : Bool := false) : MetaM (Option Expr) := do
  let t := e.consumeMData
  let .const fn us := t.getAppFn | return none
  let env ← getEnv
  if Silent.toolchain env fn || (← isRecursiveDefinition fn) then return none
  if Compiler.getInlineAttribute? env fn == some .noinline then return none
  let some (.defnInfo info) := env.find? fn | return none
  if requireFixedBody then
    let bodyFixed ← lambdaTelescope info.value fun _ fnBody => DivisorFold.onlyFixedScalarOps fnBody
    unless bodyFixed do return none
  safeBetaVec? (info.value.instantiateLevelParams info.levelParams us) t.getAppArgs.toList

/-- Push a context `ctx : vecTy → ρ` (where `∀ x, f x` transforms the terminal `Vector.mk`) through a chain of `VectorLaws.slet`
    wrappers, producing `(newTerm, proof : ctx sletTerm = newTerm)` with zero unfolding of `slet` values! -/
def overSletVec (uElem uRes : Level) (elemTy resTy : Expr) (k : Nat)
    (sletTerm : Expr) (ctxFn : Expr)
    (onLeaf : Array Expr → Expr → MetaM (Expr × Expr))
    (fuel : Nat := 1100) : MetaM (Option (Expr × Expr)) := do
  let fuel + 1 := fuel | return none
  let vecTy := mkApp2 (.const ``Vector [uElem]) elemTy (mkNatLit k)
  let sClean := sletTerm.consumeMData
  let sletName := Carried.here ``VectorLaws.slet
  if sClean.isAppOfArity sletName 4 then
    let #[valTy, _, val, restLam] := sClean.getAppArgs | return none
    let uVal ← getDecLevel valTy
    -- `VectorLaws.slet_push val restLam ctxFn : ctxFn (slet val restLam) = slet val (fun x => ctxFn (restLam x))`
    let pushPf := mkAppN (.const (Carried.here ``VectorLaws.slet_push) [uVal, uElem, uRes])
      #[valTy, vecTy, resTy, val, restLam, ctxFn]
    let some (innerNewLam, innerCongr) ← withLocalDeclD `sv valTy fun sv => do
      let restAt := (mkApp restLam sv).headBeta
      let some (subTerm, subPf) ← overSletVec uElem uRes elemTy resTy k restAt ctxFn onLeaf fuel | return none
      let f1 ← mkLambdaFVars #[sv] (mkApp ctxFn restAt).headBeta
      let f2 ← mkLambdaFVars #[sv] subTerm
      let hf ← mkLambdaFVars #[sv] subPf
      let cPf := mkAppN (.const (Carried.here ``VectorLaws.slet_congr) [uVal, uRes]) #[valTy, resTy, val, f1, f2, hf]
      return some (f2, cPf)
      | return none
    let outTerm := mkAppN (.const sletName [uVal, uRes]) #[valTy, resTy, val, innerNewLam]
    return some (outTerm, ← mkEqTrans pushPf innerCongr)
  else if let some (xs, hsz) := parseCanonicalVec? k sClean then
    onLeaf xs hsz
  else
    return none

mutual

/-- Symbolically evaluate a scalar expression `e` that may contain fixed-size `Vector` reads `v[idx]` (Nat or Fin),
    replacing `v[idx]` with the corresponding SSA scalar variable when `v` is a canonical `Vector.mk`, or recursing into
    scalar arithmetic! Returns `(e', proof? : Option (e = e'))` (`none` means `e' == e` with `rfl`). -/
def normScalar (budget : IO.Ref Nat) (e : Expr) (fuel : Nat) : MetaM (Option (Expr × Option Expr)) := do
  let fuel + 1 := fuel | return none
  let e ← instantiateMVars e
  if ← DivisorFold.isErased e then return some (e, none)
  let t := e.consumeMData
  -- Case 1: `GetElem.getElem` on `Vector α k` (`Nat` or `Fin k` index)!
  if t.isAppOfArity ``GetElem.getElem 8 then
    let #[collTy, idxTy, elemTy, _, getInst, vecExpr, idxExpr, validPf] := t.getAppArgs | return none
    if let some (_, uElem, k) ← fixedVecType? collTy then
      let env ← getEnv
      let instClean := getInst.consumeMData
      let instHeadOk := match instClean.getAppFn with
        | .const hd _ => Silent.toolchain env hd && hd != ``GetElem.mk
        | _ => false
      let instOk ← if !instHeadOk || instClean.hasFVar || instClean.hasLooseBVars then pure false else
        Option.isNone <$> Silent.still? [] instClean
      if instOk then
        if let some idx ← concreteIndex? k idxExpr then
        -- Always evaluate `vecExpr` through `evalVec?` so all `k` elements are validated and bound via `slet`:
        let vecRes? ← evalVec? budget elemTy uElem k vecExpr fuel
        if let some (vNorm, vPf) := vecRes? then
          -- Push `fun v => v[idxExpr]'validPf` over `vNorm`:
          let vecTy := mkApp2 (.const ``Vector [uElem]) elemTy (mkNatLit k)
          let ctxFn ← withLocalDeclD `vv vecTy fun vv => do
            let g := mkAppN t.getAppFn #[collTy, idxTy, elemTy, t.getAppArgs[3]!, t.getAppArgs[4]!, vv, idxExpr, validPf]
            mkLambdaFVars #[vv] g
          let step1Pf ← mkCongrArg ctxFn vPf
          let idxWhnf ← whnfR idxTy
          let isNatIdx := idxWhnf.isConstOf ``Nat
          let isFinIdx := idxWhnf.isAppOfArity ``Fin 1
          if isNatIdx || isFinIdx then
            let pushed? ← overSletVec uElem uElem elemTy elemTy k vNorm ctxFn fun xs hsz => do
              let lst := mkListLit uElem elemTy xs
              let kLit := mkNatLit k
              let hlenTy ← mkAppM ``LT.lt #[mkNatLit idx, mkNatLit k]
              let hlenPf ← mkDecideProof hlenTy
              let chosen := xs[idx]!
              if isNatIdx then
                let getPf := mkAppN (.const (Carried.here ``VectorLaws.vec_get_nat) [uElem])
                  #[elemTy, kLit, lst, hsz, idxExpr, validPf, hlenPf]
                let leafLhs := (mkApp ctxFn (mkApp4 (.const ``Vector.mk [uElem]) elemTy kLit
                  (mkApp2 (.const ``List.toArray [uElem]) elemTy lst) hsz)).headBeta
                return (chosen, ← mkExpectedTypeHint getPf (← mkEq leafLhs chosen))
              else
                let getPf := mkAppN (.const (Carried.here ``VectorLaws.vec_get_fin) [uElem])
                  #[elemTy, kLit, lst, hsz, idxExpr, hlenPf]
                let leafLhs := (mkApp ctxFn (mkApp4 (.const ``Vector.mk [uElem]) elemTy kLit
                  (mkApp2 (.const ``List.toArray [uElem]) elemTy lst) hsz)).headBeta
                return (chosen, ← mkExpectedTypeHint getPf (← mkEq leafLhs chosen))
            if let some (resScalar, pf2) := pushed? then
              return some (resScalar, some (← mkEqTrans step1Pf pf2))
    -- Otherwise fall through to normal `.app` normalization (e.g., `k[0]` on input parameter `k : Vector UInt32 8`)!
  -- Case 2: `.letE nm ty val body` where `ty` is a fixed `Vector α k`!
  if let .letE nm ty val body _ := t then
    if let some (vElemTy, uVElem, vk) ← fixedVecType? ty then
      if let some (vNorm, vPf) ← evalVec? budget vElemTy uVElem vk val fuel then
        let resTy ← inferType t
        let uRes ← getDecLevel resTy
        let vecTy := mkApp2 (.const ``Vector [uVElem]) vElemTy (mkNatLit vk)
        let ctxFn ← withLocalDeclD nm ty fun s => mkLambdaFVars #[s] (body.instantiate1 s)
        let pfLet := mkAppN (.const (Carried.here ``VectorLaws.eval_let_vec) [uVElem, uRes])
          #[vecTy, resTy, val, vNorm, vPf, ctxFn]
        let pushed? ← overSletVec uVElem uRes vElemTy resTy vk vNorm ctxFn fun xs hsz => do
          let leafVec := mkApp4 (.const ``Vector.mk [uVElem]) vElemTy (mkNatLit vk)
            (mkApp2 (.const ``List.toArray [uVElem]) vElemTy (mkListLit uVElem vElemTy xs)) hsz
          let leafBody := (mkApp ctxFn leafVec).headBeta
          let some (bNorm, bPf?) ← normScalar budget leafBody fuel | return (leafBody, ← mkEqRefl leafBody)
          match bPf? with
          | none => return (bNorm, ← mkEqRefl leafBody)
          | some bpf => return (bNorm, bpf)
        if let some (finalTerm, pfPush) := pushed? then
          return some (finalTerm, some (← mkEqTrans pfLet pfPush))
    -- Scalar `let`: normalize `val` and `body`:
    let some (val', vPf?) ← normScalar budget val fuel | return none
    return ← withLocalDeclD nm ty fun x => do
      let bInst := body.instantiate1 x
      let some (b', bPf?) ← normScalar budget bInst fuel | return none
      if vPf?.isNone && bPf?.isNone then
        return some (e, none)
      let newLet := Expr.letE nm ty val' (b'.abstract #[x]) false
      -- Since `let x := val; b` is defEq to `b[x := val]`, build congruence via `let` -> `app`:
      let fn1 ← mkLambdaFVars #[x] bInst
      let hfn ← match bPf? with
        | none => mkEqRefl fn1
        | some bpf => mkAppM ``funext #[← mkLambdaFVars #[x] bpf]
      let hv ← match vPf? with | none => mkEqRefl val | some vp => pure vp
      let eqApp ← mkCongr hfn hv
      return some (newLet, some (← mkExpectedTypeHint eqApp (← mkEq e newLet)))
  -- Case 2b: `.lam` closure (e.g. `Nat.fold m (fun _ _ acc => acc + v[0]) 0`): simplify canonical vector reads inside!
  if let .lam x ty b bi := t then
    return ← withLocalDecl x bi ty fun fv => do
      let bInst := b.instantiate1 fv
      let some (b', bPf?) ← normScalar budget bInst fuel | return none
      match bPf? with
      | none => return some (e, none)
      | some bpf =>
        let newLam ← mkLambdaFVars #[fv] b'
        let lamPf ← mkAppM ``funext #[← mkLambdaFVars #[fv] bpf]
        return some (newLam, some (← mkExpectedTypeHint lamPf (← mkEq e newLam)))
  -- Case 3: Call-by-value `.app` argument normalization first, followed by fixed-cost non-recursive scalar helper unfolding:
  if !t.isApp then return some (e, none)
  let fn := t.getAppFn
  let args := t.getAppArgs
  let mut changed := false
  let mut newArgs : Array Expr := Array.mkEmpty args.size
  let mut argPfs : Array (Option Expr) := Array.mkEmpty args.size
  for a in args do
    if ← DivisorFold.isErased a then
      newArgs := newArgs.push a
      argPfs := argPfs.push none
    else
      let some (a', apf?) ← normScalar budget a fuel | return none
      if apf?.isSome then changed := true
      newArgs := newArgs.push a'
      argPfs := argPfs.push apf?
  let (outExpr, argsPf?) : (Expr × Option Expr) ←
    if !changed then
      pure (t, none)
    else do
      -- Assemble congruence proof step-by-step for non-dependent / erased-proof applications:
      let mut curFn := fn
      let mut curPf ← mkEqRefl fn
      let mut ok := true
      for idx in [:args.size] do
        if ok then
          let aOld := args[idx]!
          match argPfs[idx]! with
          | none =>
            if curFn == fn && idx == 0 then
              curFn := mkApp fn aOld
              curPf ← mkEqRefl curFn
            else
              if ← isDefEq (mkApp curFn aOld) (mkApp (mkAppN fn (newArgs.extract 0 idx)) aOld) then
                let lhsPart := mkAppN fn (args.extract 0 (idx + 1))
                let rhsPart := mkAppN fn (newArgs.extract 0 (idx + 1))
                if ← isDefEq lhsPart rhsPart then
                  curPf ← mkEqRefl lhsPart
                else
                  curPf ← mkCongrFun curPf aOld
              else
                ok := false
          | some apf =>
            curPf ← mkCongr curPf apf
          curFn := mkAppN fn (newArgs.extract 0 (idx + 1))
      if !ok then return none
      let oe := mkAppN fn newArgs
      pure (oe, some (← mkExpectedTypeHint curPf (← mkEq e oe)))
  if let some unf ← unfoldUserNonRec? outExpr (requireFixedBody := true) then
    let some (unf', uPf?) ← normScalar budget unf fuel | return none
    let step2Pf ← match uPf? with
      | none => mkExpectedTypeHint (← mkEqRefl unf') (← mkEq outExpr unf')
      | some upf => mkExpectedTypeHint upf (← mkEq outExpr unf')
    let totalPf ← match argsPf? with
      | none => mkExpectedTypeHint step2Pf (← mkEq e unf')
      | some ap => mkExpectedTypeHint (← mkEqTrans ap step2Pf) (← mkEq e unf')
    return some (unf', some totalPf)
  return some (if changed then outExpr else e, argsPf?)

/-- Symbolically evaluate a `Vector elemTy k`-valued expression `e` into an `slet`-wrapped canonical `Vector.mk`
    and return `(sletVecTerm, proof : e = sletVecTerm)`. -/
def evalVec? (budget : IO.Ref Nat) (elemTy : Expr) (uElem : Level) (k : Nat) (e : Expr) (fuel : Nat) :
    MetaM (Option (Expr × Expr)) := do
  let fuel + 1 := fuel | return none
  let rem ← budget.get
  if rem == 0 then return none
  let e ← instantiateMVars e
  let t := e.consumeMData
  let vecTy := mkApp2 (.const ``Vector [uElem]) elemTy (mkNatLit k)
  let sletName := Carried.here ``VectorLaws.slet
  -- 1. Already a canonical `#v[e_0, ..., e_{k-1}]` (`Vector.mk [..].toArray hsz`):
  if let some (xs, _hsz) := parseCanonicalVec? k t then
    -- Normalize each scalar element `xs[j]` and bind non-atomic elements via `slet` so subsequent reads never duplicate work!
    let mut normXs : Array Expr := Array.mkEmpty k
    let mut elemEqs : Array (Option Expr) := Array.mkEmpty k
    let mut anyElemChanged := false
    for x in xs do
      let some (x', xpf?) ← normScalar budget x fuel | return none
      unless ← DivisorFold.onlyFixedScalarOps x' do return none
      if xpf?.isSome then anyElemChanged := true
      normXs := normXs.push x'
      elemEqs := elemEqs.push xpf?
    let canonTerm := mkCanonicalVec uElem elemTy k normXs
    let pfCanon ←
      if !anyElemChanged && (← isDefEq e canonTerm) then
        mkExpectedTypeHint (← mkEqRefl canonTerm) (← mkEq e canonTerm)
      else do
        -- Build congruence across `List.cons`:
        let nilE := mkApp (.const ``List.nil [uElem]) elemTy
        let mut lstPf ← mkEqRefl nilE
        for idx in [:k] do
          let rIdx := k - 1 - idx
          let xOld := xs[rIdx]!
          let xPf ← match elemEqs[rIdx]! with | some p => pure p | none => mkEqRefl xOld
          let consHead := mkApp (.const ``List.cons [uElem]) elemTy
          let p1 ← mkCongrArg consHead xPf
          lstPf ← mkCongr p1 lstPf
        let famVec ← withLocalDeclD `l (mkApp (.const ``List [uElem]) elemTy) fun l => do
          -- Need fixed length: easier to prove `mkCanonicalVec xs = mkCanonicalVec normXs` via `congrArg` on `k`-arg constructor function!
          pure l
        let _ := famVec
        -- Build `mkVecFn : elemTy → ... → elemTy → Vector elemTy k` with structural recursion on `rem : Nat`:
        let rec buildFn (rem : Nat) (fvars : Array Expr) : MetaM Expr := do
          match rem with
          | 0 => mkLambdaFVars fvars (mkCanonicalVec uElem elemTy k fvars)
          | rem + 1 =>
            withLocalDeclD ((`x).appendIndexAfter (k - 1 - rem)) elemTy fun xj =>
              buildFn rem (fvars.push xj)
        let vecMaker ← buildFn k #[]
        let mut cPf ← mkEqRefl vecMaker
        for j in [:k] do
          let xPf ← match elemEqs[j]! with | some p => pure p | none => mkEqRefl xs[j]!
          cPf ← mkCongr cPf xPf
        mkExpectedTypeHint cPf (← mkEq e canonTerm)
    -- Bind every non-trivial element `normXs[j]` via `VectorLaws.slet` once up front so subsequent reads (including inside loops)
    -- never duplicate or sink element computation!
    let rec bindNonTrivial (j : Nat) (curXs : Array Expr) : MetaM (Expr × Expr) := do
      if h : j < curXs.size then
        let xj := curXs[j]
        if ← isTrivialVecElem xj then
          bindNonTrivial (j + 1) curXs
        else
          withLocalDeclD ((`ve).appendIndexAfter j) elemTy fun fv => do
            let subXs := curXs.set! j fv
            let (subTerm, subPf) ← bindNonTrivial (j + 1) subXs
            let curCanon := mkCanonicalVec uElem elemTy k curXs
            let fOld ← mkLambdaFVars #[fv] (mkCanonicalVec uElem elemTy k subXs)
            let fNew ← mkLambdaFVars #[fv] subTerm
            let hf ← mkLambdaFVars #[fv] subPf
            let pBind := mkAppN (.const (Carried.here ``VectorLaws.slet_bind) [uElem, uElem]) #[elemTy, vecTy, xj, fOld]
            let pCongr := mkAppN (.const (Carried.here ``VectorLaws.slet_congr) [uElem, uElem]) #[elemTy, vecTy, xj, fOld, fNew, hf]
            let out := mkAppN (.const sletName [uElem, uElem]) #[elemTy, vecTy, xj, fNew]
            let pf ← mkExpectedTypeHint (← mkEqTrans pBind pCongr) (← mkEq curCanon out)
            return (out, pf)
      else
        let leaf := mkCanonicalVec uElem elemTy k curXs
        return (leaf, ← mkEqRefl leaf)
    let (boundTerm, pfBind) ← bindNonTrivial 0 normXs
    return some (boundTerm, ← mkExpectedTypeHint (← mkEqTrans pfCanon pfBind) (← mkEq e boundTerm))

  -- 2. `.letE nm ty val body`:
  if let .letE nm ty val body _ := t then
    if let some (vElemTy, uVElem, vk) ← fixedVecType? ty then
      let some (vNorm, vPf) ← evalVec? budget vElemTy uVElem vk val fuel | return none
      let vVecTy := mkApp2 (.const ``Vector [uVElem]) vElemTy (mkNatLit vk)
      let ctxFn ← withLocalDeclD nm ty fun s => mkLambdaFVars #[s] (body.instantiate1 s)
      let pfLet := mkAppN (.const (Carried.here ``VectorLaws.eval_let_vec) [uVElem, uElem])
        #[vVecTy, vecTy, val, vNorm, vPf, ctxFn]
      let some (pushedTerm, pfPush) ← overSletVec uVElem uElem vElemTy vecTy vk vNorm ctxFn (fun xs hsz => do
        let leafVec := mkApp4 (.const ``Vector.mk [uVElem]) vElemTy (mkNatLit vk)
          (mkApp2 (.const ``List.toArray [uVElem]) vElemTy (mkListLit uVElem vElemTy xs)) hsz
        let leafBody := (mkApp ctxFn leafVec).headBeta
        let some (bNorm, bPf) ← evalVec? budget elemTy uElem k leafBody fuel
          | return (leafBody, ← mkEqRefl leafBody)
        return (bNorm, bPf))
        | return none
      if !(← isDefEq (← inferType pfPush) (← mkEq (mkApp ctxFn vNorm).headBeta pushedTerm)) then return none
      let fullPf ← mkExpectedTypeHint (← mkEqTrans pfLet pfPush) (← mkEq e pushedTerm)
      -- Ensure `pushedTerm` actually reduced to an `slet` / `Vector.mk` chain:
      let checkOk ← overSletVec uElem uElem elemTy vecTy k pushedTerm (← withLocalDeclD `z vecTy fun z => mkLambdaFVars #[z] z)
        fun _ _ => return (pushedTerm, ← mkEqRefl pushedTerm)
      unless checkOk.isSome do return none
      return some (pushedTerm, fullPf)
    else
      -- Scalar `let nm : ty := val; body`: normalize `val` and wrap in `VectorLaws.slet`!
      let some (val', vPf?) ← normScalar budget val fuel | return none
      unless ← DivisorFold.onlyFixedScalarOps val' do return none
      let uVal ← getDecLevel ty
      return ← withLocalDeclD nm ty fun x => do
        let bInst := body.instantiate1 x
        let some (bNorm, bPf) ← evalVec? budget elemTy uElem k bInst fuel | return none
        let fOld ← mkLambdaFVars #[x] bInst
        let fNew ← mkLambdaFVars #[x] bNorm
        -- `e` is defEq to `fOld val`; bridge `fOld val = fOld val' = slet val' fOld = slet val' fNew`:
        let pVal ← match vPf? with
          | none => mkEqRefl (mkApp fOld val)
          | some vp => mkCongrArg fOld vp
        let pBind := mkAppN (.const (Carried.here ``VectorLaws.slet_bind) [uVal, uElem]) #[ty, vecTy, val', fOld]
        let hf ← mkLambdaFVars #[x] bPf
        let pCongr := mkAppN (.const (Carried.here ``VectorLaws.slet_congr) [uVal, uElem]) #[ty, vecTy, val', fOld, fNew, hf]
        let outTerm := mkAppN (.const sletName [uVal, uElem]) #[ty, vecTy, val', fNew]
        let full ← mkExpectedTypeHint (← mkEqTrans pVal (← mkEqTrans pBind pCongr)) (← mkEq e outTerm)
        return some (outTerm, full)

  -- 3. `Vector.set` (`Vector.set v i val hi` or `@Vector.set α n v i val hi`):
  if t.isAppOf ``Vector.set then
    let args := t.getAppArgs
    -- In Lean 4.37.1, `Vector.set` has signature `@Vector.set : {α : Type u} → {n : Nat} → Vector α n → (i : Nat) → α → (hi : ...) → Vector α n` (6 args)
    -- or `Vector.setIfInBounds` / `Fin` coercions (`Fin.val d`). Check exact arity 6:
    if args.size == 6 then
      let vecArg := args[2]!
      let idxArg := args[3]!
      let valArg := args[4]!
      let hiArg := args[5]!
      let some idx ← concreteIndex? k idxArg | return none
      if (← budget.get) == 0 then return none
      budget.modify (· - 1)
      let some (vNorm, vPf) ← evalVec? budget elemTy uElem k vecArg fuel | return none
      let ctxSet ← withLocalDeclD `vv vecTy fun vv => do
        let sApp := mkAppN t.getAppFn #[args[0]!, args[1]!, vv, idxArg, valArg, hiArg]
        mkLambdaFVars #[vv] sApp
      let pf1 ← mkCongrArg ctxSet vPf
      let leafOkRef ← IO.mkRef true
      let pushed? ← overSletVec uElem uElem elemTy vecTy k vNorm ctxSet fun xs hsz => do
        let leafVec := mkApp4 (.const ``Vector.mk [uElem]) elemTy (mkNatLit k)
          (mkApp2 (.const ``List.toArray [uElem]) elemTy (mkListLit uElem elemTy xs)) hsz
        let leafLhs := (mkApp ctxSet leafVec).headBeta
        -- Normalize `valArg` under the current context:
        let some (valNorm, valPf?) ← normScalar budget valArg fuel | do leafOkRef.set false; return (leafLhs, ← mkEqRefl leafLhs)
        unless ← DivisorFold.onlyFixedScalarOps valNorm do leafOkRef.set false; return (leafLhs, ← mkEqRefl leafLhs)
        let kLit := mkNatLit k
        let lst := mkListLit uElem elemTy xs
        let mkUpd ← withLocalDeclD `y elemTy fun y => do
          let updXs := xs.set! idx y
          mkLambdaFVars #[y] (mkListLit uElem elemTy updXs)
        let hupd ← withLocalDeclD `y elemTy fun y => do
          let updLst := (mkApp mkUpd y).headBeta
          mkLambdaFVars #[y] (← mkEqRefl updLst)
        let hupdsz ← withLocalDeclD `y elemTy fun _y =>
          mkLambdaFVars #[_y] (mkApp2 (.const ``Eq.refl [1]) (mkConst ``Nat) kLit)
        let setValPf : Expr ← match valPf? with
          | none => mkEqRefl leafLhs
          | some vpf =>
            let famV ← withLocalDeclD `vy elemTy fun vy =>
              mkLambdaFVars #[vy] (mkAppN t.getAppFn #[args[0]!, args[1]!, leafVec, idxArg, vy, hiArg])
            mkCongrArg famV vpf
        let sletSetPf := mkAppN (.const (Carried.here ``VectorLaws.vec_set_slet) [uElem])
          #[elemTy, kLit, lst, hsz, idxArg, valNorm, hiArg, mkUpd, hupd, hupdsz]
        let contLam ← withLocalDeclD `y elemTy fun y => do
          let updXs := xs.set! idx y
          mkLambdaFVars #[y] (mkCanonicalVec uElem elemTy k updXs)
        let outLeaf := mkAppN (.const sletName [uElem, uElem]) #[elemTy, vecTy, valNorm, contLam]
        let totalLeaf ← mkExpectedTypeHint (← mkEqTrans setValPf sletSetPf) (← mkEq leafLhs outLeaf)
        return (outLeaf, totalLeaf)
      if !(← leafOkRef.get) then return none
      let some (finalTerm, pf2) := pushed? | return none
      return some (finalTerm, ← mkExpectedTypeHint (← mkEqTrans pf1 pf2) (← mkEq e finalTerm))

  -- 4. `Vector.zipWith` (`@Vector.zipWith α β γ n op v1 v2`, 7 args):
  if t.isAppOfArity ``Vector.zipWith 7 then
    let #[tyA, tyB, _tyC, _nE, opFn, v1, v2] := t.getAppArgs | return none
    unless ← DivisorFold.stepClosureAtomicArgs opFn do return none
    let some (_, uA, kA) ← fixedVecType? (← inferType v1) | return none
    let some (_, uB, kB) ← fixedVecType? (← inferType v2) | return none
    unless kA == k && kB == k do return none
    if (← budget.get) < k then return none
    budget.modify (· - k)
    let some (v1Norm, v1Pf) ← evalVec? budget tyA uA k v1 fuel | return none
    let some (v2Norm, v2Pf) ← evalVec? budget tyB uB k v2 fuel | return none
    let v1Ty := mkApp2 (.const ``Vector [uA]) tyA (mkNatLit k)
    let v2Ty := mkApp2 (.const ``Vector [uB]) tyB (mkNatLit k)
    let ctx1 ← withLocalDeclD `u1 v1Ty fun u1 =>
      mkLambdaFVars #[u1] (mkAppN t.getAppFn #[tyA, tyB, elemTy, mkNatLit k, opFn, u1, v2Norm])
    let pCongr12 ← (do
      let fBoth ← withLocalDeclD `u1 v1Ty fun u1 =>
        withLocalDeclD `u2 v2Ty fun u2 =>
          mkLambdaFVars #[u1, u2] (mkAppN t.getAppFn #[tyA, tyB, elemTy, mkNatLit k, opFn, u1, u2])
      let p1 ← mkCongrArg fBoth v1Pf
      mkCongr p1 v2Pf)
    let zipOkRef ← IO.mkRef true
    let pushed1? ← overSletVec uA uElem tyA vecTy k v1Norm ctx1 fun xs1 ha => do
      let leaf1 := mkApp4 (.const ``Vector.mk [uA]) tyA (mkNatLit k)
        (mkApp2 (.const ``List.toArray [uA]) tyA (mkListLit uA tyA xs1)) ha
      let ctx2 ← withLocalDeclD `u2 v2Ty fun u2 =>
        mkLambdaFVars #[u2] (mkAppN t.getAppFn #[tyA, tyB, elemTy, mkNatLit k, opFn, leaf1, u2])
      let pushed2? ← overSletVec uB uElem tyB vecTy k v2Norm ctx2 fun xs2 hb => do
        let leaf2 := mkApp4 (.const ``Vector.mk [uB]) tyB (mkNatLit k)
          (mkApp2 (.const ``List.toArray [uB]) tyB (mkListLit uB tyB xs2)) hb
        let leafLhs := (mkApp ctx2 leaf2).headBeta
        let mut cs : Array Expr := Array.mkEmpty k
        for j in [:k] do
          let cj := (mkApp2 opFn xs1[j]! xs2[j]!).headBeta
          unless ← DivisorFold.onlyFixedScalarOps cj do zipOkRef.set false
          cs := cs.push cj
        let lstA := mkListLit uA tyA xs1
        let lstB := mkListLit uB tyB xs2
        let lstC := mkListLit uElem elemTy cs
        let kLit := mkNatLit k
        let hc := mkApp2 (.const ``Eq.refl [1]) (mkConst ``Nat) kLit
        let hzip ← mkEqRefl lstC
        let zPf := mkAppN (.const (Carried.here ``VectorLaws.vec_zipWith_list) [uA, uB, uElem])
          #[tyA, tyB, elemTy, kLit, opFn, lstA, lstB, lstC, ha, hb, hc, hzip]
        let outVec := mkCanonicalVec uElem elemTy k cs
        let zPfChecked ← mkExpectedTypeHint zPf (← mkEq leafLhs outVec)
        -- Pass `outVec` through `evalVec?` Case 1 so every non-trivial `zipWith` element is bound once via `VectorLaws.slet`
        -- (never duplicated or sunk into downstream loops/closures):
        let some (boundVec, outPf) ← evalVec? budget elemTy uElem k outVec fuel
          | do zipOkRef.set false; return (outVec, zPfChecked)
        return (boundVec, ← mkExpectedTypeHint (← mkEqTrans zPfChecked outPf) (← mkEq leafLhs boundVec))
      match pushed2? with
      | some res => return res
      | none => zipOkRef.set false; return ((mkApp ctx1 leaf1).headBeta, ← mkEqRefl (mkApp ctx1 leaf1).headBeta)
    if !(← zipOkRef.get) then return none
    let some (finalTerm, pfPush) := pushed1? | return none
    return some (finalTerm, ← mkExpectedTypeHint (← mkEqTrans pCongr12 pfPush) (← mkEq e finalTerm))

  -- 5. Constant-bounded `Nat.fold C step init` (`0 ≤ C ≤ 24`) over `Vector elemTy k`:
  if t.isAppOfArity ``Nat.fold 4 then
    let #[foldTy, bndExpr, step3, initVec] := t.getAppArgs | return none
    unless ← isDefEq foldTy vecTy do return none
    unless ← DivisorFold.onlyFixedScalarOps bndExpr do return none
    let bndWhnf ← whnf bndExpr
    let some cRounds := bndWhnf.rawNatLit? | return none
    unless cRounds ≤ 24 do return none
    let some (initNorm, initPf) ← evalVec? budget elemTy uElem k initVec fuel | return none
    if cRounds == 0 then
      let p0 := mkApp3 (.const (Carried.here ``VectorLaws.fold_zero_eq) [uElem]) vecTy step3 initVec
      return some (initNorm, ← mkExpectedTypeHint (← mkEqTrans p0 initPf) (← mkEq e initNorm))
    -- Check that `step3 i hi s` ignores `hi` so we can use `fold_const_ignore_proof` + `fold_peel_front`:
    let gFn? ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      withLocalDeclD `hi (← mkAppM ``LT.lt #[i, mkNatLit cRounds]) fun hi =>
      withLocalDeclD `s vecTy fun s => do
        let body := (mkAppN step3 #[i, hi, s]).headBeta
        if body.containsFVar hi.fvarId! then return none
        return some (← mkLambdaFVars #[i, s] body)
    let some gFn := gFn? | return none
    let hstepIgnore ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      withLocalDeclD `hi (← mkAppM ``LT.lt #[i, mkNatLit cRounds]) fun hi =>
      withLocalDeclD `s vecTy fun s => do
        let reflS ← mkEqRefl (mkAppN step3 #[i, hi, s]).headBeta
        mkLambdaFVars #[i, hi, s] reflS
    let pIgnore := mkAppN (.const (Carried.here ``VectorLaws.fold_const_ignore_proof) [uElem])
      #[vecTy, mkNatLit cRounds, step3, gFn, initVec, hstepIgnore]
    let stepWrap (g : Expr) (cnt : Nat) : MetaM Expr :=
      withLocalDeclD `i (mkConst ``Nat) fun i => do
      withLocalDeclD `hi (← mkAppM ``LT.lt #[i, mkNatLit cnt]) fun hi =>
      withLocalDeclD `a vecTy fun a =>
        mkLambdaFVars #[i, hi, a] (mkApp2 g i a).headBeta
    let sw0 ← stepWrap gFn cRounds
    let famInit ← withLocalDeclD `iv vecTy fun iv =>
      mkLambdaFVars #[iv] (mkAppN (.const ``Nat.fold [uElem]) #[vecTy, mkNatLit cRounds, sw0, iv])
    let pInit ← mkCongrArg famInit initPf
    -- Unroll `r = 0 .. cRounds - 1` sequentially via `fold_peel_front`:
    let mut curTerm := initNorm
    let mut curPf ← mkEqTrans pIgnore pInit
    let mut gIter := gFn
    for r in [:cRounds] do
      let remCnt := cRounds - 1 - r
      let ctxRound ← withLocalDeclD `s vecTy fun s => mkLambdaFVars #[s] (mkApp2 gIter (mkNatLit 0) s).headBeta
      let roundOkRef ← IO.mkRef true
      let pushedRound? ← overSletVec uElem uElem elemTy vecTy k curTerm ctxRound fun xs hsz => do
        let leafVec := mkApp4 (.const ``Vector.mk [uElem]) elemTy (mkNatLit k)
          (mkApp2 (.const ``List.toArray [uElem]) elemTy (mkListLit uElem elemTy xs)) hsz
        let stepBody := (mkApp ctxRound leafVec).headBeta
        let some (nextTerm, nextPf) ← evalVec? budget elemTy uElem k stepBody fuel
          | do roundOkRef.set false; return (stepBody, ← mkEqRefl stepBody)
        return (nextTerm, nextPf)
      if !(← roundOkRef.get) then return none
      let some (nextTerm, hs1) := pushedRound? | return none
      let peelPf := mkAppN (.const (Carried.here ``VectorLaws.fold_peel_front) [uElem])
        #[vecTy, mkNatLit remCnt, gIter, curTerm, nextTerm, hs1]
      gIter ← withLocalDeclD `i (mkConst ``Nat) fun i =>
        withLocalDeclD `a vecTy fun a => do
          let ip1 ← mkAppM ``HAdd.hAdd #[i, mkNatLit 1]
          mkLambdaFVars #[i, a] (mkApp2 gIter ip1 a).headBeta
      curTerm := nextTerm
      curPf ← mkEqTrans curPf peelPf
    let zeroStep ← stepWrap gIter 0
    let pEnd := mkApp3 (.const (Carried.here ``VectorLaws.fold_zero_eq) [uElem]) vecTy zeroStep curTerm
    let finalPf ← mkExpectedTypeHint (← mkEqTrans curPf pEnd) (← mkEq e curTerm)
    return some (curTerm, finalPf)

  -- 6. Non-recursive user helper returning `Vector elemTy k` (e.g. `initial k n ctr`, `quarter s a b c d`, `doubleRound s`):
  if let some unf ← unfoldUserNonRec? t then
    let some (unfTerm, unfPf) ← evalVec? budget elemTy uElem k unf fuel | return none
    return some (unfTerm, ← mkExpectedTypeHint unfPf (← mkEq e unfTerm))

  return none

end

/-- True when `e` performs nontrivial fixed-size `Vector` pipeline work (`Vector.set`, `Vector.zipWith`, or `Nat.fold`
    over a `Vector α k`, or a `.letE` binding a `Vector α k`) worth scalarizing. -/
def hasVectorWork (e : Expr) : MetaM Bool := do
  let t := e.consumeMData
  if t.isAppOf ``Vector.set || t.isAppOf ``Vector.zipWith then return true
  if t.isAppOfArity ``Nat.fold 4 then
    if (← fixedVecType? t.getAppArgs[0]!).isSome then return true
  if let .letE _ ty _ _ _ := t then
    if (← fixedVecType? ty).isSome then return true
  return false

/-- Mark carried `VectorLaws.slet` as `@[macro_inline]` so `toLCNF` lowers arbitrarily deep `slet` chains
    into flat SSA `let` bindings in a single linear pass before `LCNF simp`. -/
def ensureMacroInlineSlet : CoreM Unit := do
  let g := Carried.here ``VectorLaws.slet
  if (Compiler.getInlineAttribute? (← getEnv) g).isNone then
    setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) g .macroInline))

/-- Top-level `VectorScalarize` recognizer for a definition body (or subexpression) `e`. -/
def vectorize? (mode : TreeWalk.Mode) (rules : Rules) (log : IO.Ref Log) (e : Expr) : MetaM (Option Hit) := do
  unless e.hasFVar && !e.hasLevelParam do return none
  let ty ← inferType e
  -- Either `e` itself returns a fixed-size `Vector α K` (`1 ≤ K ≤ 16`) with nontrivial vector updates/folds
  -- (such as `block`), OR `e` is a scalar-returning `.letE` binding a fixed-size `Vector α K`!
  let fixedRet? ← fixedVecType? ty
  let hasWork ← hasVectorWork e
  unless hasWork do return none
  let refuse (why : String) : MetaM (Option Hit) := do
    log.modify fun l => { l with left := s!"vector-scalarize: {why}" :: l.left }
    return none
  unless (← getEnv).contains (Carried.here ``VectorLaws.slet) do Carried.add laws
  -- Build `whole` for `Mode.apart`:
  let fvs := ((← getLCtx).sortFVarsByContextOrder (collectFVars {} e).fvarIds).map mkFVar
  let mut loop := e
  for a in fvs.reverse do loop := .lam `a (← inferType a) (← kabstract loop a) .default
  loop ← instantiateMVars loop
  if let .apart f loops := mode then
    unless loops.contains loop do return none
    let new := mkAppN (← TreeWalk.alone (← TreeWalk.fresh (f ++ `_loop)) loop) fvs
    return some { rule := "apart", parts := [], new, proof := ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e new) }
  if let some why ← rules.still? e then return ← refuse why
  let budget ← IO.mkRef 1024
  match fixedRet? with
  | some (elemTy, uElem, k) =>
    let some (newTerm, pf) ← evalVec? budget elemTy uElem k e 96
      | return ← refuse "fixed-size Vector pipeline could not be statically scalarized within budget"
    let used := 1024 - (← budget.get)
    if used == 0 then return none
    ensureMacroInlineSlet
    if let .walk loops := mode then loops.modify (·.push loop)
    return some {
      rule := "vector-scalarize"
      parts := [s!"Vector-{k}", s!"ops={used}"]
      new := newTerm
      proof := ← mkExpectedTypeHint pf (← mkEq e newTerm)
    }
  | none =>
    -- Scalar-returning `.letE` binding a fixed `Vector α K` (requiring complete elimination of intermediate `Vector` ops):
    let .letE _ lTy _ _ _ := e.consumeMData | return none
    let some (_, _, k) ← fixedVecType? lTy | return none
    let some (newScalar, some pf) ← normScalar budget e 96
      | return ← refuse "fixed-size Vector let-pipeline could not be scalarized"
    if newScalar.getUsedConstants.any (fun c => c == ``Vector.mk || c == ``Vector.set || c == ``Vector.zipWith) then
      return ← refuse "fixed-size Vector let-pipeline could not be completely eliminated"
    ensureMacroInlineSlet
    if let .walk loops := mode then loops.modify (·.push loop)
    return some {
      rule := "vector-scalarize"
      parts := [s!"Vector-{k}-elim"]
      new := newScalar
      proof := ← mkExpectedTypeHint pf (← mkEq e newScalar)
    }

def rewrite (mode : TreeWalk.Mode) (rules : Rules) (body : Expr) : MetaM Result := do
  -- Check top-level body first (avoiding quadratic re-entry into already-scalarized `slet` chains!):
  let logRef ← IO.mkRef ({} : Log)
  if let some h ← vectorize? mode rules logRef body then
    let l ← logRef.get
    return { found := [(h.rule, h.parts)], left := l.left.reverse.eraseDups, new := h.new, proof := h.proof }
  let r ← everywhere (vectorize? mode rules) (← IO.mkRef 0) body body
  if r.found.isEmpty then
    let topLeft := (← logRef.get).left.reverse
    return { r with left := (topLeft ++ r.left).eraseDups, new := body, proof := ← mkEqRefl body }
  else return r

end LeanNative.Driver.VectorScalarize
