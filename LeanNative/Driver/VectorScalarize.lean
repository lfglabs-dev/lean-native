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
    return (← DivisorFold.onlyFixedScalarOps c.getAppArgs[0]!) &&
           (← DivisorFold.onlyFixedScalarOps c.getAppArgs[1]!)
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
    Respects `@[noinline]` and preserves any non-`VectorScalarize` `csimp` rewrite installed on `fn`; when
    `requireFixedBody = true` (in `normScalar`), unfolds only fixed-cost scalar helpers (never loops). -/
def unfoldUserNonRec? (e : Expr) (requireFixedBody : Bool := false) : MetaM (Option Expr) := do
  let t := e.consumeMData
  let .const fn us := t.getAppFn | return none
  let env ← getEnv
  if Silent.toolchain env fn || (← isRecursiveDefinition fn) then return none
  if Compiler.getInlineAttribute? env fn == some .noinline then return none
  if let some cEntry := (Compiler.CSimp.ext.getState env).map.find? fn then
    let isOwnVecRewrite := ((env.find? cEntry.toDeclName).bind (·.value?)).any fun v =>
      v.getUsedConstants.contains (Carried.here ``VectorLaws.slet)
    unless isOwnVecRewrite do return none
  let some (.defnInfo info) := env.find? fn | return none
  if requireFixedBody then
    let bodyFixed ← lambdaTelescope info.value fun _ fnBody => DivisorFold.onlyFixedScalarOps fnBody
    unless bodyFixed do return none
  safeBetaVec? (info.value.instantiateLevelParams info.levelParams us) t.getAppArgs.toList

/-- Build `Nat.fold` step wrapper `fun (i : Nat) (_hi : i < cnt) (a : vecTy) => g i a`. -/
def mkFoldStepWrap (vecTy g : Expr) (cnt : Nat) : MetaM Expr :=
  withLocalDeclD `i (mkConst ``Nat) fun i => do
  withLocalDeclD `hi (← mkAppM ``LT.lt #[i, mkNatLit cnt]) fun hi =>
  withLocalDeclD `a vecTy fun a =>
    mkLambdaFVars #[i, hi, a] (mkApp2 g i a).headBeta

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
        let idxWhnf ← whnfR idxTy
        let isNatIdx := idxWhnf.isConstOf ``Nat
        let isFinIdx := idxWhnf.isAppOfArity ``Fin 1
        if isNatIdx || isFinIdx then
          if let some idx ← concreteIndex? k idxExpr then
            let kLit := mkNatLit k
            -- O(1) fast path when `vecExpr` is already a canonical `Vector.mk` of trivial SSA variables/literals:
            if let some (xs, hsz) := parseCanonicalVec? k vecExpr then
              if ← xs.allM isTrivialVecElem then
                let lst := mkListLit uElem elemTy xs
                let hlenTy ← mkAppM ``LT.lt #[mkNatLit idx, kLit]
                let hlenPf ← mkDecideProof hlenTy
                let chosen := xs[idx]!
                let getPf :=
                  if isNatIdx then
                    mkAppN (.const (Carried.here ``VectorLaws.vec_get_nat) [uElem])
                      #[elemTy, kLit, lst, hsz, idxExpr, validPf, hlenPf]
                  else
                    mkAppN (.const (Carried.here ``VectorLaws.vec_get_fin) [uElem])
                      #[elemTy, kLit, lst, hsz, idxExpr, hlenPf]
                return some (chosen, some (← mkExpectedTypeHint getPf (← mkEq e chosen)))
            -- General path: evaluate `vecExpr` in CPS so all `k` elements are validated and bound once via `slet`:
            let vecTy := mkApp2 (.const ``Vector [uElem]) elemTy kLit
            let ctxFn ← withLocalDeclD `vv vecTy fun vv => do
              let g := mkAppN t.getAppFn #[collTy, idxTy, elemTy, t.getAppArgs[3]!, t.getAppArgs[4]!, vv, idxExpr, validPf]
              mkLambdaFVars #[vv] g
            let pushed? ← evalVecCPS budget elemTy uElem k elemTy uElem vecExpr ctxFn (fun xs => do
              let lst := mkListLit uElem elemTy xs
              let hsz := mkApp2 (.const ``Eq.refl [1]) (mkConst ``Nat) kLit
              let hlenTy ← mkAppM ``LT.lt #[mkNatLit idx, kLit]
              let hlenPf ← mkDecideProof hlenTy
              let chosen := xs[idx]!
              let leafLhs := (mkApp ctxFn (mkCanonicalVec uElem elemTy k xs)).headBeta
              let getPf :=
                if isNatIdx then
                  mkAppN (.const (Carried.here ``VectorLaws.vec_get_nat) [uElem])
                    #[elemTy, kLit, lst, hsz, idxExpr, validPf, hlenPf]
                else
                  mkAppN (.const (Carried.here ``VectorLaws.vec_get_fin) [uElem])
                    #[elemTy, kLit, lst, hsz, idxExpr, hlenPf]
              return some (chosen, ← mkExpectedTypeHint getPf (← mkEq leafLhs chosen))) fuel
            if let some (resScalar, pf) := pushed? then
              return some (resScalar, some (← mkExpectedTypeHint pf (← mkEq e resScalar)))
    -- Otherwise fall through to normal `.app` normalization (e.g., `k[0]` on input parameter `k : Vector UInt32 8`)!
  -- Case 2: `.letE nm ty val body` where `ty` is a fixed `Vector α k`!
  if let .letE nm ty val body _ := t then
    if let some (vElemTy, uVElem, vk) ← fixedVecType? ty then
      let resTy ← inferType t
      let uRes ← getDecLevel resTy
      let ctxFn ← withLocalDeclD nm ty fun s => mkLambdaFVars #[s] (body.instantiate1 s)
      let pushed? ← evalVecCPS budget vElemTy uVElem vk resTy uRes val ctxFn (fun xs => do
        let leafVec := mkCanonicalVec uVElem vElemTy vk xs
        let leafBody := (mkApp ctxFn leafVec).headBeta
        let some (bNorm, bPf?) ← normScalar budget leafBody fuel
          | return some (leafBody, ← mkEqRefl leafBody)
        match bPf? with
        | none => return some (bNorm, ← mkEqRefl leafBody)
        | some bpf => return some (bNorm, ← mkExpectedTypeHint bpf (← mkEq leafBody bNorm))) fuel
      if let some (finalTerm, pfPush) := pushed? then
        return some (finalTerm, some (← mkExpectedTypeHint pfPush (← mkEq e finalTerm)))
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

/-- Forward CPS symbolic evaluator for a `Vector elemTy k`-valued expression `e` inside continuation
    `ctxFn : Vector elemTy k → resTy`. Each `VectorLaws.slet` binder is opened once (`withLocalDeclD`) and closed
    once (`mkLambdaFVars` + `slet_congr`) on return, eliminating the repeated top-down `overSletVec` re-traversal
    (note: `mkLambdaFVars` abstraction over nested downstream `slet_congr` proof terms remains superlinear in total
    update depth `M`, measured at ~1.65 s for 256 chained updates and ~14 s for 667-op 20-round ChaCha20 vs 87.35 s
    prior to CPS). Returns `(outTerm, proof : (ctxFn e).headBeta = outTerm)`. -/
def evalVecCPS (budget : IO.Ref Nat)
    (elemTy : Expr) (uElem : Level) (k : Nat)
    (resTy : Expr) (uRes : Level)
    (e : Expr) (ctxFn : Expr)
    (onCanon : Array Expr → MetaM (Option (Expr × Expr)))
    (fuel : Nat) (chargeCanonBinds : Bool := true) : MetaM (Option (Expr × Expr)) := do
  let fuel + 1 := fuel | return none
  let e ← instantiateMVars e
  let t := e.consumeMData
  let kLit := mkNatLit k
  let vecTy := mkApp2 (.const ``Vector [uElem]) elemTy kLit
  let sletName := Carried.here ``VectorLaws.slet
  let lhsGoal := (mkApp ctxFn e).headBeta

  -- 1. Canonical `#v[e_0, ..., e_{k-1}]` (`Vector.mk [..].toArray hsz`):
  if let some (xs, _hsz) := parseCanonicalVec? k t then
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
    let pfCtxCanon ←
      if !anyElemChanged && (← isDefEq e canonTerm) then
        mkEqRefl (mkApp ctxFn canonTerm).headBeta
      else do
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
        let pfCanon ← mkExpectedTypeHint cPf (← mkEq e canonTerm)
        mkCongrArg ctxFn pfCanon
    -- Bind every non-trivial element `normXs[j]` via `VectorLaws.slet` once up front, charging 1 credit per generated
    -- scalar binding (unless already charged by `Vector.zipWith`), then invoke `onCanon`:
    let rec bindNonTrivialCPS (j : Nat) (curXs : Array Expr) : MetaM (Option (Expr × Expr)) := do
      if h : j < curXs.size then
        let xj := curXs[j]
        if ← isTrivialVecElem xj then
          bindNonTrivialCPS (j + 1) curXs
        else do
          if chargeCanonBinds then
            if (← budget.get) == 0 then return none
            budget.modify (· - 1)
          withLocalDeclD ((`ve).appendIndexAfter j) elemTy fun fv => do
            let subXs := curXs.set! j fv
            let some (subTerm, subPf) ← bindNonTrivialCPS (j + 1) subXs | return none
            let curLhs := (mkApp ctxFn (mkCanonicalVec uElem elemTy k curXs)).headBeta
            let fOld ← mkLambdaFVars #[fv] (mkApp ctxFn (mkCanonicalVec uElem elemTy k subXs)).headBeta
            let fNew ← mkLambdaFVars #[fv] subTerm
            let hf ← mkLambdaFVars #[fv] subPf
            let pBind := mkAppN (.const (Carried.here ``VectorLaws.slet_bind) [uElem, uRes]) #[elemTy, resTy, xj, fOld]
            let pCongr := mkAppN (.const (Carried.here ``VectorLaws.slet_congr) [uElem, uRes]) #[elemTy, resTy, xj, fOld, fNew, hf]
            let out := mkAppN (.const sletName [uElem, uRes]) #[elemTy, resTy, xj, fNew]
            let pf ← mkExpectedTypeHint (← mkEqTrans pBind pCongr) (← mkEq curLhs out)
            return some (out, pf)
      else
        onCanon curXs
    let some (boundTerm, pfBind) ← bindNonTrivialCPS 0 normXs | return none
    return some (boundTerm, ← mkExpectedTypeHint (← mkEqTrans pfCtxCanon pfBind) (← mkEq lhsGoal boundTerm))

  -- 2. `.letE nm ty val body`:
  if let .letE nm ty val body _ := t then
    if let some (vElemTy, uVElem, vk) ← fixedVecType? ty then
      let outerCtx ← withLocalDeclD nm ty fun s =>
        mkLambdaFVars #[s] (mkApp ctxFn (body.instantiate1 s)).headBeta
      let some (outTerm, outPf) ← evalVecCPS budget vElemTy uVElem vk resTy uRes val outerCtx (fun xsVal => do
        let leafVec := mkCanonicalVec uVElem vElemTy vk xsVal
        let bodyAtLeaf := body.instantiate1 leafVec
        evalVecCPS budget elemTy uElem k resTy uRes bodyAtLeaf ctxFn onCanon fuel) fuel
        | return none
      return some (outTerm, ← mkExpectedTypeHint outPf (← mkEq lhsGoal outTerm))
    else
      -- Scalar `let nm : ty := val; body`: normalize `val` and wrap in `VectorLaws.slet` once (charging 1 credit)!
      let some (val', vPf?) ← normScalar budget val fuel | return none
      unless ← DivisorFold.onlyFixedScalarOps val' do return none
      if (← budget.get) == 0 then return none
      budget.modify (· - 1)
      let uVal ← getDecLevel ty
      return ← withLocalDeclD nm ty fun x => do
        let bInst := body.instantiate1 x
        let some (bNorm, bPf) ← evalVecCPS budget elemTy uElem k resTy uRes bInst ctxFn onCanon fuel | return none
        let fOld ← mkLambdaFVars #[x] (mkApp ctxFn bInst).headBeta
        let fNew ← mkLambdaFVars #[x] bNorm
        let pVal ← match vPf? with
          | none => mkEqRefl (mkApp fOld val)
          | some vp => mkCongrArg fOld vp
        let pBind := mkAppN (.const (Carried.here ``VectorLaws.slet_bind) [uVal, uRes]) #[ty, resTy, val', fOld]
        let hf ← mkLambdaFVars #[x] bPf
        let pCongr := mkAppN (.const (Carried.here ``VectorLaws.slet_congr) [uVal, uRes]) #[ty, resTy, val', fOld, fNew, hf]
        let outTerm := mkAppN (.const sletName [uVal, uRes]) #[ty, resTy, val', fNew]
        let full ← mkExpectedTypeHint (← mkEqTrans pVal (← mkEqTrans pBind pCongr)) (← mkEq lhsGoal outTerm)
        return some (outTerm, full)

  -- 3. `Vector.set` (`@Vector.set α n v i val hi`, 6 args):
  if t.isAppOf ``Vector.set then
    let args := t.getAppArgs
    if args.size == 6 then
      let vecArg := args[2]!
      let idxArg := args[3]!
      let valArg := args[4]!
      let hiArg := args[5]!
      let some idx ← concreteIndex? k idxArg | return none
      if (← budget.get) == 0 then return none
      budget.modify (· - 1)
      let setCtx ← withLocalDeclD `vv vecTy fun vv => do
        let sApp := mkAppN t.getAppFn #[args[0]!, args[1]!, vv, idxArg, valArg, hiArg]
        mkLambdaFVars #[vv] (mkApp ctxFn sApp).headBeta
      let some (finalTerm, pf) ← evalVecCPS budget elemTy uElem k resTy uRes vecArg setCtx (fun xs => do
        let leafVec := mkCanonicalVec uElem elemTy k xs
        let leafLhs := (mkApp setCtx leafVec).headBeta
        let some (valNorm, valPf?) ← normScalar budget valArg fuel | return none
        unless ← DivisorFold.onlyFixedScalarOps valNorm do return none
        let lst := mkListLit uElem elemTy xs
        let hsz := mkApp2 (.const ``Eq.refl [1]) (mkConst ``Nat) kLit
        let famV ← withLocalDeclD `vy elemTy fun vy =>
          mkLambdaFVars #[vy] (mkApp ctxFn (mkAppN t.getAppFn #[args[0]!, args[1]!, leafVec, idxArg, vy, hiArg])).headBeta
        let pVal : Expr ← match valPf? with
          | none => mkEqRefl (mkApp famV valArg)
          | some vpf => mkCongrArg famV vpf
        withLocalDeclD `y elemTy fun y => do
          let updXs := xs.set! idx y
          let updLst := mkListLit uElem elemTy updXs
          let setEqY := mkAppN (.const (Carried.here ``VectorLaws.vec_set_list) [uElem])
            #[elemTy, kLit, lst, updLst, hsz, hsz, idxArg, y, hiArg, ← mkEqRefl updLst]
          let ctxSetEqY ← mkCongrArg ctxFn setEqY
          let some (contTerm, contPf) ← onCanon updXs | return none
          let bodyEqY ← mkEqTrans ctxSetEqY contPf
          let fNew ← mkLambdaFVars #[y] contTerm
          let hf ← mkLambdaFVars #[y] bodyEqY
          let pBind := mkAppN (.const (Carried.here ``VectorLaws.slet_bind) [uElem, uRes]) #[elemTy, resTy, valNorm, famV]
          let pCongr := mkAppN (.const (Carried.here ``VectorLaws.slet_congr) [uElem, uRes]) #[elemTy, resTy, valNorm, famV, fNew, hf]
          let outLeaf := mkAppN (.const sletName [uElem, uRes]) #[elemTy, resTy, valNorm, fNew]
          let totalLeaf ← mkExpectedTypeHint (← mkEqTrans pVal (← mkEqTrans pBind pCongr)) (← mkEq leafLhs outLeaf)
          return some (outLeaf, totalLeaf)) fuel
        | return none
      return some (finalTerm, ← mkExpectedTypeHint pf (← mkEq lhsGoal finalTerm))

  -- 4. `Vector.zipWith` (`@Vector.zipWith α β γ n op v1 v2`, 7 args):
  if t.isAppOfArity ``Vector.zipWith 7 then
    let #[tyA, tyB, _tyC, _nE, opFn, v1, v2] := t.getAppArgs | return none
    unless ← DivisorFold.stepClosureAtomicArgs opFn do return none
    let some (_, uA, kA) ← fixedVecType? (← inferType v1) | return none
    let some (_, uB, kB) ← fixedVecType? (← inferType v2) | return none
    unless kA == k && kB == k do return none
    if (← budget.get) < k then return none
    budget.modify (· - k)
    let v1Ty := mkApp2 (.const ``Vector [uA]) tyA kLit
    let v2Ty := mkApp2 (.const ``Vector [uB]) tyB kLit
    let ctx1 ← withLocalDeclD `u1 v1Ty fun u1 => do
      let z1 := mkAppN t.getAppFn #[tyA, tyB, elemTy, kLit, opFn, u1, v2]
      mkLambdaFVars #[u1] (mkApp ctxFn z1).headBeta
    let some (finalTerm, pf) ← evalVecCPS budget tyA uA k resTy uRes v1 ctx1 (fun xs1 => do
      let leaf1 := mkCanonicalVec uA tyA k xs1
      let ctx2 ← withLocalDeclD `u2 v2Ty fun u2 => do
        let z2 := mkAppN t.getAppFn #[tyA, tyB, elemTy, kLit, opFn, leaf1, u2]
        mkLambdaFVars #[u2] (mkApp ctxFn z2).headBeta
      evalVecCPS budget tyB uB k resTy uRes v2 ctx2 (fun xs2 => do
        let leafLhs := (mkApp ctx2 (mkCanonicalVec uB tyB k xs2)).headBeta
        let mut cs : Array Expr := Array.mkEmpty k
        for j in [:k] do
          let cj := (mkApp2 opFn xs1[j]! xs2[j]!).headBeta
          unless ← DivisorFold.onlyFixedScalarOps cj do return none
          cs := cs.push cj
        let lstA := mkListLit uA tyA xs1
        let lstB := mkListLit uB tyB xs2
        let lstC := mkListLit uElem elemTy cs
        let hsz := mkApp2 (.const ``Eq.refl [1]) (mkConst ``Nat) kLit
        let zPf := mkAppN (.const (Carried.here ``VectorLaws.vec_zipWith_list) [uA, uB, uElem])
          #[tyA, tyB, elemTy, kLit, opFn, lstA, lstB, lstC, hsz, hsz, hsz, ← mkEqRefl lstC]
        let ctxZPf ← mkCongrArg ctxFn zPf
        let outVec := mkCanonicalVec uElem elemTy k cs
        let some (boundVec, outPf) ← evalVecCPS budget elemTy uElem k resTy uRes outVec ctxFn onCanon fuel
          (chargeCanonBinds := false)
          | return none
        return some (boundVec, ← mkExpectedTypeHint (← mkEqTrans ctxZPf outPf) (← mkEq leafLhs boundVec))) fuel) fuel
      | return none
    return some (finalTerm, ← mkExpectedTypeHint pf (← mkEq lhsGoal finalTerm))

  -- 5. Constant-bounded `Nat.fold C step init` (`0 ≤ C ≤ 24`) over `Vector elemTy k`:
  if t.isAppOfArity ``Nat.fold 4 then
    let #[foldTy, bndExpr, step3, initVec] := t.getAppArgs | return none
    unless ← isDefEq foldTy vecTy do return none
    unless ← DivisorFold.stepClosureAtomicArgs step3 do return none
    unless ← DivisorFold.onlyFixedScalarOps bndExpr do return none
    let bndWhnf ← whnf bndExpr
    let some cRounds := bndWhnf.rawNatLit? | return none
    unless cRounds ≤ 24 do return none
    if cRounds == 0 then
      let p0 := mkApp3 (.const (Carried.here ``VectorLaws.fold_zero_eq) [uElem]) vecTy step3 initVec
      let ctxP0 ← mkCongrArg ctxFn p0
      let some (initTerm, initPf) ← evalVecCPS budget elemTy uElem k resTy uRes initVec ctxFn onCanon fuel | return none
      return some (initTerm, ← mkExpectedTypeHint (← mkEqTrans ctxP0 initPf) (← mkEq lhsGoal initTerm))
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
    let ctxPIgnore ← mkCongrArg ctxFn pIgnore
    let sw0 ← mkFoldStepWrap vecTy gFn cRounds
    let foldInitCtx ← withLocalDeclD `iv vecTy fun iv =>
      mkLambdaFVars #[iv] (mkApp ctxFn (mkAppN (.const ``Nat.fold [uElem]) #[vecTy, mkNatLit cRounds, sw0, iv])).headBeta
    let some (unrolledTerm, unrolledPf) ← evalVecCPS budget elemTy uElem k resTy uRes initVec foldInitCtx
      (fun xs0 => unrollFoldCPS budget elemTy uElem k resTy uRes cRounds gFn xs0 ctxFn onCanon fuel) fuel
      | return none
    return some (unrolledTerm, ← mkExpectedTypeHint (← mkEqTrans ctxPIgnore unrolledPf) (← mkEq lhsGoal unrolledTerm))

  -- 6. Non-recursive user helper returning `Vector elemTy k` (e.g. `initial k n ctr`, `quarter s a b c d`, `doubleRound s`):
  if let some unf ← unfoldUserNonRec? t then
    let some (unfTerm, unfPf) ← evalVecCPS budget elemTy uElem k resTy uRes unf ctxFn onCanon fuel | return none
    return some (unfTerm, ← mkExpectedTypeHint unfPf (← mkEq lhsGoal unfTerm))

  return none

/-- Unroll `rem` remaining rounds of `Nat.fold rem (fun i _ a => gIter i a) (mkCanonicalVec xs)` in forward CPS. -/
def unrollFoldCPS (budget : IO.Ref Nat)
    (elemTy : Expr) (uElem : Level) (k : Nat)
    (resTy : Expr) (uRes : Level)
    (rem : Nat) (gIter : Expr) (xs : Array Expr) (ctxFn : Expr)
    (onCanon : Array Expr → MetaM (Option (Expr × Expr)))
    (fuel : Nat) : MetaM (Option (Expr × Expr)) := do
  let fuel + 1 := fuel | return none
  let vecTy := mkApp2 (.const ``Vector [uElem]) elemTy (mkNatLit k)
  let curVec := mkCanonicalVec uElem elemTy k xs
  let sw ← mkFoldStepWrap vecTy gIter rem
  let lhsFold := (mkApp ctxFn (mkAppN (.const ``Nat.fold [uElem]) #[vecTy, mkNatLit rem, sw, curVec])).headBeta
  match rem with
  | 0 =>
    let pEnd := mkApp3 (.const (Carried.here ``VectorLaws.fold_zero_eq) [uElem]) vecTy sw curVec
    let ctxPEnd ← mkCongrArg ctxFn pEnd
    let some (resTerm, resPf) ← onCanon xs | return none
    return some (resTerm, ← mkExpectedTypeHint (← mkEqTrans ctxPEnd resPf) (← mkEq lhsFold resTerm))
  | rem' + 1 =>
    let stepBody := (mkApp2 gIter (mkNatLit 0) curVec).headBeta
    let peelPf := mkAppN (.const (Carried.here ``VectorLaws.fold_peel_front) [uElem])
      #[vecTy, mkNatLit rem', gIter, curVec, stepBody, ← mkEqRefl stepBody]
    let ctxPeel ← mkCongrArg ctxFn peelPf
    let gNext ← withLocalDeclD `i (mkConst ``Nat) fun i =>
      withLocalDeclD `a vecTy fun a => do
        let ip1 ← mkAppM ``HAdd.hAdd #[i, mkNatLit 1]
        mkLambdaFVars #[i, a] (mkApp2 gIter ip1 a).headBeta
    let swNext ← mkFoldStepWrap vecTy gNext rem'
    let remFoldCtx ← withLocalDeclD `sv vecTy fun sv =>
      mkLambdaFVars #[sv] (mkApp ctxFn (mkAppN (.const ``Nat.fold [uElem]) #[vecTy, mkNatLit rem', swNext, sv])).headBeta
    let some (nextTerm, nextPf) ← evalVecCPS budget elemTy uElem k resTy uRes stepBody remFoldCtx
      (fun xsNext => unrollFoldCPS budget elemTy uElem k resTy uRes rem' gNext xsNext ctxFn onCanon fuel) fuel
      | return none
    return some (nextTerm, ← mkExpectedTypeHint (← mkEqTrans ctxPeel nextPf) (← mkEq lhsFold nextTerm))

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

/-- True when `ty` reduces under `whnfR` or `whnf` to `Vector ...` (catching `abbrev` and `def` aliases). -/
def isVectorType (ty : Expr) : MetaM Bool := do
  let r ← whnfR ty
  if r.isAppOf ``Vector then return true
  if [``Nat, ``Bool, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize,
      ``Int, ``Int8, ``Int16, ``Int32, ``Int64].any r.isConstOf then return false
  return (← whnf r).isAppOf ``Vector

/-- True when `e` still contains any non-parameter runtime `Vector` value, `Vector`-typed `let`/lambda binder, or `Vector`-state fold. -/
def hasResidualVectorPipeline (e : Expr) : MetaM Bool :=
  let rec go (t : Expr) : Nat → MetaM Bool
    | 0 => return true
    | fuel + 1 => do
      let t := t.consumeMData
      if ← DivisorFold.isErased t then return false
      if !t.isFVar then
        if ← isVectorType (← inferType t) then return true
      match t with
      | .letE nm ty v b _ =>
        if ← isVectorType ty then return true
        if ← go v fuel then return true
        withLocalDeclD nm ty fun fv => go (b.instantiate1 fv) fuel
      | .lam nm ty b bi =>
        if ← isVectorType ty then return true
        withLocalDecl nm bi ty fun fv => go (b.instantiate1 fv) fuel
      | .forallE nm ty b bi =>
        if ← go ty fuel then return true
        withLocalDecl nm bi ty fun fv => go (b.instantiate1 fv) fuel
      | .app .. =>
        if ← go t.getAppFn fuel then return true
        t.getAppArgs.anyM (go · fuel)
      | .proj _ _ s => go s fuel
      | _ => return false
  go e 4096

/-- Mark carried `VectorLaws.slet` as `@[macro_inline]` so `toLCNF` lowers `slet` chains linearly. -/
def ensureMacroInlineSlet : CoreM Unit := do
  let g := Carried.here ``VectorLaws.slet
  if (Compiler.getInlineAttribute? (← getEnv) g).isNone then
    setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) g .macroInline))

/-- Top-level `VectorScalarize` recognizer (`allowVecReturn = false` permits only `Vector-K-elim`). -/
def vectorize? (allowVecReturn : Bool) (mode : TreeWalk.Mode) (rules : Rules) (log : IO.Ref Log) (e : Expr) :
    MetaM (Option Hit) := do
  unless e.hasFVar && !e.hasLevelParam do return none
  let ty ← inferType e
  let fixedRet? ← if allowVecReturn then fixedVecType? ty else pure none
  if !allowVecReturn then
    if ← isVectorType ty then return none
  unless ← hasVectorWork e do return none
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
  let maxBudget : Nat := 1024
  let budget ← IO.mkRef maxBudget
  withOptions (fun opts => Lean.maxRecDepth.set opts (max (Lean.maxRecDepth.get opts) 32768)) <|
  withTheReader Core.Context (fun ctx => { ctx with maxRecDepth := max ctx.maxRecDepth 32768 }) do
    match fixedRet? with
    | some (elemTy, uElem, k) =>
      let vecTy := mkApp2 (.const ``Vector [uElem]) elemTy (mkNatLit k)
      let idCtx ← withLocalDeclD `v vecTy fun v => mkLambdaFVars #[v] v
      let some (newTerm, pf) ← evalVecCPS budget elemTy uElem k vecTy uElem e idCtx (fun xs => do
        let canon := mkCanonicalVec uElem elemTy k xs
        return some (canon, ← mkEqRefl canon)) 4096
        | return ← refuse "fixed-size Vector pipeline could not be statically scalarized within budget"
      let used := maxBudget - (← budget.get)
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
      let some (newScalar, some pf) ← normScalar budget e 4096
        | return ← refuse "fixed-size Vector let-pipeline could not be scalarized"
      if ← hasResidualVectorPipeline newScalar then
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
  let bodyIsScalar := !(← isVectorType (← inferType body))
  if let some h ← vectorize? true mode rules logRef body then
    let l ← logRef.get
    return { found := [(h.rule, h.parts)], left := l.left.reverse.eraseDups, new := h.new, proof := h.proof }
  let r ← everywhere (vectorize? (!bodyIsScalar) mode rules) (← IO.mkRef 0) body body
  let topLeft := (← logRef.get).left.reverse
  if r.found.isEmpty then
    return { r with left := (topLeft ++ r.left).eraseDups, new := body, proof := ← mkEqRefl body }
  if bodyIsScalar then
    if ← hasResidualVectorPipeline r.new then
      let why := "vector-scalarize: fixed-size Vector let-pipeline could not be completely eliminated"
      return { found := [], left := (topLeft ++ r.left ++ [why]).eraseDups, new := body, proof := ← mkEqRefl body }
  return r

end LeanNative.Driver.VectorScalarize
