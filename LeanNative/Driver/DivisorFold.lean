import LeanNative.Driver.FoldFusion
import LeanNative.Driver.DivisorLaws
import LeanNative.Driver.TreeWalk
import LeanNative.Driver.BucketTable
import LeanNative.Driver.Carried

/-! # Paired `O(sqrt n)` divisor folds in place of `O(n)` trial division

`n.fold (fun i _ acc => if n % (i + 1) == 0 then op acc (i + 1) else acc) b0` (and its `UInt64`, `UInt32`, `List.range` and
`Array.range` forms) tests all `n` numbers `1 … n`, although divisors above `sqrt n` pair bijectively with cofactors `n / d`
below `sqrt n`. For any right-commutative reducer `op` (`∀ b x y, op (op b x) y = op (op b y) x`), `DivisorLaws` proves that
the `O(sqrt n)` paired fold (skipping even candidates when `n` is odd, and leaving `n = 0` at `b0` with zero steps) computes
the exact same value. Nothing here is trusted: Lean's kernel checks every generated equation in the program's environment. -/

namespace LeanNative.Driver.DivisorFold
open Lean Meta FoldFusion

def laws : String := carried% [
  DivisorLaws.nat_fold, DivisorLaws.uint64_fold, DivisorLaws.uint32_fold,
  DivisorLaws.list_range_eq_fold, DivisorLaws.array_range_eq_fold,
  DivisorLaws.ite_beq_zero_swap, DivisorLaws.ite_bne_swap,
  DivisorLaws.ite_prop_eq_beq, DivisorLaws.ite_prop_eq_swap_beq,
  DivisorLaws.one_add_nat, DivisorLaws.one_add_u64, DivisorLaws.one_add_u32,
  DivisorLaws.succ_toU64_of_lt, DivisorLaws.one_add_toU64_of_lt,
  DivisorLaws.succ_toU32_of_lt, DivisorLaws.one_add_toU32_of_lt,
  DivisorLaws.comm_nat_add, DivisorLaws.comm_nat_mul,
  DivisorLaws.comm_int_add, DivisorLaws.comm_int_mul,
  DivisorLaws.comm_u64_add, DivisorLaws.comm_u64_mul, DivisorLaws.comm_u64_xor, DivisorLaws.comm_u64_or, DivisorLaws.comm_u64_and,
  DivisorLaws.comm_u32_add, DivisorLaws.comm_u32_mul, DivisorLaws.comm_u32_xor, DivisorLaws.comm_u32_or, DivisorLaws.comm_u32_and,
  DivisorLaws.comm_i64_add, DivisorLaws.comm_i32_add,
  DivisorLaws.rcomm_const,
  DivisorLaws.rcomm_nat_add, DivisorLaws.rcomm_nat_mul, DivisorLaws.rcomm_nat_max, DivisorLaws.rcomm_nat_min,
  DivisorLaws.rcomm_int_add, DivisorLaws.rcomm_int_mul, DivisorLaws.rcomm_int_max, DivisorLaws.rcomm_int_min,
  DivisorLaws.rcomm_u64_add, DivisorLaws.rcomm_u64_mul, DivisorLaws.rcomm_u64_xor, DivisorLaws.rcomm_u64_or, DivisorLaws.rcomm_u64_and,
  DivisorLaws.rcomm_u32_add, DivisorLaws.rcomm_u32_mul, DivisorLaws.rcomm_u32_xor, DivisorLaws.rcomm_u32_or, DivisorLaws.rcomm_u32_and,
  DivisorLaws.rcomm_i64_add, DivisorLaws.rcomm_i32_add]

/-- Constants that `DivisorFold` may introduce into a rewritten definition. -/
def added : List Name := [
  ``Nat.fold, ``Nat.log2, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod,
  ``UInt64.add, ``UInt64.div, ``UInt64.mod, ``UInt64.mul, ``UInt64.shiftRight, ``UInt64.land, ``Nat.toUInt64, ``UInt64.toNat,
  ``UInt32.add, ``UInt32.div, ``UInt32.mod, ``UInt32.mul, ``UInt32.land, ``Nat.toUInt32, ``UInt32.toNat, ``UInt32.toUInt64,
  ``ite, ``Prod.mk, ``Prod.fst, ``Prod.snd]

inductive Dom where
  | nat (n : Expr)
  | u64 (n : Expr)
  | u32 (n : Expr)

def Dom.val : Dom → Expr
  | .nat n | .u64 n | .u32 n => n

def Dom.ty : Dom → Expr
  | .nat _ => mkConst ``Nat
  | .u64 _ => mkConst ``UInt64
  | .u32 _ => mkConst ``UInt32

def Dom.tag : Dom → String
  | .nat _ => "Nat"
  | .u64 _ => "UInt64"
  | .u32 _ => "UInt32"

def Dom.canonCand (dom : Dom) (i : Expr) : MetaM Expr :=
  match dom with
  | .nat _ => mkAppM ``HAdd.hAdd #[i, mkNatLit 1]
  | .u64 _ => do mkAppM ``HAdd.hAdd #[mkApp (mkConst ``Nat.toUInt64) i, ← mkNumeral (mkConst ``UInt64) 1]
  | .u32 _ => do mkAppM ``HAdd.hAdd #[mkApp (mkConst ``Nat.toUInt32) i, ← mkNumeral (mkConst ``UInt32) 1]

def Dom.zero (dom : Dom) : MetaM Expr :=
  match dom with
  | .nat _ => return mkNatLit 0
  | .u64 _ => mkNumeral (mkConst ``UInt64) 0
  | .u32 _ => mkNumeral (mkConst ``UInt32) 0

/-- Extract `(accTy, bound, step3, rawStepFn, b0, bridgeProof?)` where `step3 : (i : Nat) → i < bound → accTy → accTy`,
    `rawStepFn` is the original un-wrapped step closure passed by the source program, and `bridgeProof?` proves
    `e = Nat.fold bound step3 b0`. -/
def outerFold? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr × Expr × Option Expr)) := do
  match e.getAppFnArgs, (whole? e).map (·.getAppArgs) with
  | (``Nat.fold, #[accTy, bound, step, b0]), _ =>
    return some (accTy, bound, step, step, b0, none)
  | (``List.foldl, #[accTy, _, f, b0, r]), _ =>
    unless r.isAppOfArity ``List.range 1 do return none
    let bound := r.appArg!
    let u ← getDecLevel accTy
    let step3 ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      withLocalDeclD `hi (← mkAppM ``LT.lt #[i, bound]) fun hi =>
      withLocalDeclD `b accTy fun b =>
        mkLambdaFVars #[i, hi, b] (mkApp2 f b i).headBeta
    let pf := mkAppN (.const (Carried.here ``DivisorLaws.list_range_eq_fold) [u]) #[accTy, bound, f, b0]
    return some (accTy, bound, step3, f, b0, some pf)
  | (``Array.foldl, _), some #[_, accTy, f, b0, r] =>
    unless r.isAppOfArity ``Array.range 1 do return none
    let bound := r.appArg!
    let u ← getDecLevel accTy
    let step3 ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      withLocalDeclD `hi (← mkAppM ``LT.lt #[i, bound]) fun hi =>
      withLocalDeclD `b accTy fun b =>
        mkLambdaFVars #[i, hi, b] (mkApp2 f b i).headBeta
    let pf := mkAppN (.const (Carried.here ``DivisorLaws.array_range_eq_fold) [u]) #[accTy, bound, f, b0]
    return some (accTy, bound, step3, f, b0, some pf)
  | _, _ => return none

def domOfBound (bound : Expr) : Dom :=
  if bound.isAppOfArity ``UInt64.toNat 1 then .u64 bound.appArg!
  else if bound.isAppOfArity ``UInt32.toNat 1 then .u32 bound.appArg!
  else .nat bound

/-- Prove `cand = dom.canonCand i` under `(i : Nat) (hi : i < bound)`. -/
def normCand? (dom : Dom) (i hi cand : Expr) : MetaM (Option Expr) := do
  let canon ← dom.canonCand i
  if ← isDefEq cand canon then return some (← mkEqRefl canon)
  match dom with
  | .nat _ =>
    let alt ← mkAppM ``HAdd.hAdd #[mkNatLit 1, i]
    if ← isDefEq cand alt then
      return some (mkApp (mkConst (Carried.here ``DivisorLaws.one_add_nat)) i)
    return none
  | .u64 n =>
    let i64 := mkApp (mkConst ``Nat.toUInt64) i
    let alt1 ← mkAppM ``HAdd.hAdd #[← mkNumeral (mkConst ``UInt64) 1, i64]
    if ← isDefEq cand alt1 then
      return some (mkApp (mkConst (Carried.here ``DivisorLaws.one_add_u64)) i64)
    let ip1 ← mkAppM ``HAdd.hAdd #[i, mkNatLit 1]
    if ← isDefEq cand (mkApp (mkConst ``Nat.toUInt64) ip1) then
      return some (mkApp3 (mkConst (Carried.here ``DivisorLaws.succ_toU64_of_lt)) n i hi)
    let oneP ← mkAppM ``HAdd.hAdd #[mkNatLit 1, i]
    if ← isDefEq cand (mkApp (mkConst ``Nat.toUInt64) oneP) then
      return some (mkApp3 (mkConst (Carried.here ``DivisorLaws.one_add_toU64_of_lt)) n i hi)
    return none
  | .u32 n =>
    let i32 := mkApp (mkConst ``Nat.toUInt32) i
    let alt1 ← mkAppM ``HAdd.hAdd #[← mkNumeral (mkConst ``UInt32) 1, i32]
    if ← isDefEq cand alt1 then
      return some (mkApp (mkConst (Carried.here ``DivisorLaws.one_add_u32)) i32)
    let ip1 ← mkAppM ``HAdd.hAdd #[i, mkNatLit 1]
    if ← isDefEq cand (mkApp (mkConst ``Nat.toUInt32) ip1) then
      return some (mkApp3 (mkConst (Carried.here ``DivisorLaws.succ_toU32_of_lt)) n i hi)
    let oneP ← mkAppM ``HAdd.hAdd #[mkNatLit 1, i]
    if ← isDefEq cand (mkApp (mkConst ``Nat.toUInt32) oneP) then
      return some (mkApp3 (mkConst (Carried.here ``DivisorLaws.one_add_toU32_of_lt)) n i hi)
    return none

/-- Extract `(nExpr, candExpr)` from `n % cand`. -/
def modArgs? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``HMod.hMod, #[_, _, _, _, a, b]) => some (a, b)
  | (``Nat.mod, #[a, b]) | (``UInt64.mod, #[a, b]) | (``UInt32.mod, #[a, b]) => some (a, b)
  | _ => none

/-- Check that EVERY `.letE` binding and EVERY literal beta-redex argument `((fun _ => ...) arg)` anywhere inside `e`
    (including nested inside `.app`, `.lam`, `.proj`, `.mdata`) uses an `onlyFixedScalarOps` value so helper/condition
    unfolding or `zetaAll` cannot silently drop an unused non-scalar computation. -/
def checkAllSubtermsFixed (checkFixed : Expr → MetaM Bool) (e : Expr) (fuel : Nat := 64) : MetaM Bool := do
  let fuel + 1 := fuel | return false
  let t := (← instantiateMVars e).consumeMData
  match t with
  | .letE x ty val body _ =>
    unless ← checkFixed val do return false
    withLocalDeclD x ty fun fv => checkAllSubtermsFixed checkFixed (body.instantiate1 fv) fuel
  | .lam x ty body bi =>
    withLocalDecl x bi ty fun fv => checkAllSubtermsFixed checkFixed (body.instantiate1 fv) fuel
  | .app f a =>
    if t.getAppFn.consumeMData.isLambda then
      unless ← t.getAppArgs.allM checkFixed do return false
    return (← checkAllSubtermsFixed checkFixed f fuel) && (← checkAllSubtermsFixed checkFixed a fuel)
  | .proj _ _ s | .mdata _ s => checkAllSubtermsFixed checkFixed s fuel
  | _ => return true

/-- Delta/zeta-unfold non-recursive user helper calls inside a condition expression, refusing to beta/zeta-drop non-scalar arguments or `let`s. -/
def unfoldUserCond (checkFixed : Expr → MetaM Bool) (e : Expr) (fuel : Nat := 8) : MetaM Expr := do
  match fuel with
  | 0 => return e
  | fuel + 1 =>
    let raw := e.consumeMData
    unless ← checkAllSubtermsFixed checkFixed raw do return raw
    if raw.isApp && raw.getAppFn.consumeMData.isLambda then
      unless ← raw.getAppArgs.allM checkFixed do return raw
    let e := raw.headBeta
    if let .letE _ _ v b _ := e then
      unless ← checkFixed v do return e
      return ← unfoldUserCond checkFixed (b.instantiate1 v) fuel
    if let .const c _ := e.getAppFn then
      if !Silent.toolchain (← getEnv) c && !(← isRecursiveDefinition c) then
        -- Validate ALL runtime arguments BEFORE unfolding `c` so an unused parameter cannot drop non-scalar work (`R5-3`):
        unless ← e.getAppArgs.allM checkFixed do return e
        if let some e' ← unfoldDefinition? e then
          -- Validate ALL nested `.letE` / beta-redex subterms inside the unfolded body (`R5-4`):
          unless ← checkAllSubtermsFixed checkFixed e' do return e
          return ← unfoldUserCond checkFixed e' fuel
    return e

/-- Match the `ite` condition against `n % cand == 0` (or `0 == n % cand`, `n % cand != 0` with swapped branches,
    `n % cand = 0`, `0 = n % cand`). Returns `(cand, activeBranch, inactiveBranch, mkCondNormProof)` where
    `mkCondNormProof yes no` proves `(ite cond dec brTrue brFalse) = (if n % cand == 0 then activeBranch else inactiveBranch)`. -/
def matchDivCond? (checkFixed : Expr → MetaM Bool) (dom : Dom) (accTy condProp decInst brTrue brFalse : Expr) :
    MetaM (Option (Expr × Expr × Expr × (Expr → MetaM Expr))) := do
  -- `R8-1`: Validate the runtime `Decidable` decision procedure `decInst` (unfolding at most fixed-cost user condition helpers
  -- when `decInst` mentions them via `instDecidableEqBool (isDiv n d) true`)!
  let decUnf ← unfoldUserCond checkFixed decInst
  let decFixed ← (do
    if ← checkFixed decUnf then return true
    -- When `condProp` is `userCond args = Bool.true`, `decInst` is `@instDecidableEqBool (userCond args) true` (never a user predicate `Divides` with custom `Decidable`!):
    let dClean := decUnf.consumeMData
    if dClean.isAppOfArity ``instDecidableEqBool 2 then
      let a0 ← unfoldUserCond checkFixed dClean.getAppArgs[0]!
      let a1 ← unfoldUserCond checkFixed dClean.getAppArgs[1]!
      return (← checkFixed a0) && (← checkFixed a1)
    return false)
  unless decFixed do return none
  -- Also ensure `condProp` itself is either a direct Boolean equality `bExpr = Bool.true` or a canonical `Eq` (`s1` guard):
  let rawEq? := condProp.consumeMData.eq?
  unless rawEq?.isSome do return none
  let z ← dom.zero
  let domTy := dom.ty
  let u ← getDecLevel accTy
  let condUnf ← unfoldUserCond checkFixed condProp
  -- Case 1: Boolean equality `(bExpr = true)`
  if let some (_, bExpr, tConst) := condUnf.consumeMData.eq? then
    if tConst.isConstOf ``Bool.true then
      let bClean ← unfoldUserCond checkFixed bExpr
      match bClean.getAppFnArgs with
      | (``BEq.beq, #[_, beqInst, lhsRaw, rhsRaw]) =>
        let lhs ← unfoldUserCond checkFixed lhsRaw
        let rhs ← unfoldUserCond checkFixed rhsRaw
        unless (← checkFixed beqInst) && (← checkFixed lhs) && (← checkFixed rhs) do return none
        unless ← BucketTable.compares bClean lhs rhs do return none
        if let some (nMod, cand) := modArgs? lhs then
          if nMod == dom.val then
            if ← checkFixed cand then
              if ← isDefEq rhs z then
                let mkPf (_ : Expr) : MetaM Expr :=
                  mkEqRefl (mkAppN (.const ``ite [u]) #[accTy, condProp, decInst, brTrue, brFalse])
                return some (cand, brTrue, brFalse, mkPf)
        if let some (nMod, cand) := modArgs? rhs then
          if nMod == dom.val then
            if ← checkFixed cand then
              if ← isDefEq lhs z then
                let mkPf (modZeroExpr : Expr) : MetaM Expr := do
                  mkAppOptM (Carried.here ``DivisorLaws.ite_beq_zero_swap)
                    #[some domTy, some accTy, none, none, some modZeroExpr, some z, some brTrue, some brFalse]
                return some (cand, brTrue, brFalse, mkPf)
      | (``bne, #[_, beqInst, lhsRaw, rhsRaw]) =>
        let lhs ← unfoldUserCond checkFixed lhsRaw
        let rhs ← unfoldUserCond checkFixed rhsRaw
        unless (← checkFixed beqInst) && (← checkFixed lhs) && (← checkFixed rhs) do return none
        unless ← BucketTable.compares bClean lhs rhs do return none
        if let some (nMod, cand) := modArgs? lhs then
          if nMod == dom.val then
            if ← checkFixed cand then
              if ← isDefEq rhs z then
                let mkPf (modZeroExpr : Expr) : MetaM Expr := do
                  mkAppOptM (Carried.here ``DivisorLaws.ite_bne_swap)
                    #[some domTy, some accTy, none, some modZeroExpr, some z, some brFalse, some brTrue]
                return some (cand, brFalse, brTrue, mkPf)
      | _ => pure ()
  -- Case 2: Propositional equality `n % cand = 0` or `0 = n % cand`
  if let some (eqTy, lhsRaw, rhsRaw) := condUnf.consumeMData.eq? then
    if ← isDefEq eqTy domTy then
      let lhs ← unfoldUserCond checkFixed lhsRaw
      let rhs ← unfoldUserCond checkFixed rhsRaw
      unless (← checkFixed lhs) && (← checkFixed rhs) do return none
      if let some (nMod, cand) := modArgs? lhs then
        if nMod == dom.val then
          if ← checkFixed cand then
            if ← isDefEq rhs z then
              let mkPf (modZeroExpr : Expr) : MetaM Expr := do
                mkAppOptM (Carried.here ``DivisorLaws.ite_prop_eq_beq)
                  #[some domTy, some accTy, none, some modZeroExpr, some z, some brTrue, some brFalse]
              return some (cand, brTrue, brFalse, mkPf)
      if let some (nMod, cand) := modArgs? rhs then
        if nMod == dom.val then
          if ← checkFixed cand then
            if ← isDefEq lhs z then
              let mkPf (modZeroExpr : Expr) : MetaM Expr := do
                mkAppOptM (Carried.here ``DivisorLaws.ite_prop_eq_swap_beq)
                  #[some domTy, some accTy, none, some modZeroExpr, some z, some brTrue, some brFalse]
              return some (cand, brTrue, brFalse, mkPf)
  return none

/-- Table of right-commutative binary operators: `(accTypeConst, opConst, rcommLaw, commLaw?)`.
    Note (`R5-1`): arbitrary-precision `Nat`/`Int` multiplication is intentionally excluded because reordering
    factors changes multi-precision operand bit-lengths across iterations. -/
def rcommTable : List (Name × List Name × Name × Option Name) := [
  (``Nat, [``HAdd.hAdd, ``Nat.add], ``DivisorLaws.rcomm_nat_add, some ``DivisorLaws.comm_nat_add),
  (``Nat, [``Max.max], ``DivisorLaws.rcomm_nat_max, none),
  (``Nat, [``Min.min], ``DivisorLaws.rcomm_nat_min, none),
  (``Int, [``HAdd.hAdd, ``Int.add], ``DivisorLaws.rcomm_int_add, some ``DivisorLaws.comm_int_add),
  (``Int, [``Max.max], ``DivisorLaws.rcomm_int_max, none),
  (``Int, [``Min.min], ``DivisorLaws.rcomm_int_min, none),
  (``UInt64, [``HAdd.hAdd, ``UInt64.add], ``DivisorLaws.rcomm_u64_add, some ``DivisorLaws.comm_u64_add),
  (``UInt64, [``HMul.hMul, ``UInt64.mul], ``DivisorLaws.rcomm_u64_mul, some ``DivisorLaws.comm_u64_mul),
  (``UInt64, [``HXor.hXor, ``UInt64.xor], ``DivisorLaws.rcomm_u64_xor, some ``DivisorLaws.comm_u64_xor),
  (``UInt64, [``HOr.hOr, ``UInt64.lor], ``DivisorLaws.rcomm_u64_or, some ``DivisorLaws.comm_u64_or),
  (``UInt64, [``HAnd.hAnd, ``UInt64.land], ``DivisorLaws.rcomm_u64_and, some ``DivisorLaws.comm_u64_and),
  (``UInt32, [``HAdd.hAdd, ``UInt32.add], ``DivisorLaws.rcomm_u32_add, some ``DivisorLaws.comm_u32_add),
  (``UInt32, [``HMul.hMul, ``UInt32.mul], ``DivisorLaws.rcomm_u32_mul, some ``DivisorLaws.comm_u32_mul),
  (``UInt32, [``HXor.hXor, ``UInt32.xor], ``DivisorLaws.rcomm_u32_xor, some ``DivisorLaws.comm_u32_xor),
  (``UInt32, [``HOr.hOr, ``UInt32.lor], ``DivisorLaws.rcomm_u32_or, some ``DivisorLaws.comm_u32_or),
  (``UInt32, [``HAnd.hAnd, ``UInt32.land], ``DivisorLaws.rcomm_u32_and, some ``DivisorLaws.comm_u32_and),
  (``Int64, [``HAdd.hAdd, ``Int64.add], ``DivisorLaws.rcomm_i64_add, some ``DivisorLaws.comm_i64_add),
  (``Int32, [``HAdd.hAdd, ``Int32.add], ``DivisorLaws.rcomm_i32_add, some ``DivisorLaws.comm_i32_add)]

/-- Extract `(opFn, lhs, rhs)` from a 2-operand arithmetic / bitwise / lattice call. -/
def binArgs? (e : Expr) : Option (Name × Expr × Expr) :=
  let (c, args) := e.consumeMData.getAppFnArgs
  if args.size ≥ 2 then some (c, args[args.size - 2]!, args[args.size - 1]!) else none

/-- Given `yesD` over `(acc : accTy)` and `(d : domTy)`, recognize `(op : accTy → domTy → accTy, hcomm, mkYesEq)`
    where `mkYesEq dVal` proves `yesD[d := dVal] = op acc dVal`. -/
def matchReducer? (accTy domTy acc d yesD : Expr) :
    MetaM (Option (Expr × Expr × (Expr → MetaM Expr) × String)) := do
  let uAcc ← getDecLevel accTy
  let uDom ← getDecLevel domTy
  -- Divisor-independent update (e.g. `acc + 1` divisor count on any type):
  if !yesD.containsFVar d.fvarId! then
    let g ← mkLambdaFVars #[acc] yesD
    let op ← withLocalDeclD `b accTy fun b =>
      withLocalDeclD `x domTy fun x =>
        mkLambdaFVars #[b, x] (mkApp g b).headBeta
    let hcomm := mkAppN (.const (Carried.here ``DivisorLaws.rcomm_const) [uAcc, uDom]) #[domTy, accTy, g]
    let mkEq (dVal : Expr) : MetaM Expr := mkEqRefl (yesD.replaceFVar d dVal)
    return some (op, hcomm, mkEq, "count")
  let .const accConst _ ← whnfR accTy | return none
  let some (opConst, lhs, rhs) := binArgs? yesD | return none
  let some (_, _, rcommLaw, commLaw?) := rcommTable.find? fun (ac, ops, _, _) => ac == accConst && ops.contains opConst
    | return none
  -- Rebuild binary call with arbitrary `(a, b)`:
  let args := yesD.consumeMData.getAppArgs
  let mkBin (a b : Expr) : Expr :=
    mkAppN yesD.consumeMData.getAppFn ((args.extract 0 (args.size - 2)).push a |>.push b)
  if lhs == acc && !rhs.containsFVar acc.fvarId! then
    let w ← mkLambdaFVars #[d] rhs
    let op ← withLocalDeclD `b accTy fun b =>
      withLocalDeclD `x domTy fun x =>
        mkLambdaFVars #[b, x] (mkBin b (mkApp w x).headBeta)
    let hcomm := mkAppN (.const (Carried.here rcommLaw) [uDom]) #[domTy, w]
    let mkEq (dVal : Expr) : MetaM Expr := mkEqRefl (mkBin acc (rhs.replaceFVar d dVal))
    return some (op, hcomm, mkEq, toString opConst)
  if rhs == acc && !lhs.containsFVar acc.fvarId! then
    let some commLaw := commLaw? | return none
    let w ← mkLambdaFVars #[d] lhs
    let op ← withLocalDeclD `b accTy fun b =>
      withLocalDeclD `x domTy fun x =>
        mkLambdaFVars #[b, x] (mkBin b (mkApp w x).headBeta)
    let hcomm := mkAppN (.const (Carried.here rcommLaw) [uDom]) #[domTy, w]
    let mkEq (dVal : Expr) : MetaM Expr := do
      let wd := lhs.replaceFVar d dVal
      return mkApp2 (mkConst (Carried.here commLaw)) wd acc
    return some (op, hcomm, mkEq, toString opConst)
  return none

/-- True when `e` is erased at runtime (a `Sort`, proof term, type, or `Prop`/`Type`-valued family). -/
def isErased (e : Expr) : MetaM Bool := do
  if e.isSort then return true
  if e.hasLooseBVars then return false
  if ← isProof e then return true
  let ty ← inferType e
  if ty.isSort then return true
  forallTelescopeReducing ty fun _ r => return r.isSort

/-- Scalar / `O(1)` array-read types allowed as parameters to fixed-cost typeclass instances. -/
def isAllowedScalarInstanceArgType (ty : Expr) : MetaM Bool := do
  let t ← whnfR ty
  let (c, args) := t.getAppFnArgs
  if [``Nat, ``Int, ``Bool, ``Char,
      ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize,
      ``Int8, ``Int16, ``Int32, ``Int64, ``ISize,
      ``Float, ``Float32].contains c then
    return true
  if c == ``Fin && args.size == 1 then return true
  return false

/-- Allowed `O(1)` non-`Decidable` scalar / array-indexing typeclasses (explicitly excluding `Decidable` proposition instances
    whose terms carry runtime operand expressions that MUST be validated structurally!). -/
def allowedStaticScalarClasses : List Name :=
  [``HAdd, ``Add, ``HSub, ``Sub, ``HMul, ``Mul, ``HDiv, ``Div, ``HMod, ``Mod, ``Neg,
   ``HAnd, ``AndOp, ``HOr, ``OrOp, ``HXor, ``XorOp,
   ``HShiftLeft, ``ShiftLeft, ``HShiftRight, ``ShiftRight, ``Complement,
   ``Max, ``Min, ``OfNat, ``BEq, ``LT, ``LE, ``Ord, ``DecidableEq,
   ``Std.PreorderPackage, ``Std.LinearPreorderPackage, ``Std.LinearOrderPackage,
   ``GetElem]

/-- True when `e` is a canonical toolchain-synthesized `O(1)` scalar or `Array`/`ByteArray` indexing typeclass instance
    (rejecting local `⟨fun ...⟩` instances, `Decidable*`, `List` indexing, and `O(m)` `Array`/`ByteArray`/`String` comparisons). -/
def isCanonicalFixedClassInstance (env : Environment) (e : Expr) : MetaM Bool := do
  let t := e.consumeMData
  let .const head _ := t.getAppFn | return false
  unless Silent.toolchain env head do return false
  let clsTy ← whnfR (← inferType t)
  let (clsName, clsArgs) := clsTy.getAppFnArgs
  unless allowedStaticScalarClasses.contains clsName do return false
  -- Reject any `List` constants and any `pow` constants:
  if t.getUsedConstants.any (fun c => c.getRoot == `List || c.components.any (fun | .str _ s => s == "pow" | _ => false)) then
    return false
  unless t.getUsedConstants.all (fun c => Silent.toolchain env c || (env.find? c).any (· matches .thmInfo _)) do return false
  if clsName == ``GetElem then
    -- `GetElem coll idx elem valid`: allow only `Array`, `ByteArray`, and `Vector` indexed by `Nat` or `Fin`!
    unless clsArgs.size ≥ 2 do return false
    let collWhnf ← whnfR clsArgs[0]!
    let idxWhnf ← whnfR clsArgs[1]!
    let collOk := collWhnf.isAppOfArity ``Array 1 || collWhnf.isConstOf ``ByteArray || collWhnf.isAppOfArity ``Vector 2
    let idxOk := idxWhnf.isConstOf ``Nat || idxWhnf.isAppOfArity ``Fin 1
    return collOk && idxOk
  else
    -- Arithmetic, bitwise, `OfNat`, `Max`, `Min`, `BEq`, `LT`, `LE`: every type argument of the class MUST be a scalar type
    -- (never `Array`, `ByteArray`, `String`, `Substring`, `List`, or `Prod`)!
    for ca in clsArgs do
      if (← inferType ca).isSort then
        unless ← isAllowedScalarInstanceArgType ca do return false
    return true

/-- Positive `O(1)` fixed-cost toolchain scalar/indexing constant allowlist (rejects `*.pow`, `Nat.gcd`, `Nat.decidableBallLT`,
    `Nat.fold`, `List.getElem`, `Array.instBEq`, `String.instBEq`, and all user functions). -/
def isScalarStepConst (env : Environment) (c : Name) : Bool :=
  let hasNonFixedComp := c.components.any fun
    | .str _ s => s == "pow" || s == "gcd" || s == "lcm" || s.startsWith "decidableBall" || s.startsWith "decidableExists"
    | _ => false
  Silent.toolchain env c && !hasNonFixedComp && (
    Silent.isFixed c ||
    [``Nat.zero, ``Nat.succ, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod,
     ``Nat.beq, ``Nat.ble, ``Nat.decEq, ``Nat.decLt, ``Nat.decLe, ``Nat.pred,
     ``Nat.land, ``Nat.lor, ``Nat.xor,
     ``Nat.toUInt8, ``Nat.toUInt16, ``Nat.toUInt32, ``Nat.toUInt64, ``Nat.toUSize,
     ``Nat.toInt8, ``Nat.toInt16, ``Nat.toInt32, ``Nat.toInt64, ``Nat.toISize,
     ``Int.ofNat, ``Int.negSucc, ``Int.add, ``Int.sub, ``Int.mul, ``Int.neg, ``Int.natAbs,
     ``Int.tdiv, ``Int.tmod, ``Int.ediv, ``Int.emod, ``Int.fdiv, ``Int.fmod,
     ``Int.decEq, ``Int.decLt, ``Int.decLe,
     ``ByteArray.get, ``ByteArray.uget, ``Vector.get,
     ``Array.size, ``ByteArray.size, ``Vector.size,
     ``Prod.mk, ``Prod.fst, ``Prod.snd, ``Fin.mk, ``Fin.val,
     ``HAdd.hAdd, ``Add.add, ``HSub.hSub, ``Sub.sub, ``HMul.hMul, ``Mul.mul,
     ``HDiv.hDiv, ``Div.div, ``HMod.hMod, ``Mod.mod, ``Neg.neg,
     ``HAnd.hAnd, ``AndOp.and, ``HOr.hOr, ``OrOp.or, ``HXor.hXor, ``XorOp.xor,
     ``HShiftLeft.hShiftLeft, ``ShiftLeft.shiftLeft, ``HShiftRight.hShiftRight, ``ShiftRight.shiftRight,
     ``Complement.complement, ``Max.max, ``Min.min, ``OfNat.ofNat,
     ``BEq.beq, ``bne, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``Eq, ``Ne, ``And, ``Or, ``Not,
     ``ite, ``dite, ``Decidable.decide, ``Decidable.isTrue, ``Decidable.isFalse,
     ``instDecidableEqBool, ``instDecidableEqNat, ``instDecidableEqChar, ``instDecidableEqFin,
     ``instDecidableEqUInt8, ``instDecidableEqUInt16, ``instDecidableEqUInt32, ``instDecidableEqUInt64, ``instDecidableEqUSize,
     ``instDecidableEqInt8, ``instDecidableEqInt16, ``instDecidableEqInt32, ``instDecidableEqInt64, ``instDecidableEqISize,
     ``instDecidableAnd, ``instDecidableOr, ``instDecidableNot, ``Bool.decEq,
     ``GetElem.getElem, ``Array.instGetElemNatLtSize].contains c)

/-- Verify with bounded structural fuel that an unwrapped runtime scalar expression uses only fixed-cost toolchain
    scalar/array-read operations, contains no runtime `.lam` closures or loop combinators, recursively validates
    every `Decidable` operand expression, and rejects `O(m)` container/string comparisons and `*.pow`. -/
def onlyFixedScalarOps (e : Expr) (fuel : Nat := 64) : MetaM Bool := do
  let fuel + 1 := fuel | return false
  let e ← instantiateMVars e
  if ← isErased e then return true
  let env ← getEnv
  if !e.hasLooseBVars then
    if ← isCanonicalFixedClassInstance env e then
      -- Even for an allowed static class instance, ensure every non-erased sub-argument (e.g. `OfNat` literal or sub-instance) is fixed-cost:
      return ← e.consumeMData.getAppArgs.allM fun a => onlyFixedScalarOps a fuel
  match e with
  | .bvar _ | .fvar _ | .lit _ => return true
  | .mdata _ s | .proj _ _ s => onlyFixedScalarOps s fuel
  | .const c _ => return isScalarStepConst env c
  | .app f a => return (← onlyFixedScalarOps f fuel) && (← onlyFixedScalarOps a fuel)
  | .letE nm ty val body _ =>
    if !(← onlyFixedScalarOps val fuel) then return false
    withLocalDeclD nm ty fun x => onlyFixedScalarOps (body.instantiate1 x) fuel
  | .lam .. | .forallE .. | .mvar _ | .sort _ => return false

/-- True when a raw fold step closure `stepFn` does not precompute non-atomic partial-application arguments once before the loop. -/
def stepClosureAtomicArgs (stepFn : Expr) : MetaM Bool := do
  let s := stepFn.consumeMData
  if s.isLambda || s.isConst || s.isFVar then return true
  if s.isApp && (s.getAppFn.consumeMData.isConst || s.getAppFn.consumeMData.isFVar) then
    return ← s.getAppArgs.allM fun a => do pure ((← isErased a) || (← isAtom a))
  return false

/-- Check that every `.letE` along the spine of an un-zeta-reduced worker/step body binds a fixed-cost scalar value,
    and also recurse under projections `(let ...; inner).2` before any `zetaAll` normalization! -/
def spineLetsFixed (e : Expr) (fuel : Nat := 32) : MetaM Bool := do
  let fuel + 1 := fuel | return false
  let t := (← instantiateMVars e).consumeMData
  match t with
  | .letE nm ty val body _ =>
    if !(← onlyFixedScalarOps val) then return false
    withLocalDeclD nm ty fun x => spineLetsFixed (body.instantiate1 x) fuel
  | .proj _ _ s => spineLetsFixed s fuel
  | _ =>
    if t.isAppOfArity ``Prod.snd 3 || t.isAppOfArity ``Prod.fst 3 then
      spineLetsFixed t.appArg! fuel
    else
      return true

/-- Check that EVERY `.letE` binding and EVERY literal beta-redex argument anywhere inside `e` binds an `onlyFixedScalarOps` value. -/
def allLetsFixed (e : Expr) (fuel : Nat := 64) : MetaM Bool :=
  checkAllSubtermsFixed (onlyFixedScalarOps ·) e fuel

/-- Recognize and prove a paired `O(sqrt n)` divisor fold for `e`. -/
def divisor? (mode : TreeWalk.Mode) (rules : Rules) (log : IO.Ref Log) (e : Expr) : MetaM (Option Hit) := do
  unless e.hasFVar && !e.hasLevelParam do return none
  let some (accTy, bound, step3, rawStepFn, b0, bridgePf?) ← outerFold? e | return none
  let dom := domOfBound bound
  unless ← isAtom dom.val do return none
  -- Ensure `dom.val` actually appears as the dividend `dom.val % _` in `step3` (including behind user condition helpers)
  -- before claiming `divisor-fold`!
  let hasDivMod (t : Expr) : Bool :=
    (t.find? fun s => match modArgs? s with | some (a, _) => a == dom.val | none => false).isSome
  let mentionsDividend ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    withLocalDeclD `hi (← mkAppM ``LT.lt #[i, bound]) fun hi =>
    withLocalDeclD `b accTy fun b => do
      let body := (mkAppN step3 #[i, hi, b]).headBeta
      if hasDivMod body then return true
      let o ← opened rules (·.isAppOfArity ``ite 5) (lets := #[]) (e := body) fun lets c => do
        let ci ← inlined lets c
        if hasDivMod ci then return some ()
        let #[_, cProp, _, _, _] := ci.getAppArgs | return none
        let cUnf ← unfoldUserCond (fun _ => pure true) cProp
        if hasDivMod cUnf then return some ()
        if let some (_, bE, _) := cUnf.consumeMData.eq? then
          if hasDivMod (← unfoldUserCond (fun _ => pure true) bE) then return some ()
        return none
      return o.isSome
  unless mentionsDividend do return none
  let refuse (why : String) : MetaM (Option Hit) := do
    log.modify fun l => { l with left := s!"divisor-fold: {why}" :: l.left }
    return none
  unless (← getEnv).contains (Carried.here ``DivisorLaws.nat_fold) do Carried.add laws
  -- Build `whole` for `Mode.apart` / `Mode.walk` using syntactic replacement of `given`:
  let given := if TreeWalk.isKnown (← getEnv) b0 then #[dom.val] else #[dom.val, b0]
  let mut loop := e
  for a in given.reverse do
    loop ← withLocalDeclD `aFv (← inferType a) fun aFv => do
      let rec replExact (t : Expr) (fuel : Nat) : Expr :=
        match fuel with
        | 0 => t
        | fuel + 1 =>
          let c := t.consumeMData
          if c == a then aFv
          else match c with
            | .app fn arg => .app (replExact fn fuel) (replExact arg fuel)
            | .lam nm ty bd bi => .lam nm (replExact ty fuel) (replExact bd fuel) bi
            | .forallE nm ty bd bi => .forallE nm (replExact ty fuel) (replExact bd fuel) bi
            | .letE nm ty v bd nd => .letE nm (replExact ty fuel) (replExact v fuel) (replExact bd fuel) nd
            | .proj nm idx s => .proj nm idx (replExact s fuel)
            | _ => c
      mkLambdaFVars #[aFv] (replExact loop 128)
  loop ← instantiateMVars loop
  let whole ← mkLambdaFVars (((← getLCtx).sortFVarsByContextOrder (collectFVars {} loop).fvarIds).map mkFVar) loop
  if let .apart f loops := mode then
    unless loops.contains whole do return none
    let new := mkAppN (← TreeWalk.alone (← TreeWalk.fresh (f ++ `_loop)) loop) given
    return some { rule := "apart", parts := [], new, proof := ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e new) }
  if let some why ← rules.still? e then return ← refuse why
  unless ← stepClosureAtomicArgs rawStepFn do
    return ← refuse "step closure precomputes a non-atomic argument once before the loop"
  unless ← onlyFixedScalarOps b0 do
    return ← refuse "initial accumulator is not a fixed-cost scalar expression"
  let parsed ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    withLocalDeclD `hi (← mkAppM ``LT.lt #[i, bound]) fun hi =>
    withLocalDeclD `acc accTy fun acc => do
      let rawApp := (mkAppN step3 #[i, hi, acc]).headBeta
      let some res ← opened rules (·.isAppOfArity ``ite 5) (lets := #[]) (e := rawApp) fun lets choice => do
        for l in lets do
          if let some val ← l.fvarId!.getValue? then
            unless ← onlyFixedScalarOps val do return none
        unless ← allLetsFixed choice do return none
        let #[_, condProp, decInst, brTrue, brFalse] := choice.getAppArgs | return none
        let condInl ← inlined lets condProp
        let decInl ← inlined lets decInst
        let trueInl ← inlined lets brTrue
        let falseInl ← inlined lets brFalse
        return some (condInl, decInl, trueInl, falseInl)
        | return Except.error "step body is not a fixed-cost conditional modulo test"
      let (condInl, decInl, trueInl, falseInl) := res
      if condInl.containsFVar hi.fvarId! || trueInl.containsFVar hi.fvarId! || falseInl.containsFVar hi.fvarId! then
        return .error "step depends on bounds proof"
      let some (cand, activeBr, inactiveBr, mkCondPf) ← matchDivCond? (onlyFixedScalarOps ·) dom accTy condInl decInl trueInl falseInl
        | return .error "condition is not `n % d == 0`"
      unless inactiveBr == acc do return .error "non-divisible branch changes the accumulator"
      unless ← onlyFixedScalarOps activeBr do
        return .error "weight expression is not a fixed-cost scalar step"
      let some candEq ← normCand? dom i hi cand
        | return .error "candidate divisor is not `i + 1`"
      let dCanon ← dom.canonCand i
      let z ← dom.zero
      let modCand ← mkAppM ``HMod.hMod #[dom.val, cand]
      let condNormPf ← mkCondPf modCand
      -- Abstract `cand` syntactically (never via `kabstract`'s `isDefEq` delta-unfolding!) across `activeBr`:
      let activeAbst ← withLocalDeclD `dTmp dom.ty fun dTmp => do
        let replaced : Expr := Id.run do
          let rec go (t : Expr) (fuel : Nat) : Expr :=
            match fuel with
            | 0 => t
            | fuel + 1 =>
              let c := t.consumeMData
              if c == cand then dTmp
              else match c with
                | .app f a => .app (go f fuel) (go a fuel)
                | .lam nm ty bd bi => .lam nm (go ty fuel) (go bd fuel) bi
                | .letE nm ty v bd nd => .letE nm (go ty fuel) (go v fuel) (go bd fuel) nd
                | .proj nm idx s => .proj nm idx (go s fuel)
                | _ => c
          return go activeBr 64
        return replaced.abstract #[dTmp]
      if (activeAbst.instantiate1 z).containsFVar i.fvarId! then
        return .error "active branch uses raw loop index outside the candidate divisor"
      let some (op, hcomm, mkRedEq, opLabel) ←
          withLocalDeclD `d dom.ty fun d => do
            let yesD := activeAbst.instantiate1 d
            let some (op, hcomm, mkEq, lbl) ← matchReducer? accTy dom.ty acc d yesD | return none
            -- Ensure `op` captures no loop-local variable `i`/`hi`/`acc`
            if op.containsFVar i.fvarId! || op.containsFVar hi.fvarId! || op.containsFVar acc.fvarId! then
              return none
            return some (op, hcomm, mkEq, lbl)
        | return .error "reducer is not right-commutative"
      -- Assemble `hstep : ∀ i hi acc, step3 i hi acc = if n % dCanon == 0 then op acc dCanon else acc`:
      let mkCanonIte (cExpr yesExpr : Expr) : MetaM Expr := do
        let m ← mkAppM ``HMod.hMod #[dom.val, cExpr]
        let b ← mkAppM ``BEq.beq #[m, z]
        mkAppM ``ite #[← mkEq b (mkConst ``Bool.true), yesExpr, acc]
      let fam ← withLocalDeclD `x dom.ty fun x => do
        mkLambdaFVars #[x] (← mkCanonIte x (activeAbst.instantiate1 x))
      let candStepPf ← mkCongrArg fam candEq
      let redEqPf ← mkRedEq dCanon
      let famRed ← withLocalDeclD `y accTy fun y => do
        mkLambdaFVars #[y] (← mkCanonIte dCanon y)
      let redStepPf ← mkCongrArg famRed redEqPf
      let stepEq ← mkEqTrans condNormPf (← mkEqTrans candStepPf redStepPf)
      let targetRhs ← mkCanonIte dCanon (mkApp2 op acc dCanon).headBeta
      let stepEqChecked ← mkExpectedTypeHint stepEq (← mkEq rawApp targetRhs)
      return .ok (op, hcomm, ← mkLambdaFVars #[i, hi, acc] stepEqChecked, opLabel)
  match parsed with
  | .error why => return ← refuse why
  | .ok (op, hcomm, hstep, opLabel) =>
    let opFixed ← withLocalDeclD `b accTy fun b =>
      withLocalDeclD `x dom.ty fun x =>
        onlyFixedScalarOps (mkApp2 op b x).headBeta
    unless opFixed do return ← refuse "weight expression is not a fixed-cost scalar step"
    -- `R5-1` & `R6-1`: For divisor-dependent arbitrary-precision `Nat`/`Int` reducers (`opLabel != "count"`, covering
    -- `HAdd.hAdd`, `Nat.add`, `Int.add`, `Max.max`, and `Min.min`), pairing reorders cofactor `n / d` relative to small divisors `d`.
    -- Ensure the divisor weight `w(d)` cannot inject an unbounded external `B`-bit `Nat`/`Int` (`B >> log n`) via free variables
    -- or `Array Nat`/`Array Int` reads, guaranteeing `|w(d)| ≤ poly(n)` (`O(log n)` bits) so `O(sqrt n · log n)` big-integer
    -- arithmetic/comparison work strictly improves on `Ω(n)` trial divisions!
    let .const accTyConst _ ← whnfR accTy | return ← refuse "unsupported accumulator type"
    if (accTyConst == ``Nat || accTyConst == ``Int) && opLabel != "count" then
      let weightBounded ← withLocalDeclD `b accTy fun b =>
        withLocalDeclD `x dom.ty fun x => do
          let body := (mkApp2 op b x).headBeta
          let hasBigElemRead := (body.find? fun s =>
            s.isAppOf ``GetElem.getElem && s.getAppNumArgs ≥ 3 &&
              (s.getAppArgs[2]!.isConstOf ``Nat || s.getAppArgs[2]!.isConstOf ``Int)).isSome
          if hasBigElemRead then return false
          for fvId in (collectFVars {} body).fvarIds do
            if fvId != b.fvarId! && fvId != x.fvarId! && (dom.val.isFVar && fvId == dom.val.fvarId!) == false then
              let fvTy ← whnfR (← fvId.getType)
              let (fc, _) := fvTy.getAppFnArgs
              unless [``Bool, ``Char, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize,
                      ``Int8, ``Int16, ``Int32, ``Int64, ``ISize].contains fc do
                return false
          return true
      unless weightBounded do
        return ← refuse "arbitrary-precision divisor weight depends on an external unbounded value"
    let uAcc ← getDecLevel accTy
    let (lawName, fastName) := match dom with
      | .nat _ => (``DivisorLaws.nat_fold, ``DivisorLaws.fastNat)
      | .u64 _ => (``DivisorLaws.uint64_fold, ``DivisorLaws.fastU64)
      | .u32 _ => (``DivisorLaws.uint32_fold, ``DivisorLaws.fastU32)
    Carried.compileInline fastName
    let new := mkAppN (.const (Carried.here fastName) [uAcc]) #[accTy, dom.val, op, b0]
    let mainPf := mkAppN (.const (Carried.here lawName) [uAcc]) #[accTy, dom.val, op, hcomm, b0, step3, hstep]
    let fullPf ← match bridgePf? with
      | none => pure mainPf
      | some bpf => mkEqTrans bpf mainPf
    if let .walk loops := mode then loops.modify (·.push whole)
    return some {
      rule := "divisor-fold"
      parts := [dom.tag, opLabel]
      new
      proof := ← mkExpectedTypeHint fullPf (← mkEq e new)
    }

def rewrite (mode : TreeWalk.Mode) (rules : Rules) (body : Expr) : MetaM Result := do
  let r ← everywhere (divisor? mode rules) (← IO.mkRef 0) body body
  if r.found.isEmpty then return { r with new := body, proof := ← mkEqRefl body } else return r

end LeanNative.Driver.DivisorFold
