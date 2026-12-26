import LeanNative.Driver.Par
import LeanNative.Driver.ReplaceGate

/-! # Step 2 of the replacement: a kernel `k` and a proof of `f = K.denote k` for a function of the program

The reading of the function is not trusted: the gate checks the theorem, and refuses when the reading is wrong. `find` also
runs two checks that nothing repeats later, `Gate.loudCall?` (effects) and `Gate.followsStock` (the compiled code is that of
the definition). Those, and that `find` offers nothing they refuse, are trusted: `TRUSTED.md`, "Replacement gate".

The pattern is one `Nat.fold` over a `UInt64`, in a function from words to a word. Count, seed, step and result are read
into `Exp`, unfolding `let` and the program's own functions on the way. Reading also writes the term back with the
operations of the prelude, `f'`, so that `f` and `K.denote k` unfold to it side by side. A condition written as a
proposition (`if a = b`) is no unfolding of the Boolean test in `K`: `f'` takes such conditionals as parameters, and
`decided` proves that the two are the same function. Names of the program are not looked at. -/

namespace LeanNative.Driver.KernelOffer
open Lean Meta LeanNative.Replace

deriving instance Repr, BEq for Ty, Op, Cmp, Exp, K

def word : Expr := mkConst ``UInt64

def opConst : Op → Name
  | .add => ``UInt64.add | .sub => ``UInt64.sub | .mul => ``UInt64.mul | .div => ``UInt64.div
  | .mod => ``UInt64.mod | .and => ``UInt64.land | .or => ``UInt64.lor | .xor => ``UInt64.xor

def ops : List (Op × ThreadRules.WOp) :=
  [(.add, .add), (.sub, .sub), (.mul, .mul), (.div, .div), (.mod, .mod), (.and, .and), (.or, .or), (.xor, .xor)]

def relOf (c : Cmp) (a b : Expr) : Expr :=
  match c with
  | .eq => mkApp3 (mkConst ``Eq [1]) word a b
  | .lt => mkApp4 (mkConst ``LT.lt [0]) word (mkConst ``instLTUInt64) a b
  | .le => mkApp4 (mkConst ``LE.le [0]) word (mkConst ``instLEUInt64) a b

def decOf (c : Cmp) (a b : Expr) : Expr :=
  mkApp2 (mkConst (match c with | .eq => ``UInt64.decEq | .lt => ``UInt64.decLt | .le => ``UInt64.decLe)) a b

/-- The test of `K` as a proposition, and how it is decided. -/
def testOf (c : Cmp) (a b : Expr) : Expr × Expr :=
  let t := mkApp2 (mkConst ``Decidable.decide) (relOf c a b) (decOf c a b)
  (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) t (mkConst ``true), mkApp2 (mkConst ``instDecidableEqBool) t (mkConst ``true))

def iteOf (p : Expr × Expr) (t e : Expr) : Expr := mkApp5 (mkConst ``ite [1]) word p.1 p.2 t e

/-- What a step is read against: the parameters, the index of the loop, the value so far, and the three conditionals
    over a proposition. -/
structure Scope where
  params : Array Expr
  idx : Option Expr := none
  acc : Option Expr := none
  conds : Cmp → Expr

/-- The number of terms that may still be read: `let` is unfolded, so a small definition can be a big term. -/
abbrev Read := StateT Nat (OptionT MetaM)

/-- An instance or operation of the term is the prelude's. The program may define its own, and an equation read without
    looking at it is false: the kernel would then compute both sides, for as long as the loop runs. -/
def standard (e prelude : Expr) : MetaM Bool := withReducibleAndInstances (isDefEq e prelude)

/-- The operands of `c` applied to `args`, when that is the operation `op` on words. -/
def operands? (op : Op) (names : ThreadRules.WOp) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let (outer, _, inner, _) := names.names
  let .const c _ := e.getAppFn | return none
  unless (c == outer && e.getAppNumArgs == 6) || (c == inner && e.getAppNumArgs == 4) ||
      (c == opConst op && e.getAppNumArgs == 2) do return none
  unless ← standard e.appFn!.appFn! (mkConst (opConst op)) do return none
  return some (e.appFn!.appArg!, e.appArg!)

/-- A literal of `Nat` or, with `type`, of words. -/
def literal? (e : Expr) (type : Name := ``Nat) : MetaM (Option Nat) := do
  if type == ``Nat then if let some n := e.rawNatLit? then return some n
  let (``OfNat.ofNat, #[.const t _, n, inst]) := e.consumeMData.getAppFnArgs | return none
  let some n := n.rawNatLit? | return none
  let prelude := if type == ``Nat then mkApp (mkConst ``instOfNatNat) (mkRawNatLit n)
    else mkApp (mkConst ``UInt64.instOfNat) (mkRawNatLit n)
  return if t == type && (← standard inst prelude) then some n else none

/-- A condition: the test, its sides, whether it is a proposition in the end, and how the prelude decides it. -/
def readCond (e : Expr) (prop : Bool := true) : (fuel : Nat := 256) → Read (Cmp × Expr × Expr × Bool × Expr)
  | 0 => failure
  | fuel + 1 => do
  let test (c : Cmp) (a b : Expr) := (c, a, b, prop, decOf c a b)
  let e ← whnfCore e
  match e.getAppFnArgs with
  | (``Eq, #[.const ``Bool _, x, .const ``true t]) =>
    let (c, a, b, _) ← readCond x false fuel
    return (c, a, b, false, mkApp2 (mkConst ``instDecidableEqBool) x (.const ``true t))
  | (``Eq, #[.const ``UInt64 _, a, b]) => return test .eq a b
  | (``LT.lt, #[.const ``UInt64 _, i, a, b]) => if ← standard i (mkConst ``instLTUInt64) then return test .lt a b
  | (``LE.le, #[.const ``UInt64 _, i, a, b]) => if ← standard i (mkConst ``instLEUInt64) then return test .le a b
  | (``GT.gt, #[.const ``UInt64 _, i, a, b]) => if ← standard i (mkConst ``instLTUInt64) then return test .lt b a
  | (``GE.ge, #[.const ``UInt64 _, i, a, b]) => if ← standard i (mkConst ``instLEUInt64) then return test .le b a
  | (``BEq.beq, #[.const ``UInt64 _, i, a, b]) =>
    if ← standard i (mkApp2 (mkConst ``instBEqOfDecidableEq [0]) word (mkConst ``instDecidableEqUInt64)) then
      return test .eq a b
  | (``Decidable.decide, #[p, i]) =>
    let r@(_, _, _, _, prelude) ← readCond p false fuel
    unless ← standard i prelude do failure
    return r
  | _ => pure ()
  let some e' ← unfoldDefinition? e | failure
  readCond e' prop fuel

/-- Reads a word: the expression, and the same term over the prelude. -/
def readWord (s : Scope) (e : Expr) : (fuel : Nat := 256) → Read (Exp × Expr)
  | 0 => failure
  | fuel + 1 => do
  let go e := readWord s e fuel
  let budget + 1 ← get | failure
  set budget
  let e ← whnfCore (← instantiateMVars e)
  if let some i := s.params.idxOf? e then return (.param i, e)
  if s.acc == some e then return (.acc, e)
  let f := e.getAppFn
  let args := e.getAppArgs
  let .const c _ := f | failure
  for (op, names) in ops do
    if let some (a, b) ← operands? op names e then
      let (a, a') ← go a
      let (b, b') ← go b
      return (.bin op a b, mkApp2 (mkConst (opConst op)) a' b')
  if (c == ``UInt64.ofNat || c == ``Nat.toUInt64) && args.size == 1 && s.idx == some args[0]! then
    return (.idx, mkApp (mkConst ``UInt64.ofNat) args[0]!)
  let num? ← if (c == ``UInt64.ofNat || c == ``Nat.toUInt64) && args.size == 1 then do
      let some n ← literal? args[0]! <||> (return (← whnf args[0]!).rawNatLit?) | failure
      pure (some n)
    else literal? e ``UInt64
  if let some n := num? then
    let n := n % 2 ^ 64
    return (.lit n, mkApp (mkConst ``UInt64.ofNat) (mkRawNatLit n))
  if c == ``ite && args.size == 5 then
    let (test, a, b, prop, prelude) ← readCond args[1]!
    unless ← standard args[2]! prelude do failure
    let (a, a') ← go a
    let (b, b') ← go b
    let (t, t') ← go args[3]!
    let (e, e') ← go args[4]!
    return (.ite test a b t e, if prop then mkApp4 (s.conds test) a' b' t' e' else iteOf (testOf test a' b') t' e')
  -- a function or constant of the program
  let some e' ← unfoldDefinition? e | failure
  go e'

def condType : Expr := mkForall `a .default word <| mkForall `b .default word <|
  mkForall `t .default word <| mkForall `e .default word word

/-- `(fun a b t e => if a ~ b then t else e) = (fun a b t e => if decide (a ~ b) = true then t else e)` -/
def decided (c : Cmp) : MetaM Expr :=
  withLocalDeclsDND #[(`a, word), (`b, word), (`t, word), (`e, word)] fun xs => do
    let #[a, b, t, e] := xs | throwError "four variables"
    let p := relOf c a b
    let q := testOf c a b
    let same (x : Expr) := mkApp2 (mkConst ``Eq.refl [1]) word x
    let toTest := mkApp4 (mkConst ``Eq.symm [1]) (mkSort 0) q.1 p
      (mkApp2 (mkConst ``decide_eq_true_eq) p (decOf c a b))
    let h := mkAppN (mkConst ``ite_congr [1]) #[word, p, q.1, t, e, t, e, decOf c a b, q.2, toTest,
      .lam `h q.1 (same t) .default, .lam `h (mkNot q.1) (same e) .default]
    xs.foldrM (fun x h => do mkFunExt (← mkLambdaFVars #[x] h)) h

/-- The kernel of a definition and a proof of `f = K.denote k`. -/
def kernelOf? (name : Name) (value : Expr) : MetaM (Option (K × Expr × Expr)) := do
  let tests := [Cmp.eq, .lt, .le]
  withLocalDeclsDND #[(`eq, condType), (`lt, condType), (`le, condType)] fun cs =>
  lambdaTelescope value fun xs body => do
    if xs.isEmpty then return none
    for x in xs do
      unless (← whnfR (← inferType x)).isConstOf ``UInt64 do return none
    unless (← whnfR (← inferType body)).isConstOf ``UInt64 do return none
    let mut body ← zetaReduce body
    -- a definition that only calls another one of the program
    for _ in [0:8] do
      if (body.find? (·.isAppOf ``Nat.fold)).isSome then break
      let some b ← unfoldDefinition? body | break
      body ← zetaReduce b
    let some fold := body.find? (·.isAppOfArity ``Nat.fold 4) | return none
    if fold.hasLooseBVars then return none
    let #[ty, count, step, seed] := fold.getAppArgs | return none
    unless (← whnfR ty).isConstOf ``UInt64 do return none
    let scope : Scope := { params := xs, conds := fun c => cs[tests.idxOf c]! }
    let read : Read (K × Expr) := do
      let count ← whnfCore count
      let (n, n') ← if count.isAppOfArity ``UInt64.toNat 1 then do
          let (n, n') ← readWord scope count.appArg!
          pure (n, mkApp (mkConst ``UInt64.toNat) n')
        else do
          let some n ← literal? count | failure
          unless n < 2 ^ 64 do failure
          pure (Exp.lit n, count)
      let (z, z') ← readWord scope seed
      withLocalDeclD `i (mkConst ``Nat) fun i =>
      withLocalDeclD `h (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) i count) fun h =>
      withLocalDeclD `acc word fun acc => do
        let (s, s') ← readWord { scope with idx := some i, acc := some acc } (mkApp3 step i h acc).headBeta
        let out := body.replace fun e => if e == fold then some acc else none
        let (r, r') ← readWord { scope with acc := some acc } out
        let loop := mkApp4 (mkConst ``Nat.fold [0]) word n' (← mkLambdaFVars #[i, h, acc] s') z'
        let k : K := { params := xs.toList.map fun _ => .u64, count := n, init := z, step := s, result := r }
        return (k, ← mkLambdaFVars (cs ++ xs) (.app (← mkLambdaFVars #[acc] r') loop))
    let some ((k, general), _) ← (read.run 4096).run | return none
    unless k.wf do return none
    -- `general` at the program's conditionals is `f`, at those of `K` it is `K.denote k`
    let fnType ← inferType (mkConst name)
    let mut here := general
    let mut proof := mkApp2 (mkConst ``Eq.refl [1]) (← inferType general) general
    for c in tests do
      let h ← decided c
      let some (_, a, b) := (← inferType h).eq? | return none
      let type := (← whnf (← inferType here)).bindingBody!
      proof := mkAppN (mkConst ``congr [1, 1]) #[condType, type, here, ← there proof, a, b, proof, h]
      here := .app here a
    let statement := mkApp3 (mkConst ``Eq [1]) fnType (mkConst name) (.app (mkConst ``K.denote) (encode k))
    return some (k, statement, ← instantiateMVars proof)
where
  there (proof : Expr) : MetaM Expr := do
    let some (_, _, b) := (← inferType proof).eq? | throwError "no equation"
    return b

/-- The declarations whose code calls `f`. The boxed form, through which `f` is used as a value, is there for every
    function over words; it counts when stock's C text, which holds the constant closures, takes its address. -/
def callers (f : String) (m : IR.LNIR0.Module) (stockC : String) : List String :=
  let boxed := f ++ "___boxed"
  let taken := [s!"(void*){boxed},", s!"(void*)({boxed})"].any fun s => (stockC.splitOn s).length > 1
  m.decls.filterMap fun d =>
    if d.name != f && d.body.callees.contains f && (d.name != boxed || taken) then some d.name else none

/-- A function of the program, its kernel and the theorem the gate is asked about. -/
structure Offer where
  fn : Name
  k : K
  statement : Expr
  proof : Expr

/-- Why no function of the program is looked at. `added` is an import that the compiler has added. -/
def programRefusal? (added : Name := .anonymous) : CoreM (Option String) := do
  let env ← getEnv
  unless env.header.moduleNames.all fun n => n == added || [`Init, `Std].contains n.getRoot do return some "imports"
  if env.header.isModule then return some "module"
  if Par.hasStartup env then return some "startup"
  return none

/-- The definitions that are looked at, in source order. -/
def functions : CoreM (Array (Name × Expr)) := do
  let env ← getEnv
  let impure := (Compiler.LCNF.impureExt.getState env).toList.map (·.2.name)
  let ordered := (impure.map fun n => (Par.sourcePos env n, n)).toArray.qsort fun a b => Prod.lexLt a.1 b.1
  return ordered.filterMap fun (_, n) => do
    let some (.defnInfo ci) := env.find? n | none
    guard (ci.levelParams.isEmpty && ci.safety == .safe)
    return (n, ci.value)

/-- The reason for the receipt if `find` would read no kernel in the program without the import `added`. It decides
    nothing but whether the program is elaborated again for `find`. Like `KernelRoute.attempt` it leaves no trace. -/
def noCandidate? (added : Name) : CoreM (Option String) := do
  let steps ← IO.getNumHeartbeats
  let saved ← get
  try withCurrHeartbeats do
    tryCatchRuntimeEx (do
      if let some why ← programRefusal? added then return some why
      let mut why := "recognition"
      for (n, value) in ← functions do
        try if (← (kernelOf? n value).run').isSome then return none
        catch e => why := s!"reading {n}: {← e.toMessageData.toString}"
      return some why) fun e => return some s!"search: {← e.toMessageData.toString}"
  finally
    set saved
    IO.setNumHeartbeats steps

/-- The first function of the program, in source order, that can be offered; an error is the reason for the receipt. -/
def find (m : IR.LNIR0.Module) (stockC : String) : CoreM (Except String Offer) := do
  if let some why ← programRefusal? then return .error why
  let env ← getEnv
  let mut found : Array (String × Offer) := #[]
  let mut why := "recognition"
  for (n, value) in ← functions do
    let f := IR.LCNFIngest.mangleDeclName "" n
    let some (k, statement, proof) ← try (kernelOf? n value).run' catch e => do
      why := s!"reading {n}: {← e.toMessageData.toString}"
      pure none
      | continue
    if n == `main || (toString n).toName != n || (getExportNameFor? env n).isSome ||
        n.components.any (fun c => c.toString.startsWith "_") then
      why := "name"; continue
    if (callers f m stockC).isEmpty then why := "calls"; continue
    unless callsOnly f m do why := "address"; continue
    if let some c ← Gate.loudCall? n then why := s!"reaches {c}"; continue
    found := found.push (f, { fn := n, k, statement, proof })
  if found.isEmpty then return .error why
  let follows ← Gate.followsStock (found.map (·.1)).toList
  let some (_, o) := found.find? (follows.contains ·.1) | return .error "compiled code"
  return .ok o

end LeanNative.Driver.KernelOffer
