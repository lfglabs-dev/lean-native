import Lean
import LeanNative.IR.ToolchainOrigin

/-! # Can anybody see when a function of the program is called?

A rewrite that is a theorem keeps all results, but it may call a function at another time, or not at all. That shows if the
call prints, panics, starts a task, runs code that came in as an argument, or does not end. `Silent.why?` accepts a function only
if everything that it can run is known to do none of this. What it does not know, it refuses.

It follows the code that runs: the definition, the `implemented_by` function and the `csimp` replacement of each constant, also
inside the toolchain. The end points are the toolchain's C functions on numbers, strings and arrays. -/

namespace LeanNative.Driver.Silent
open Lean Meta

/-- The types whose C functions compute a value and do nothing else, if their name has no `!`, which marks those that may panic. -/
def pureRoots : List Name := [`Nat, `Int, `UInt8, `UInt16, `UInt32, `UInt64, `USize, `Int8, `Int16, `Int32, `Int64, `ISize,
  `Float, `Float32, `Bool, `Char, `String, `Substring, `ByteArray, `ByteSlice, `FloatArray, `Array, `mixHash, `mixHash32,
  `strictAnd, `strictOr]

def isPureC (n : Name) : Bool :=
  -- the width of `USize`
  n == ``System.Platform.getNumBits || pureRoots.contains n.getRoot && !n.components.any fun
    | .str _ s => s.contains '!' || s == "markLinear" || s == "propagateMark"
    | _ => true

/-- Axioms that leave no code. -/
def erased : List Name := [``propext, ``Classical.choice, ``Quot.sound, ``lcProof, ``lcUnreachable, ``lcErased, ``lcAny]

/-- For each imported module whether it is the toolchain's. The place of its file decides, not its name (`IR.isToolchainModule`). -/
abbrev Origins := Array Bool

/-- `none` without the toolchain's `Init`, all of it: such a program can declare the names used here itself. -/
def origins? (env : Environment) : IO (Option Origins) := do
  let known ← env.header.moduleNames.mapM fun m =>
    if [`Init, `Std, `Lean].contains m.getRoot then IR.isToolchainModule m else return false
  return if (env.header.moduleNames.zip known).contains (`Init, true) then some known else none

def Origins.toolchain (o : Origins) (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i => o[i.toNat]?.getD false

/-- What the compiler takes for `n` in code that comes after its `csimp` theorem. -/
def replacement? (env : Environment) (n : Name) : Option Name :=
  (Compiler.CSimp.ext.getState env).map.find? n |>.map (·.toDeclName) |>.filter (· != n)

/-- Why the code of the constant `n` need not be the code of its definition. -/
def overridden? (env : Environment) (n : Name) : Option String :=
  if (Compiler.getImplementedBy? env n).isSome then some s!"{n} is implemented_by another function"
  else if isExtern env n then some s!"{n} is extern"
  else if hasInitAttr env n then some s!"{n} is computed by an initializer"
  else match replacement? env n, env.find? n with
    | some m, _ => some s!"a csimp theorem replaces {n} by {m}"
    | _, some (.defnInfo c) => if c.safety != .safe then some s!"{n} is unsafe or partial" else none
    | _, some (.opaqueInfo _) => some s!"{n} is opaque or partial"
    | _, some (.axiomInfo _) => some s!"{n} is an axiom"
    | _, _ => none

/-- The next constants whose code runs if `n` runs, or why `n` is refused. -/
def step (o : Origins) (env : Environment) (n : Name) : Except String (List Name) := do
  -- functions by `partial_fixpoint`, which need not end
  if (`Lean.Order).isPrefixOf n then throw s!"{n} may not end"
  if let some (.opaqueInfo _) := env.find? n then unless isExtern env n do throw s!"{n} is opaque or partial"
  if isExtern env n then
    if o.toolchain env n && isPureC n then return [] else throw s!"{n} is code outside Lean that may do more than compute"
  if hasInitAttr env n then throw s!"{n} is computed by an initializer"
  if let some m := Compiler.getImplementedBy? env n then
    -- other parts of the toolchain hide loops without end this way, such as `while`
    if o.toolchain env n && (`WellFounded :: pureRoots).contains m.getRoot then return [m]
    throw s!"{n} is implemented_by another function"
  let other := (replacement? env n).toList
  match env.find? n with
  | some (.defnInfo c) =>
    if c.safety != .safe && !o.toolchain env n then throw s!"{n} is unsafe or partial"
    return other ++ c.value.getUsedConstants.toList
  | some (.axiomInfo _) => if erased.contains n then return other else throw s!"{n} is an axiom"
  | some _ => return other
  | none => throw s!"{n} is unknown"

/-- Why the code that `roots` can run is not known to be silent. -/
def reach? (o : Origins) (env : Environment) (roots : List Name) : Option String := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    match step o env n with
    | .ok next => todo := next ++ todo
    | .error why => return some why
  return none

/-- No value of type `type` holds code: no function, no `Thunk`, no `Task`, no instance of a class. A value of a type variable
cannot be run by somebody who does not know the type. -/
partial def isData (o : Origins) (type : Expr) (seen : List Expr := []) (fuel : Nat := 24) : MetaM Bool := do
  if fuel == 0 then return false
  if ← isProp type then return true
  let type ← whnf type
  if type.isSort || type.isFVar || seen.contains type then return true
  let .const c us := type.getAppFn | return false
  if c == ``Task then return false
  if o.toolchain (← getEnv) c && (pureRoots.contains c || c == ``BitVec) && c != ``Array then return true
  let some (.inductInfo i) := (← getEnv).find? c | return false
  let args := type.getAppArgs
  i.ctors.allM fun k => do
    let t ← instantiateForall (← instantiateTypeLevelParams (← getConstVal k) us) (args.extract 0 i.numParams)
    forallTelescope t fun xs _ => xs.allM fun x => do isData o (← inferType x) (type :: seen) (fuel - 1)

/-- Why somebody could see when `e` is computed; `none` if nobody can. `more` are constants that the rewrite moves with it. -/
def still? (o : Origins) (more : List Name) (e : Expr) : MetaM (Option String) := do
  for x in (collectFVars {} e).fvarIds do
    unless ← isData o (← x.getType) do return some s!"{← x.getUserName} may hold code that comes from the caller"
  return reach? o (← getEnv) (e.getUsedConstants.toList ++ more)

/-- The same for the calls of the function `g` for the elements of an array or list. -/
def quiet? (o : Origins) (more : List Name) (g : Expr) : MetaM (Option String) := do
  let .forallE _ dom _ _ ← whnf (← inferType g) | return some "not a function"
  unless ← isData o dom do return some s!"an element of type {← ppExpr dom} may hold code"
  still? o more g

end LeanNative.Driver.Silent
