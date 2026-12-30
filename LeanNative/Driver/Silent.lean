import Lean
import LeanNative.IR.ToolchainOrigin

/-! # Can anybody see when a function of the program is called?

A rewrite that is a theorem keeps all results, but it may call a function at another time, or not at all. That shows if the
call prints, panics, starts a task, runs code that came in as an argument, or does not end. `quiet?` accepts a function only
if everything that it can run is known to do none of this. What it does not know, it refuses.

It follows the code that runs: the definition, and in the toolchain also the `implemented_by` function and the `csimp` replacement
of each constant. A program that says such things itself does not come here (`SourceRewrite.wanted`). The end points are the toolchain's C functions on numbers, strings and arrays. -/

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

/-- Are all imported modules the toolchain's, with its `Init` among them? The places of the files decide, not the names. Another
program can declare the names used here itself. -/
def onlyToolchain (env : Environment) : IO Bool := do
  return env.header.moduleNames.contains `Init && (← env.header.moduleNames.allM (IR.isToolchainModule ·))

/-- Not declared by the program, if `onlyToolchain`. -/
def toolchain (env : Environment) (n : Name) : Bool := (env.getModuleIdxFor? n).isSome

/-- The next constants whose code runs if `n` runs, or why `n` is refused. -/
def step (env : Environment) (n : Name) : Except String (List Name) := do
  -- functions by `partial_fixpoint`, which need not end
  if (`Lean.Order).isPrefixOf n then throw s!"{n} may not end"
  let other := (Compiler.CSimp.ext.getState env).map.find? n |>.map (·.toDeclName) |>.filter (· != n) |>.toList
  if let some (.opaqueInfo _) := env.find? n then unless isExtern env n do throw s!"{n} is opaque or partial"
  if isExtern env n then
    if toolchain env n && isPureC n then return other else throw s!"{n} is code outside Lean that may do more than compute"
  if hasInitAttr env n then throw s!"{n} is computed by an initializer"
  if let some m := Compiler.getImplementedBy? env n then
    -- other parts of the toolchain hide loops without end this way, such as `while`
    if toolchain env n && (`WellFounded :: pureRoots).contains m.getRoot then return m :: other
    throw s!"{n} is implemented_by another function"
  match env.find? n with
  | some (.defnInfo c) =>
    if c.safety != .safe && !toolchain env n then throw s!"{n} is unsafe or partial"
    return other ++ c.value.getUsedConstants.toList
  | some (.axiomInfo _) => if erased.contains n then return other else throw s!"{n} is an axiom"
  | some _ => return other
  | none => throw s!"{n} is unknown"

/-- Why the code that `roots` can run is not known to be silent. -/
def reach? (env : Environment) (roots : List Name) : Option String := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    match step env n with
    | .ok next => todo := next ++ todo
    | .error why => return some why
  return none

/-- No value of type `type` holds code: no function, no `Thunk`, no `Task`, no instance of a class. A value of a type variable can
hold code, which runs if the program has a proof of what the type is. `seen` are the types looked at so far. -/
def holdsNoCode (type : Expr) (fuel : Nat := 24) : StateT (Std.HashSet Expr) MetaM Bool := do
  let fuel + 1 := fuel | return false
  if ← isProp type then return true
  let type ← whnf type
  if type.isSort || (← get).contains type then return true
  modify (·.insert type)
  let .const c us := type.getAppFn | return false
  if c == ``Task then return false
  if toolchain (← getEnv) c && (pureRoots.contains c || c == ``BitVec) && c != ``Array then return true
  let some (.inductInfo i) := (← getEnv).find? c | return false
  let args := type.getAppArgs
  i.ctors.allM fun k => do
    let t ← instantiateForall (← instantiateTypeLevelParams (← getConstVal k) us) (args.extract 0 i.numParams)
    forallTelescope t fun xs _ => xs.allM fun x => do holdsNoCode (← inferType x) fuel

def isData (type : Expr) : MetaM Bool := (holdsNoCode type).run' {}

/-- Why somebody could see when `e` is computed; `none` if nobody can. `more` are constants that the rewrite moves with it. -/
def still? (more : List Name) (e : Expr) : MetaM (Option String) := do
  for x in (collectFVars {} e).fvarIds do
    unless ← isData (← x.getType) do return some s!"{← x.getUserName} may hold code that comes from the caller"
  return reach? (← getEnv) (e.getUsedConstants.toList ++ more)

/-- The same for the calls of the function `g` for the elements of an array or list. -/
def quiet? (more : List Name) (g : Expr) : MetaM (Option String) := do
  let .forallE _ dom _ _ ← whnf (← inferType g) | return some "not a function"
  unless ← isData dom do return some s!"an element of type {← ppExpr dom} may hold code"
  still? more g

/-! ## What Lean's compiler made of a function

Lean drops an argument that a function does not use, together with the work for it, and computes a term without variables only once.
Both are decided after its own simplifications, so the compiled code is asked and not the definition. -/

open Compiler.LCNF in
/-- The compiled code of a function of the program, before Lean takes out of it what it computes once. -/
def compiled? (n : Name) : CoreM (Option (Decl .pure × Code .pure)) := do
  if toolchain (← getEnv) n then return none
  let some d ← getMonoDecl? n | return none
  let .code c := d.value | return none
  return some (d, c)

open Compiler.LCNF in
/-- Which of its parameters `n` uses. With `through` a parameter does not count if it is only handed to a function that does not use
it; one that a loop only hands to itself is not used either. -/
def used (through : Bool) (n : Name) (fuel : Nat := 64) : StateT (NameMap (Array Bool)) CoreM (Option (Array Bool)) := do
  let fuel + 1 := fuel | return none
  if let some known := (← get).find? n then return known
  let some (d, c) ← compiled? n | return none
  modify (·.insert n (d.params.map fun _ => false))
  let args (as : Array (Arg .pure)) (mask : Array Bool) : List FVarId :=
    as.toList.zipIdx.filterMap fun | (.fvar x, i) => if mask.getD i true then some x else none | _ => none
  let ((), vars) ← (c.forM fun
    | .let l _ => do
      let found ← match l.value with
        | .const g _ as => do
          let mask ← if through then used through g fuel else pure none
          pure (args as (mask.getD #[]))
        | .fvar x as => pure (x :: args as #[])
        | .proj _ _ x => pure [x]
        | _ => pure []
      modify (found ++ ·)
    | .jmp _ as => modify (args as #[] ++ ·)
    | .cases k => modify (k.discr :: ·)
    | .return x => modify (x :: ·)
    | _ => pure () : StateT (List FVarId) (StateT (NameMap (Array Bool)) CoreM) Unit).run []
  let vars := Std.HashSet.ofList vars
  let mask := d.params.map (vars.contains ·.fvarId)
  modify (·.insert n mask)
  return some mask

/-- Do the callers of `f` have to compute the same arguments if they call `new` in its place? `new` is never copied into a caller. `f` can
be, and then only what it uses in the end counts. -/
def sameArguments (f new : Name) : CoreM Bool := do
  let some mask ← (used false new).run' {} | return false
  return (← (used false f).run' {}) == some mask && (← (used true f).run' {}) == some mask

/-- Functions that take little work with arguments that are numbers of the source. -/
def small (env : Environment) (n : Name) : Bool :=
  (env.find? n).any (·.isCtor) || [``List.range, ``Array.range, ``Array.mkEmpty, ``Array.emptyWithCapacity, ``Array.push, ``Array.size, ``Array.usize, ``List.toArray].contains n ||
    (toolchain env n && isExtern env n && isPureC n && ![`Array, `String, `Substring, `ByteArray, `FloatArray].contains n.getRoot)

open Compiler.LCNF in
/-- Something that takes work and that Lean computes once for the whole program, in the code that `f` can run. -/
def onceForAll? (f : Name) : CoreM (Option Name) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := [f]
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some (_, c) ← compiled? n | continue
    let ((), calls) ← (c.forM fun
      | .let l _ => match l.value with
        | .const g _ as => do
          -- a function that still waits for arguments does nothing yet
          let waits := (← compiled? g).any fun (d, _) => as.size < d.params.size
          modify ((g, waits) :: ·)
        | _ => pure ()
      | _ => pure () : StateT (List (Name × Bool)) CoreM Unit).run []
    -- the name that Lean gives to such a term
    let once (i : Nat) := n ++ (`_closed).appendIndexAfter i
    if (n matches .str ..) && n.getString!.startsWith "_closed_" then
      if let some (g, _) := calls.find? fun (g, waits) => !waits && !small env g && !((g matches .str ..) && g.getString!.startsWith "_closed_") then return some g
    let mut i := 0
    while (← getMonoDecl? (once i)).isSome do
      todo := once i :: todo
      i := i + 1
    todo := calls.map (·.1) ++ todo
  return none

end LeanNative.Driver.Silent
