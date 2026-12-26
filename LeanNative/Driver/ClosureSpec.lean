module

public import Lean
public import Lean.Compiler.LCNF.EmitC
public import LeanNative.Driver.SpecEffects
import all Lean.Compiler.LCNF.Specialize
import all Lean.Compiler.LCNF.SimpleGroundExpr
import all Lean.Compiler.LCNF.ElimDeadBranches
import all Lean.Compiler.LCNF.PublicDeclsExt

/-! # Functions specialised at known function arguments

Lean's compiler specialises a function at a function argument only if it is marked `@[specialize]`. Here the
unmarked functions of the program get the same treatment. The source is elaborated once, with stock's
compiler; `recording` notes each run of the compiler and the environment it started from. `respecialised`
then runs the compiler, and nothing else, again on the same definitions in the same environments, with one
difference: after a function is compiled, its entry in the specialiser's table also names the parameters
that are functions and stay fixed in its recursion. Lean's specialiser does the rest: one copy for each pair
of function and argument, captured values as further parameters.

The entries are marked as those of a function that is itself a copy, so an argument that is only passed on
makes no copy, and the function itself keeps the code it has without them. -/

public section

namespace LeanNative.Driver.ClosureSpec
open Lean Compiler LCNF

/-- One run of the compiler during the elaboration. -/
structure Run where
  ctx : Core.Context
  state : Core.State
  names : Array Name
  baseOpts : Options

/-- The runs that led to an environment, the last one first. A branch that is dropped takes its runs with it. -/
initialize runsExt : EnvExtension (List Run) ←
  registerEnvExtension (pure []) (asyncMode := .sync)
    (replay? := some fun old new _ s =>
      (new.take (new.length - old.length)).filter (fun run => !s.any (·.names == run.names)) ++ s)

/-- Runs `act` with a compiler that notes its successful runs. -/
def recording {α} (act : IO α) : IO α := do
  let compile ← compileDeclsRef.get
  compileDeclsRef.set fun names baseOpts => do
    let state ← get
    let run := { ctx := ← read, names, baseOpts, state := { state with
      env := runsExt.setState state.env [], messages := {}, infoState := {}, snapshotTasks := #[], traceState := {} } }
    compile names baseOpts
    modifyEnv (runsExt.modifyState · (run :: ·))
  try act finally compileDeclsRef.set compile

/-- `env` with what the compiler has written so far in `code`. -/
def withCodeOf (code env : Environment) : Environment :=
  let env := baseExt.setState env (baseExt.getState code)
  let env := monoExt.setState env (monoExt.getState code)
  let env := impureExt.setState env (impureExt.getState code)
  let env := impureSigExt.setState env (impureSigExt.getState code)
  let env := declOrderExt.setState env (declOrderExt.getState code)
  let env := publicDeclsExt.setState env (publicDeclsExt.getState code)
  let env := closedTermCacheExt.setState env (closedTermCacheExt.getState code)
  let env := auxDeclCacheExt.setState env (auxDeclCacheExt.toEnvExtension.getState code)
  let env := EnvExtension.setState simpleGroundDeclExt env (EnvExtension.getState simpleGroundDeclExt code)
  let env := PersistentEnvExtension.setState specExtension env (PersistentEnvExtension.getState specExtension code)
  let env := PersistentEnvExtension.setState Specialize.specCacheExt env (PersistentEnvExtension.getState Specialize.specCacheExt code)
  let env := PersistentEnvExtension.setState UnreachableBranches.functionSummariesExt env (PersistentEnvExtension.getState UnreachableBranches.functionSummariesExt code)
  PersistentEnvExtension.setState IR.declMapExt env (PersistentEnvExtension.getState IR.declMapExt code)

/-- For each parameter of `decl`, whether the body calls it: directly, or by passing it on to a parameter that
`called` says is called. -/
def calledParams (called : Name → Array Bool) (decl : Decl .pure) : Array Bool := Id.run do
  let .code code := decl.value | return decl.params.map fun _ => false
  let note (c : Code .pure) : StateM FVarIdSet Unit := do
    let .let { value, .. } _ := c | return
    match value with
    | .fvar f args => unless args.isEmpty do modify (·.insert f)
    | .const g _ args =>
      for arg in args, isCalled in called g do
        if let (.fvar f, true) := (arg, isCalled) then modify (·.insert f)
    | _ => return
  let ((), found) := (code.forM note).run {}
  return decl.params.map fun p => found.contains p.fvarId

/-- The specialiser's entries for one run of the compiler. A function that has the user's `@[specialize]` or
`@[nospecialize]` keeps what they say. -/
def entriesFor (names : Array Name) (wanted : Decl .pure → Bool) : CoreM (Array SpecEntry) := do
  let env ← getEnv
  let decls := names.filterMap fun n => getDeclCore? env baseExt ((Compiler.isUnsafeRecName? n).getD n)
  if decls.isEmpty then return #[]
  let ofEntry (n : Name) : Array Bool :=
    ((getSpecEntryCore? env n).map (·.paramsInfo.map (· matches .fixedHO | .user))).getD #[]
  let mut called : NameMap (Array Bool) := decls.foldl (init := {}) fun m d => m.insert d.name (d.params.map fun _ => false)
  for _ in decls do
    let now := called
    called := decls.foldl (init := called) fun m d =>
      m.insert d.name (calledParams (fun n => (now.find? n).getD (ofEntry n)) d)
  let auto := fun n (marked : Option (Array Nat)) => marked == some #[] || (marked.isNone && decls.any fun d => d.name == n && wanted d)
  let entries ← (computeSpecEntries decls auto (decls.map fun _ => true)).run
  return entries.filterMap fun e =>
    let isCalled := (called.find? e.declName).getD #[]
    let infos := e.paramsInfo.mapIdx fun i info => if info matches .fixedHO && !isCalled.getD i false then .other else info
    if (getSpecializationArgs? env e.declName).isNone && infos.any (· matches .fixedHO) then
      some { e with paramsInfo := infos } else none

/-- Runs the compiler again for each of `runs`; after each run `wanted` functions get their entries. -/
def replay (runs : List Run) (wanted : Decl .pure → Bool) : CoreM Environment := do
  let mut code? : Option Environment := none
  for run in runs do
    let env := (code?.map (withCodeOf · run.state.env)).getD run.state.env
    let ctx := { run.ctx with initHeartbeats := ← IO.getNumHeartbeats, cancelTk? := none }
    let act := do
      LCNF.main run.names run.baseOpts
      for entry in ← entriesFor run.names wanted do
        modifyEnv (specExtension.addEntry · entry)
    let ((), state) ← act.run ctx { run.state with env }
    code? := some state.env
  let final ← getEnv
  return (code?.map (withCodeOf · final)).getD final

/-- The largest function that is copied, in the compiler's count of instructions. -/
def maxSize : Nat := 400
/-- The most copies of one function. -/
def maxCopies : Nat := 16
/-- The code may grow by half of what stock has, and by `slack` instructions. -/
def slack : Nat := 1000

/-- The function that `name` is a copy of: `g` for `g._at_.caller.spec_3`. -/
def copyOf? : Name → Option Name
  | .str p s => (copyOf? p).or (if s == "_at_" then some p else none)
  | .num p _ => copyOf? p
  | .anonymous => none

/-- The functions of the program that got a copy, once for each copy. -/
def copied (env : Environment) : List Name :=
  (declOrderExt.getState env).1.filterMap fun n =>
    match n with
    | .str _ s => if s.startsWith "spec_" then copyOf? n else none
    | _ => none

/-- Which of the copied functions `copies` make `wrong` differ from stock's code: those that `wrong` is a copy of,
or else those whose copies it calls (`called`), or else all. -/
def causes (copies : List Name) (wrong : Name) (called : List Name) : List Name :=
  let within (n : Name) := copies.filter fun g => (n.toString.splitOn s!"{g}._at_").length > 1
  [within wrong, called.flatMap within].find? (!·.isEmpty) |>.getD copies

def codeSize (env : Environment) : Nat :=
  (impureExt.getState env).foldl (fun n _ d => n + d.size) 0

/-- Whether a function gets an entry. `@[noinline]` asks to keep the call, inlined functions have no calls. -/
def eligible (env : Environment) (dropped : List Name) (d : Decl .pure) : Bool :=
  d.size ≤ maxSize && !d.inlineable && !hasNoInlineAttribute env d.name && !dropped.contains d.name

/-- The environment with the code in which functions are specialised at known function arguments, or `none` to
keep stock's code: nothing to do, too much growth, messages that differ (`SpecEffects`), an error of the
compiler, or a second run of the compiler that does not give stock's code when it has no further entries. `stockC` is what stock's `emitC` gives. -/
def respecialised (stockC : String) : CoreM (Option Environment) := do
  let stock ← getEnv
  if stock.header.isModule then return none
  let runs := (runsExt.getState stock).reverse
  let known := (copied stock).eraseDups
  let rec within (rounds : Nat) (dropped : List Name) : CoreM (Option Environment) := do
    let env ← replay runs (eligible stock dropped)
    let copies := (copied env).filter fun g => (specExtension.getState env).specInfo.contains g && !known.contains g
    if copies.isEmpty then return none
    let many := copies.eraseDups.filter fun g => copies.count g > maxCopies
    let bad ← if many.isEmpty then
        if codeSize env > codeSize stock * 3 / 2 + slack then return none
        let some wrong ← SpecEffects.mismatches stock env | return none
        pure (wrong.flatMap fun (f, called) => causes copies f called).eraseDups
      else pure many
    match rounds, bad with
    | _, [] => return some env
    | 0, _ => return none
    | rounds + 1, bad => within rounds (bad ++ dropped)
  let state ← get
  let keepStock : Exception → CoreM (Option Environment) := fun _ => do set state; return none
  tryCatchRuntimeEx (handler := keepStock) do
    let some env ← within 4 [] | return none
    let again ← replay runs fun _ => false
    unless (declOrderExt.getState again).1 == (declOrderExt.getState stock).1 do return none
    setEnv again
    let same := (← emitC `Main) == stockC
    setEnv stock
    return if same then some env else none

end LeanNative.Driver.ClosureSpec
