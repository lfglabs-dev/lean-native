import LeanNative.Driver.FoldFusion
import LeanNative.Driver.Silent

/-! # Proved rewrites of a program's definitions, while the program is elaborated

`elaborate` runs the source through Lean's own command loop. After a command that defines a function `f` with a rewrite it adds
* `f._fused`, the new definition, and
* `f._fused_eq : @f = @f._fused`, which the kernel checks and which may rest on the three standard axioms only,
and gives the theorem to Lean's compiler as a `csimp` equation. Stock Lean then compiles every later caller with the new
definition; no compiled code is edited here, and borrowing, inlining and specialisation are Lean's own. If anything fails, the
environment is the one from before the attempt, and the receipt says why. Both names end in a number, so that no source can use them.

Trusted: that Lean's compiler applies a `csimp` theorem correctly, as stock Lean relies on for its library. What an equation cannot
say is the matter of `Silent`: only functions whose calls nobody can see are moved. That check is not proved. -/

namespace LeanNative.Driver.SourceRewrite
open Lean Meta Elab

def fusedName (f : Name) : Name := .num (f ++ `_fused) 1
def theoremName (f : Name) : Name := .num (f ++ `_fused_eq) 1

/-- What became of one function. -/
structure Entry where
  fn : Name
  /-- per joined fold, its producers from the last to the first -/
  folds : List (List FoldFusion.Stage) := []
  /-- why other folds or producers of the function were left -/
  left : List String := []
  /-- nothing: later code uses the new definition -/
  refused : Option String := none

def Entry.json (e : Entry) : Json :=
  let stage : FoldFusion.Stage → Json
    | .map => "map" | .filter => "filter" | .filterMap => "filterMap"
  .mkObj <| [("function", toJson (toString e.fn)), ("rule", "fold-fusion"),
    ("folds", .arr (e.folds.map fun f => .arr (f.map stage).toArray).toArray),
    ("installed", toJson e.refused.isNone)] ++
    (if e.left.isEmpty then [] else [("left", toJson e.left)]) ++
    match e.refused with
    | none => [("theorem", toJson (toString (theoremName e.fn))), ("proof", "kernel-checked")]
    | some why => [("reason", toJson why)]

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Run `act` with none of the options of the source. Some of them would let a declaration in without the kernel, and under
`Elab.async` its refusal would only be logged. -/
def checked {α : Type} (act : CoreM α) : CoreM α := withOptions (fun _ => {}) act

/-- The constants that a joined loop drops or adds, besides the functions of the program. -/
def moved : List Name := [``Array.map, ``Array.filter, ``Array.filterMap, ``List.map, ``List.filter, ``List.filterMap,
  ``ite, ``instDecidableEqBool, ``Option.elim]

/-- Define `f._fused`, prove `f = f._fused` and register the equation; `none` if there is no producer to join in `f`. Throws if it
cannot be done. `origins` is filled at the first function with a fold. -/
def define? (origins : IO.Ref (Option (Option Silent.Origins))) (f : Name) : CoreM (Option Entry) := checked do
  let env ← getEnv
  let some (.defnInfo info) := env.find? f | return none
  if info.safety != .safe || f == `main || (privateToUserName f).isInternalDetail || isNoncomputable env f then return none
  -- cheap: most functions have no fold
  unless info.value.getUsedConstants.any fun c => FoldFusion.sequences.any (·.fold == c) do return none
  if ← isRecursiveDefinition f then return none
  if (← origins.get).isNone then origins.set (some (← Silent.origins? env))
  let some (some o) := ← origins.get | return none
  let helper c := !o.toolchain env c && (Silent.overridden? env c).isNone
  MetaM.run' <| lambdaTelescope info.value fun xs body => do
    let r ← FoldFusion.rewrite { helper, quiet? := Silent.quiet? o moved, still? := Silent.still? o moved } body
    if r.found.isEmpty then
      return if r.left.isEmpty then none else some { fn := f, refused := some ("; ".intercalate r.left) }
    if let some why := Silent.overridden? env f then return some { fn := f, folds := r.found, refused := some why }
    let fused := fusedName f
    let us := info.levelParams.map mkLevelParam
    addDecl <| .defnDecl { info with
      name := fused, value := ← instantiateMVars (← mkLambdaFVars xs r.new), hints := .abbrev, all := [fused] }
    -- what the program asked for `f` holds for its replacement
    if let some kind := Compiler.getInlineAttribute? env f then
      setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) fused kind))
    if let some which := Compiler.specializeAttr.getParam? env f then
      setEnv (← ofExcept (Compiler.specializeAttr.setParam (← getEnv) fused which))
    compileDecls #[fused]
    let mut pf := r.proof
    for x in xs.reverse do pf ← mkAppM ``funext #[← mkLambdaFVars #[x] pf]
    let thm := theoremName f
    addDecl <| .thmDecl {
      name := thm, levelParams := info.levelParams, type := ← mkEq (mkConst f us) (mkConst fused us), value := ← instantiateMVars pf }
    for a in ← collectAxioms thm do
      unless allowedAxioms.contains a do throwError "the equation rests on the axiom {a}"
    Compiler.CSimp.add thm .global
    return some { fn := f, folds := r.found, left := r.left }

/-- Try the rewrite of `f` within limits of its own. After a failure the environment and the messages are as before. -/
def attempt (origins : IO.Ref (Option (Option Silent.Origins))) (f : Name) : CoreM (Option Entry) := do
  let before ← get
  let failed (why : String) : CoreM (Option Entry) := do
    set before
    return some { fn := f, refused := some why }
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 50000 * 1000 }) do
      let e ← define? origins f
      if (← Core.getMessageLog).hasErrors && !before.messages.hasErrors then failed "the new definition does not compile"
      else
        if e.all (·.refused.isSome) then set before
        return e)
    fun e => do failed (← e.toMessageData.toString)

/-- What the source can say about `f` to the compiler, also after its definition. -/
structure Marks where
  implementedBy : Option Name
  isExtern : Bool
  hasInit : Bool
  inline : Option Compiler.InlineAttributeKind
  isSpecialize : Bool
  exported : Option Name
  replacement : Option Name
  deriving BEq

def marks (env : Environment) (f : Name) : Marks where
  implementedBy := Compiler.getImplementedBy? env f
  isExtern := isExtern env f
  hasInit := hasInitAttr env f
  inline := Compiler.getInlineAttribute? env f
  isSpecialize := (Compiler.specializeAttr.getParam? env f).isSome
  exported := getExportNameFor? env f
  replacement := Silent.replacement? env f

/-- The program's constants so far, the installed rewrites with the marks of their functions, and the receipt. -/
structure State where
  seen : NameSet := {}
  installed : List (Name × Marks) := []
  entries : Array Entry := #[]

/-- `env` without the `csimp` equation of `f`, in every open scope. -/
def forget (env : Environment) (f : Name) : Environment :=
  Compiler.CSimp.ext.ext.modifyState (asyncMode := .local) env fun s => { s with stateStack := s.stateStack.map fun t =>
    { t with state := { t.state with map := { t.state.map with map₂ := t.state.map.map₂.erase f } } } }

/-- After a command: end the rewrites of functions that got a new mark, and look at the new functions. -/
def afterCommand (origins : IO.Ref (Option (Option Silent.Origins))) : StateT State Command.CommandElabM Unit := do
  for (f, old) in (← get).installed do
    let now := marks (← getEnv) f
    if now == old then continue
    -- from here on the compiler has to see `f` as the source marks it
    if now.replacement == some (fusedName f) then
      modifyEnv (forget · f)
    modify fun s => { s with
      installed := s.installed.filter (·.1 != f)
      entries := s.entries.map fun e =>
        if e.fn == f then { e with left := "a later attribute of the source ends the rewrite" :: e.left } else e }
  let new := (← getEnv).constants.map₂.foldl (init := #[]) fun out n _ => out.push n
  let seen := (← get).seen
  let fresh := new.filter (!seen.contains ·) |>.qsort Name.lt
  let env ← getEnv
  for f in fresh do
    if let some e ← Command.liftCoreM (attempt origins f) then
      -- `where` and `mutual`: the other functions of the command are compiled already
      let early := fresh.any fun g => g != f && ((env.find? g).bind (·.value?)).any (·.getUsedConstants.contains f)
      let e := if early && e.refused.isNone then { e with left := "code of the same command calls the old definition" :: e.left } else e
      modify fun s => { s with entries := s.entries.push e }
      if e.refused.isNone then
        let m := marks (← getEnv) f
        modify fun s => { s with installed := (f, m) :: s.installed }
  let env ← getEnv
  modify fun s => { s with seen := env.constants.map₂.foldl (init := s.seen) fun seen n _ => seen.insert n }

/-- Elaborate the source with rewrites. The environment, unless there are errors, all messages and the receipt. -/
def loop (src filePath : String) (modName : Name) (opts : Options) : IO (Option Environment × MessageLog × Array Entry) := do
  let input := Parser.mkInputContext src filePath
  let (header, parser, messages) ← Parser.parseHeader input
  -- as `runFrontend` does: it changes the variables that the compiler makes, and with them the order in which it releases objects
  let opts := Elab.async.set opts true
  let (env, messages) ← processHeader header opts messages input (mainModule := modName)
  if messages.hasErrors then return (none, messages, #[])
  let mut front : Frontend.State := { commandState := Command.mkState env {} opts, parserState := parser, cmdPos := parser.pos }
  -- Lean empties the messages before each command
  let mut messages := messages
  let mut state : State := {}
  let origins ← IO.mkRef none
  let mut done := false
  while !done do
    let (d, next) ← (Frontend.processCommand { inputCtx := input }).run front
    done := d
    messages := messages ++ next.commandState.messages
    for task in next.commandState.snapshotTasks do
      for snap in task.get.getAll do messages := messages ++ snap.diagnostics.msgLog
    front := { next with commandState := { next.commandState with messages := {}, snapshotTasks := #[] } }
    -- a file of the module system hides its definitions from later code
    unless env.header.isModule || messages.hasErrors do
      let (((), s), next) ← ((Frontend.runCommandElabM ((afterCommand origins).run state)) { inputCtx := input }).run front
      state := s
      messages := messages ++ next.commandState.messages
      front := next
  return (if messages.hasErrors then none else some front.commandState.env, messages, state.entries)

/-- `Lean.Elab.runFrontend` with rewrites, and the entries of the receipt. `none` if the source has errors after a rewrite was
installed: then the caller elaborates it without any. -/
def elaborate (src filePath : String) (modName : Name) (opts : Options) : IO (Option (Option Environment) × Array Entry) := do
  let (env?, messages, entries) ← loop src filePath modName opts
  if env?.isNone && entries.any (·.refused.isNone) then
    let why := "the source has errors after a rewrite"
    return (none, entries.map fun e => if e.refused.isNone then { e with refused := some why } else e)
  for m in messages.toList do
    unless m.isSilent do IO.print (← m.toString)
  return (some env?, entries)

end LeanNative.Driver.SourceRewrite
