import LeanNative.Driver.FoldFusion

/-! # Proved rewrites of a program's definitions, before any code is made

`build-exe` first elaborates the source as always. `candidates` looks for rewrites in that finished environment; without one
the build goes on with it, unchanged. Otherwise `again` elaborates the same source a second time, and right after the
command that defines a function `f` with a rewrite it adds
* `f._fused`, the new definition, and
* `f._fused_eq : @f = @f._fused`, which the kernel checks and which may rest on the three standard axioms only,
and gives the theorem to Lean's compiler as a `csimp` equation. Stock Lean then compiles every later caller with the new
definition; no compiled code is edited here, and borrowing, inlining and specialisation are Lean's own.

Trusted: that Lean's compiler applies a `csimp` theorem correctly, as stock Lean relies on for its library. `quietReason?`
covers what an equation cannot say. Everything else can only fail: then the first environment is used, and the receipt says why. -/

namespace LeanNative.Driver.SourceRewrite
open Lean Meta Elab

/-- What became of one function. -/
structure Entry where
  fn : Name
  /-- per joined fold, its producers from the last to the first -/
  folds : List (List FoldFusion.Stage) := []
  /-- nothing: the program is built with the new definition -/
  refused : Option String := none

def Entry.json (e : Entry) : Json :=
  let stage : FoldFusion.Stage → Json
    | .map => "map" | .filter => "filter" | .filterMap => "filterMap"
  .mkObj <| [("function", toJson (toString e.fn)), ("rule", "fold-fusion"),
    ("folds", .arr (e.folds.map fun f => .arr (f.map stage).toArray).toArray),
    ("installed", toJson e.refused.isNone)] ++
    match e.refused with
    | none => [("theorem", toJson s!"{e.fn}._fused_eq"), ("proof", "kernel-checked")]
    | some why => [("reason", toJson why)]

/-- Pure code that prints: the order and the number of its messages could change. By convention the toolchain marks
functions that may panic with `!`. -/
def isLoud : Name → Bool
  | n@(.str _ s) => s.contains '!' || s.startsWith "panic" ||
      [``dbgTrace, ``dbgTraceVal, ``dbgTraceIfShared, ``dbgStackTrace, ``dbgSleep].contains n
  | _ => false

/-- Why the code of the program's constant `n` need not be the code of its definition. -/
def overridden? (env : Environment) (n : Name) : Option String :=
  if (Compiler.getImplementedBy? env n).isSome then some s!"{n} is implemented_by another function"
  else if isExtern env n then some s!"{n} is extern"
  else if hasInitAttr env n then some s!"{n} is computed by an initializer"
  else match env.find? n with
    | some (.defnInfo c) => if c.safety != .safe then some s!"{n} is unsafe or partial" else none
    | some (.opaqueInfo _) => some s!"{n} is opaque or partial"
    | some (.axiomInfo _) => some s!"{n} is an axiom"
    | _ => none

/-- The constants of the program: its own file and the modules it imports from outside the toolchain. -/
def ofProgram (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => !([`Init, `Std, `Lean].contains (env.header.moduleNames[i.toNat]?.getD .anonymous).getRoot)
  | none => env.contains n

/-- Why the equation of `root` may not tell the whole behaviour of its code; `none` if it does. Looks at everything of the
program that `root` reaches. -/
def quietReason? (env : Environment) (root : Name) : Option String := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [root]
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n || !ofProgram env n then continue
    seen := seen.insert n
    if let some why := overridden? env n then return some why
    let some c := env.find? n | continue
    let used := match c with
      | .defnInfo d => d.value.getUsedConstants.toList
      | _ => []
    if let some d := used.find? isLoud then return some s!"{n} uses {d}, which can print"
    todo := used ++ todo
  return none

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Run `act` with none of the options of the source. Some of them would let a declaration in without the kernel, and under
`Elab.async` its refusal would only be logged. -/
def checked {α : Type} (act : CoreM α) : CoreM α := withOptions (fun _ => {}) act

/-- Define `f._fused` and prove `f = f._fused`; `none` if there is nothing to join in `f`. Throws if it cannot be done. -/
def define? (f : Name) : CoreM (Option (List (List FoldFusion.Stage))) := checked do
  let env ← getEnv
  let some (.defnInfo info) := env.find? f | return none
  if info.safety != .safe || f == `main || (privateToUserName f).isInternalDetail || isNoncomputable env f then return none
  -- cheap: most functions have no fold
  unless info.value.getUsedConstants.any fun c => FoldFusion.sequences.any (·.fold == c) do return none
  MetaM.run' <| lambdaTelescope info.value fun xs body => do
    let some (folds, new, pf) ← FoldFusion.rewrite? (ofProgram env) body | return none
    if let some why := quietReason? env f then throwError why
    let fused := f ++ `_fused
    let us := info.levelParams.map mkLevelParam
    addDecl <| .defnDecl { info with
      name := fused, value := ← instantiateMVars (← mkLambdaFVars xs new), hints := .abbrev, all := [fused] }
    -- what the program asked for `f` holds for its replacement
    if let some kind := Compiler.getInlineAttribute? env f then
      setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) fused kind))
    if let some which := Compiler.specializeAttr.getParam? env f then
      setEnv (← ofExcept (Compiler.specializeAttr.setParam (← getEnv) fused which))
    compileDecls #[fused]
    let mut pf := pf
    for x in xs.reverse do pf ← mkAppM ``funext #[← mkLambdaFVars #[x] pf]
    let thm := f ++ `_fused_eq
    addDecl <| .thmDecl {
      name := thm, levelParams := info.levelParams, type := ← mkEq (mkConst f us) (mkConst fused us), value := ← instantiateMVars pf }
    for a in ← collectAxioms thm do
      unless allowedAxioms.contains a do throwError "the equation rests on the axiom {a}"
    return some folds

/-- The functions with a rewrite. The environment is left as it was. -/
def candidates : CoreM (Array Entry) := do
  let env ← getEnv
  if env.header.isModule then return #[]
  let mut out := #[]
  for (f, _) in env.constants.map₂.toList do
    try
      if let some folds ← define? f then out := out.push { fn := f, folds }
    catch e => out := out.push { fn := f, refused := some (← e.toMessageData.toString) }
    setEnv env
  return out.qsort fun a b => a.fn.lt b.fn

/-- Why the constants `roots` of `a` are not the same in `b`; `none` if they are. Lean numbers the helpers that it makes itself,
and the numbers can differ, so such a constant is compared by what it stands for. -/
def difference? (a b : Environment) (roots : List Name) : Option String := Id.run do
  let own (env : Environment) (n : Name) := env.constants.map₂.contains n
  let mut same : Std.HashMap Name Name := {}
  let mut todo := roots.map fun n => (n, n)
  while true do
    let (n, m) :: rest := todo | break
    todo := rest
    if let some m' := same[n]? then
      if m == m' then continue else return some s!"{n} stands for two constants the second time"
    unless n == m || (n.isInternalDetail && m.isInternalDetail) do return some s!"{n} has become {m}"
    same := same.insert n m
    let (some c, some d) := (a.find? n, b.find? m) | return some s!"{n} is missing the second time"
    for (x, y) in [(some c.type, some d.type), (c.value? (allowOpaque := true), d.value? (allowOpaque := true))] do
      let consts (e : Option Expr) := (e.map (·.getUsedConstants)).getD #[]
      let (us, vs) := (consts x, consts y)
      unless us.size == vs.size do return some s!"{n} is different the second time"
      let pairs := us.zip vs |>.filter fun (u, v) => own a u || u != v
      let rename (e : Expr) := e.replace fun
        | .const u ls => (pairs.find? (·.1 == u)).map fun (_, v) => .const v ls
        | _ => none
      unless x.map rename == y do return some s!"{n} is different the second time"
      todo := pairs.toList ++ todo
  return none

/-- Commands that only declare something. Any other, such as `#eval`, could act on the world, and must not run twice. -/
def declares : List SyntaxNodeKind := [``Parser.Command.declaration, ``Parser.Command.«mutual», ``Parser.Command.«namespace»,
  ``Parser.Command.«section», ``Parser.Command.«end», ``Parser.Command.«open», ``Parser.Command.«variable», ``Parser.Command.«universe»,
  ``Parser.Command.«set_option», ``Parser.Command.«attribute», ``Parser.Command.«export», ``Parser.Command.«deriving»,
  ``Parser.Command.moduleDoc, ``Parser.Command.eoi, ``Parser.Command.«in», ``Parser.Command.notation, ``Parser.Command.mixfix,
  ``Parser.Command.«syntax», ``Parser.Command.«macro», ``Parser.Command.«macro_rules»]

/-- The first command of the source that `declares` does not list, with the syntax as it is at that point. -/
def other? (input : Parser.InputContext) (state : Parser.ModuleParserState) (s : Command.State) : Option SyntaxNodeKind :=
  let scope := s.scopes.head!
  let (cmd, _, _) := Parser.parseCommand input
    { env := s.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } state {}
  if declares.contains cmd.getKind then
    if cmd.getKind == ``Parser.Command.«in» then cmd.getArgs.find? (fun a => !a.isAtom && !declares.contains a.getKind) |>.map (·.getKind)
    else none
  else some cmd.getKind

/-- Elaborate the source again and install the rewrites of `fns`. -/
def again (src filePath : String) (modName : Name) (opts : Options) (first : Environment) (fns : List Name) :
    IO (Except String Environment) := do
  let input := Parser.mkInputContext src filePath
  let (header, parser, messages) ← Parser.parseHeader input
  if messages.hasErrors then return .error "the header does not parse the second time"
  let (env, messages) ← processHeader header opts messages input (mainModule := modName)
  let step : Frontend.FrontendM Unit := do
    let mut left := fns
    let mut done := false
    while !done do
      if let some kind := other? input (← get).parserState (← Frontend.getCommandState) then
        throw <| .userError s!"the source has a command that may act: {kind}"
      done ← Frontend.processCommand
      for f in left do
        unless (← Frontend.getCommandState).env.contains f do continue
        left := left.erase f
        Frontend.runCommandElabM <| Command.liftCoreM do
          let some _ ← define? f | throwError "{f}: no rewrite the second time"
          Compiler.CSimp.add (f ++ `_fused_eq) .global
    unless left.isEmpty do
      let log := (← Frontend.getCommandState).messages.toList.filter (·.severity == .error)
      throw <| .userError s!"{left} not found the second time {← log.mapM (·.toString)}"
  try
    let (_, s) ← (step.run { inputCtx := input }).run
      { commandState := Command.mkState env messages opts, parserState := parser, cmdPos := parser.pos }
    if s.commandState.messages.hasErrors then return .error "the second elaboration reports errors"
    let env := s.commandState.env
    -- the same program: nothing the additions could have changed for a later command
    let roots := first.constants.map₂.toList.map (·.1) |>.filter (!·.isInternalDetail)
    if let some why := difference? first env roots then return .error why
    return .ok env
  catch e => return .error (toString e)

/-- The environment to build from, and the entries of the receipt. The caller has enabled initializers, for the import of `again`. -/
def run (src filePath : String) (modName : Name) (opts : Options) (env : Environment) : IO (Environment × Array Entry) := do
  let ctx : Core.Context := { fileName := filePath, fileMap := src.toFileMap, options := opts }
  let (found, _) ← candidates.toIO ctx { env }
  let wanted := found.filter (·.refused.isNone)
  if wanted.isEmpty then return (env, found)
  match ← again src filePath modName opts env (wanted.map (·.fn)).toList with
  | .ok new => return (new, found)
  | .error why => return (env, found.map fun e => if e.refused.isNone then { e with refused := some why } else e)

end LeanNative.Driver.SourceRewrite
