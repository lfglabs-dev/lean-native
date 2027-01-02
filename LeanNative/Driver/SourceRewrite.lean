import LeanNative.Driver.BucketTable
import LeanNative.Driver.TreeWalk
import LeanNative.Driver.DivisorFold
import LeanNative.Driver.SegmentScan
import LeanNative.Driver.ParityButterfly
import LeanNative.Driver.LinearBitFold
import LeanNative.Driver.VectorScalarize
import LeanNative.Driver.SortedSearch
import LeanNative.Driver.MatrixTranspose
import LeanNative.Driver.Silent

/-! # Proved rewrites of a program's definitions, while the program is elaborated

`elaborate` runs the source through Lean's own command loop. After a command that defines a function `f` with a rewrite it adds
* `f._fused`, the new definition, and
* `f._fused_eq : @f = @f._fused`, which the kernel checks and which may rest on the three standard axioms only,
and gives the theorem to Lean's compiler as a `csimp` equation. Stock Lean then compiles every later caller with the new
definition; no compiled code is edited here, and borrowing, inlining and specialisation are Lean's own. If anything fails, the
environment is the one from before the attempt, and the receipt says why. Both names end in a number, so that no source can use them.

Trusted: that Lean's compiler applies a `csimp` theorem correctly, as stock Lean relies on for its library. What an equation cannot
say is the matter of `Silent`: only functions whose calls nobody can see are moved. That check is not proved. It reads definitions,
so it needs a program that does not tell the compiler to run something else. `wanted` leaves all others to `BuildExe.elaborateFile`. -/

namespace LeanNative.Driver.SourceRewrite
open Lean Meta Elab

def fusedName (f : Name) : Name := .num (f ++ `_fused) 1
def takesName (f : Name) : Name := .num (f ++ `_takes) 1
def keyedName (f : Name) : Name := .num (f ++ `_keyed) 1
def apartName (f : Name) (k : Nat) : Name := .num (f ++ `_apart) k
def theoremName (f : Name) : Name := .num (f ++ `_fused_eq) 1

/-- Rewrites that `define?` installed in this environment, in order: `(f, theoremName f, usedTakes)`. `BuildExe.whileCopies`
replays only these equations and `_takes` marks when it compiles a definition again in a fresh toolchain environment. -/
initialize installedExt : EnvExtension (Array (Name × Name × Bool)) ← registerEnvExtension (pure #[])

/-- What became of one function. -/
structure Entry where
  fn : Name
  /-- the rules that were used, in order, each with what it found -/
  rules : List (String × List String) := []
  /-- why other places of the function were left -/
  left : List String := []
  /-- nothing: later code uses the new definition -/
  refused : Option String := none

def Entry.json (e : Entry) : Json :=
  .mkObj <| [("function", toJson (toString e.fn)),
    ("rules", .arr (e.rules.map fun (rule, parts) => .mkObj [("rule", toJson rule), ("parts", toJson parts)]).toArray),
    ("installed", toJson e.refused.isNone)] ++
    (if e.left.isEmpty then [] else [("left", toJson e.left)]) ++
    match e.refused with
    | none => [("theorem", toJson (toString (theoremName e.fn))), ("proof", "kernel-checked")]
    | some why => [("reason", toJson why)]

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Run `act` with none of the options of the source. Some of them would let a declaration in without the kernel, and under
`Elab.async` its refusal would only be logged. -/
def checked {α : Type} (act : CoreM α) : CoreM α := withOptions (fun _ => {}) act

/-- The constants that a new loop drops or adds, besides the functions of the program. -/
def moved : List Name := BucketTable.added ++ TreeWalk.added ++ DivisorFold.added ++ SegmentScan.added ++
  [``Array.map, ``Array.filter, ``Array.filterMap, ``List.map, ``List.filter, ``List.filterMap,
   ``Array.emptyWithCapacity, ``Array.push, ``ByteArray.foldl, ``Vector.mk, ``Vector.set, ``Vector.zipWith,
   ``ite, ``instDecidableEqBool, ``Option.elim]

/-- The loops and fixed-vector operations at which the rules start. -/
def starts : List Name := [``Array.foldl, ``List.foldl, ``ByteArray.foldl,
  ``Array.range, ``List.range, ``Array.ofFn, ``Nat.fold, ``Nat.repeat, ``Vector.set, ``Vector.zipWith]

/-- `e` with each of the variables `lent` behind a call of the identity `name`, which takes its argument: Lean compiles it as a function
with `@[export]`, none of whose parameters is borrowed. It is one only while it is compiled, so its name in C stays its own. -/
def takes (name : Name) (lent : List Expr) (e : Expr) : MetaM Expr := do
  let u := .param `u
  let id ← withLocalDeclD `α (.sort (.succ u)) fun α => withLocalDeclD `a α fun a => mkLambdaFVars #[α, a] a
  addDecl <| .defnDecl { name, levelParams := [`u], type := ← inferType id, value := id, hints := .abbrev, safety := .safe }
  let exported := exportAttr.ext.getState (← getEnv)
  for n in [name, name ++ `_redArg] do setEnv (← ofExcept (exportAttr.setParam (← getEnv) n `taken))
  Carried.compileApart name
  modifyEnv (exportAttr.ext.setState · exported)
  lent.foldrM (init := e) fun x e => do
    let type ← inferType x
    return .letE (← x.fvarId!.getUserName) type (mkApp2 (mkConst name [← getDecLevel type]) type x) (e.abstract #[x]) false

/-- Define `f._fused`, prove `f = f._fused` and register the equation; `none` if there is no producer to join in `f`. Throws if it
cannot be done. It leaves the rules `out` away, and adds to `tried` each that found something. -/
def define? (tried : IO.Ref (List String)) (out : List String) (f : Name) : CoreM (Option Entry) := checked do
  let env ← getEnv
  let some (.defnInfo info) := env.find? f | return none
  if info.safety != .safe || f == `main || (privateToUserName f).isInternalDetail || isNoncomputable env f || hasInitAttr env f then return none
  -- cheap: most functions have no loop or recursive scan helper of a kind that a rule knows
  let hasRecCall ← info.value.getUsedConstants.anyM fun c =>
    if starts.contains c then pure true
    else if Silent.toolchain env c then pure false
    else isRecursiveDefinition c
  unless hasRecCall do return none
  if ← isRecursiveDefinition f then return none
  -- a function with a rewrite of its own is called, not opened: its new loop would be lost
  let helper c := !Silent.toolchain env c && !((Compiler.CSimp.ext.getState env).map.contains c)
  MetaM.run' <| lambdaTelescope info.value fun xs body => do
    let rules := { helper, quiet? := Silent.quiet? moved, still? := Silent.still? moved }
    -- first the tables: a fold over a table would take its outer loop away
    let use (rule : String) (rewrite : Expr → MetaM FoldFusion.Result) (e : Expr) : MetaM FoldFusion.Result := do
      if out.contains rule then return { new := e, proof := ← mkEqRefl e }
      let r ← rewrite e
      unless r.found.isEmpty do tried.modify (rule :: ·)
      return r
    let t ← use "bucket-table" (BucketTable.rewrite rules) body
    let r ← use "fold-fusion" (FoldFusion.rewrite rules) t.new
    let loops ← IO.mkRef #[]
    let w ← use "tree-walk" (TreeWalk.rewrite (.walk loops) rules) r.new
    let dv ← use "divisor-fold" (DivisorFold.rewrite (.walk loops) rules) w.new
    let sg ← use "segment-scan" (SegmentScan.rewrite (.walk loops) rules) dv.new
    let pb ← use "parity-butterfly" (ParityButterfly.rewrite (.walk loops) rules) sg.new
    let lb ← use "linear-bit-fold" (LinearBitFold.rewrite (.walk loops) rules) pb.new
    let ss ← use "sorted-search" (SortedSearch.rewrite (.walk loops) rules) lb.new
    let mt ← use "matrix-transpose" (MatrixTranspose.rewrite (.walk loops) rules) ss.new
    let vs ← use "vector-scalarize" (VectorScalarize.rewrite (.walk loops) rules) mt.new
    let algFound := w.found ++ dv.found ++ sg.found ++ pb.found ++ lb.found ++ ss.found ++ mt.found ++ vs.found
    let found := t.found ++ r.found ++ algFound
    let left := t.left ++ r.left ++ w.left ++ dv.left ++ sg.left ++ pb.left ++ lb.left ++ ss.left ++ mt.left ++ vs.left
    if found.isEmpty then
      return if left.isEmpty then none else some { fn := f, refused := some ("; ".intercalate left) }
    let keep (why : String) : MetaM (Option Entry) := return some { fn := f, refused := some why }
    -- a function that Lean copies into its callers can lose work there, which `f._fused` would not
    let inlined := (Compiler.getInlineAttribute? env f).any (· != .noinline)
    if inlined || Compiler.hasSpecializeAttribute env f || isInstanceCore env f || (← (xs.push body).anyM fun x => return (← isClass? (← inferType x)).isSome) then
      return ← keep "it is copied into its callers"
    -- not only what the rules move: Lean can compute the rest of the function at another time too, and every helper of the
    -- new body must be silent as well
    if mt.found.isEmpty then
      if let some why ← Silent.still? moved body then return ← keep why
      if let some why ← Silent.still? [] vs.new then return ← keep why
    else
      if let some why ← Silent.still? moved (← MatrixTranspose.scrubMatched rules body) then return ← keep why
      if let some why ← Silent.still? [``Array.emptyWithCapacity] (← MatrixTranspose.scrubMatched rules vs.new) then return ← keep why
    let fused := fusedName f
    let us := info.levelParams.map mkLevelParam
    let define (fused : Name) (value : Expr) : MetaM Unit := do
      addDecl <| .defnDecl { info with name := fused, value := ← instantiateMVars (← mkLambdaFVars xs value), hints := .abbrev, all := [fused] }
      Carried.compileApart fused
    let before ← getEnv
    -- does the old code, with a name for the key of each table, compute it in both loops?
    let marks ← IO.mkRef []
    unless t.found.isEmpty do
      let (core, types) := (← getThe Core.State, ← getThe Meta.State)
      define (keyedName f) (← BucketTable.rewrite rules body marks).new
      let computed ← (← marks.get).allM fun mark => Silent.inBothLoops (keyedName f) mark
      -- also the numbers of new variables, on which the order depends in which Lean releases objects
      set core; set types
      unless computed do return ← keep "Lean leaves out a test, and a table would compute its key"
    -- an extracted loop / fixed-vector pipeline is checked on its own domain, and all the rest with
    -- this loop as a function in its place
    unless algFound.isEmpty do
      let (core, types) := (← getThe Core.State, ← getThe Meta.State)
      let why ← do
        let apart (name : Name) (e : Expr) : MetaM Bool := do
          let ls ← loops.get
          let nw ← TreeWalk.rewrite (.apart f ls) rules e
          let nd ← DivisorFold.rewrite (.apart f ls) rules nw.new
          let ns ← SegmentScan.rewrite (.apart f ls) rules nd.new
          let np ← ParityButterfly.rewrite (.apart f ls) rules ns.new
          let nl ← LinearBitFold.rewrite (.apart f ls) rules np.new
          let nss ← SortedSearch.rewrite (.apart f ls) rules nl.new
          let nmt ← MatrixTranspose.rewrite (.apart f ls) rules nss.new
          let nv ← VectorScalarize.rewrite (.apart f ls) rules nmt.new
          define name nv.new
          return nw.found.length + nd.found.length + ns.found.length + np.found.length +
            nl.found.length + nss.found.length + nmt.found.length + nv.found.length == algFound.length
        if !(← apart (apartName f 1) body) || !(← Silent.sameApart f (apartName f 1)) then pure (some "Lean knows more at a loop than it would in the walk")
        else if t.found.isEmpty && r.found.isEmpty then pure none
        else if !(← apart (apartName f 2) r.new) then pure (some "a loop is not there any more")
        else Silent.moreWork? f (apartName f 2)
      set core; set types
      if let some why := why then return ← keep why
    define fused vs.new
    -- a caller must not see that the new function gives back an array that the old one used up
    let lent := (← Silent.onlyLent f fused).filterMap (xs[·]?)
    unless lent.isEmpty do
      setEnv before
      define fused (← takes (takesName f) lent vs.new)
    unless ← Silent.sameArguments f fused do return ← keep "its callers would compute other arguments"
    unless ← Silent.sameToCallers f fused do return ← keep "Lean would know less about it in its callers"
    if (algFound.filter (·.1 != "vector-scalarize")).isEmpty then
      if let some why ← Silent.moreWork? f fused then return ← keep why
    let mut pf ← mkEqTrans (← mkEqTrans (← mkEqTrans (← mkEqTrans (← mkEqTrans
      (← mkEqTrans (← mkEqTrans (← mkEqTrans (← mkEqTrans t.proof r.proof) w.proof) dv.proof) sg.proof)
      pb.proof) lb.proof) ss.proof) mt.proof) vs.proof
    for x in xs.reverse do pf ← mkAppM ``funext #[← mkLambdaFVars #[x] pf]
    let thm := theoremName f
    addDecl <| .thmDecl {
      name := thm, levelParams := info.levelParams, type := ← mkEq (mkConst f us) (mkConst fused us), value := ← instantiateMVars pf }
    for a in ← collectAxioms thm do
      unless allowedAxioms.contains a do throwError "the equation rests on the axiom {a}"
    Compiler.CSimp.add thm .global
    modifyEnv (installedExt.modifyState · (·.push (f, thm, !lent.isEmpty)))
    return some { fn := f, rules := found, left }

/-- Try the rewrite of `f` within limits of its own. After a failure the environment and the messages are as before. `early`: there is
compiled code already that calls `f`. If the rules together are refused, one less may do: a loop that cannot become a walk or a table
does not keep the others from being joined. -/
def attempt (f : Name) (early : Bool) : CoreM (Option Entry) := do
  let before ← get
  let tried ← IO.mkRef []
  let one (out : List String) : CoreM (Option Entry) := do
    let failed (why : String) : CoreM (Option Entry) := do
      set before
      return some { fn := f, refused := some why }
    tryCatchRuntimeEx
      (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 200000 * 1000 }) do
        let e ← define? tried out f
        if (← Core.getMessageLog).hasErrors && !before.messages.hasErrors then failed "the new definition does not compile"
        -- a later caller would have calls of both, and could compute twice what it computes once now
        else if early && e.any (·.refused.isNone) then failed "code that was compiled before calls it"
        else
          if e.all (·.refused.isSome) then set before
          return e)
      fun e => do failed (← e.toMessageData.toString)
  let first ← one []
  let some why := first.bind (·.refused) | return first
  if early then return first
  let found ← tried.get
  let algRules := ["tree-walk", "divisor-fold", "segment-scan", "parity-butterfly", "linear-bit-fold",
    "vector-scalarize", "sorted-search", "matrix-transpose"]
  let algHit := algRules.filter found.contains
  for out in [["tree-walk"], ["divisor-fold"], ["segment-scan"], ["parity-butterfly"],
      ["linear-bit-fold"], ["vector-scalarize"], ["sorted-search"], ["matrix-transpose"], ["bucket-table"],
      algHit, algHit ++ ["bucket-table"]] do
    if out.isEmpty then continue
    unless out.all found.contains do continue
    if let some e ← one out then
      if e.refused.isNone then return some { e with left := s!"without {" and ".intercalate out}: {why}" :: e.left }
  return first

/-- Words with which a source can give a function other code than its definition, or hide that it does; and those for effects in code
that says it has none, which Lean's compiler moves about in the callers of a function by what it knows of that. The next are those
with which a caller sees which values are one object in memory, or how many were made: an equation does not say that. Then two
loops of the library that `Silent.callSites` knows with an empty list to start from, and the names that Lean's compiler makes, by which
`Silent` knows its functions. -/
def compilerWords : List String := ["csimp", "implemented_by", "extern", "export", "macro", "dbg", "unsafe", "markLinear",
  "Ptr", "ptrEq", "Exclusive", "ShareCommon", "shareCommon", "Heartbeats", "allocprof", "initialize",
  "mapTR", "filterTR", "_at_", "_lam", "_elam", "_closed", "_redArg", "_boxed", "_fused"]

/-- The commands with `#` that a source may use, and `#v[…]`. Others, such as `#dump_async_env_state`, list what is in the environment. -/
def plainCommands : List String := ["eval", "check", "check_failure", "print", "reduce", "synth", "guard", "guard_expr", "guard_msgs", "v"]

/-- Is each word after a `#` one of `plainCommands`? -/
def onlyPlainCommands (src : String) : Bool := (src.splitOn "#").drop 1 |>.all fun text =>
  let word := (text.takeWhile fun c => c.isAlphanum || c == '_').toString
  word.isEmpty || plainCommands.contains word

/-- A command without any of these words defines no function for a rule: the folds, `Nat.repeat`, `#v[`/`Vector`, and the outer loops of a table. -/
def loopWords : List String := ["fold", "repeat", "range", "ofFn", "Vector", "#v["]

/-- The attributes that leave a function the code of its definition. Others do not, such as `init`, which computes a constant when the
program starts, or are not known here. -/
def plainAttributes : List String := ["inline", "always_inline", "noinline", "inline_if_reduce", "specialize", "nospecialize", "simp", "ext",
  "grind", "reducible", "irreducible", "semireducible", "instance", "instance_reducible", "default_instance", "match_pattern",
  "inherit_doc", "deprecated", "coe", "refl", "symm", "congr", "elab_as_elim", "class"]

def mentions (text word : String) : Bool := (text.splitOn word).length > 1

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '?' || c == '!'

def hasIdentToken (s ident : String) : Bool := Id.run do
  if ident.isEmpty then return false
  let hay := s.toList.toArray
  let needle := ident.toList.toArray
  let n := hay.size
  let m := needle.size
  if n < m then return false
  for i in [:n - m + 1] do
    let preOk := i == 0 || !isIdentChar hay[i - 1]!
    let postOk := i + m == n || !isIdentChar hay[i + m]!
    if preOk && postOk then
      let mut eq := true
      for j in [:m] do
        if hay[i + j]! != needle[j]! then eq := false
      if eq then return true
  return false

/-- True when `src` defines at least one recursive `def <name>` (e.g. a standalone recursive sorted threshold scan). -/
def hasRecDef (src : String) : Bool :=
  ((src.splitOn "def ").drop 1).any fun seg =>
    let nm := (seg.trimAsciiStart.takeWhile isIdentChar).toString
    !nm.isEmpty && hasIdentToken (seg.trimAsciiStart.dropWhile isIdentChar).toString nm

/-- Is each list of attributes in the source, `@[…]` or `attribute […]`, one of `plainAttributes`? Anything unclear is a no, also in
a comment. -/
def onlyPlainAttributes (src : String) : Bool :=
  let later := (src.splitOn "attribute").drop 1 |>.map (·.trimAsciiStart.toString)
  let lists := (src.splitOn "@[").drop 1 ++ later.map (·.drop 1 |>.toString)
  later.all (·.startsWith "[") && lists.all fun text =>
    let list := (text.splitOn "]").head!
    -- a comment, a string or a name in quotes could hold the `]`, so none of their signs may be there
    list != text && list.all (fun c : Char => c.isAlphanum || c.isWhitespace || "_.,-".contains c) && !mentions list "--" && (list.splitOn ",").all fun item =>
      let words := (item.split Char.isWhitespace).toList.map (·.toString) |>.filter fun w => !["", "local", "scoped"].contains w
      words.head?.any fun w => plainAttributes.contains ((w.dropPrefix "-").toString)

/-- Does the source say `inline` in lists of attributes only? In a term it copies a function that is marked `noinline`. -/
def noInlineTerm (src : String) : Bool :=
  let count (text : String) := (text.splitOn "inline").length - 1
  let lists := (src.splitOn "@[").drop 1 ++ ((src.splitOn "attribute").drop 1)
  count src == (lists.map fun text => count (text.splitOn "]").head!).sum

/-- The options that a source may set, with those below them. Others change the code that the compiler makes, or show it: with
`trace.Compiler.result` a source can see which function `run` calls, and `#guard_msgs` makes an error of it. -/
def plainOptions : List Name := [`autoImplicit, `relaxedAutoImplicit, `linter, `pp, `maxRecDepth, `Elab.async]

/-- Does the source set `plainOptions` only? -/
def onlyPlainOptions (src : String) : Bool := (src.splitOn "set_option").drop 1 |>.all fun text =>
  let name := (text.trimAsciiStart.takeWhile (!·.isWhitespace)).toString
  plainOptions.any fun o => name == toString o || name.startsWith s!"{o}."

/-- Only a source of this kind is elaborated here: it has a loop or recursive definition, it imports nothing but `Init` and `Std`, and it says nothing to
the compiler about the code of a function. `elaborate` looks at the imported files too. -/
def wanted (src : String) : IO Bool := do
  unless ((loopWords ++ ["map"]).any (mentions src) || hasRecDef src) && !compilerWords.any (mentions src) && onlyPlainAttributes src && noInlineTerm src && onlyPlainOptions src && onlyPlainCommands src do return false
  let (header, _, _) ← Parser.parseHeader (Parser.mkInputContext src "")
  return (headerToImports header).all fun i => ofLibrary i.module
where ofLibrary (m : Name) := m.getRoot == `Init || m.getRoot == `Std

structure State where
  /-- the last function that the compiler has seen -/
  last : Option Name := none
  entries : Array Entry := #[]

/-- After a command: look at the functions that it defines. -/
def afterCommand : StateT State Command.CommandElabM Unit := do
  let env ← getEnv
  let last := (← get).last
  let fresh := (IR.declMapExt.getEntries env).takeWhile (some ·.name != last) |>.map (·.name) |>.reverse
  for f in fresh do
    -- `where` and `mutual`, or a command that does not say `foldl`
    let early := fresh.any fun g => g != f && ((env.find? g).bind (·.value? (allowOpaque := true))).any (·.getUsedConstants.contains f)
    if let some e ← Command.liftCoreM (attempt f early) then
      modify fun s => { s with entries := s.entries.push e }
  let env ← getEnv
  modify fun s => { s with last := (IR.declMapExt.getEntries env).head?.map (·.name) }

def report (messages : MessageLog) : IO Unit := do
  for m in messages.toList do unless m.isSilent do IO.print (← m.toString)

/-- `Lean.Elab.runFrontend` with rewrites, and the entries of the receipt; no environment if the source has errors.
`none`, before any message, if an imported file is not the library's. -/
def elaborate (src filePath : String) (modName : Name) (options : Options) :
    IO (Option (Option Environment × Array Entry)) := do
  let input := Parser.mkInputContext src filePath
  let (header, parser, messages) ← Parser.parseHeader input
  -- as `runFrontend` does. The second changes the variables that the compiler makes, and with them the order in which it
  -- releases objects
  let opts := Elab.async.setIfNotSet (Lean.internal.cmdlineSnapshots.setIfNotSet options true) true
  let (env, messages) ← processHeader header opts messages input (mainModule := modName)
  -- the library itself, in which no module defines commands, and not a project with the same names
  unless (← Silent.onlyToolchain env) && env.header.moduleNames.all wanted.ofLibrary do
    return none
  let mut front : Frontend.State := { commandState := Command.mkState env {} opts, parserState := parser, cmdPos := parser.pos }
  let mut state : State := {}
  -- the commands whose messages are not printed yet; other threads can still be at work on them
  let mut running : Array Command.State := #[{ front.commandState with messages }]
  let mut recNames : Array String := #[]
  let mut failed := messages.hasErrors
  let mut done := failed
  if failed then report messages
  while !done do
    -- `Frontend.processCommand`, which would drop the errors of the parser
    let scope := front.commandState.scopes.head!
    let context : Parser.ParserModuleContext := {
      env := front.commandState.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (stx, parsed, syntaxErrors) := Parser.parseCommand input context front.parserState {}
    let ((), next) ← ((Frontend.elabCommandAtFrontend stx) { inputCtx := input }).run
      { front with parserState := parsed, cmdPos := front.parserState.pos, commands := front.commands.push stx }
    done := Parser.isTerminalCommand stx
    running := running.push { next.commandState with messages := syntaxErrors ++ next.commandState.messages }
    let cmdText := String.Pos.Raw.extract src front.parserState.pos next.parserState.pos
    let defSegs := (cmdText.splitOn "def ").drop 1
    let mut definedHere : Array String := #[]
    for seg in defSegs do
      let nm := (seg.trimAsciiStart.takeWhile isIdentChar).toString
      if !nm.isEmpty then
        definedHere := definedHere.push nm
        let bodyAfterName := (seg.trimAsciiStart.dropWhile isIdentChar).toString
        if hasIdentToken bodyAfterName nm && !recNames.contains nm then
          recNames := recNames.push nm
    let callsPrevRec := !definedHere.isEmpty &&
      recNames.any fun nm => !definedHere.contains nm && hasIdentToken cmdText nm
    let folds := loopWords.any (mentions cmdText) || callsPrevRec
    front := { next with commandState := { next.commandState with messages := {}, snapshotTasks := #[] } }
    unless done || folds do continue
    for command in running do
      let messages := command.snapshotTasks.foldl (init := command.messages) fun log task =>
        task.get.getAll.foldl (init := log) fun log snap => log ++ snap.diagnostics.msgLog
      failed := failed || messages.hasErrors
      report messages
    running := #[]
    -- a file of the module system hides its definitions from later code
    unless env.header.isModule || failed do
      let (((), s), next) ← ((Frontend.runCommandElabM (afterCommand.run state)) { inputCtx := input }).run front
      state := s
      front := { next with commandState := { next.commandState with messages := {}, snapshotTasks := #[] } }
  if failed && state.entries.any (·.refused.isNone) then
    IO.eprintln "[lean-native] the file was elaborated with proved rewrites of its definitions; --no-rewrites turns them off"
  return some (if failed then none else some front.commandState.env, state.entries)

end LeanNative.Driver.SourceRewrite
