import LeanNative.Driver.ReplaceGate

/-! Diagnostic only. Elaborate a trusted generated trial source, not a linked artifact.
Inspect both members of each trial pair with the production call collector and
quiet list. Neither this pairing convention nor an empty list authorizes installation. -/
open Lean LeanNative.Driver.BuildExe LeanNative.Replace.Gate

/-- Supplement reachedCalls, which records named fap/pap edges, with unresolved
local applications. Never infer that imported code has no such applications. -/
private def indirectSites (root : Name) : CoreM (Array Name) := do
  let locals := Compiler.LCNF.impureExt.getState (← getEnv)
  let mut seen : NameSet := {}
  let mut todo := [root]
  let mut sites := #[]
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some decl := locals.find? n | throwError "missing compiled body {n}"
    let .code body := decl.value | throwError "external local body {n}"
    let (_, (edges, indirect)) := (body.forM (m := StateM (List Name × Bool)) fun c => do
      let .let d _ := c | return
      match d.value with
      | .fap g .. | .pap g .. => if locals.contains g then modify fun s => (g :: s.1, s.2)
      | .fvar .. => modify fun s => (s.1, true)
      | _ => pure ()).run ([], false)
    if indirect then sites := sites.push n
    todo := edges ++ todo
  return sites.qsort Name.lt

/-- Experimental fresh replay: add only flat monomorphic local records over Nat/Bool.
Rebuild the inductive through addDecl, not by transplanting an environment extension.
No structure or projection extension entries or auxiliary definitions such as
casesOn are restored here. The ordinary production comparison remains separate. -/
private def withRecords (user : Environment) (d : DefinitionVal) : CoreM Unit := do
  let (seen, missing) := closureUntil (fun n => !user.constants.map₂.contains n) user.find? d.name
  unless missing.isEmpty do throwError "incomplete dependencies"
  for n in seen.keys.toArray.qsort Name.lt do
    unless user.constants.map₂.contains n do continue
    let some (.inductInfo v) := user.find? n | continue
    let [ctor] := v.ctors | throwError "not a record: {n}"
    let some (.ctorInfo c) := user.find? ctor | throwError "missing constructor: {ctor}"
    unless isStructure user n && v.all == [n] && v.levelParams.isEmpty && v.type == mkSort .one &&
        v.numParams == 0 && v.numIndices == 0 && v.numNested == 0 && !v.isUnsafe && !v.isRec &&
        c.induct == n && !c.isUnsafe && c.numFields > 0 do throwError "unsupported record: {n}"
    let mut ty := c.type
    for _ in [:c.numFields] do
      let .forallE _ field rest _ := ty | throwError "bad constructor: {ctor}"
      unless field.isConstOf ``Nat || field.isConstOf ``Bool do throwError "unsupported field: {ctor}"
      ty := rest
    unless ty == mkConst n do throwError "bad constructor result: {ctor}"
    addDecl (.inductDecl [] 0 [{name := n, type := v.type, ctors := [{name := ctor, type := c.type}]}] false)
    Compiler.LCNF.main #[n] {}
  ThreadRules.addFresh user d

/-- Fresh direct imports for trusted module fixtures only. Preserve the
original flags of direct toolchain imports, not the user extension state. Guard
against non-toolchain transitive dependencies as well. This is not a loader for
untrusted input; elaboration has already executed the fixture. -/
private def cleanModule (user : Environment) (level : OLeanLevel) : CoreM Environment := do
  unless user.header.isModule do throwError "expected module fixture"
  let imports ← user.header.imports.filterM fun i => LeanNative.IR.isToolchainModule i.module
  unless imports.any (·.module == `Init) do throwError "missing Init"
  unsafe Lean.enableInitializersExecution
  let fresh ← Lean.importModules imports {} (loadExts := true) (level := level)
  unless ← fresh.header.moduleNames.allM (fun n => LeanNative.IR.isToolchainModule n) do
    throwError "unexpected non-toolchain dependency"
  return fresh

/-- Record failures *inside* the reconstruction callback before stockCandidates
turns them into misses. A later miss is not necessarily a code difference. -/
private def replayStatus (roots : Array Name) (add : DefinitionVal → CoreM Unit) :
    CoreM (Name → String × Option String) := do
  let symbol := LeanNative.IR.LCNFIngest.mangleDeclName ""
  let attempts ← IO.mkRef ({} : NameMap (Option String))
  let matchesFound ← stockCandidates "" (fun s _ => roots.any (fun n => symbol n == s)) fun d => do
    try
      add d
      attempts.modify (·.insert d.name none)
    catch e =>
      let msg ← e.toMessageData.toString
      attempts.modify (·.insert d.name (some msg))
      throw e
  let log ← attempts.get
  for n in roots do
    unless log.contains n do throwError "no replay attempt for {n}"
  return fun n =>
    if matchesFound.any (·.1 == symbol n) then ("matched", none)
    else if let some (some msg) := log.find? n then ("reconstruction-failed", some msg)
    else ("unconfirmed-after-reconstruction", none)

/-- Standard C extern metadata, following EmitC's omission of erased/void slots.
A false borrow flag is not an ownership proof. No claims about linked symbols. -/
private def externSlots (n : Name) : CoreM Json := do
  let env ← getEnv
  let some (.standard _ symbol) := (getExternAttrData? env n).bind (getExternEntryFor · `c)
    | return .null
  let some sig ← Compiler.LCNF.getImpureSignature? n | return .null
  let params := sig.params.filter fun p => !(p.type.isErased || p.type.isVoid)
  return Json.mkObj [("symbol", toJson symbol), ("borrow", toJson (params.map (·.borrow))),
    ("types", toJson (params.map fun p => toString p.type)), ("result", toJson (toString sig.type))]

/-- Inspect the saved monomorphic LCNF in the fresh private toolchain view.
This earlier phase is not the final compiled body. Nodes explain named edges,
not execution order, callback targets, termination, effects or artifact identity. -/
private def monoGraph (roots : Array Name) : CoreM Json := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending := roots.toList
  let mut nodes := #[]
  while !pending.isEmpty do
    let n :: rest := pending | break
    pending := rest
    if seen.contains n then continue
    if nodes.size >= 256 then throwError "mono diagnostic exceeded node bound"
    seen := seen.insert n
    let mut kind := "missing"
    let mut edges := #[]
    let mut indirect := false
    if let some (.ctorInfo _) := env.find? n then
      kind := "constructor"
    else if let some decl ← Compiler.LCNF.getMonoDecl? n then
      match decl.value with
      | .extern .. => kind := "extern"
      | .code body =>
        kind := "body"
        let (_, (refs, dynamic)) := (body.forM (m := StateM (NameSet × Bool)) fun c => do
          let .let d _ := c | return
          match d.value with
          | .const g .. => modify fun s => (s.1.insert g, s.2)
          | .fvar _ args => unless args.isEmpty do modify fun s => (s.1, true)
          | _ => pure ()).run ({}, false)
        indirect := dynamic
        edges := refs.toArray.qsort Name.lt
        pending := edges.toList ++ pending
    let slots ← if kind == "extern" then externSlots n else pure Json.null
    nodes := nodes.push (Json.mkObj [("name", toJson n), ("kind", toJson kind), ("standardC", slots),
      ("named", toJson edges), ("indirect", toJson indirect), ("gateQuiet", toJson (quiet n))])
  return Json.arr nodes

private def scan : CoreM Unit := do
  let env ← getEnv
  let mut roots := #[]
  let mut equations : NameMap Name := {}
  for (n, ci) in env.constants.map₂.toList do
    let .defnInfo _ := ci | continue
    let fast := n ++ `trialFold
    let some (.defnInfo _) := env.find? fast | continue
    let some (.thmInfo thm) := env.find? (fast ++ `equation) | continue
    let some (_, lhs, rhs) := thm.type.eq? | throwError "not an equation: {thm.name}"
    let levels := thm.levelParams.map Level.param
    unless lhs == mkConst n levels && rhs == mkConst fast levels do
      throwError "unexpected equation: {thm.name}"
    equations := (equations.insert n thm.name).insert fast thm.name
    roots := roots.push n |>.push fast
  if roots.isEmpty then throwError "no trial pairs"
  let symbol := LeanNative.IR.LCNFIngest.mangleDeclName ""
  let candidates := dataflowCandidates env ""
  for n in roots do
    unless (candidates.filter (·.1 == symbol n)).length == 1 do
      throwError "missing or ambiguous stock candidate: {n}"
  -- A miss can mean unavailable dependencies or a mismatch, not necessarily different code.
  let stock ← followsStock (roots.toList.map symbol)
  let records ← replayStatus roots (withRecords env)
  let directPrivate ← cleanModule env .private
  -- Positive control for an unresolved callback inside an imported body.
  let probe ← withoutModifyingEnv do
    setEnv directPrivate
    monoGraph #[`List.foldl, `MissingDiagnosticNode]
  IO.println (Json.mkObj [("monoControl", probe), ("diagnosticOnly", toJson true)]).compress
  let control ← replayStatus roots fun d => do
    setEnv directPrivate
    withRecords env d
  let fresh ← cleanModule env .exported
  -- Only replace the clean starting environment inside the isolated replay.
  -- The original reachedCode and exact equality check remain in stockCandidates.
  let matched ← replayStatus roots fun d => do
    setEnv fresh
    withRecords env d
  for root in roots do
      let some equation := equations.find? root | throwError "unpaired root: {root}"
      let deps := (← Lean.collectAxioms equation).qsort Name.lt
      unless deps.all allowedAxioms.contains do throwError "unexpected dependencies: {deps}"
      let some sig ← Compiler.LCNF.getImpureSignature? root
        | throwError "missing impure root signature: {root}"
      let signature := Json.mkObj [("types", toJson (sig.params.map fun p => toString p.type)),
        ("borrow", toJson (sig.params.map (·.borrow))), ("result", toJson (toString sig.type))]
      let calls := ((← reachedCalls root).toList.eraseDups.mergeSort Name.lt).toArray
      let unknown := calls.filter (!quiet ·)
      let sites ← indirectSites root
      let graph ← withoutModifyingEnv do
        setEnv directPrivate
        monoGraph unknown
      IO.println (Json.mkObj [("localIndirectBodies", toJson sites), ("toolchainMono", graph),
        ("equation", toJson equation), ("axioms", toJson deps), ("impureSignature", signature),
        ("directPrivateMatched", toJson ((control root).1 == "matched")),
        ("directPrivateStatus", toJson (control root).1), ("directPrivateError", toJson (control root).2),
        ("moduleReplayMatched", toJson ((matched root).1 == "matched")),
        ("moduleReplayStatus", toJson (matched root).1), ("moduleReplayError", toJson (matched root).2),
        ("recordReplayMatched", toJson ((records root).1 == "matched")),
        ("recordReplayStatus", toJson (records root).1), ("recordReplayError", toJson (records root).2),
        ("stockMatched", toJson (stock.contains (symbol root))),
        ("root", toJson root), ("calls", toJson calls),
        ("outsideQuiet", toJson unknown), ("diagnosticOnly", toJson true)]).compress

def main (args : List String) : IO Unit := do
  let [path, dir] := args | throw (IO.userError "expected trial source and tool olean directory")
  withElaboratedFile path `Main scan [dir]
