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

/-- Fresh, exported-level imports for trusted module fixtures only. Preserve the
original flags of direct toolchain imports, not the user extension state. Guard
against non-toolchain transitive dependencies as well. This is not a loader for
untrusted input; elaboration has already executed the fixture. -/
private def cleanModule (user : Environment) : CoreM Environment := do
  unless user.header.isModule do throwError "expected module fixture"
  let imports ← user.header.imports.filterM fun i => LeanNative.IR.isToolchainModule i.module
  unless imports.any (·.module == `Init) do throwError "missing Init"
  unsafe Lean.enableInitializersExecution
  let fresh ← Lean.importModules imports {} (loadExts := true) (level := .exported)
  unless ← fresh.header.moduleNames.allM (fun n => LeanNative.IR.isToolchainModule n) do
    throwError "unexpected non-toolchain dependency"
  return fresh

private def scan : CoreM Unit := do
  let env ← getEnv
  let mut roots := #[]
  for (n, ci) in env.constants.map₂.toList do
    let .defnInfo _ := ci | continue
    let fast := n ++ `trialFold
    let some (.defnInfo _) := env.find? fast | continue
    let some (.thmInfo thm) := env.find? (fast ++ `equation) | continue
    let some (_, lhs, rhs) := thm.type.eq? | throwError "not an equation: {thm.name}"
    let levels := thm.levelParams.map Level.param
    unless lhs == mkConst n levels && rhs == mkConst fast levels do
      throwError "unexpected equation: {thm.name}"
    roots := roots.push n |>.push fast
  if roots.isEmpty then throwError "no trial pairs"
  let symbol := LeanNative.IR.LCNFIngest.mangleDeclName ""
  let candidates := dataflowCandidates env ""
  for n in roots do
    unless (candidates.filter (·.1 == symbol n)).length == 1 do
      throwError "missing or ambiguous stock candidate: {n}"
  -- A miss can mean unavailable dependencies or a mismatch, not necessarily different code.
  let stock ← followsStock (roots.toList.map symbol)
  let records ← stockCandidates "" (fun s _ => roots.any (fun n => symbol n == s)) (withRecords env)
  let fresh ← cleanModule env
  -- Only replace the clean starting environment inside the isolated replay.
  -- The original reachedCode and exact equality check remain in stockCandidates.
  let matched ← stockCandidates "" (fun s _ => roots.any (fun n => symbol n == s)) fun d => do
    setEnv fresh
    withRecords env d
  for root in roots do
      let calls := ((← reachedCalls root).toList.eraseDups.mergeSort Name.lt).toArray
      let unknown := calls.filter (!quiet ·)
      let sites ← indirectSites root
      IO.println (Json.mkObj [("localIndirectBodies", toJson sites),
        ("moduleReplayMatched", toJson (matched.any (·.1 == symbol root))),
        ("recordReplayMatched", toJson (records.any (·.1 == symbol root))),
        ("stockMatched", toJson (stock.contains (symbol root))),
        ("root", toJson root), ("calls", toJson calls),
        ("outsideQuiet", toJson unknown), ("diagnosticOnly", toJson true)]).compress

def main (args : List String) : IO Unit := do
  let [path, dir] := args | throw (IO.userError "expected trial source and tool olean directory")
  withElaboratedFile path `Main scan [dir]
