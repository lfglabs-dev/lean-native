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
  for root in roots do
      let calls := ((← reachedCalls root).toList.eraseDups.mergeSort Name.lt).toArray
      let unknown := calls.filter (!quiet ·)
      let sites ← indirectSites root
      IO.println (Json.mkObj [("localIndirectBodies", toJson sites),
        ("stockMatched", toJson (stock.contains (symbol root))),
        ("root", toJson root), ("calls", toJson calls),
        ("outsideQuiet", toJson unknown), ("diagnosticOnly", toJson true)]).compress

def main (args : List String) : IO Unit := do
  let [path, dir] := args | throw (IO.userError "expected trial source and tool olean directory")
  withElaboratedFile path `Main scan [dir]
