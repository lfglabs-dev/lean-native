import LeanNative.Driver.ReplaceGate

/-! Diagnostic only. Elaborate a trusted generated trial source, not a linked artifact.
Inspect both members of each trial pair with the production call collector and
quiet list. Neither this pairing convention nor an empty list authorizes installation. -/
open Lean LeanNative.Driver.BuildExe LeanNative.Replace.Gate

private def scan : CoreM Unit := do
  let env ← getEnv
  let mut count := 0
  for (n, ci) in env.constants.map₂.toList do
    let .defnInfo _ := ci | continue
    let fast := n ++ `trialFold
    let some (.defnInfo _) := env.find? fast | continue
    unless env.contains (fast ++ `equation) do continue
    count := count + 1
    for root in [n, fast] do
      let calls := ((← reachedCalls root).toList.eraseDups.mergeSort Name.lt).toArray
      let unknown := calls.filter (!quiet ·)
      IO.println (Json.mkObj [("root", toJson root), ("calls", toJson calls),
        ("outsideQuiet", toJson unknown), ("diagnosticOnly", toJson true)]).compress
  if count == 0 then throwError "no trial pairs"

def main (args : List String) : IO Unit := do
  let [path, dir] := args | throw (IO.userError "expected trial source and tool olean directory")
  withElaboratedFile path `Main scan [dir]
