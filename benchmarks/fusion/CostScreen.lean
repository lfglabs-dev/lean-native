import LeanNative.Driver.Optimize

/- Whole-process screen only. The caller checks successful exits and work arguments;
compare actual stdout across all three builds and all measured blocks here. -/
open Lean LeanNative.Driver.Optimize

structure Sample where
  ns : Nat
  output : String
  n : Nat
  rounds : Nat
  stderr : String
  deriving FromJson

structure Block where
  a : Sample
  aa : Sample
  b : Sample
  deriving FromJson

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let rows ← IO.ofExcept (Json.parse line >>= fromJson? (α := List Block))
  let first :: _ := rows | throw (IO.userError "empty benchmark")
  let samples := rows.flatMap fun r => [r.a, r.aa, r.b]
  unless samples.all (fun s => s.ns > 0 && !s.output.isEmpty) do
    throw (IO.userError "missing sample time or output")
  let a := medianNat (rows.map (·.a.ns))
  let aa := medianNat (rows.map (·.aa.ns))
  let b := medianNat (rows.map (·.b.ns))
  let spread := absDiffNat a aa * 1000 / min a aa
  let gain := (a - b) * 1000 / a
  let gate := benchmarkGate {
    runs := rows.length, aaPairCount := rows.length, abSampleCount := rows.length,
    errorCount := (samples.filter fun s => !s.stderr.isEmpty).length,
    workUnitsMatched := samples.all fun s => s.n == first.a.n && s.rounds == first.a.rounds &&
      s.n > 0 && s.rounds > 0,
    digestsMatched := samples.all (·.output == first.a.output),
    abGainPermille := gain, aaSpreadPermille := spread }
  IO.println (Json.mkObj [("passed", toJson gate.passed), ("reason", toJson gate.reason),
    ("aaSpreadPermille", toJson spread), ("abGainPermille", toJson gain),
    ("medianNs", toJson [a, aa, b]), ("productionInstalled", toJson false)]).compress
