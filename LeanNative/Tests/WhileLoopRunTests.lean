import LeanNative.Tests.WhileLoopToolchainTests

/-! Loops compared with stock Lean. See `WhileLoopPrograms`. -/
namespace LeanNative.Tests.WhileLoop
open Lean LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

run_cmd withHarness fun h => do
  compare h "effects" "effects" effects "stopped at 10"
  native h "effects" "effects" "told"
  compare h "scans" "scans" scans "6 8"
  for (f, pays) in [("skip", true), ("blanks", false)] do
    native h "scans" "scans" f
    unless (← copied h "scans" f) == pays do h.fail s!"scans: {f} should {if pays then "" else "not "}have a copy for small numbers"
  let rest := sparse "def step : T Nat → Nat\n  | .b x n => x + n\n  | _ => 3" ++ "def main : IO Unit := IO.println s!\"{f (.b 4 5)} {f .a} {f (.b 0 0)}\"\n"
  compare h "a case for the rest" "rest" rest "3 3 0"
  native h "a case for the rest" "rest" "f"
  compare h "a long loop" "long" long "end 0" modes
  native h "a long loop" "long" "f"
  compare h "theorems" "theorems" theorems "7 10 10 "
  for f in ["g", "h"] do native h "theorems" "theorems" f
  -- its loop calls what a local theorem put there, and a fresh compile does not
  let ll ← IO.FS.readFile (h.path "theorems.lnir.ll")
  if (ll.splitOn "\n").any (fun l => l.startsWith "define" && (l.splitOn "repeatM_erased___at___00f_spec").length > 1) then
    h.fail "theorems: the loop of f is native"
  for safeFirst in [true, false] do compare h s!"shared, {safeFirst}" s!"shared{safeFirst}" (shared safeFirst) ") (" modes
  compare h "split" "split" split "7 "
  let ll ← IO.FS.readFile (h.path "split.lnir.ll")
  for (part, isNative) in [("", false), ("___redArg", false), ("___redArg___lam__0", false), ("___redArg___lam__1", true)] do
    unless (ll.splitOn "\n").any (fun l => l.startsWith "define" && (l.splitOn s!"___00total_spec__0{part}(").length > 1) == isNative do
      h.fail s!"split: {part} should {if isNative then "" else "not "}be native"
  -- code under the name of the copy, but under another key of the compiler's table: `whileCopies` looks by key, ingest reads the name
  let src := h.path "misplaced.lean"
  IO.FS.writeFile src <| "import Lean\nopen Lean\n" ++ halves "def f" ++ "unsafe def evil (x : Nat) : Nat := x / 3 + unsafeCast 0
run_cmd do
  let table := Compiler.LCNF.impureExt.getState (← getEnv)
  let some copy := (table.toList.map (·.1)).find? (·.toString.endsWith \"_at_.f.spec_0._redArg\") | throwError \"no copy\"
  let some d := table.find? `evil | throwError \"no code\"
  modifyEnv (Compiler.LCNF.impureExt.modifyState · (·.insert `evil { d with name := copy }))
def main (args : List String) : IO Unit := IO.println s!\"{f args.length}\"\n"
  let r ← ours h src "misplaced" []
  unless r.exitCode != 0 && (r.stderr.splitOn s!"'{copyOf "f"}' is stored under the name 'evil'").length == 2 do
    h.fail s!"misplaced: {r.exitCode} {r.stderr}"
  -- `optimize` as a library function takes the same loops and refuses the same parts
  let src := h.path "split-optimize.lean"
  IO.FS.writeFile src split
  let (m, refused, _) ← LeanNative.Driver.Optimize.optimizeInput src
  let (raw, _) ← withElaboratedFile src `Main do LeanNative.IR.LCNFIngest.ingestLocalImpureModule src "" (← acceptedCopies)
  let gone := (raw.decls.map (·.name)).filter fun n => !m.decls.any (·.name == n)
  unless gone.length == 1 && gone.all (refused.lookup · == some "part_of_stock_loop") do
    h.fail s!"split: optimize lacks {gone}, refused {refused}"

end LeanNative.Tests.WhileLoop
