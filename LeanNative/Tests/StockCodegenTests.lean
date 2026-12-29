import LeanNative.Tests.StockCodegenPrograms

/-! Sequential builds of the programs in `StockCodegenPrograms`, from source, from an `.olean` and over an
imported module. -/
namespace LeanNative.Tests.StockCodegen

/- `forEach` runs every case, also after an error, and `withHarness` reports what is thrown and what is recorded. -/
run_cmd do
  let seen ← IO.mkRef ([] : List Nat)
  let error (r : Except IO.Error Unit) : String := match r with | .ok _ => "none" | .error e => toString e
  let thrown ← (forEach (List.range 7) fun i => do
    seen.modify (i :: ·)
    if i == 2 then throw <| IO.userError "case 2").toBaseIO
  unless error thrown == "case 2" && (← seen.get).mergeSort == List.range 7 do throwError "forEach: {error thrown}, ran {← seen.get}"
  let failed ← (withHarness fun h => forEach (List.range 7) fun i => if i % 3 == 0 then h.fail s!"case {i};" else pure ()).toBaseIO
  unless ["case 0;", "case 3;", "case 6;"].all fun m => (error failed).splitOn m |>.length |> (· == 2) do
    throwError "withHarness: {error failed}"

run_cmd withHarness fun h => do
  forEach programs fun (name, src, rewritten, expected, _) => do
    IO.FS.writeFile (h.path s!"{name}.lean") src
    let r ← h.build [h.path s!"{name}.lean"] name
    h.counted name r rewritten
    if r.exitCode != 0 then h.fail s!"{name}: build failed: {r.stderr.take 600}"
    else h.printsAs name name expected
    -- Ingestion alone must not call the compiled helper where stock prints its attribute.
    if name.startsWith "Helper" then
      let p ← h.build [h.path s!"{name}.lean"] s!"{name}Plain" (dataflow := false)
      if p.exitCode != 0 then h.fail s!"{name} without dataflow: build failed: {p.stderr.take 600}"
      else h.printsAs s!"{name} without dataflow" s!"{name}Plain" expected
  -- The stored code of `PassRestored` has a variable whose number the compiler hands out again.
  forEach programs fun (name, src, rewritten, expected, _) => do
    if name == "Plain" || name.endsWith "Restored" then
      let mod := name ++ "Olean"
      h.compile mod src
      let r ← h.build ["--from-olean", mod] mod
      h.counted mod r rewritten
      if r.exitCode != 0 then h.fail s!"{mod}: build failed: {r.stderr.take 600}"
      else h.printsAs mod mod expected
  forEach imported fun (name, dep, rest, rewritten) => do
    h.compile s!"{name}Dep" dep
    h.compile name (s!"import {name}Dep\n" ++ rest)
    h.counted name (← h.build [h.path s!"{name}.lean"] name) rewritten
    h.counted s!"{name} --from-olean" (← h.build ["--from-olean", name] name) rewritten

end LeanNative.Tests.StockCodegen
