import LeanNative.Tests.StockCodegenPrograms

/-! Sequential builds of the programs in `StockCodegenPrograms`, from source, from an `.olean` and over an
imported module. -/
namespace LeanNative.Tests.StockCodegen
open LeanNative.Driver.BuildExe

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

/- Without other imports than the toolchain's, `toolchainOnly` gives the environment from before the first command. It must be the one that
   an import of the same modules gives: nothing of the file is in it, neither a constant, nor a `@[csimp]` theorem, nor a value that the file
   put there itself. For a `module`, which does not see all that its imports import, there is an import. -/
run_cmd do
  let file := "@[noinline] def mine (n : Nat) : Nat := n + 1\ntheorem same : @List.length = @List.length := rfl\n"
  for (head, kept) in [("import Init\n", true), ("module\nimport Init\npublic section\n", false)] do
    IO.FS.withTempFile fun _ path => show IO Unit from do
      IO.FS.writeFile path (head ++ file)
      let problem ← withElaboratedFile path.toString `Main do
        let env ← Lean.getEnv
        let modules := env.header.moduleNames
        let given ← toolchainOnly env modules
        let fresh ← toolchainOnly (importedOnlyExt.setState env none) modules
        -- the file's environment shares its store of constants made on demand with the one it came from
        let plant (n : Nat) : Lean.MetaM Unit := Lean.Meta.realizeConst `Nat `Nat.planted <| Lean.addDecl <| .defnDecl
          { name := `Nat.planted, levelParams := [], type := .const `Nat [], value := .lit (.natVal n), hints := .abbrev, safety := .safe }
        (plant 7).run'
        let planted ← try Lean.withEnv given (do (plant 1).run'; return ((← Lean.getEnv).find? `Nat.planted).bind (·.value?)) catch _ => pure none
        if planted == some (.lit (.natVal 7)) then return "a constant that the file made on demand is in it"
        let some imported := importedOnlyExt.getState env | return "no environment kept"
        let coded (e : Lean.Environment) := (Lean.Compiler.LCNF.impureExt.getState e).toList.length
        unless env.contains `mine && coded env > 0 do return "the file has no code"
        if (imported.header.moduleNames == modules && !imported.header.isModule) != kept then return "kept for a wrong file"
        if (given.header.mainModule == `Main) != kept then return "not the environment expected"
        for e in [given, fresh] do
          if e.contains `mine || e.contains `same || coded e != 0 then return "something of the file is in it"
          let names := e.header.moduleNames
          unless (if kept then names == modules else modules.all names.contains) && (importedOnlyExt.getState e).isNone do return "other modules"
        unless given.constants.map₁.size == fresh.constants.map₁.size && given.constants.map₂.toList.isEmpty do return "other constants"
        -- with a module left out, the kept one is not used
        unless (← toolchainOnly env #[`Init.Prelude]).header.moduleNames == #[`Init.Prelude] do return "used for other modules"
        return ""
      unless problem.isEmpty do throw <| IO.userError s!"toolchainOnly, {repr head}: {problem}"

/- A module of the user's under a name of the toolchain. Afterwards that name leads to the toolchain's module again. What the file imported
   counts, so there is a new import. A command of the file does not change where we look for modules. -/
run_cmd withHarness fun h => do
  IO.FS.writeFile (h.path "Lake.lean") "import Lean.Util.Path\ndef planted := 1\n"
  let r ← IO.Process.output { cmd := h.lean, env := h.env, args := #["-R", h.path "", "-o", h.path "Lake.olean", h.path "Lake.lean"] }
  unless r.exitCode == 0 do h.fail s!"Lake.lean: {r.stdout}{r.stderr}"
  IO.FS.writeFile (h.path "User.lean") "import Lake\n#eval (Lean.searchPathRef.modify (·.drop 1) : IO Unit)\n"
  let sysroot ← LeanNative.IR.resolveLeanSysroot
  -- the second path starts like the toolchain's library
  for dir in ([h.path "", s!"{sysroot}/lib/lean/{String.join (List.replicate 40 "../")}{h.path ""}"] : List System.FilePath) do
    let problem ← withElaboratedFile (h.path "User.lean") `Main (dirs := [dir]) do
      let env ← Lean.getEnv
      unless env.contains `planted && env.header.moduleNames.contains `Lake do return "not the module of the user"
      let path ← Lean.searchPathRef.get
      unless path.head? == some dir do return "the file changed the search path"
      if ← LeanNative.IR.isToolchainModule `Lake then return "taken for the toolchain's"
      Lean.searchPathRef.set (path.drop 1)
      unless ← LeanNative.IR.isToolchainModule `Lake do return "the toolchain's Lake is not found"
      if (← toolchainOnly env env.header.moduleNames).contains `planted then return "used with a module of the user"
      return ""
    unless problem.isEmpty do h.fail s!"another Lake in {dir}: {problem}"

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
