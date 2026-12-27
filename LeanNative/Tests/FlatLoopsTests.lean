import LeanNative.Tests.FlatLoopsPrograms

/-! `Driver/FlatLoops.lean`: which definitions get flat loops, what is refused and why; the loops of every shape are proved, and a
wrong loop is not. -/
namespace LeanNative.Tests.FlatLoops
open Lean Elab LeanNative.Driver LeanNative.Driver.BuildExe LeanNative.Driver.FlatLoops LeanNative.Transform.FlatLoops
open LeanNative.Tests.StockCodegen

def g777 := "def g (n : Nat) : Nat := n + 777\n"
/-- `attribute [implemented_by g] n`, also for a name that is not there yet. -/
def plant (n : String) := "import Lean\nopen Lean Compiler\n" ++ g777 ++ loop "f" ++
  s!"run_cmd modifyEnv fun env => (implementedByAttr.setParam env {n} `g).toOption.getD env\n"
def plantExtern (n : String) := "import Lean\nopen Lean Compiler\n" ++ loop "f" ++ "@[noinline] def other (r a b i : Nat) := r + a + b + i\n" ++
  s!"run_cmd modifyEnv fun env => externAttr.ext.addEntry env ({n}, \{ entries := [.standard `all \"l_other\"] })\n"

/-- A loop in a loop. Lean's code for the inner one returns the tuple it got, filled again, and with `boxed` it also allocates a
    `UInt64` in every round. The new code returns a new tuple. -/
def inner (f : String) (boxed : Bool) : String := s!"def {f} (g : Array (Array Nat)) : Nat := Id.run do
  let mut found := #[0]
  let mut last{if boxed then " : UInt64" else ""} := 0
  let mut i := 0
  while i < found.size do
    for v in g[found[i]!]! do
      last := last * 3 + {if boxed then "v.toUInt64" else "v"}
      if v > i then found := found.push v
    i := i + 1
  return found.size + {if boxed then "last.toNat" else "last"}
"

/-- `(name, program, the definitions with flat loops, those without and a part of the reason)`. -/
def cases : List (String × String × List Name × List (Name × String)) :=
  let late := "stock's code is not what the definition gives"
  [ ("plain", loop "f" ++ loop "k", [`f, `k], [])
  , ("cells", inner "f" false ++ inner "k" true, [`k], [(`f, "the new function allocates more in its loops")])
  , ("no loop", "def f (n : Nat) : Nat := n\n", [], [])
  , ("attributes", "@[specialize] " ++ loop "f" ++ "@[never_extract] " ++ loop "h" ++ "@[noinline] " ++ loop "i" ++
      "@[reducible] " ++ loop "j", [`h, `i, `j], [(`f, late)])
  , ("the new name", plant "`f._flat.x", [], [(`f, "no code for f._flat.x")])
  , ("a helper of the new name", plantExtern "`LeanNative.Flat.range2PN._at_.f._flat.x.spec_0", [], [(`f, "f._flat.x.spec_0 has")])
  , ("a helper of the old name", plantExtern
      "Lean.mkPrivateNameCore `Init.Data.Range.Basic `Std.Legacy.Range.forIn'.loop ++ `_at_.f.spec_0._redArg", [], [(`f, "")])
  , ("implemented by, before", g777 ++ "@[implemented_by g] " ++ loop "f" ++ loop "k", [`k], [])
  , ("implemented by, after", loop "f" ++ g777 ++ "attribute [implemented_by g] f\n" ++ loop "k", [`k], [(`f, "f has implemented_by")])
  , ("replaced by a theorem", loop "g" ++ loop "f" ++ "@[csimp] theorem f_eq : @f = @g := rfl\n", [`g], [(`f, "f has csimp")])
  , ("a similar name", "def f._flat := 0\n" ++ loop "f", [`f], [])
  , ("a name of the loops", "def LeanNative.Flat.range2P := 0\n" ++ loop "f", [], [(`f, "")])
  , ("a pass", "import Lean\nopen Lean Compiler LCNF\n@[cpass] def own : PassInstaller := .append .base #[]\n" ++ loop "f", [],
      [(`f, "the program extends the compiler")])
  -- what was inlined stays, as in stock's code for a function that comes later; a call goes to the new function
  , ("inlined, then replaced", "def one (n : Nat) := n + 1\ndef two (n : Nat) := n + 2\n@[inline] def step (n : Nat) := one n\n" ++
      (loop "f").replace "a + b" "step a + b" ++ loop "k" ++ "attribute [implemented_by two] step\n", [`f, `k], [])
  , ("called, then replaced", "@[noinline] def one (n : Nat) := n + 1\ndef two (n : Nat) := n + 2\n" ++
      (loop "f").replace "a + b" "one a + b" ++ loop "k" ++ "attribute [implemented_by two] one\n", [`k], [(`f, late)]) ]

-- the deepest loop decides, then the next one
#guard LoopCells.Cells.more [3, 1, 1] [4, 0, 1] && !LoopCells.Cells.more [4, 0, 1] [3, 1, 1]
#guard !LoopCells.Cells.more [9, 9] [0, 0, 1] && !LoopCells.Cells.more [2, 1] [2, 1, 0] && LoopCells.Cells.more [1] []

@[noinline] def panicked {α : Type} (a : α) : α := @panic α ⟨a⟩ "planted"

def checkCases (h : Harness) : IO Unit := do
  let mut bad := #[]
  for (name, src, flat, kept) in cases do
    let (r, same) ← if src.startsWith "import Lean\n" then reportApart h src else report src
    unless r.flat.size == flat.length && flat.all r.flat.contains && r.kept.size == kept.length && same == flat.isEmpty &&
        kept.all fun (n, why) => r.kept.any fun (m, w) => m == n && (why.isEmpty || (w.splitOn why).length > 1) do
      bad := bad.push s!"{name}: flat {r.flat}, kept {r.kept}, the same module: {same}"
  unless bad.isEmpty do throw <| IO.userError ("\n".intercalate bad.toList)
  -- a panic is no exception, and gives stock's module, too
  let (r, same) ← report (loop "f") (some do return panicked (← pinned.loadFrom (← findOLean pinned.moduleName)))
  unless same && r.flat.isEmpty && r.kept.any fun (n, why) => n == `f && (why.splitOn "planted").length > 1 do
    throw <| IO.userError s!"panic: flat {r.flat}, kept {r.kept}, the same module: {same}"

/-- What a loop runs over and where its variables start is computed once, as before: each call is in the new code one time. -/
def checkOnce : IO Unit := do
  let traced (n type : String) (value : String) := s!"@[never_extract, noinline] def {n} (n : Nat) : {type} := dbgTrace \"{n}\" fun _ => {value}\n"
  let src := traced "over" "Std.Legacy.Range" "[0:n]" ++ traced "items" "Array Nat" "Array.range n" ++ traced "all" "List Nat" "List.range n" ++
    traced "begins" "Nat" "n" ++ String.join (["over", "items", "all"].map fun r =>
      ((loop s!"f_{r}").replace "[0:n]" s!"{r} n").replace "a := 0" "a := begins n")
  IO.FS.withTempFile fun _ path => do
    IO.FS.writeFile path src
    withElaboratedFile path.toString `Main do
      let env ← getEnv
      let file ← findOLean pinned.moduleName
      for (info, need) in candidates env do
        let (attrs, new) ← ofExcept (← withLoops env need (pinned.loadFrom file))
        let ((code, made), _) ← ofExcept <| ← alone new do
          let made ← addFlat info (info.name ++ `_flat.x) attrs (← BuildExe.reachedHere info.name)
          let decls ← made.filterMapM (Compiler.LCNF.getLocalImpureDecl? ·)
          return (← decls.mapM (Compiler.LCNF.ppDecl' · .impure), made)
        let calls (n : String) := ((String.join (code.toList.map toString)).splitOn s!" {n} ").length - 1
        let r := (info.name.toString.drop 2).toString
        unless calls r == 1 && calls "begins" == 1 do throwError "{info.name}, {made}: {code}"
      unless (candidates env).size == 3 do throwError "three loops"

/-- `text`, elaborated in the namespace `Wrong`, and its errors. A text that does not parse is an error of the test. -/
def errorsOf (text : String) : Command.CommandElabM (List String) := do
  let before := (← get).messages
  let scopes := (← get).scopes
  modify ({ · with messages := {}, scopes := [{ header := "" }] })
  elabText (text.replace "LeanNative.Flat" "LeanNative.Wrong" |>.replace "LeanNative.Right" "LeanNative.Flat")
  let errors ← (← get).messages.toList.filterM fun m => pure (m.severity == .error)
  modify ({ · with messages := before, scopes })
  errors.mapM (·.toString)

/-- Every shape is proved with Lean's own axioms, and mentions what the loop runs over, its values and its body once each. -/
def checkShapes : Command.CommandElabM Unit := do
  for s in shapes do
    let axioms ← Command.liftCoreM (collectAxioms s.eqName)
    unless axioms.all [``propext, ``Classical.choice, ``Quot.sound].contains do throwError "{s.eqName}: {axioms}"
    Command.runTermElabM fun _ => do
      let info ← getConstInfo s.eqName
      Meta.forallTelescope info.type fun xs type => do
        let some (_, _, rhs) := type.eq? | throwError "{s.eqName}"
        let explicit ← xs.filterM fun x => return (← x.fvarId!.getBinderInfo).isExplicit
        let args := rhs.getAppArgs.extract (rhs.getAppNumArgs - explicit.size)
        unless args == explicit do throwError "{s.eqName}: {rhs}"

/-- A loop with one change is accepted by the parser, as a definition and as one that ends. It gives another result than the
    library's loop, which the right one does not, and its theorem has no proof. -/
def checkWrong (s : Shape) (old new over : String) : Command.CommandElabM Unit := do
  let text := shapeText s
  let first :: second :: rest := text.splitOn old | throwError "{old} is not there"
  let wrong := s.kind.text ++ old.intercalate ((first ++ new ++ second) :: rest)
  let saved ← get
  let errors ← errorsOf wrong
  let name (e : String) : Name := .str `LeanNative.Wrong (s.base ++ e)
  let axioms (e : String) : Command.CommandElabM (Option (Array Name)) := do
    if (← getEnv).contains (name e) then some <$> Command.liftCoreM (collectAxioms (name e)) else return none
  let proved (e : String) : Command.CommandElabM Bool :=
    return (← axioms e).any (·.all [``propext, ``Classical.choice, ``Quot.sound].contains)
  unless !errors.isEmpty && (← proved "N") && (← proved "") && !(← proved "_eq") do
    throwError "{new} for {old}: loop {← proved "N"}, wrapper {← proved ""}, theorem {← axioms "_eq"}, {errors}"
  let run (space : String) := s!"Id.run (LeanNative.{space}.{s.base} {over} 0 1 step)"
  let guards ← errorsOf ("def step (i : Nat) (s : Nat × Nat) : Id (ForInStep (Nat × Nat)) :=\n" ++
    "  if i = 5 then .done (s.2, 77) else .yield (s.2, s.1 + s.2 + i)\n" ++
    s!"#guard Id.run (forIn {over} (0, 1) step) == {run "Right"}\n#guard Id.run (forIn {over} (0, 1) step) != {run "Flat"}\n")
  unless guards.isEmpty do throwError "{new} for {old}: {guards}"
  set saved

/-- The equality is the type of the `while` loop. A result that is not the library's is refused. A loop that repeats a finished
    round has no result, so it is accepted: that ours stops is not proved. -/
def checkWhile : Command.CommandElabM Unit := do
  let s : Shape := { kind := .while, isMProd := false, vars := 2 }
  let text := s.kind.text ++ shapeText s
  let change (new : String) := do
    let parts := text.splitOn "| .done s => ⟨s, by rw [while_step, h]⟩"
    unless parts.length == 2 do throwError "the text of `while` has changed"
    let saved ← get
    let errors ← errorsOf (new.intercalate parts)
    set saved
    return errors
  let [error] ← change "| .done _ => ⟨(a0, a1), by rw [while_step, h]⟩" | throwError "one error, about the equality"
  unless (error.splitOn "⊢ (a0, a1) =").length == 2 do throwError "{error}"
  let again ← change "| .done _ => ⟨(while2PCore f a0 a1).val, (while2PCore f a0 a1).property⟩"
  unless again.isEmpty do throwError "{again}"

/-- With its module changed or missing, the compiler builds stock's program and says why. -/
def checkModule (h : Harness) (own : ByteArray) : IO Unit := do
  let src := h.path "M.lean"
  IO.FS.writeFile src (loop "f" ++ "def main : IO Unit := IO.println s!\"{f 10}\"\n")
  for (name, module, why) in [("changed", some (own.push 0), "has changed"), ("missing", none, "is missing")] do
    let r ← (← compiler h name module).build [src] s!"m-{name}" (dataflow := false)
    unless r.exitCode == 0 && ((flatField r.stdout).splitOn s!"the compiler's own module {why}").length > 1 do
      h.fail s!"{name}: {r.exitCode} {flatField r.stdout}{r.stderr}"; continue
    let run ← IO.Process.output { cmd := h.path s!"m-{name}" }
    unless run.stdout == "55\n" do h.fail s!"{name}: prints {run.stdout}"

set_option Elab.async false in
run_cmd do
  checkShapes
  checkWrong { kind := .range, isMProd := false, vars := 2 } "| .done s => pure s" "| .done _ => pure (a0, a1)" "[0:9]"
  checkWrong { kind := .range, isMProd := false, vars := 2 } "a0 a1 r.start" "a0 a1 (r.start + 1)" "[0:9]"
  checkWrong { kind := .array, isMProd := false, vars := 2 } "a0 a1 0 else" "a0 a1 1 else" "#[3, 4, 5, 6]"
  checkWrong { kind := .list, isMProd := false, vars := 2 } "| .done s => pure s" "| .done _ => pure (a0, a1)" "[3, 4, 5, 6]"
  checkWhile
run_cmd withHarness fun h => checkCases h
#eval checkOnce
run_cmd withHarness fun h => do checkModule h (← IO.FS.readBinFile (← findOLean pinned.moduleName))

end LeanNative.Tests.FlatLoops
