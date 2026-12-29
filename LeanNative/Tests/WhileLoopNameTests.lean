import LeanNative.Tests.WhileLoopRestTests

/-!
# Loops that use a function under a name of the toolchain

`BuildExe.whileCopies` compiles a loop again in an environment with the toolchain's modules. A function that the loop uses must be the same
there. A `module` file, and a library that it imports, does not see the private functions of `Init` and can declare a function under such a
name. A program can also declare the `casesOn` of a type itself, and Lean compiles every `casesOn` as a `match`. In each program here `odd` is
such a function: the kernel gives it another value than the code of the loop uses. Each has a control that is accepted.
-/
namespace LeanNative.Tests.WhileLoop
open Lean LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

/-- Says for each copy of the loop why it is refused. -/
def reasonsProgram := "import LeanNative.Driver.BuildExe
open LeanNative.Driver.BuildExe
def main : IO Unit := do
  withElaboratedFile \"Probe.lean\" `Probe do
    for (n, reason) in ← whileCopies do IO.println s!\"{n}: {reason.getD \"accepted\"}\"
"

/-- `honest` is a `match` on an option, and `forged` always takes the last branch. `odd` is `forged`, with the code of `honest`, under the
private name `name` of `module`. -/
def forgedOption (module name : String) := "
public section
@[inline] def honest (motive : Option String.Pos.Raw → Sort u) (x : Option String.Pos.Raw)
    (a : (v : String.Pos.Raw) → motive (some v)) (b : (x : Option String.Pos.Raw) → motive x) : motive x :=
  Option.casesOn x (b none) (fun v => a v)
def forged (motive : Option String.Pos.Raw → Sort u) (x : Option String.Pos.Raw)
    (_ : (v : String.Pos.Raw) → motive (some v)) (b : (x : Option String.Pos.Raw) → motive x) : motive x := b x
end
meta def odd : Name := mkPrivateNameCore `" ++ module ++ " `" ++ name ++ "
run_cmd Elab.Command.liftCoreM do
  let some (.defnInfo d) := (← getEnv).find? `forged | throwError \"no definition\"
  let d := { d with name := odd }
  if (← getEnv).contains odd then throwError \"the file sees {odd}\"
  addDecl (.defnDecl d)
  setEnv (← ofExcept <| Compiler.setInlineAttribute (← getEnv) odd .noinline)
  compileDecl (.defnDecl d)
  setEnv (← ofExcept <| Compiler.implementedByAttr.setParam (← getEnv) odd `honest)
"

/-- A loop that adds 1 in its code when `call` is a `match` on `x`. -/
def addingLoop (call : String) := s!"public def f (x : Option String.Pos.Raw) (n : Nat) : Nat := Id.run do
  let mut i := 0
  while i < n do i := i + {call} (fun _ => Nat) x (fun _ => 1) (fun _ => 5)
  return i
"

def moduleHeader := "module\npublic meta import Lean\n"
def oddTerm (module name : String) := "public meta section
syntax \"odd!\" : term
@[term_elab termOdd!] def elabOdd : Elab.Term.TermElab := fun _ _ => return mkConst (mkPrivateNameCore `" ++ module ++ " `" ++ name ++ ") [1]
end
example : odd! (fun _ => Nat) (some ⟨0⟩) (fun _ => 1) (fun _ => 5) = 5 := rfl
"

/-- A type that the program adds without Lean's `inductive` command, and its `casesOn`: Lean's own, or one that gives another
element than the right branch where there is one. -/
def ownCases (lean : Bool) := "import Lean
open Lean Classical
run_cmd Elab.Command.liftCoreM do
  addDecl (.inductDecl [] 0 [{ name := `T, type := mkSort 1, ctors := [{ name := `T.a, type := mkConst `T }, { name := `T.b, type := mkConst `T }] }] false)
  compileDecls #[`T]
noncomputable def T.odd {motive : T → Sort u} (t : T) (a : motive .a) (b : motive .b) : motive t :=
  let right : motive t := T.rec (motive := motive) a b t
  if h : ∃ x : motive t, x ≠ right then choose h else right
run_cmd Elab.Command.liftCoreM do
" ++ (if lean then "  (mkCasesOn `T).run'\n" else "  let some (.defnInfo d) := (← getEnv).find? `T.odd | throwError \"no definition\"
  addDecl (.defnDecl { d with name := `T.casesOn })
  modifyEnv (markAuxRecursor · `T.casesOn)\n") ++ "def step (t : T) : Nat := T.casesOn (motive := fun _ => Nat) t 100 0
" ++ (if lean then "example : step .a = 100 := rfl\n" else "example : step .a ≠ 100 := by
  have h : ∃ x : Nat, x ≠ 100 := ⟨0, by decide⟩
  show T.casesOn (motive := fun _ => Nat) .a 100 0 ≠ 100
  unfold T.casesOn
  simp only [dite_eq_left h]
  exact choose_spec h\n") ++ "def f (t : T) : Nat := Id.run do
  let mut x := 0
  while x < step t do x := x + 1
  return x
"

/-- `(what is tried, library, program, what the check says of the loop)`. -/
def clashes : List (String × String × String × String) :=
  let (module, name) := ("Init.Prelude", "Lean.replaceRef.match_1")
  let odd := s!"copy: f uses _private.{module}.0.{name}, which is neither the toolchain's nor a safe definition of the file"
  let program := moduleHeader ++ "open Lean\n"
  let own := "(fun (_ : Option String.Pos.Raw → Type) (x : Option String.Pos.Raw) (a : String.Pos.Raw → Nat) (_ : Option String.Pos.Raw → Nat) => a (x.getD ⟨0⟩))"
  let importing := "module\nimport all Lib\npublic meta import Lean\nopen Lean\n"
  [ ("a function beside one with a name of `Init`", "", program ++ forgedOption module name ++ addingLoop "honest", "accepted")
  , ("a function with a name of `Init`", "", program ++ forgedOption module name ++ oddTerm module name ++ addingLoop "odd!", odd)
  , ("a loop beside a library", program ++ forgedOption module name, importing ++ addingLoop own, "accepted")
  , ("a function of a library", program ++ forgedOption module name, importing ++ addingLoop "honest",
      "copy: f uses honest, which is neither the toolchain's nor a safe definition of the file")
  , ("a function of a library with a name of `Init`", program ++ forgedOption module name, importing ++ oddTerm module name ++ addingLoop "odd!", odd)
  , ("a type with Lean's `casesOn`", "", ownCases true, "accepted")
  , ("a type with another `casesOn`", "", ownCases false, "copy: f does not compile alone") ]

run_cmd withHarness fun h => do
  let run (args : Array String) : IO String := do
    let r ← IO.Process.output { cmd := h.lean, args, env := h.env, cwd := some h.dir }
    unless r.exitCode == 0 do throw <| IO.userError s!"{args}: {r.stdout}{r.stderr}"
    return r.stdout
  IO.FS.writeFile (h.path "Reasons.lean") reasonsProgram
  for (label, library, program, says) in clashes do
    unless library.isEmpty do
      IO.FS.writeFile (h.path "Lib.lean") library
      discard <| run #["-o", "Lib.olean", "Lib.lean"]
    IO.FS.writeFile (h.path "Probe.lean") program
    let out ← run #["--run", "Reasons.lean"]
    unless (out.splitOn "\n").contains s!"{copyOf "f"}: {says}" do h.fail s!"{label}: {out}"

end LeanNative.Tests.WhileLoop
