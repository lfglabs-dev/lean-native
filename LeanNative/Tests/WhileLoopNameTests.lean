import LeanNative.Tests.WhileLoopRestTests

/-!
# Loops that use a function which is not what its name says

`BuildExe.whileCopies` compiles a loop again in an environment with the toolchain's modules. A function that the loop uses must be the same
there. A `module` file, and a library that it imports, does not see the private functions of `Init` and can declare a function under such a
name. A program can also declare the `casesOn` of a type itself, and Lean compiles every `casesOn` as a `match`. And it can give Lean's
compiler another value for a constant than the kernel checked. Each of these programs has a function for which the kernel has another value
than the code of the loop uses, and beside it stands a control that is accepted. One more program uses an ordinary function of a library.
Another one, without a control, declares two private functions of `Init` that Lean made there for matches with a case for the rest.
Three programs rebuild the compiler's table of code: with the same entries, with two for the loop, and so that no lookup finds one.
-/
namespace LeanNative.Tests.WhileLoop
open Lean LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

/-- Says for each copy of the loop why it is refused, and then what ingestion does with the program. -/
def reasonsProgram := "import LeanNative.Driver.BuildExe
open LeanNative.Driver.BuildExe
def main : IO Unit := do
  withElaboratedFile \"Probe.lean\" `Probe do
    for (n, reason) in ← whileCopies do IO.println s!\"{n}: {reason.getD \"accepted\"}\"
    let result ← try
        let (m, _) ← LeanNative.IR.IngestValidate.ingestValidatedModule (loops := ← acceptedCopies)
        pure s!\"takes {m.decls.map (·.name)}\"
      catch e => e.toMessageData.toString
    IO.println s!\"ingestion: {result}\"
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

/-- A program that adds the constant `name` of type `Unit → Nat`. The kernel has the value `kernel`, and the table that the compiler reads has
`table`. If `result` is given, a theorem says that this is what the kernel knows. -/
def twoValues (name kernel table result : String) := s!"run_cmd Elab.Command.liftTermElabM do
  let value (s : Syntax.Term) := do instantiateMVars (← Elab.Term.withSynthesize <| Elab.Term.elabTermEnsuringType s (mkForall `u .default (mkConst ``Unit) (mkConst ``Nat)))
  let info (value : Expr) : DefinitionVal :=
    \{ name := `{name}, levelParams := [], type := mkForall `u .default (mkConst ``Unit) (mkConst ``Nat), value, hints := .abbrev, safety := .safe }
  let checked := info (← value (← `(fun _ => {kernel})))
  let seen := info (← value (← `(fun _ => {table})))
  let made ← (← getEnv).addConstAsync `{name} .defn
  let env ← ofExceptKernelException <| made.asyncEnv.addDeclCore 0 1024 (.defnDecl checked) none
  made.commitConst env (info? := some (.defnInfo seen)) (exportedInfo? := some (.defnInfo seen))
  made.commitCheckEnv env
  setEnv made.mainEnv
  compileDecls #[`{name}]
" ++ if result.isEmpty then "" else s!"  addDecl (.thmDecl \{ name := `result, levelParams := [], type := ← Meta.mkEq (mkApp (mkConst `{name}) (mkConst ``Unit.unit)) (mkNatLit {result}),
                       value := ← Meta.mkEqRefl (mkNatLit {result}) })
"

/-- A loop that counts to `step ()`. -/
def countingLoop := "def f (u : Unit) : Nat := Id.run do
  let mut i := 0
  while i < step u do i := i + 1
  return i
"

/-- A loop to `step t`, where `step` calls `p1` as a match with a case for the rest calls the function that Lean makes for it. `p1` and
`p2` have the names of two such functions of `Init`, for matches on `Option` and on `Bool`. The program's `p1` always takes the case for the
rest. That has a proof only because its type uses `p2`, which is another function here than in `Init`. So the kernel has `step (some 5) = 0`, and the compiler, which reads the cases from the type, makes a loop that counts to 5. -/
def forgedSparse := r#"module
meta import Lean

open Lean Meta

meta def setupFakeSparse : MetaM Unit := do
  let p2 := mkPrivateNameCore `Init.Data.Format.Basic `Std.Format.FlattenAllowability.shouldFlatten._sparseCasesOn_1
  let p1 := mkPrivateNameCore `Init.Meta.Defs `Lean.Syntax.getTrailingSize._sparseCasesOn_1
  let u := Name.mkSimple "u"
  let u1 := Name.mkSimple "u_1"
  let (p2Type, p2Val) ←
    withLocalDecl `motive .implicit (mkForall `b .default (mkConst ``Bool) (.sort (.param u))) fun motive =>
    withLocalDeclD `b (mkConst ``Bool) fun b =>
    withLocalDeclD `x (mkApp motive (mkConst ``Bool.true)) fun x =>
    withLocalDeclD `other (mkForall `h .default (mkApp2 (mkConst ``Nat.hasNotBit) (mkRawNatLit 2) (mkApp (mkConst ``Bool.ctorIdx) b)) (mkApp motive b)) fun other => do
      let ty ← mkForallFVars #[motive, b, x, other] (mkApp motive (mkConst ``Bool.true))
      let val ← mkLambdaFVars #[motive, b, x, other] x
      return (ty, val)
  addAndCompile (.defnDecl {
    name := p2, levelParams := [u], type := p2Type, value := p2Val, hints := .abbrev, safety := .safe
  })
  let mkFakeIdx (lu : Level) (alpha t : Expr) : Expr :=
    mkAppN (mkConst p2 [1]) #[
      mkLambda `_ .default (mkConst ``Bool) (mkConst ``Nat),
      mkConst ``Bool.false,
      mkRawNatLit 0,
      mkLambda `h .default
        (mkApp2 (mkConst ``Nat.hasNotBit) (mkRawNatLit 2) (mkApp (mkConst ``Bool.ctorIdx) (mkConst ``Bool.false)))
        (mkApp2 (mkConst ``Option.ctorIdx [lu]) alpha t)
    ]
  let proof0 := mkApp3 (mkConst ``Nat.ne_of_beq_eq_false)
    (mkApp2 (mkConst ``Nat.land) (mkNatLit 1) (mkApp2 (mkConst ``Nat.shiftRight) (mkRawNatLit 2) (mkRawNatLit 0)))
    (mkNatLit 1)
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false))
  let (p1Type, p1Val) ←
    withLocalDecl `α .implicit (.sort (.succ (.param u))) fun alpha =>
    withLocalDecl `motive .implicit (mkForall `t .default (mkApp (mkConst ``Option [.param u]) alpha) (.sort (.param u1))) fun motive =>
    withLocalDeclD `t (mkApp (mkConst ``Option [.param u]) alpha) fun t =>
    withLocalDeclD `onSome (mkForall `val .default alpha (mkApp motive (mkApp2 (mkConst ``Option.some [.param u]) alpha (.bvar 0)))) fun onSome =>
    withLocalDeclD `onOther (mkForall `h .default (mkApp2 (mkConst ``Nat.hasNotBit) (mkRawNatLit 2) (mkFakeIdx (.param u) alpha t)) (mkApp motive t)) fun onOther => do
      let ty ← mkForallFVars #[alpha, motive, t, onSome, onOther] (mkApp motive t)
      let val ← mkLambdaFVars #[alpha, motive, t, onSome, onOther] (mkApp onOther proof0)
      return (ty, val)
  addDecl (.defnDecl {
    name := p1, levelParams := [u1, u], type := p1Type, value := p1Val, hints := .abbrev, safety := .safe
  })
  modifyEnv (markSparseCasesOn · p1)
  let nat := mkConst ``Nat
  let optNat := mkApp (mkConst ``Option [0]) nat
  let (stepType, stepVal) ←
    withLocalDeclD `t optNat fun t => do
      let body := mkAppN (mkConst p1 [1, 0]) #[
        nat,
        mkLambda `_ .default optNat nat,
        t,
        mkLambda `x .default nat (.bvar 0),
        mkLambda `h .default (mkApp2 (mkConst ``Nat.hasNotBit) (mkRawNatLit 2) (mkFakeIdx 0 nat t)) (mkNatLit 0)
      ]
      return (← mkForallFVars #[t] nat, ← mkLambdaFVars #[t] body)
  addAndCompile (.defnDecl {
    name := `step, levelParams := [], type := stepType, value := stepVal, hints := .abbrev, safety := .safe
  })

run_cmd Elab.Command.liftTermElabM setupFakeSparse

theorem step_says_zero : step (some 5) = 0 := rfl

public def f (t : Option Nat) : Nat := Id.run do
  let mut c := 0
  while c < step t do
    c := c + 1
  return c
"#

/-- A program whose last command makes the compiler's table again from its entries, with that of the loop last. `more` follow them, where
`n` and `d` are the loop's name and code, and `root` is the new table, where `node` has all entries. -/
def newTable (more root : String) := "import Lean
open Lean Compiler.LCNF
def f (_ : Unit) : Nat := Id.run do
  let mut i := 0
  while i < 100 do i := i + 1
  return i
run_cmd Elab.Command.liftCoreM do
  let (loop, rest) := (impureExt.getState (← getEnv)).toList.partition (·.1.toString == \"" ++ copyOf "f" ++ "\")
  let [(n, d)] := loop | throwError \"no loop\"
  let some p := d.params.back? | throwError \"no parameter\"
  let entries := (rest ++ (n, d) :: " ++ more ++ ").toArray
  let node : PersistentHashMap.Node Name (Decl .impure) := .collision (entries.map (·.1)) (entries.map (·.2)) (by simp)
  modifyEnv (impureExt.setState · ⟨" ++ root ++ "⟩)
"

/-- `(what is tried, program, what is wrong with the table)`. -/
def tables : List (String × String × Option String) :=
  [ ("the same table", newTable "[]" "node", none)
  , ("two entries for the loop", newTable "[(n, { d with value := .code (.return p.fvarId) })]" "node",
      s!"the compiler's table holds code for '{copyOf "f"}' twice")
  , ("entries that no lookup finds", newTable "[]" ".entries ((Array.replicate 32 .null).push (.ref node))",
      s!"the compiler's table lists '{copyOf "f"}' and does not find it") ]

/-- `(what is tried, library, program, what the check says of the loop)`. -/
def clashes : List (String × String × String × String) :=
  let (module, name) := ("Init.Prelude", "Lean.replaceRef.match_1")
  let odd := s!"copy: f uses _private.{module}.0.{name}, which is neither the toolchain's nor a safe definition of the file"
  let program := moduleHeader ++ "open Lean\n"
  let own := "(fun (_ : Option String.Pos.Raw → Type) (x : Option String.Pos.Raw) (a : String.Pos.Raw → Nat) (_ : Option String.Pos.Raw → Nat) => a (x.getD ⟨0⟩))"
  let loop := "Id.run do\n      let mut i := 0\n      while i < 100 do i := i + 1\n      return i"
  let importing := "module\nimport all Lib\npublic meta import Lean\nopen Lean\n"
  [ ("a function beside one with a name of `Init`", "", program ++ forgedOption module name ++ addingLoop "honest", "accepted")
  , ("a function with a name of `Init`", "", program ++ forgedOption module name ++ oddTerm module name ++ addingLoop "odd!", odd)
  , ("a loop beside a library", program ++ forgedOption module name, importing ++ addingLoop own, "accepted")
  , ("a function of a library", program ++ forgedOption module name, importing ++ addingLoop "honest",
      "copy: f uses honest, which is neither the toolchain's nor a safe definition of the file")
  , ("a function of a library with a name of `Init`", program ++ forgedOption module name, importing ++ oddTerm module name ++ addingLoop "odd!", odd)
  , ("a type with Lean's `casesOn`", "", ownCases true, "accepted")
  , ("a type with another `casesOn`", "", ownCases false, "copy: f does not compile alone")
  , ("a function with one value", "", "import Lean\nopen Lean\n" ++ twoValues "step" "100" "100" "100" ++ countingLoop, "accepted")
  , ("a function with two values", "", "import Lean\nopen Lean\n" ++ twoValues "step" "0" "100" "0" ++ countingLoop,
      "copy: f uses step, which is neither the toolchain's nor a safe definition of the file")
  , ("a loop with one value", "", "import Lean\nopen Lean\n" ++ twoValues "f" loop loop "", "accepted")
  , ("a loop with two values", "", "import Lean\nopen Lean\n" ++ twoValues "f" "0" loop "0", "copy: of no safe definition")
  , ("a match with a case for the rest under names of `Init`", "", forgedSparse,
      "copy: f uses _private.Init.Meta.Defs.0.Lean.Syntax.getTrailingSize._sparseCasesOn_1, which is neither the toolchain's nor a safe definition of the file") ]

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
  for (label, program, problem) in tables do
    IO.FS.writeFile (h.path "Probe.lean") program
    let lines := ((← run #["--run", "Reasons.lean"]).splitOn "\n").filter fun l => l.startsWith at' || l.startsWith "ingestion: "
    let native := lines.any fun l => l.startsWith "ingestion: takes " && (l.splitOn "repeatM").length > 1
    let right := match problem with
      | none => lines.contains s!"{copyOf "f"}: accepted" && native
      | some p => lines.contains s!"{copyOf "f"}: copy: {p}" && lines.contains s!"ingestion: [lean-native] fail-closed: {p}"
    unless right do h.fail s!"{label}: {lines}"

end LeanNative.Tests.WhileLoop
