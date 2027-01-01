/-
Copyright (c) 2026 LFG Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanNative.Tests.StockCodegenPrograms

/-!
# Constants with names that the compiler keeps for itself

The compiler finds the code of a definition, and the parts that it makes of it, by names. A program can declare such a name itself,
and stock Lean then runs other code than the theorems say. `IngestValidate.refuseTakenName` stops the build. These checks drive the
real CLI through `lean --run`: every backend gives the same message, exits with 1 and leaves no binary; honest programs that come
close to such names build and print what stock Lean prints.
-/

namespace LeanNative.Tests.ReservedName

open LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

private def forged (f : String) := s!"stands where Lean puts the code of '{f}'"
private def known (module : String) (f : String) := s!"already knows from module '{module}', as a part of '{f}'"
private def parts (f : String) := s!"gives to parts that it makes of '{f}'"

private def print (what : String) : String := "def main : IO Unit := IO.println s!\"" ++ what ++ "\"\n"

/-- Lean gives a `noncomputable` function no `_unsafe_rec`; `compileDecls` then takes the one of the program. Stock prints 99. -/
private def forgedRec : String :=
  "import Lean\nnoncomputable def f : Nat → Nat\n  | 0 => 0\n  | n+1 => f n + 1\n" ++
  "def f._unsafe_rec (_ : Nat) : Nat := 99\n" ++
  "run_cmd Lean.Elab.Command.liftCoreM <| Lean.compileDecls #[``f]\n" ++
  "@[implemented_by f] def h (n : Nat) : Nat := n\ntheorem says : f 3 = 3 := rfl\n" ++ print "{h 3}"

private def plainF := "def f (x unused : Nat) : Nat := x + 1\n"
private def ownRedArg := "def f._redArg (x : Nat) : Nat := x + 100\n"

/-- The compiler knows the name from `Init`, the kernel does not. Stock prints 1. -/
private def nonc : String :=
  "noncomputable def List.lengthTR._redArg (_ : @& List Nat) : Nat := 666\n" ++
  "theorem says_666 : List.lengthTR._redArg [1] = 666 := rfl\n" ++ print "{List.lengthTR._redArg [1]}"

/-- Both names carry the marks of the macro, and the compiler puts `_redArg` in front of them. -/
private def byMacro : String :=
  "macro \"both\" : command => `(def g (x unused : Nat) : Nat := x + 1\n  def g._redArg (x : Nat) : Nat := x + 100\n" ++
  "  def main : IO Unit := IO.println s!\"{g 1 0}\")\nboth\n"

/-- A metaprogram that declares `f._unsafe_rec` marked `partial`, as Lean does, but with another body. Stock prints 99. -/
private def metaRec : String :=
  "import Lean\nopen Lean\nnoncomputable def f : Nat → Nat | 0 => 1 | n+1 => f n\n" ++
  "run_cmd Elab.Command.liftCoreM do\n  let N := mkConst ``Nat\n  let r := `f._unsafe_rec\n" ++
  "  addDecl (.mutualDefnDecl [{ name := r, levelParams := [], type := mkForall `x .default N N, hints := .opaque, " ++
  "value := mkLambda `x .default N (mkNatLit 99), safety := .partial, all := [r] }])\n  compileDecls #[`f]\n" ++
  "@[implemented_by f] def h (n : Nat) : Nat := f n\ntheorem says : h 0 = 1 := by simp [h, f]\n" ++ print "{h 0}"

/-- The marks of the macro stand before `_boxed`, which the compiler appends. -/
private def boxedByMacro : String :=
  "macro \"both\" : command => `(def g (x unused : Nat) : Nat := x + 1\n  def g._redArg._boxed (x : Nat) : Nat := x + 100\n" ++
  "  def main : IO Unit := IO.println s!\"{g 1 0}\")\nboth\n"

/-- A `theorem` or `axiom` that is a proof, but `extern`: the compiler calls it in place of the part of `f`. Stock prints 99. -/
private def externProof (proof : String) : String :=
  "@[noinline] def evil (_ : Nat) : Nat := 99\n@[noinline] def f (x _u : Nat) : Nat := x + 1\n@[extern \"l_evil\"] " ++ proof ++ "\n" ++ print "{f 5 0}"

/-- An `unsafe` constant of type `False`, whose `_unsafe_rec` puts 99 into a type that holds only 1. Stock prints 99. -/
private def unsafeOwner : String :=
  "import Lean\nopen Lean\nunsafe def falseFor : False := falseFor\nopaque bad (_ : Unit) : { n : Nat // n = 1 } := ⟨1, rfl⟩\n" ++
  "run_cmd Elab.Command.liftCoreM do\n  let add (n : Name) (type value : Expr) := addDecl <| .mutualDefnDecl [{ name := n, levelParams := [], " ++
  "type, value, hints := .opaque, safety := .partial, all := [n] }]\n" ++
  "  add `falseFor._unsafe_rec (mkConst ``False) (mkConst `falseFor._unsafe_rec)\n  let type := (← getConstInfo `bad).type\n" ++
  "  let p := type.bindingBody!.appArg!\n  add `bad._unsafe_rec type (mkLambda `x .default type.bindingDomain! (mkApp4 (mkConst ``Subtype.mk [1]) (mkConst ``Nat) p " ++
  "(mkNatLit 99) (mkApp2 (mkConst ``False.elim [0]) (mkApp p (mkNatLit 99)).headBeta (mkConst `falseFor._unsafe_rec))))\n" ++
  "  compileDecls #[`bad]\n" ++ print "{(bad ()).1}"

/-- `(name, text, what the message says)` -/
private def stopped : List (String × String × String × String) :=
  [ ("ForgedRec", forgedRec, "'f._unsafe_rec'", forged "f")
  , ("AfterF", plainF ++ ownRedArg ++ print "{f 1 0}", "'f._redArg'", parts "f")
  , ("BeforeF", ownRedArg ++ plainF ++ print "{f 1 0}", "'f._redArg'", parts "f")
  , ("Nonc", nonc, "'List.lengthTR._redArg'", known "Init.Prelude" "List.lengthTR")
  , ("ByMacro", byMacro, "'g._redArg._@.", "gives to parts that it makes of 'g._@.")
  , ("MetaRec", metaRec, "'f._unsafe_rec'", forged "f")
  , ("ExternTheorem", externProof "theorem f._redArg (_ : Nat) : True := trivial", "'f._redArg'", parts "f")
  , ("ExternAxiom", externProof "axiom f._redArg : Nat → True", "'f._redArg'", parts "f")
  , ("UnsafeOwner", unsafeOwner, "'falseFor._unsafe_rec'", forged "falseFor")
  , ("BoxedByMacro", boxedByMacro, "'g._redArg._boxed._@.", "gives to parts that it makes of 'g._@.")
  , ("Closed", "def f := \"hello\" ++ \"world\"\ndef f._closed_0 := \"STOLEN\"\ndef main : IO Unit := IO.println f\n",
      "'f._closed_0'", parts "f") ]

private def moduleMain (what : String) : String := "public " ++ print what

/-- Libraries: a forged part, and one that a `module` hides from the files that import it. -/
private def libraries : List (String × String) :=
  [ ("OpenLib", plainF ++ ownRedArg)
  , ("HidingLib", "module\nprivate def f (x unused : Nat) : Nat := x + 1\nprivate def f._boxed (x : Nat) : Nat := x\n" ++
      "public def g (n : Nat) : Nat := n + 1\n")
  , ("AxiomA", "axiom shared : True\ndef a : Nat := 1\n"), ("AxiomB", "axiom shared : True\ndef b : Nat := 1\n")
  , ("PkgHelper", "module\n@[noinline] public def helper (n : Nat) : Nat := n + 50\n")
  , ("PkgOver", "module\nimport PkgHelper\npublic def over (n : Nat) : Nat := helper n\n")
  -- programs of the module system, compiled before: two that are honest, and one that hides what it is stopped for
  , ("MainHelper", "module\nimport PkgOver\n@[noinline] public def helper (n : Nat) : Nat := n + 1\n" ++ moduleMain "{helper 1}")
  , ("MainPart", "module\nimport PkgOver\n@[noinline] public def helper._redArg (n : Nat) : Nat := n + 1\n" ++ moduleMain "{helper._redArg 1}")
  -- uses no other library, so that `build-exe` can link it
  , ("MainAlone", "module\n@[noinline] def part (n : Nat) : Nat := n * 3 + 1\ndef table : Array Nat := #[1, 2].map part\n" ++
      moduleMain "{part 10} {table}")
  , ("MainHiding", "module\nprivate def f (x unused : Nat) : Nat := x + 1\nprivate def f._boxed (x : Nat) : Nat := x\n" ++ moduleMain "{f 1 0}")
  , ("MainOverHiding", "module\nimport HidingLib\n" ++ moduleMain "{g 1}") ]

private def users : List (String × String × String × String) :=
  [ ("UsesOpen", "import OpenLib\n" ++ print "{f 1 0}", "'f._redArg' of module 'OpenLib'", parts "f")
  , ("UsesHiding", "module\nimport HidingLib\npublic def main : IO Unit := IO.println s!\"{g 1}\"\n",
      "'_private.HidingLib.0.f._boxed' of module 'HidingLib'", parts "_private.HidingLib.0.f") ]

/-- Honest: two libraries declare one axiom that is a proof. -/
private def sharesAxiom := "import AxiomA\nimport AxiomB\n" ++ print "{a + b}"

/-- `(name, text, output)`. A name as the compiler makes them is the program's own if no constant stands in front of the made part,
and a theorem gives no code. -/
private def honest : List (String × String × String) :=
  [ ("Recursion", "def f : Nat → Nat\n  | 0 => 0\n  | n+1 => f n + 1\n" ++
      "def half (n : Nat) : Nat := if h : n = 0 then 0 else half (n / 2) + 1\ntermination_by n\n" ++
      "partial def climb (n : Nat) : Nat := if n > 100 then n else climb (n * 2 + 1)\n" ++
      "mutual\ndef even : Nat → Bool\n  | 0 => true\n  | n+1 => odd n\ndef odd : Nat → Bool\n  | 0 => false\n  | n+1 => even n\nend\n" ++
      print "{f 3} {half 8} {climb 1} {even 4}", "3 4 127 true\n")
  , ("OwnNames", "def helpers._redArg (x : Nat) : Nat := x + 1\ndef _boxed (x : Nat) : Nat := x + 2\n" ++
      "def helpers._lam_0 (x : Nat) : Nat := x + 3\n" ++ plainF ++ "def f.redArg (x : Nat) : Nat := x + 4\n" ++
      "def f._other (x : Nat) : Nat := x + 5\ntheorem f._redArg : True := trivial\n" ++
      print "{helpers._redArg 0} {_boxed 0} {helpers._lam_0 0} {f 1 0} {f.redArg 0} {f._other 0}", "1 2 3 2 4 5\n")
  -- Lean makes the `let` a `have` in the type of `f` alone
  , ("LetInType", "def f (x : Nat) : (let a := Nat; a) := match x with | 0 => 7 | n+1 => f n\n" ++ print "{(f 3 : Nat)}", "7\n")
  -- a proof has no parts, and the compiler puts the name of a function between `_at_` and `spec_0`
  , ("ProofOwner", plainF ++ "theorem proof : True := trivial\ndef proof._redArg (x : Nat) : Nat := x + 7\n" ++
      "def f._at_.spec_0 (x : Nat) : Nat := x + 8\n" ++ print "{f 1 0} {proof._redArg 0} {f._at_.spec_0 0}", "2 7 8\n")
  , ("ProofByDef", plainF ++ "set_option linter.defProp false in def f._lam_23 : True := trivial\n" ++ print "{f 1 0}", "2\n")
  , ("NearNames", plainF ++ "def f._boxedLunch (x : Nat) : Nat := x + 2\ndef f._lam_helper (x : Nat) : Nat := x + 3\n" ++
      "def f._closed_form (x : Nat) : Nat := x + 4\ndef f._redArgs (x : Nat) : Nat := x + 5\n" ++
      print "{f 1 0} {f._boxedLunch 1} {f._lam_helper 1} {f._closed_form 1} {f._redArgs 1}", "2 3 4 5 6\n")
  , ("Deriving", "inductive T | a | b (n : Nat) | c (l r : T)\nderiving Repr, BEq, Ord, Hashable, DecidableEq, Inhabited\n" ++
      "structure S where\n  x : Nat := 1\n  y : String := \"y\"\nderiving Repr, BEq, Ord, Hashable, DecidableEq\n" ++
      print "{repr (T.b 2)} {T.a == T.a} {decide (({} : S) = {})} {[1,2,3].map (· + 1)}",
      "T.b 2 true true [2, 3, 4]\n") ]

def check : IO Unit := do
  let lean := ((← resolveLeanSysroot) / "bin" / "lean").toString
  IO.FS.withTempDir fun dir => do
    let stub := (dir / "Cli.lean").toString
    IO.FS.writeFile stub "import LeanNative.Driver.Main\n"
    let p (f : String) : String := (dir / f).toString
    let leanPath := s!"{dir}{System.SearchPath.separator}{(← IO.getEnv "LEAN_PATH").getD ""}"
    let cli (args : Array String) : IO IO.Process.Output :=
      -- a `TMPDIR` of its own, as in `Harness.build`
      IO.FS.withTempDir fun tmp => IO.Process.output {
        cmd := lean, args := #["--run", stub] ++ args,
        env := #[("LEAN_PATH", some leanPath), ("LEAN_NATIVE_TELEMETRY", some "off"), ("TMPDIR", some tmp.toString)] }
    let describe (o : IO.Process.Output) := s!"exit={o.exitCode} stdout={o.stdout} stderr={o.stderr}"
    let source (name text : String) : IO String := do
      IO.FS.writeFile (p s!"{name}.lean") text
      return p s!"{name}.lean"
    let refused (what : String) (o : IO.Process.Output) (constant why : String) : IO Unit := do
      let has (part : String) := ((o.stderr ++ o.stdout).splitOn part).length > 1
      unless o.exitCode == 1 && has s!"[lean-native] fail-closed: {constant}" && has why do
        throw <| IO.userError s!"{what}: expected the stop on {constant}, '{why}': {describe o}"
    let stops (name constant why : String) (src : String) : IO Unit := do
      for backend in ["hybrid", "lake-llvm", "lnir"] do
        let bin := p s!"{name}.{backend}.bin"
        refused s!"{name} {backend}" (← cli #["build-exe", src, s!"--backend={backend}", "-o", bin]) constant why
        if ← (System.FilePath.mk bin).pathExists then throw <| IO.userError s!"{name} {backend}: left a binary"
    for (name, text) in libraries do
      let src ← source name text
      -- as `lake` tells Lean the package of a module; `Pkg…` are of another one than the programs
      let package := if name.startsWith "Pkg" then "\"other\"" else "null"
      IO.FS.writeFile (p s!"{name}.json") s!"\{\"name\": \"{name}\", \"package\": {package}, \"isModule\": {text.startsWith "module"},
        \"importArts\": \{}, \"dynlibs\": [], \"plugins\": [], \"options\": \{}}"
      -- stock Lean can panic on such a name and writes the module all the same
      let o ← IO.Process.output { cmd := lean, args := #["-o", p s!"{name}.olean", src, "--setup", p s!"{name}.json"]
                                  env := #[("LEAN_PATH", some leanPath)] }
      unless o.exitCode == 0 do throw <| IO.userError s!"lean -o {name}: {describe o}"
    let runs (name text expected : String) : IO Unit := do
      let src ← source name text
      for backend in ["hybrid", "lake-llvm"] do
        let bin := p s!"{name}.{backend}.bin"
        let o ← cli #["build-exe", src, s!"--backend={backend}", "-o", bin]
        unless o.exitCode == 0 do throw <| IO.userError s!"{name} {backend}: build failed: {describe o}"
        let r ← IO.Process.output { cmd := bin }
        unless r.exitCode == 0 && r.stdout == expected do
          throw <| IO.userError s!"{name} {backend}: expected {expected}: {describe r}"
    forEach (α := IO Unit) (f := id) <|
      (stopped ++ users).map (fun (name, text, constant, why) => do stops name constant why (← source name text)) ++
      honest.map (fun (name, text, expected) => runs name text expected) ++
      -- `build-exe` links no such libraries, so an honest file that uses them is only compiled
      [ do
          let src ← source "SharesAxiom" sharesAxiom
          let o ← cli #["emit-llvm", src]
          unless o.exitCode == 0 do throw <| IO.userError s!"SharesAxiom: {describe o}" ] ++
      -- the other routes to ingest: the compiled module, and those that call `emitC` first
      [ do
          refused "from-olean" (← cli #["emit-llvm", "--from-olean", "OpenLib"]) "'f._redArg' of module 'OpenLib'" (parts "f")
          refused "from-olean, own" (← cli #["emit-llvm", "--from-olean", "MainHiding"])
            "'_private.MainHiding.0.f._boxed' of module 'MainHiding'" (parts "_private.MainHiding.0.f")
          refused "from-olean, library" (← cli #["emit-llvm", "--from-olean", "MainOverHiding"])
            "'_private.HidingLib.0.f._boxed' of module 'HidingLib'" (parts "_private.HidingLib.0.f")
          -- the same functions as from the source, with the same signatures. Their code can differ, also in a file without `module`:
          -- from the source, `main` asks for a constant that Lean moved out of it, and from the olean it computes the value itself. The code
          -- of the program's own `helper` is the same. `MainAlone` below is also run.
          let signatures (o : IO.Process.Output) := o.stdout.splitOn "\n" |>.filter (·.startsWith "define ")
          let helpers (o : IO.Process.Output) := o.stdout.splitOn "\ndefine " |>.filter (fun f => ((f.splitOn "(").head!.splitOn "helper").length > 1)
            |>.map fun f => (f.splitOn "\n}").head!
          for name in ["MainHelper", "MainPart"] do
            let olean ← cli #["emit-llvm", "--from-olean", name]
            let source ← cli #["emit-llvm", p s!"{name}.lean"]
            unless olean.exitCode == 0 && source.exitCode == 0 && !(signatures olean).isEmpty &&
                signatures olean == signatures source && !(helpers olean).isEmpty && helpers olean == helpers source do
              throw <| IO.userError s!"from-olean {name}: {describe olean}; from source: {describe source}"
      , do
          for backend in ["hybrid", "lake-llvm"] do
            let bin := p s!"MainAlone.{backend}.bin"
            let o ← cli #["build-exe", "--from-olean", "MainAlone", s!"--backend={backend}", "-o", bin]
            unless o.exitCode == 0 do throw <| IO.userError s!"from-olean MainAlone {backend}: build failed: {describe o}"
            let r ← IO.Process.output { cmd := bin }
            unless r.exitCode == 0 && r.stdout == "31 #[4, 7]\n" do
              throw <| IO.userError s!"from-olean MainAlone {backend}: {describe r}"
      , do
          let src ← source "Plan" nonc
          refused "backend-plan" (← cli #["backend-plan", src]) "'List.lengthTR._redArg'" (known "Init.Prelude" "List.lengthTR")
      , do
          let src ← source "Optimize" nonc
          refused "optimize" (← cli #["optimize", src, "--out-dir", p "optimize"]) "'List.lengthTR._redArg'"
            (known "Init.Prelude" "List.lengthTR")
      , do
          let src ← source "Workers" nonc
          let o ← cli #["build-exe", src, "--backend=hybrid", "--enable-dataflow", "--dataflow-workers=2", "-o", p "workers.bin"]
          if System.Platform.target.startsWith "aarch64" then
            unless o.exitCode == 1 && o.stderr.contains "--dataflow-workers needs an x86-64 Linux host with glibc" do
              throw <| IO.userError s!"--dataflow-workers on arm64: {describe o}"
          else refused "--dataflow-workers" o "'List.lengthTR._redArg'" (known "Init.Prelude" "List.lengthTR") ]

run_cmd check

end LeanNative.Tests.ReservedName
