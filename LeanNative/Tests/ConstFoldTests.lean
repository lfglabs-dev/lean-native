/-
Copyright (c) 2026 LFG Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanNative.Driver.Main

/-!
# Constants whose value is not that of their compiled body

`ConstFold` may replace the read of a constant by a literal only if stock's C global holds the value of the
constant's compiled body. Here it holds another one: `init` and `builtin_init` store the result of an action,
`extern` prints other C code, and a constant read during initialization can still be zero. Each program is
built with stock Lean and with `--backend=hybrid`. Stock must print what the case is about, hybrid the same,
and the functions that read the constants must be native.
-/

namespace LeanNative.Tests.ConstFold

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Driver LeanNative.Driver.BuildExe

private def run (exe : String) : IO String := do
  let r ← IO.Process.output { cmd := exe }
  unless r.exitCode == 0 do throw <| IO.userError s!"constants: exit code {r.exitCode}: {r.stderr}"
  return r.stdout

/-- What stock and hybrid print. `dep` is the source of a module `Dep` that `src` imports; `native` are the
    functions that must be native. -/
private def outputs (src : String) (native : List String) (dep : Option String := none) : IO (List String × List String) :=
  IO.FS.withTempDir fun dir => do
    let old ← Lean.searchPathRef.get
    try
      let mut depC := ""
      if let some d := dep then
        IO.FS.writeFile (dir / "Dep.lean") d
        let r ← IO.Process.output { cmd := ((← resolveLeanSysroot) / "bin" / "lean").toString, cwd := dir,
                                    args := #["-o", "Dep.olean", "-c", "Dep.c", "Dep.lean"] }
        unless r.exitCode == 0 do throw <| IO.userError s!"constants: Dep: {r.stdout}{r.stderr}"
        depC := (← IO.FS.readFile (dir / "Dep.c")).replace "_G_initialized" "_G_initialized_Dep"
      let file := (dir / "Main.lean").toString
      IO.FS.writeFile file src
      let (raw, fallbacks, stockC) ← withElaboratedFile file `Main (dirs := [dir]) do
        let stockC ← Lean.Compiler.LCNF.emitC `Main
        let (raw, fallbacks) ← ingestValidatedForMode file .hybrid
        return (raw, fallbacks, stockC)
      let build (exe : String) (mode : BackendMode) : IO (List String × Module) := do
        let exe := (dir / exe).toString
        let (mod, receipt) ← classifyFromIngested file raw fallbacks mode
        let _ ← buildExecutableFromClassified mod receipt (stockC ++ "\n" ++ depC) exe
        return ((← run exe).trimAscii.toString.splitOn "\n", mod)
      let (want, _) ← build "stock" .lakeLlvm
      let (got, mod) ← build "hybrid" .hybrid
      for n in native do
        unless mod.decls.any (·.name == LCNFIngest.mangleDeclName "" (.mkSimple n)) do
          throw <| IO.userError s!"constants: {n} is not native: {fallbacks}"
      return (want, got)
    finally Lean.searchPathRef.set old

private def check (what src : String) (native want : List String) (dep : Option String := none) : IO Unit := do
  let (stock, hybrid) ← outputs src native dep
  unless stock == want do throw <| IO.userError s!"constants, {what}: stock Lean prints {stock}, the test expects {want}"
  let bad := (want.zip hybrid).filter fun (a, b) => a != b
  unless hybrid == want do throw <| IO.userError s!"constants, {what}: (stock Lean, native code) differ in {bad}"

private def types : List String :=
  ["UInt8", "UInt16", "UInt32", "UInt64", "USize", "Int8", "Int16", "Int32", "Int64", "ISize"]

/-- Late attributes on a constant of value 7, read by a function, through a second constant and inside a term. -/
private def lateKinds : List (String × String × Nat) :=
  [("init", "init set@", 99), ("builtin", "builtin_init set@", 99), ("inline", "extern c inline \"(88)\"", 88),
   ("implemented", "implemented_by other@", 7)]

private def lateProgram : String := Id.run do
  let mut defs := ""
  let mut body := ""
  for t in types do
    defs := defs ++ s!"def set{t} : IO {t} := pure 99\n@[noinline] def other{t} : {t} := 55\n"
    for (k, attr, _) in lateKinds do
      let c := k ++ t
      defs := defs ++ s!"@[noinline] def {c} : {t} := 7\n\
        @[noinline] def {c}_early (x : {t}) : {t} := x + {c}\n\
        attribute [{attr.replace "@" t}] {c}\n"
      if k != "implemented" then
        defs := defs ++ s!"@[noinline] def {c}_via : {t} := {c}\n@[noinline] def {c}_via2 : {t} := {c}_via\n\
          @[noinline] def {c}_direct (x : {t}) : {t} := x + {c}\n\
          @[noinline] def {c}_through (x : {t}) : {t} := x + {c}_via2\n\
          @[noinline] def {c}_term (x : {t}) : {t} := x ^^^ ({c} + 1)\n"
        body := body ++ s!"  IO.println s!\"{c} \{{c}_early 1} \{{c}_direct 1} \{{c}_through 1} \{{c}_term 0}\"\n"
      else body := body ++ s!"  IO.println s!\"{c} \{{c}_early 1}\"\n"
  return defs ++ "def main : IO Unit := do\n" ++ body

/-- The readers that must be native. A direct caller of an `extern c inline` stays with stock C. -/
private def lateNative : String → List String
  | "implemented" => ["_early"]
  | "inline" => ["_through", "_term"]
  | _ => ["_early", "_direct", "_through", "_term"]

private def lateAttributes : IO Unit := check "late attributes" lateProgram
  (types.flatMap fun t => lateKinds.flatMap fun (k, _, _) =>
    (lateNative k).map (k ++ t ++ ·))
  (types.flatMap fun t => lateKinds.map fun (k, _, v) =>
    if k == "implemented" then s!"{k}{t} {v + 1}" else s!"{k}{t} {v + 1} {v + 1} {v + 1} {v + 1}")

/-- `early` is computed before `late`, and reads it through an exported function: stock's global is still zero. -/
private def initOrder : IO Unit := check "order of initialization"
  "@[extern \"g_late\"] opaque g : Unit → Int32
@[noinline] def early : Int32 := g ()
@[noinline] def late : Int32 := -7
@[noinline, export g_late] def gImpl (_ : Unit) : Int32 := late + late
def main : IO Unit := do
  IO.println s!\"{early}\"
  IO.println s!\"{late}\"\n" ["gImpl"] ["0", "-7"]

/-- Constants of an imported module of the user's, and a constant that gets its value from one. -/
private def importedModule : IO Unit := check "imported module"
  "import Dep
@[noinline] def fromDep : Int32 := 7
attribute [init setDep] fromDep
@[noinline] def viaDep : Int32 := depInit
@[noinline] def useLocal (x : Int32) : Int32 := x + fromDep
@[noinline] def useInit (x : Int32) : Int32 := x + depInit
@[noinline] def useVia (x : Int32) : Int32 := x + viaDep
@[noinline] def useWord (x : UInt32) : UInt32 := x + depWord
@[noinline] def usePlain (x : Int32) : Int32 := x + depPlain
def main : IO Unit := do
  for n in [useLocal 1, useInit 1, useVia 1, usePlain 1] do IO.println s!\"{n}\"
  IO.println s!\"{useWord 1}\"\n"
  ["useLocal", "useInit", "useVia", "usePlain"] ["100", "100", "100", "-4", "89"]
  (some "def setDep : IO Int32 := pure 99
@[noinline] def depInit : Int32 := 7
attribute [init setDep] depInit
@[noinline] def depPlain : Int32 := -5
@[noinline] def depWord : UInt32 := 7
attribute [extern c inline \"(88)\"] depWord\n")

/-- A user's functions whose names end like Lean's do what the user wrote. -/
private def similarNames : IO Unit := check "names like Lean's"
  "@[noinline] def User.Int32.add (a b : Int32) : Int32 := a * b
@[noinline] def User.Int32.neg (a : Int32) : Int32 := a - 1
@[noinline] def User.Int32.ofNat (_ : Nat) : Int32 := 40
@[noinline] def sum : Int32 := User.Int32.add 5 3
@[noinline] def useAdd (x : Int32) : Int32 := x + User.Int32.add 5 3
@[noinline] def useNeg (x : Int32) : Int32 := x + User.Int32.neg 5
@[noinline] def useOfNat (x : Int32) : Int32 := x + User.Int32.ofNat 5
@[noinline] def useSum (x : Int32) : Int32 := x + sum
def main : IO Unit := do
  for n in [useAdd 1, useNeg 1, useOfNat 1, useSum 1] do IO.println s!\"{n}\"\n"
  ["useAdd", "useNeg", "useOfNat", "useSum"] ["16", "5", "41", "16"]

/-- An imported name of the user's for a C function of `lean.h`. Stock runs the C function, not the Lean body beside it. The
constant `Trick.Int32.add (-5) (-3)` is not folded, because `scalarFap` knows Lean's full names only: it is read from stock. -/
private def externNames : IO Unit := do
  check "an imported name for a C function"
    "import Dep
@[noinline] def constant (x : Int32) : Int32 := x - Trick.Int32.add (-5) (-3)
def main : IO Unit := IO.println s!\"{constant 0}\"\n" ["constant"] ["8"]
    (some "@[extern c \"lean_int32_add\"] def Trick.Int32.add (a b : Int32) : Int32 := a * b\n")
  unless ConstFold.runtimeFn? `Trick.Int32.add == none && ConstFold.scalarFap `Trick.Int32.add [.word .i32 1, .word .i32 1] == none do
    throw <| IO.userError "constants: Trick.Int32.add is computed"

/-- `ConstFold.foldable` asked directly. A user can declare a second `takes._closed_0`, but stock's C for that
    does not compile, so the answer for a closed term with an attribute has no program to show it. -/
private def predicate : IO Unit := IO.FS.withTempDir fun dir => do
  let marks := [("aInit", "init setIt"), ("aBuiltin", "builtin_init setIt"), ("aInline", "extern c inline \"(88)\""),
    ("aExport", "export c_other"), ("aImplemented", "implemented_by other")]
  -- Every literal once: Lean shares equal closed terms between functions.
  let clashes := marks.zipIdx.map fun ((k, attr), i) => s!"@[noinline] def {k} (x : Int32) : Int32 := x - (-{i + 10})
def {k}._closed_0 : Int32 := 40
attribute [{attr}] {k}._closed_0\n"
  let file := (dir / "Main.lean").toString
  IO.FS.writeFile file <| "def setIt : IO Int32 := pure 99
def other : Int32 := 55
def User.Int32.add (a b : Int32) : Int32 := a * b
def named : Int32 := -6
@[noinline] def takes (x : Int32) : Int32 := x - (-5)\n" ++ String.join clashes
  withElaboratedFile file `Main do
    let env ← Lean.getEnv
    let closed (k : String) (n : Nat) : Lean.Name := .str (.mkSimple k) s!"_closed_{n}"
    let functions := ConstFold.signedTypes.flatMap fun (t, _) => ["ofNat", "neg", "add", "sub", "mul"].map (Lean.Name.str t)
    for f in functions ++ [closed "takes" 0, closed "takes" 1] do
      unless ConstFold.foldable env f do throwError "{f} must be computed"
    for (k, _) in marks do
      unless Lean.isClosedTermName env (closed k 0) do throwError "{closed k 0} is no closed term: the test shows nothing"
    for f in [`User.Int32.add, `named, `Int32.toUInt32, `Nat.add] ++ marks.map (closed ·.1 0) do
      if ConstFold.foldable env f then throwError "{f} must not be computed"
    let empty ← Lean.mkEmptyEnvironment
    for f in functions do
      if ConstFold.foldable empty f then throwError "{f} must not be computed where it is not imported"

run_cmd lateAttributes
run_cmd initOrder
run_cmd importedModule
run_cmd similarNames
run_cmd externNames
run_cmd predicate

end LeanNative.Tests.ConstFold
