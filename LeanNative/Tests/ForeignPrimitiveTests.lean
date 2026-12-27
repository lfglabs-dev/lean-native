/-
Copyright (c) 2026 LFG Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanNative.Driver.Main

/-!
# A primitive counts only if it is the toolchain's

A program that does not import `Init` may declare `UInt64.add` itself, and stock Lean calls that declaration. The user's
`UInt64.add` here gives its second argument (its first when both are equal), so a native `add` shows in the answer. The
checks drive the real CLI through `lean --run`: `hybrid` and `lake-llvm` binaries must give the same exit code, and where
stock Lean does not link the program either (an imported user module), the LLVM text must not hold the function.
-/

namespace LeanNative.Tests.ForeignPrimitive

/-- `Lean.Runtime` makes the link dynamic: in the static one `l_UInt64_add` is there twice, for stock Lean too. -/
private def header (imports : String := "") : String :=
  s!"prelude\n{imports}import Init.System.ST\nimport Lean.Runtime\n"

private def ownAdd : String :=
  "@[noinline] def UInt64.add (a b : UInt64) : UInt64 := match UInt64.decEq a b with | isTrue _ => a | isFalse _ => b\n"

private def mainOf (word : String) : String :=
  "def IO.RealWorld : Type := Unit\n" ++
  "def EIO (ε : Type) (α : Type) : Type := EST ε IO.RealWorld α\n" ++
  "inductive IO.Error | e\n" ++
  "abbrev IO : Type → Type := EIO IO.Error\n" ++
  s!"def main (_ : List String) : IO UInt32 := fun s => .ok ({word}).toUInt32 s\n"

private def scalar : String :=
  header ++ ownAdd ++ "@[noinline] def use (a b : UInt64) : UInt64 := UInt64.add a b\n" ++ mainOf "use 5 6"

/-- A signed primitive of the program's own, on a type of its own. -/
private def signed : String :=
  header ++ "structure Int64 where\n  ofUInt64 ::\n  toUInt64 : UInt64\n" ++
  "@[noinline] def Int64.add (_ b : Int64) : Int64 := b\n" ++
  "@[noinline] def use (a b : UInt64) : UInt64 := (Int64.add ⟨a⟩ ⟨b⟩).toUInt64\n" ++ mainOf "use 5 6"

/-- `use` stays in stock C, which knows it by its export name only: `main` must not call it by another name. -/
private def exported : String := scalar.replace "@[noinline] def use" "@[noinline, export test_use] def use"

/-- The code of `use` has the call only after the helper is inlined or specialised. -/
private def inlined : String :=
  header ++ ownAdd ++ "@[inline] def via (a b : UInt64) : UInt64 := UInt64.add b a\n" ++
  "@[noinline] def use (a b : UInt64) : UInt64 := via a b\n" ++ mainOf "use 5 6"

private def specialised : String :=
  header ++ ownAdd ++
  "@[specialize] def via (f : UInt64 → UInt64 → UInt64) : List UInt64 → UInt64 → UInt64\n" ++
  "  | .nil, a => a\n  | .cons x xs, a => via f xs (f a x)\n" ++
  "@[noinline] def use (xs : List UInt64) : UInt64 := via UInt64.add xs 1\n" ++
  mainOf "use (.cons 5 (.cons 6 .nil))"

/-- The sum of squares, which `--enable-dataflow` and `--dataflow-workers` know by the names of the instances. -/
private def loop : String :=
  header "import Init.Data.List.Basic\n" ++ ownAdd ++
  "@[noinline] def UInt64.mul (a b : UInt64) : UInt64 := match UInt64.decEq a b with | isTrue _ => a | isFalse _ => b\n" ++
  "instance instAddUInt64 : Add UInt64 := ⟨UInt64.add⟩\n" ++
  "instance instMulUInt64 : Mul UInt64 := ⟨UInt64.mul⟩\n" ++
  "@[noinline] def sq (n : UInt64) : UInt64 :=\n" ++
  "  (List.range n.toNat).foldl (fun s i => s + UInt64.ofNat i * UInt64.ofNat i) 0\n" ++ mainOf "sq 5"

/-- A module of the user's for `imported`: a scalar primitive, and shims with a C pattern that ingest has no callee for. -/
private def library : String :=
  "prelude\nimport Init.Core\n" ++ ownAdd ++
  "@[inline] def viaInline (a b : UInt64) : UInt64 := UInt64.add b a\n" ++
  "@[extern c inline \"(size_t)42\"] opaque Array.usize {α : Type} (a : @& Array α) : USize\n"

private def imported : String :=
  "prelude\nimport Init.Core\nimport Library\n" ++
  "@[noinline] def useAdd (a b : UInt64) : UInt64 := UInt64.add a b\n" ++
  "@[noinline] def useInline (a b : UInt64) : UInt64 := viaInline a b\n" ++
  "@[noinline] def useSize (a : Array Nat) : USize := Array.usize a\n" ++
  "@[noinline] def usePlain (a b : UInt64) : UInt64 := match UInt64.decEq a b with | isTrue _ => a | isFalse _ => b\n"

/-- Only the whole name is the primitive's. -/
private def otherName : String :=
  "@[noinline] def Foo.UInt64.add (a b : UInt64) : UInt64 := a * b\n" ++
  "@[noinline] def use (a b : UInt64) : UInt64 := Foo.UInt64.add a b + 1\n" ++
  "def main : IO Unit := IO.println (use 5 6)\n"

def check : IO Unit := do
  let lean := ((← Driver.BuildExe.resolveLeanSysroot) / "bin" / "lean").toString
  IO.FS.withTempDir fun dir => do
    let p (f : String) : String := (dir / f).toString
    IO.FS.writeFile (p "Cli.lean") "import LeanNative.Driver.Main\n"
    let path := ":".intercalate ((← Lean.searchPathRef.get).map (·.toString) ++ [dir.toString])
    let ran (cmd : String) (args : Array String) : IO IO.Process.Output :=
      IO.Process.output { cmd, args, env := #[("LEAN_NATIVE_TELEMETRY", some "off"), ("LEAN_PATH", some path)] }
    let cli (args : Array String) := ran lean (#["--run", p "Cli.lean"] ++ args)
    let describe (o : IO.Process.Output) := s!"exit={o.exitCode} stdout={o.stdout} stderr={o.stderr}"
    let source (name text : String) : IO String := do
      IO.FS.writeFile (p s!"{name}.lean") text
      return p s!"{name}.lean"
    let wrong ← IO.mkRef (#[] : Array String)
    let gives (name : String) (args : Array String) (code : UInt32) : IO Unit := do
      let o ← cli (#["build-exe", "-o", p "out"] ++ args)
      unless o.exitCode == 0 do throw <| IO.userError s!"{name} {args}: build failed: {describe o}"
      let r ← ran (p "out") #[]
      unless r.exitCode == code do
        wrong.modify (·.push s!"{name} {args.toList.drop 1}: stock Lean gives {code}, this program {describe r}")
    let text (args : Array String) : IO String := do
      let o ← cli (#["emit-llvm"] ++ args)
      unless o.exitCode == 0 do throw <| IO.userError s!"emit-llvm {args}: {describe o}"
      return o.stdout
    let native (ll f : String) : Bool :=
      (ll.splitOn "\n").any fun l => l.startsWith "define" && (l.splitOn s!" @{f}(").length > 1
    let expect (ll : String) (inC inNative : List String) : IO Unit := do
      for f in inC do if native ll f then wrong.modify (·.push s!"{f} must stay in stock C")
      for f in inNative do unless native ll f do wrong.modify (·.push s!"{f} must be native")

    for (name, code, program) in [("Scalar", 6, scalar), ("Signed", 6, signed), ("Exported", 6, exported),
        ("Inlined", 5, inlined), ("Specialised", 6, specialised), ("Loop", 4, loop)] do
      let src ← source name program
      for backend in ["lake-llvm", "hybrid"] do gives name #[src, s!"--backend={backend}"] code
    gives "Loop" #[p "Loop.lean", "--backend=hybrid", "--enable-dataflow"] 4
    if ← Driver.Par.glibcHost then
      gives "Loop" #[p "Loop.lean", "--backend=hybrid", "--enable-dataflow", "--dataflow-workers=2"] 4

    let compile (name program : String) (args : Array String := #[]) : IO Unit := do
      let o ← ran lean (args ++ #[s!"--root={dir}", "-o", p s!"{name}.olean", ← source name program])
      unless o.exitCode == 0 do throw <| IO.userError s!"{name}: {describe o}"
    for (name, program) in [("Packaged", scalar), ("PackagedExport", exported)] do
      IO.FS.writeFile (p "setup.json") (s!"\{\"name\":\"{name}\",\"package\":\"pkg\",\"isModule\":false," ++
        "\"importArts\":{},\"dynlibs\":[],\"plugins\":[],\"options\":{}}")
      compile name program #["--setup", p "setup.json"]
      for backend in ["lake-llvm", "hybrid"] do gives name #[s!"--from-olean={name}", s!"--backend={backend}"] 6

    compile "Library" library
    expect (← text #[← source "Imported" imported]) ["l_useAdd", "l_useInline", "l_useSize"] ["l_usePlain"]
    expect (← text #[← source "OtherName" otherName]) [] ["l_use", "l_Foo_UInt64_add"]
    -- The target's own `UInt64.add` is the toolchain's.
    expect (← text #["--from-olean=Init.Data.UInt.Basic"]) [] ["l_UInt64_pow", "l_UInt64_add___boxed"]
    unless (← wrong.get).isEmpty do throw <| IO.userError ("\n".intercalate (← wrong.get).toList)

run_cmd check

end LeanNative.Tests.ForeignPrimitive
