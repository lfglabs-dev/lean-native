/-
Copyright (c) 2026 LFG Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanNative.Driver.Main

/-!
# `@[export]` names against mangled names of other local declarations

`EmitC` names a function by its `@[export]` name; lean-native names it by mangling and drops from
`stock.c` every body carrying a native name. When the two coincide across declarations, a `hybrid`
binary calls the wrong function. These checks drive the real CLI through `lean --run`:
colliding modules are refused by every ingesting route, `lake-llvm` and non-colliding modules
keep the answer of stock Lean. A name of the runtime shims (`lean_native_rt_*`) is refused
in the same way. An export name that the toolchain library already defines is
refused on every backend: stock `leanc` rejects it as a duplicate symbol or lets it replace the
library function. Toolchain modules are told apart by
where their `.olean` lies, so a user module named `Lake.*` gets no exemption.
-/

namespace LeanNative.Tests.ExportSymbolCollision

open LeanNative.Driver.BuildExe

private def diag (sym : String) : String := s!"export symbol collision on '{sym}'"

private def fG (exportName : String) : String :=
  "def g (n : UInt64) : UInt64 := n + 1\n" ++
  s!"@[export {exportName}] def f (n : UInt64) : UInt64 := n * 100\n" ++
  "def main : IO Unit := IO.println s!\"f={f 5} g={g 5}\"\n"

private def fH (exportH : String) : String :=
  "@[export zz_f] def f (n : UInt64) : UInt64 := n * 100\n" ++
  s!"@[export {exportH}] def h (n : UInt64) : UInt64 := n + 7\n" ++
  "def main : IO Unit := IO.println s!\"f={f 5} h={h 5}\"\n"

private def externOf (exportAttr sym : String) : String :=
  s!"{exportAttr}def g (n : UInt64) : UInt64 := n + 1\n" ++
  s!"@[extern \"{sym}\"] opaque e : UInt64 → UInt64\n" ++
  "def main : IO Unit := IO.println s!\"e={e 5} g={g 5}\"\n"

private def exportImported (sym : String) : String :=
  s!"@[export {sym}] def mine (n : Nat) : List Nat := [n + 1000]\n" ++
  "def main : IO Unit := IO.println s!\"mine={mine 3} range={List.range 3}\"\n"

/-- `h` has a body, but its `@[extern]` name is the symbol of the native `p.g`: stock runs `p.g`. -/
private def externBody : String :=
  "@[noinline] def p.g (x : UInt64) : UInt64 := x * 100\n" ++
  "@[extern \"l_p_g\"] def h (x : UInt64) : UInt64 := x + 1\n" ++
  "def main : IO Unit := IO.println s!\"h={h 5}\"\n"

private def externRuntime : String :=
  "@[extern \"lean_nat_gcd\"] opaque mygcd : @& Nat → @& Nat → Nat\n" ++
  "def main : IO Unit := IO.println s!\"mine={mygcd 12 18} gcd={Nat.gcd 12 18}\"\n"

private def externShimName : String :=
  "@[export uint32_complement] def p (x : UInt32) : UInt32 := x * 100\n" ++
  "@[extern \"uint32_complement\"] opaque h : UInt32 → UInt32\n" ++
  "@[noinline] def useH (x : UInt32) : UInt32 := h x + 1\n" ++
  "def main : IO Unit := IO.println s!\"h={useH 5}\"\n"

/-- `mine` has the C name of a shim and `e` calls it: stock Lean prints 14, and native code would call the shim,
    which multiplies (20). -/
private def shimBoth : String :=
  "@[export lean_native_rt_nat_mul] def mine (a b : Nat) : Nat := a + b * 2\n" ++
  "@[extern \"lean_native_rt_nat_mul\"] opaque e : Nat → Nat → Nat\n" ++
  "@[noinline] def go (a b : Nat) : Nat := e a b\n" ++
  "def main (args : List String) : IO Unit := IO.println s!\"e={go (args.length + 4) 5}\"\n"

/-- Stock Lean does not link this program: nothing defines the symbol. -/
private def shimExtern : String :=
  "@[extern \"lean_native_rt_nat_mul\"] opaque e : Nat → Nat → Nat\n" ++
  "@[noinline] def go (a b : Nat) : Nat := e a b\n" ++
  "def main (args : List String) : IO Unit := IO.println s!\"e={go (args.length + 4) 5}\"\n"

private def shimExport : String :=
  "@[export lean_native_rt_nat_mul, noinline] def mine (a b : Nat) : Nat := a + b * 2\n" ++
  "def main (args : List String) : IO Unit := IO.println s!\"mine={mine args.length 21}\"\n"

/-- An exported function that native code does not support (`Float`) stays in the C code, under its export name only. -/
private def exportFloat : String :=
  "@[export my_g, noinline] def g (n : UInt64) : UInt64 := (Float.ofNat n.toNat * 2.5).toUInt64\n"

private def exportCalled : String := exportFloat ++
  "@[noinline] def f (n : UInt64) : UInt64 := g n * 2\n" ++
  "def main : IO Unit := IO.println s!\"{f 4}\"\n"

/-- As `exportCalled`, but the export name is the mangled name, which the C code then defines: `f` can stay native. -/
private def exportOwnName : String := exportCalled.replace "my_g" "l_g"

/-- `f` allocates a closure of the exported function (`app` is not specialized). -/
private def exportPartial : String :=
  "@[export my_g, noinline] def g (a b : Nat) : Nat := (Float.ofNat a * 2.5).toUInt64.toNat + b\n" ++
  "@[noinline, nospecialize] def app (h : Nat → Nat) (n : Nat) : Nat := h n\n" ++
  "@[noinline] def f (n : Nat) : Nat := app (g n) 5\n" ++
  "def main : IO Unit := IO.println s!\"{f 4}\"\n"

private def exportClosure : String := exportFloat ++
  "@[noinline] def f (ns : List UInt64) : List UInt64 := ns.map g\n" ++
  "def main : IO Unit := IO.println s!\"{f [4]}\"\n"

private def exportUnsafe : String :=
  "@[export my_g, noinline] unsafe def g (n : UInt64) : UInt64 := n + 1\n" ++
  "@[implemented_by g] def h (n : UInt64) : UInt64 := n + 1\n" ++
  "@[noinline] def f (n : UInt64) : UInt64 := h n * 2\n" ++
  "def main : IO Unit := IO.println s!\"{f 4}\"\n"

private def exportConstant : String :=
  "@[noinline] def mk (n : Nat) : UInt64 := (n * 7).toUInt64\n" ++
  "@[export my_c] def c : UInt64 := mk 6\n" ++
  "@[noinline] def f (n : UInt64) : UInt64 := c + n * 2\n" ++
  "def main : IO Unit := IO.println s!\"{f 4}\"\n"

/-- The only call of the imported `start` stands in the module's initializer. -/
private def initCall : String :=
  "@[init start] opaque g : Nat\n" ++
  "@[noinline] def twice (n : UInt64) : UInt64 := n * 2\n" ++
  "def main : IO Unit := IO.println s!\"g={g} {twice 4}\"\n"

/-- With a backend: the export names that the toolchain defines, on that backend. Without: all other checks. They
    are separate modules because each of these builds searches the toolchain's libraries. -/
def check (toolchain? : Option String := none) : IO Unit := do
  let lean := ((← resolveLeanSysroot) / "bin" / "lean").toString
  IO.FS.withTempDir fun dir => do
    let stub := (dir / "Cli.lean").toString
    IO.FS.writeFile stub "import LeanNative.Driver.Main\n"
    let p (f : String) : String := (dir / f).toString
    let cli (args : Array String) (env : Array (String × Option String) := #[]) : IO IO.Process.Output :=
      IO.Process.output { cmd := lean, args := #["--run", stub] ++ args,
                          env := env.push ("LEAN_NATIVE_TELEMETRY", some "off") }
    let source (name text : String) : IO String := do
      IO.FS.writeFile (p s!"{name}.lean") text
      return p s!"{name}.lean"
    let describe (o : IO.Process.Output) := s!"exit={o.exitCode} stdout={o.stdout} stderr={o.stderr}"
    let refused (what sym : String) (args : Array String)
        (env : Array (String × Option String) := #[]) : IO Unit := do
      let o ← cli args env
      unless o.exitCode != 0 && (o.stderr.splitOn (diag sym)).length > 1 do
        throw <| IO.userError s!"{what}: expected refusal `{diag sym}`: {describe o}"
    let refusedBuild (name sym text : String) (backend : String := "hybrid") : IO Unit := do
      let src ← source name text
      let bin := p s!"{name}.bin"
      let o ← cli #["build-exe", src, s!"--backend={backend}", "-o", bin]
      let ran ← if ← (System.FilePath.mk bin).pathExists then
          pure s!" and the binary printed {(← IO.Process.output { cmd := bin }).stdout}" else pure ""
      unless o.exitCode != 0 && ran.isEmpty && (o.stderr.splitOn (diag sym)).length > 1 do
        throw <| IO.userError s!"{name}: expected refusal `{diag sym}`{ran}: {describe o}"
    let runs (name text backend expected : String) : IO Unit := do
      let src ← source name text
      let bin := p s!"{name}.{backend}.bin"
      let o ← cli #["build-exe", src, s!"--backend={backend}", "-o", bin]
      unless o.exitCode == 0 do throw <| IO.userError s!"{name} {backend}: build failed: {describe o}"
      let r ← IO.Process.output { cmd := bin }
      unless r.exitCode == 0 && r.stdout == expected do
        throw <| IO.userError s!"{name} {backend}: expected {expected}: {describe r}"

    -- An export name that the linked toolchain library defines: a Lean function, then a C one, then
    -- one of a C library that `libleanshared` hides and the static link does not.
    if let some backend := toolchain? then
      refusedBuild "ImportedDecl" "l_List_range" (exportImported "l_List_range") backend
      refusedBuild "ImportedFold" "l_Nat_foldRev" (exportImported "l_Nat_foldRev") backend
      refusedBuild "ImportedRuntime" "lean_apply_1" (exportImported "lean_apply_1") backend
      refusedBuild "HiddenLibrary" "uv__accept" (exportImported "uv__accept") backend
      -- Other inputs of the static link: each of these names once gave a program that crashed.
      for sym in ["pthread_atfork", "logAPIs", "initialize_Lake", "ccadical_init", "mi_malloc",
          -- Shared libraries of the link: a definition in the program goes before theirs at run time.
          "pthread_create", "read", "exp"] do
        refusedBuild s!"Linked_{sym}" sym (exportImported sym) backend
      runs "NormalExport" (exportImported "my_export") backend "mine=[1003] range=[0, 1, 2]\n"
      -- Controls: an `@[extern]` only calls its symbol, so these agree with stock Lean.
      runs "ExternBody" externBody backend "h=500\n"
      runs "ExternRuntime" externRuntime backend "mine=6 gcd=6\n"
      return

    -- The export name of one declaration is the mangled name of another.
    refusedBuild "BodyTheft" "l_f" (fH "l_f")
    refusedBuild "Duplicate" "l_g" (fG "l_g")
    -- An exported declaration called through its mangled name, which stock Lean never defines.
    refusedBuild "ExternMangled" "l_g" (externOf "@[export zz_g] " "l_g")

    -- `lake-llvm` strips no stock body and keeps the stock answer.
    runs "BodyTheftStock" (fH "l_f") "lake-llvm" "f=500 h=12\n"
    -- Controls: no collision, a call through the export name, and through an unexported mangled name.
    runs "DistinctExports" (fH "zz_unrelated_h") "hybrid" "f=500 h=12\n"
    runs "OwnMangledName" (fG "l_f") "hybrid" "f=500 g=6\n"
    runs "ExternExported" (externOf "@[export zz_g] " "zz_g") "hybrid" "e=6 g=6\n"
    runs "ExternUnexported" (externOf "" "l_g") "hybrid" "e=6 g=6\n"
    -- Exported declarations that stay in the C code: callers use the export name or stay there too.
    runs "ExportCalled" exportCalled "hybrid" "20\n"
    runs "ExportClosure" exportClosure "hybrid" "[10]\n"
    runs "ExportPartial" exportPartial "hybrid" "15\n"
    runs "ExportOwnName" exportOwnName "hybrid" "20\n"
    for (name, text, native) in [("ExportOwnName", exportOwnName, true), ("ExportCalled", exportCalled, false)] do
      let o ← cli #["emit-llvm", ← source name text]
      unless o.exitCode == 0 && ((o.stdout.splitOn "@l_f(").length > 1) == native do
        throw <| IO.userError s!"{name}: expected native f = {native}: {describe o}"
    runs "ExportUnsafe" exportUnsafe "hybrid" "10\n"
    runs "ExportConstant" exportConstant "hybrid" "50\n"

    -- Names of the runtime shims are refused, however the runtime is linked; stock Lean may use them.
    refusedBuild "ShimBoth" "lean_native_rt_nat_mul" shimBoth
    refusedBuild "ShimExtern" "lean_native_rt_nat_mul" shimExtern
    refusedBuild "ShimExport" "lean_native_rt_nat_mul" shimExport
    runs "ShimBothStock" shimBoth "lake-llvm" "e=14\n"
    -- The same when both declarations are imported.
    let leanPath := s!"{dir}{System.SearchPath.separator}{(← IO.getEnv "LEAN_PATH").getD ""}"
    IO.FS.writeFile (p "ShimLib.lean") ((shimBoth.splitOn "@[noinline]").head!)
    let lib ← IO.Process.output
      { cmd := lean, args := #[s!"--root={dir}", "-o", p "ShimLib.olean", p "ShimLib.lean"] }
    unless lib.exitCode == 0 do throw <| IO.userError s!"lean -o failed: {describe lib}"
    let user ← source "ShimUser" ("import ShimLib\n@[noinline]" ++ (shimBoth.splitOn "@[noinline]").getLast!)
    refused "imported shim name" "lean_native_rt_nat_mul"
      #["build-exe", user, "--backend=hybrid", "-o", p "ShimUser.bin"] #[("LEAN_PATH", some leanPath)]

    -- An imported declaration whose signature native code does not support is refused by its name too.
    IO.FS.writeFile (p "ShimFloat.lean") "@[extern \"lean_native_rt_nat_mul\"] opaque e : Float → Float\n"
    let lib ← IO.Process.output
      { cmd := lean, args := #[s!"--root={dir}", "-o", p "ShimFloat.olean", p "ShimFloat.lean"] }
    unless lib.exitCode == 0 do throw <| IO.userError s!"lean -o failed: {describe lib}"
    let user ← source "FloatUser" "import ShimFloat\ndef main : IO Unit := IO.println s!\"e={e 2.0}\"\n"
    refused "imported shim name, Float" "lean_native_rt_nat_mul"
      #["build-exe", user, "--backend=hybrid", "-o", p "FloatUser.bin"] #[("LEAN_PATH", some leanPath)]

    -- The walk over the environment misses the call in an initializer. `stock.o` has it, and a prebuilt
    -- `lean_native_rt.o` would supply the shim. (The same check finds a call below the walk's depth bound;
    -- clang needs minutes for such a function, so there is no case for it.)
    let rtDir := dir / "rt"
    IO.FS.createDirAll rtDir
    let sysroot ← resolveLeanSysroot
    let clangBin ← resolveClangBin sysroot
    let clangInc := sysroot / "include" / "clang"
    let bundled : Array String :=
      if clangBin == (sysroot / "bin" / "clang").toString && (← clangInc.pathExists) then
        #["-isystem", clangInc.toString]
      else #[]
    let _ ← runCheckedCmd clangBin (#["-c", "-O2", "-DNDEBUG", "-I", (sysroot / "include").toString] ++ bundled ++
      #[(← resolveRuntimeCPath).toString, "-o", (rtDir / "lean_native_rt.o").toString])
    IO.FS.writeFile (p "ShimInit.lean")
      "@[export lean_native_rt_io_mono_ms_now] def start : IO Nat := pure 999\n"
    let lib ← IO.Process.output
      { cmd := lean, args := #[s!"--root={dir}", "-o", p "ShimInit.olean", p "ShimInit.lean"] }
    unless lib.exitCode == 0 do throw <| IO.userError s!"lean -o failed: {describe lib}"
    let user ← source "InitUser" ("import ShimInit\n" ++ initCall)
    let o ← cli #["build-exe", user, "--backend=hybrid", "--lto=off", "-o", p "InitUser.bin"]
      #[("LEAN_PATH", some leanPath), ("LEAN_NATIVE_RUNTIME_DIR", some rtDir.toString)]
    unless o.exitCode != 0 && (o.stderr.splitOn (diag "lean_native_rt_io_mono_ms_now")).length > 1 &&
        (o.stderr.splitOn "the program's C code names it").length > 1 && !(← (dir / "InitUser.bin").pathExists) do
      throw <| IO.userError s!"InitUser: expected refusal by the check of stock.o: {describe o}"
    -- Control: the same runtime object serves a program without such a name.
    let user ← source "ShimPlain" (fH "zz_unrelated_h")
    let o ← cli #["build-exe", user, "--backend=hybrid", "--lto=off", "-o", p "ShimPlain.bin"]
      #[("LEAN_NATIVE_RUNTIME_DIR", some rtDir.toString)]
    unless o.exitCode == 0 do throw <| IO.userError s!"prebuilt runtime object: {describe o}"
    let r ← IO.Process.output { cmd := p "ShimPlain.bin" }
    unless r.stdout == "f=500 h=12\n" do throw <| IO.userError s!"prebuilt runtime object: {describe r}"

    -- The other ingesting routes refuse as well, on source and on `--from-olean`.
    let src ← source "Routes" (fH "l_f")
    refused "emit-llvm" "l_f" #["emit-llvm", src, "-o", p "routes.ll"]
    refused "census" "l_f" #["census", src, "--module", "Main"]
    refused "ingest-check" "l_f" #["ingest-check", src]
    refused "backend-plan" "l_f" #["backend-plan", src, "--backend=hybrid"]
    let plan ← cli #["backend-plan", src, "--backend=lake-llvm"]
    unless plan.exitCode == 0 do throw <| IO.userError s!"backend-plan lake-llvm: {describe plan}"
    let compiled ← IO.Process.output
      { cmd := lean, args := #[s!"--root={dir}", "-o", p "Routes.olean", src] }
    unless compiled.exitCode == 0 do throw <| IO.userError s!"lean -o failed: {describe compiled}"
    refused "build-exe --from-olean" "l_f"
      #["build-exe", "--from-olean", "Routes", "--backend=hybrid", "-o", p "olean.bin"]
      #[("LEAN_PATH", some leanPath)]

    -- A user module under a toolchain root name, loaded from its `.olean`.
    let user := dir / "user"
    IO.FS.createDirAll (user / "Lake")
    let userPath := s!"{user}{System.SearchPath.separator}{(← IO.getEnv "LEAN_PATH").getD ""}"
    for (name, text) in [("Mine", exportImported "l_List_range"), ("Ext", externShimName)] do
      let file := (user / "Lake" / s!"{name}.lean").toString
      IO.FS.writeFile file text
      let o ← IO.Process.output { cmd := lean, args :=
        #[s!"--root={user}", "-o", (user / "Lake" / s!"{name}.olean").toString, file] }
      unless o.exitCode == 0 do throw <| IO.userError s!"lean -o Lake.{name} failed: {describe o}"
    for backend in ["hybrid", "lake-llvm"] do
      refused s!"--from-olean Lake.Mine {backend}" "l_List_range"
        #["build-exe", "--from-olean", "Lake.Mine", s!"--backend={backend}", "-o", p "mine.bin"]
        #[("LEAN_PATH", some userPath)]
      let bin := p s!"ext.{backend}.bin"
      let o ← cli #["build-exe", "--from-olean", "Lake.Ext", s!"--backend={backend}", "-o", bin]
        #[("LEAN_PATH", some userPath)]
      unless o.exitCode == 0 do throw <| IO.userError s!"Lake.Ext {backend}: {describe o}"
      let r ← IO.Process.output { cmd := bin }
      unless r.stdout == "h=501\n" do
        throw <| IO.userError s!"Lake.Ext {backend}: expected h=501: {describe r}"

    -- A genuine toolchain module keeps its own export names.
    let own ← cli #["ingest-check", "--from-olean", "Init.Meta.Defs"]
    unless own.exitCode == 0 do throw <| IO.userError s!"Init.Meta.Defs refused: {describe own}"

run_cmd check

end LeanNative.Tests.ExportSymbolCollision
