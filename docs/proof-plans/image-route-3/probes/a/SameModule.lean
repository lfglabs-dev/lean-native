import LeanNative
import LeanNative.Transform.Replace.ArrayWrapper
import Image.Object
import Image.Check

/-!
# Probe (a): the wrapper in the module of the program

`lean --run SameModule.lean PROGRAM.lean FUNCTION WORK FORM`. Nothing here is part of the product.

The program is read as `build-exe` reads it. Two builds are made from the same module:

* `ordinary`: what `build-exe --lto=off` compiles without a route;
* `same`: the declaration of `f` has the name `f__ordinary`, and `arrayWrapper` has the name `f`, in the same module. No line of C is
  changed by this file. With FORM = `own` the wrapper is in a module and an object of its own instead.

The code behind the wrapper is a stand-in of two ARM64 instructions that always declines (`mov x0, #0; ret`), and the word for
the CPU is always 1. So every call takes the declining arm. It is no kernel and computes nothing.
-/

open LeanNative LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Driver LeanNative.Driver.BuildExe LeanNative.Replace

def declines : ByteArray := ⟨#[0x00, 0x00, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6]⟩
def answersOne : ByteArray := ⟨#[0x20, 0x00, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6]⟩

/-- The text of one function in LLVM text, from `define` to the closing brace. -/
def functionText (text f : String) : List String :=
  let rec go : List String → Bool → List String → List String
    | [], _, acc => acc.reverse
    | l :: ls, true, acc => if l == "}" then (l :: acc).reverse else go ls true (l :: acc)
    | l :: ls, false, acc =>
      if l.startsWith "define " && (l.splitOn s!"@{f}(").length > 1 then go ls true [l] else go ls false acc
  go (text.splitOn "\n") false []

def rename (old new : String) (ls : List String) : List String := ls.map fun l => new.intercalate (l.splitOn old)

def orFail {α} (what : String) : Option α → IO α
  | some a => pure a
  | none => throw (.userError what)

unsafe def main (args : List String) : IO Unit := do
  let [src, fn, work, variant] := args | throw (.userError "PROGRAM FUNCTION WORK same|own|same-inline|own-inline")
  -- `-inline`: clang may copy any function into any caller, to see what the forms do then
  let inlines := variant.endsWith "-inline"
  let form := (variant.splitOn "-").headD ""
  let f := LCNFIngest.mangleDeclName "" fn.toName
  let arch := TargetArch.hostDefault
  let seen ← IO.mkRef (none : Option (Module × List (String × String) × String))
  discard <| classifyAndEmitSource src .hybrid arch (strict := true) (inspect := fun m fb c => seen.set (some (m, fb, c)))
  let (raw, fallbacks, stockC) ← orFail "nothing ingested" (← seen.get)
  if let some (_, why) := fallbacks.find? (·.1 == f) then
    IO.println s!"{fn}: compiled by stock ({why}): this form does not apply"
    return
  let [d] := raw.decls.filter (·.name == f) | throw (.userError "not one declaration")
  let w : ArrayWrapper := {
    name := f, entry := "probe_entry", cpuWord := "probe_word"
    ordinary := f ++ "__ordinary", owned := d.params.any (!·.borrow) }
  -- a name that occurs anywhere is refused
  for n in [w.entry, w.cpuWord, w.ordinary] do
    if (stockC.splitOn n).length > 1 || ((reprStr raw).splitOn n).length > 1 then throw (.userError s!"the program has the name {n}")
  -- the ordinary build
  let (ordinary, _) ← classifyFromIngested src raw fallbacks .hybrid arch "off"
  let some ordText := LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr? ordinary arch | throw (.userError "ordinary: no text")
  -- the other build: the mark keeps the optimizer from copying `f` into its callers; it goes away with the change
  let mark (b : Bool) (m : Module) : Module :=
    { m with decls := m.decls.map fun e => if e.name == f then { e with «recursive» := b || d.recursive } else e }
  let change (m : Module) : Module :=
    let m := mark false m
    { m with
      decls := (m.decls.map fun e => if e.name == f then { e with name := w.ordinary } else e) ++ if form == "same" then [arrayWrapper w] else []
      externSigs := m.externSigs.filter (·.1 != f) ++ (w.sigs.filter (·.1 != w.ordinary)) ++
        if form == "same" then [] else [(f, [.obj], .obj)] }
  -- as `build-exe` for a program that imports only `Init` and `Std`
  let (closed, receipt) ← (fun (c, r) => (c, { r with staticRuntime := true })) <$> classifyFromIngested src (mark true raw) fallbacks .hybrid arch "off" (unmark := change)
  unless (closed.decls.filter (·.name == w.ordinary)).length == 1 do throw (.userError "the ordinary code is not native after the change")
  let some text := LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr? closed arch | throw (.userError "no text")
  -- the answer to the question of the brief
  let before := functionText ordText f
  let after := functionText text w.ordinary
  IO.println s!"{fn}: text of the ordinary function {before.length} lines; of the declining arm {after.length} lines; equal but for the name: {decide (before = rename w.ordinary f after) && !before.isEmpty}"
  let others := ordinary.decls.filter fun e => e.name != f
  let same := others.filter fun e => functionText ordText e.name == functionText text e.name
  IO.println s!"other functions of the module: {others.length}, with the same text: {same.length}; changed: {(others.filter fun e => !same.any (·.name == e.name)).map (·.name)}"
  IO.FS.createDirAll work
  IO.FS.writeFile ((work : System.FilePath) / s!"ordinary.ll") ordText
  IO.FS.writeFile ((work : System.FilePath) / s!"{form}.ll") text
  -- compile, with the function that the product uses; the link inside it must fail, because the two symbols are nowhere yet
  IO.FS.createDirAll work
  let keepDir := (work : System.FilePath) / variant
  if ← keepDir.pathExists then IO.FS.removeDirAll keepDir
  let tmp := (← IO.getEnv "LEAN_NATIVE_KEEP_WORK_DIR").getD ""
  unless tmp == keepDir.toString do throw (.userError s!"set LEAN_NATIVE_KEEP_WORK_DIR={keepDir}")
  -- with `own` the C body of `f` must go too; the product removes the bodies of the declarations of the module only
  let stock := if form == "same" then stockC else stripOverriddenCDefs stockC [f]
  let inner ← (buildExecutableFromClassified closed receipt stock (keepDir.toString ++ ".exe") arch "-O3" "off" (some text)).toBaseIO
  match inner with
  | .ok _ => throw (.userError "the link without the code must fail")
  | .error e => unless ((toString e).splitOn "undefined symbol: probe_entry").length > 1 || ((toString e).splitOn s!"undefined symbol: {f}").length > 1 do throw e
  let sysroot ← resolveLeanSysroot
  let clang ← resolveClangBin sysroot
  let compile (ll o : String) : IO Unit := do
    let c := #["-DNDEBUG", "-I", (sysroot / "include").toString, "-isystem", (sysroot / "include" / "clang").toString]
    let more := if inlines then #["-mllvm", "-inline-threshold=100000"] else #[]
    discard <| compileGenerated clang "-O3" (← resolveRuntimeCPath) #[] c more keepDir ll o
  if inlines then
    IO.FS.writeFile (keepDir / "again.ll") text
    compile (keepDir / "again.ll").toString (keepDir / "lnir.o").toString
  let image := (keepDir / "image.o").toString
  IO.FS.writeBinFile image (Image.object .aarch64 [{ name := w.entry, bytes := declines }, { name := w.cpuWord, bytes := answersOne }])
  let mut all := #[(keepDir / "driver_main.o").toString, (keepDir / "lnir.o").toString, (keepDir / "stock.o").toString]
  if form != "same" then
    let wm : Module := { moduleName := "wrappers", decls := [arrayWrapper w], externSigs := w.sigs }
    let some wt := LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr? wm arch | throw (.userError "wrapper: no text")
    IO.FS.writeFile (keepDir / "callers.ll") wt
    compile (keepDir / "callers.ll").toString (keepDir / "callers.o").toString
    all := all.push (keepDir / "callers.o").toString
  let objects ← all.filterM fun (o : String) => System.FilePath.pathExists o
  let exe := keepDir.toString ++ ".exe"
  linkWithLeanRuntime sysroot clang arch receipt.staticRuntime (#["-O3", "-Wl,-z,separate-loadable-segments"] ++ objects.push image ++ #["-o", exe])
  -- the checker on the linked file
  let file ← IO.FS.readBinFile exe
  let callers ← objects.toList.mapM fun (o : String) => IO.FS.readBinFile o
  for (name, code) in [(w.entry, declines), (w.cpuWord, answersOne)] do
    match Image.check file name.toUTF8 code [f.toUTF8] callers with
    | .ok r => IO.println s!"Image.check {name}: accepted, address {r.addr}, calls in {r.calls.map fun c => String.fromUTF8! c.caller}"
    | .error e => IO.println s!"Image.check {name}: refused: {e}"
