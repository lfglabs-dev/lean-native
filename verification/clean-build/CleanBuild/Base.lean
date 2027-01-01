import CleanBuild.Hidden
import LeanNative.Driver.ReplaceGate

/-! The modules of the toolchain that a program may import: which they are and what is in their files, as it was when this program
was built. The import runs the initializers of what it loads, so everything is compared before it. Names are compared as names: one
with `..` or `/` in a component is no module of the list, wherever it would lead as a path. -/

namespace CleanBuild.Base
open Lean Elab Term LeanNative.Driver LeanNative.Replace.Gate

/-- All that `importModules` reads of a module: its data, and the code that the compiler made for it. -/
def parts : List String := [".olean", ".olean.server", ".olean.private", ".ir.sig", ".ir"]

partial def modules (root : System.FilePath) (n : Name) (rel : String) : StateT (Array (Name × String)) IO Unit := do
  if ← (root / (rel ++ ".olean")).pathExists then modify (·.push (n, rel))
  if ← (root / rel).isDir then
    let mut subs : Std.TreeSet String := {}
    for e in ← (root / rel).readDir do
      if ← e.path.isDir then subs := subs.insert e.fileName
      else if e.fileName.endsWith ".olean" then subs := subs.insert (e.fileName.dropEnd 6).copy
    for s in subs do modules root (.str n s) (rel ++ "/" ++ s)

/-- One line for each file. A build that cannot read them gets no list, and then every import is refused. -/
def record : IO (List String) := do
  let lib := (sysroot% : System.FilePath) / "lib" / "lean"
  let ((), ms) ← (do modules lib `Init "Init"; modules lib `Std "Std").run #[]
  let files := ms.flatMap fun (_, rel) => (parts.map (rel ++ ·)).toArray
  return (files.zip (← digests (files.map fun (rel : String) => lib / rel))).toList.map fun (rel, d) => s!"{d} {rel}"

elab "record_toolchain%" : term => do return toExpr ("\n".intercalate (← try record catch _ => pure []))

def recorded : String := record_toolchain%

/-- The environment of these imports. -/
unsafe def load (imports : Array Import) : G Environment := do
  let lib ← guardIO "BASE" (IO.FS.realPath ((sysroot% : System.FilePath) / "lib" / "lean"))
  let mut files : Array (String × String) := #[]
  let mut arts : NameMap ImportArtifacts := {}
  for line in recorded.splitOn "\n" do
    let [digest, rel] := line.splitOn " " | refuse "BASE" "no list of the toolchain"
    files := files.push (digest, rel)
    if rel.endsWith ".olean" then
      let stem := (rel.dropEnd 6).copy
      let file (s : String) : System.FilePath := lib / (stem ++ s)
      arts := arts.insert ((stem.splitOn "/").foldl .str .anonymous)
        (.ofArrays #[#[file ".olean", file ".olean.server", file ".olean.private"], #[file ".ir.sig", file ".ir"]])
  for i in imports do
    unless arts.contains i.module do refuse "TABLE" s!"imports {i.module}, which is no module of `Init` or `Std`"
  -- without `Init` the file could bring its own `Nat`, with which the kernel computes as if it were the one it knows
  unless imports.any (·.module == `Init) do refuse "TABLE" "does not import `Init`"
  for (_, rel) in files do
    unless (← guardIO "BASE" (IO.FS.realPath (lib / rel))) == lib / rel do refuse "BASE" s!"{rel} is a symbolic link"
  for (want, rel) in files, got in ← guardIO "BASE" (digests (files.map fun f => lib / f.2)) do
    unless got == want do refuse "BASE" s!"{rel} has changed since this compiler was built"
  enableInitializersExecution
  let env ← guardIO "BASE" (importModules imports {} (loadExts := true) (level := .private) (arts := arts))
  for m in env.header.moduleNames do
    unless arts.contains m do refuse "BASE" s!"{m} was loaded and is no module of `Init` or `Std`"
  return env

end CleanBuild.Base
