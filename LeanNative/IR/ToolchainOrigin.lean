/-
Copyright (c) 2026 LFG Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Util.Path

/-!
# Which modules belong to the toolchain

Decided by where the `.olean` lies, never by the module's name: a user may call a module `Std.Mine`.
-/

namespace LeanNative.IR

initialize toolchainLibCache : IO.Ref (Option System.FilePath) ← IO.mkRef none

/-- Locate the active Lean toolchain sysroot reliably across hosted and managed-VM environments. -/
def resolveLeanSysroot (cwd : Option System.FilePath := none) : IO System.FilePath := do
  if let some envRoot ← IO.getEnv "LEAN_SYSROOT" then
    if !envRoot.isEmpty then
      return System.FilePath.mk envRoot
  try
    let out ← IO.Process.output { cmd := "lean", args := #["--print-prefix"], cwd }
    if out.exitCode == 0 && !out.stdout.trimAscii.isEmpty then
      return System.FilePath.mk out.stdout.trimAscii.toString
  catch _ => pure ()
  -- Not `Lean.findSysroot`: it answers "" for an empty `LEAN_SYSROOT`.
  let home := (← IO.getEnv "HOME").getD ""
  let elan := (← IO.getEnv "ELAN_HOME").getD s!"{home}/.elan"
  let tc := (Lean.toolchain.replace "/" "--").replace ":" "---"
  for base in [elan, "/var/lib/sandboxed-node/.elan", "/var/lib/orb-node/work/caches/elan"] do
    let p := System.FilePath.mk base / "toolchains" / tc
    if !tc.isEmpty && (← (p / "bin" / "lean").pathExists) then return p
  throw <| IO.userError s!"could not locate the Lean sysroot for {Lean.toolchain}"

/-- Whether the `.olean` that `modName` resolves to lies in the toolchain's library directory, both
    paths resolved. `none` when that cannot be determined. -/
def toolchainModule? (modName : Lean.Name) : IO (Option Bool) := do
  try
    let lib ← match ← toolchainLibCache.get with
      | some lib => pure lib
      | none => IO.FS.realPath ((← resolveLeanSysroot) / "lib" / "lean")
    toolchainLibCache.set (some lib)
    let olean ← IO.FS.realPath (← Lean.findOLean modName)
    return some (olean.toString.startsWith (lib.toString.push System.FilePath.pathSeparator))
  catch _ => return none

/-- `toolchainModule?`, where an unknown origin counts as the user's. -/
def isToolchainModule (modName : Lean.Name) : IO Bool :=
  return (← toolchainModule? modName) == some true

/-- Whether every module among `modules`, an import closure, is in `Init` or `Std` or is known to be
    outside the toolchain. -/
def onlyInitAndStd (modules : Array Lean.Name) : IO Bool :=
  modules.allM fun m => do
    if m.getRoot == `Init || m.getRoot == `Std then return true
    return (← toolchainModule? m) == some false

/-- Whether there is a file. `System.FilePath.pathExists` answers `false` for every error; here an error that leaves the
    question open stays an error. -/
def present (p : System.FilePath) : IO Bool := do
  match ← p.metadata.toBaseIO with
  | .ok _ => return true
  | .error (.noFileOrDirectory ..) => return false
  | .error e => throw e

/-- The toolchain's `leanc` when `build-exe` can link with it: not on macOS (not tested), and only with
    the bundled `clang`, which writes the objects, and the static libraries. -/
def staticLeanc? (sysroot : System.FilePath) : IO (Option System.FilePath) := do
  let leanc := sysroot / "bin" / "leanc"
  let found := !System.Platform.isOSX && (← present leanc) &&
    (← present (sysroot / "bin" / "clang")) && (← present (sysroot / "lib" / "lean" / "libleanrt.a"))
  return if found then some leanc else none

/-- The process that links runs `clang` without the caller's environment: `LIBRARY_PATH`,
    `COMPILER_PATH`, `CCC_OVERRIDE_OPTIONS` and the like would change what is linked. -/
def cleanLinkArgs (cmd : String) (args : Array String) : IO IO.Process.SpawnArgs := do
  let kept ← ["TMPDIR", "LEAN_STACK_SIZE_KB", "MIMALLOC_ARENA_RESERVE"].mapM fun v =>
    return (v, ← IO.getEnv v)
  return { cmd, args := #["--no-default-config"] ++ args, env := kept.toArray, inheritEnv := false }

/-- The quoted words of one command line of `clang -###`. -/
private def quotedWords (line : String) : Array String := Id.run do
  let mut words := #[]
  let mut word := ""
  let mut inside := false
  let mut escaped := false
  for c in line.toList do
    if escaped then
      word := word.push c
      escaped := false
    else if inside && c == '\\' then escaped := true
    else if c == '"' then
      if inside then words := words.push word
      word := ""
      inside := !inside
    else if inside then word := word.push c
  return words

/-- The files that the `ld.lld` command `words` links, in order. Throws on an option it does not know,
    which could name another input, and on a library it cannot find. -/
private def linkerFiles (words : List String) : IO (Array System.FilePath) := do
  let rec dirsOf : List String → List System.FilePath
    | [] => []
    | "-L" :: d :: rest => ⟨d⟩ :: dirsOf rest
    | w :: rest => if w.startsWith "-L" then ⟨(w.drop 2).toString⟩ :: dirsOf rest else dirsOf rest
  let dirs := dirsOf words
  let find (names : List String) : IO System.FilePath := do
    for d in dirs do
      for n in names do
        if ← present (d / n) then return d / n
    throw <| IO.userError s!"[lean-native] fail-closed: no file {names} for the linker in {dirs}"
  let rec go (static : Bool) (files : Array System.FilePath) : List String → IO (Array System.FilePath)
    | [] => return files
    | "-o" :: _ :: rest | "-z" :: _ :: rest | "-m" :: _ :: rest | "-L" :: _ :: rest
    | "-dynamic-linker" :: _ :: rest => go static files rest
    | "-Bstatic" :: rest => go true files rest
    | "-Bdynamic" :: rest => go false files rest
    | w :: rest => do
      if w.startsWith "-l" then
        let n := (w.drop 2).toString
        let names := if n.startsWith ":" then [(n.drop 1).toString]
          else if static then [s!"lib{n}.a"] else [s!"lib{n}.so", s!"lib{n}.a"]
        go static (files.push (← find names)) rest
      else if !w.startsWith "-" then go static (files.push ⟨w⟩) rest
      else if w.startsWith "-L" || w.startsWith "--sysroot=" || w.startsWith "--hash-style=" ||
          w.startsWith "--build-id" || ["--eh-frame-hdr", "-pie", "--start-group", "--end-group",
            "--as-needed", "--no-as-needed", "--gc-sections", "-EL", "-X",
            "--fix-cortex-a53-843419"].contains w then
        go static files rest
      else throw <| IO.userError s!"[lean-native] fail-closed: unknown linker option '{w}'"
  go false #[] words

/-- The files that `leanc` really links into an executable, read from `leanc -###`, each with whether it
    is a shared library. Throws when a file cannot be read or is of another kind. -/
def staticLinkInputs (leanc : System.FilePath) : IO (Array (System.FilePath × Bool)) := do
  -- `/dev/null` stands for the program's objects.
  let out ← IO.Process.output (← cleanLinkArgs leanc.toString #["-###", "/dev/null", "-o", "a.out"])
  unless out.exitCode == 0 do
    throw <| IO.userError s!"[lean-native] fail-closed: {leanc} -### failed: {out.stderr}"
  let commands := (out.stderr.splitOn "\n").map quotedWords |>.filter fun ws =>
    (ws[0]?.bind (System.FilePath.fileName ⟨·⟩)) == some "ld.lld"
  let [command] := commands
    | throw <| IO.userError s!"[lean-native] fail-closed: no single link command from {leanc}: {out.stderr}"
  let mut inputs : Array (System.FilePath × Bool) := #[]
  for f in ← linkerFiles (command.toList.drop 1) do
    if f.toString == "/dev/null" || inputs.any (·.1 == f) then continue
    let head ← IO.FS.withFile f .read fun h => h.read 18
    let isArchive := head.extract 0 8 == "!<arch>\n".toUTF8 || head.extract 0 8 == "!<thin>\n".toUTF8
    -- ELF `e_type`, little-endian: 1 is an object, 3 a shared library.
    let elfType := if head.extract 0 4 == ⟨#[0x7f, 0x45, 0x4c, 0x46]⟩ && head.size == 18 then
      head[16]!.toNat + 256 * head[17]!.toNat else 0
    unless isArchive || elfType == 1 || elfType == 3 do
      throw <| IO.userError s!"[lean-native] fail-closed: cannot read the link input {f}"
    inputs := inputs.push (f, elfType == 3)
  return inputs

end LeanNative.IR
