/-
Copyright (c) 2027 LFG Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanNative.Driver.Par

/-!
# `build-exe --runtime-bitcode`: Lean's allocator and object runtime as bitcode

Two members of the toolchain's `libleanrt.a`, `mimalloc.cpp.o` and `object.cpp.o`, are machine code, so the linker's optimizer
cannot inline their short paths. With the option they are compiled from preprocessed texts of the same sources as fat LTO objects and
linked in front of the library, which then does not give its two members. Everything else of the link stays.

Nothing is taken on a name: the library, the texts and the objects have the digests of `pins`, or the program is linked as without
the option. So another compiler version, which writes other bytes, is never used. The link is traced: it has both objects and neither
member, or it is done again as without the option. `docs/proof-plans/runtime-bitcode/DESIGN.md` has the reasons and what is trusted.
-/

namespace LeanNative.Driver.RuntimeBitcode
open LeanNative.IR LeanNative.Driver.BuildExe

abbrev flagName := "--runtime-bitcode"

/-- A text, the member of `libleanrt.a` with the same source, and the digests of the text and of the object made from it. -/
structure Text where
  name : String
  textSha : String
  objectSha : String

def Text.member (t : Text) : String := t.name ++ ".cpp.o"

/-- The texts for one build of Lean on one target. `archiveSha` is the digest of its `libleanrt.a`. -/
structure Pin where
  githash : String
  triple : String
  archiveSha : String
  texts : List Text

/-- Printed by `scripts/runtime_bitcode.py`. -/
def pins : List Pin := [{
  githash := "6be762c4573d467cf3159beda61a8e74cc269a36"
  triple := "aarch64-unknown-linux-gnu"
  archiveSha := "7dbff59680190e989c341a02cc0132307f3b974c9d306ee76f55928dfa63fe96"
  texts := [
    { name := "mimalloc"
      textSha := "c91479f8d389e1f085b913717fc8f3abf3419d26b50c03e43fe7741ae5d4d840"
      objectSha := "5efc78034de21b510c050edbe174a6cfe9c4d683466a1b735e53ec19837dff40" },
    { name := "object"
      textSha := "4158ec9f5cbe43dde7349e9e76fdeda0bba4425a31e3162f612e5c4a2679842c"
      objectSha := "3cb074ed08185577ca51b27b44de5a27777d24ad31aa36caa254dea5875cfc94" }] }]

/-- Lean's own flags for these files that are not yet fixed in the preprocessed text, and two of our own. The objects are fat LTO
objects, like `stock.o`. `-fno-strict-aliasing`: in Lean's library the allocator and the code that fills an object are in different
objects; optimized together, type rules would let LLVM move a store into the object over the allocator's store into the same bytes. -/
def compileFlags (triple : String) : Array String :=
  #["--driver-mode=g++", s!"--target={triple}", "-O3", "-std=c++20", "-fPIE", "-ftls-model=local-exec", "-ffp-contract=off",
    "-fno-strict-aliasing", "-w"] ++ fatLtoFlags

/-- Flags of the link that has the objects. LLVM inlines a function only where the caller has all its target features. On ARM64 clang
gives these two to all C and C++ code, but the functions of `lnir.o`, which come from LLVM text, name none: with what the linker assumes
of them the allocator would be inlined into no function of native code. Every ARM64 processor has the first; the second calls a
function that asks the processor, as all C code of the program does. -/
def linkFlags (triple : String) : Array String :=
  if triple.startsWith "aarch64-" then #["-Xlinker", "-mllvm", "-Xlinker", "-mattr=+v8a,+outline-atomics"] else #[]

/-- Where a build looks. -/
structure Place where
  sysroot : System.FilePath
  clang : String
  /-- Folders that can hold `bitcode/<target>/<name>.ii`. -/
  dirs : List System.FilePath
  /-- The folder of finished objects; none when caches are off. -/
  cache? : Option System.FilePath
  githash : String := Lean.githash
  triple : String := TargetArch.hostDefault.triple
  pins : List Pin := pins

/-- The place of this process. The source file can change the current folder while this runs, so each path starts at `startDir`. -/
def here : IO Place := do
  let sysroot := startDir / (← resolveLeanSysroot startDir)
  let cache? ← if ← ArtifactCache.cacheDisabled then pure none else some <$> ArtifactCache.resolveCacheDir
  let cache? := cache?.map (startDir / · / "runtime-bitcode")
  return {
    sysroot, clang := (sysroot / "bin" / "clang").toString
    dirs := (← activeRuntimeSearchDirs).map (startDir / ·)
    cache? }

/-- The symbols that `ours` and `member`, two lists of `nm`, do not have in common: those that either defines for other objects, with
their kind, and those that only `ours` needs. None means that the linker finds in `ours` all that it could take from `member`. -/
def symbolDifference (ours member : List (String × String)) : List String :=
  let needed (s : String × String) : Bool := ["U", "w", "v"].contains s.1
  let defined (l : List (String × String)) := l.filter fun s => !needed s && (s.1.any Char.isUpper || s.1 == "u")
  let without (a b : List (String × String)) :=
    let b := Std.HashSet.ofList b
    a.filter (!b.contains ·)
  (without (defined ours) (defined member)).map (fun s => s!"only ours defines {s.2} ({s.1})") ++
  (without (defined member) (defined ours)).map (fun s => s!"only the member defines {s.2} ({s.1})") ++
  (without (ours.filter needed) member).map (fun s => s!"only ours needs {s.2} ({s.1})")

/-- Runs `act` in a new folder that only this user can open. -/
def withPrivateDir {α : Type} (act : System.FilePath → IO α) : IO α := do
  let tmp := ((← IO.getEnv "TMPDIR").filter (!·.isEmpty)).getD "/tmp"
  let dir := startDir / tmp / s!"lean-native-runtime-{← IO.Process.getPID}-{← IO.monoNanosNow}"
  IO.FS.createDir dir
  try
    IO.setAccessRights dir { user := { read := true, write := true, execution := true } }
    act dir
  finally IO.FS.removeDirAll dir

/-- The bytes of `file` and their digest. They are read once: the digest is that of a copy in `dir`. -/
private def readWithSha (dir file : System.FilePath) : IO (ByteArray × String) := do
  let bytes ← IO.FS.readBinFile file
  let copy := dir / "digest"
  IO.FS.writeBinFile copy bytes
  return (bytes, ← Par.sha256Of copy.toString)

/-- The object of `t`, made in the private folder `dir`. An error is the reason not to use it. -/
private def compile (p : Place) (archive dir : System.FilePath) (t : Text) : ExceptT String IO ByteArray := do
  let file := System.FilePath.mk "bitcode" / p.triple / s!"{t.name}.ii"
  let some found ← p.dirs.findM? fun d => (present (d / file) : IO Bool)
    | throw s!"{file} is in no runtime folder"
  let (text, sha) ← readWithSha dir (found / file)
  unless sha == t.textSha do throw s!"{found / file} is not the text that this version knows (sha256 {sha})"
  IO.FS.writeBinFile (dir / s!"{t.name}.ii") text
  let run (cmd : System.FilePath) (args : Array String) : ExceptT String IO Unit := do
    let out ← IO.Process.output { ← cleanLinkArgs cmd.toString args with cwd := dir }
    unless out.exitCode == 0 do throw s!"{cmd} failed for {t.name}: {out.stderr.take 300}"
  -- the object records the name of its source: a relative one is the same in every build
  run p.clang (compileFlags p.triple ++ #["-x", "c++-cpp-output", "-c", s!"{t.name}.ii", "-o", s!"{t.name}.o"])
  let (object, sha) ← readWithSha dir (dir / s!"{t.name}.o")
  unless sha == t.objectSha do
    throw s!"{p.clang} makes another object of {t.name} than the clang of this version of Lean (sha256 {sha})"
  let out ← IO.Process.output { cmd := (p.sysroot / "bin" / "llvm-ar").toString, args := #["x", archive.toString, t.member], cwd := dir }
  unless out.exitCode == 0 do throw s!"llvm-ar failed for {t.member}: {out.stderr.take 300}"
  let ours ← machineSymbols p.clang (dir / s!"{t.name}.o").toString true false
  let differences := symbolDifference ours (← machineSymbols p.clang (dir / t.member).toString false false)
  unless differences.isEmpty do throw s!"the symbols of {t.name} and {t.member} differ: {", ".intercalate (differences.take 5)}"
  return object

/-- The object of `t`: from the cache, where its digest is checked again, or compiled. -/
private def object (p : Place) (archive dir : System.FilePath) (t : Text) : ExceptT String IO ByteArray := do
  let cached? := p.cache?.map (· / s!"{t.objectSha}.o")
  if let some cached := cached? then
    if let .ok (bytes, sha) ← (readWithSha dir cached).toBaseIO then
      if sha == t.objectSha then return bytes
  let bytes ← compile p archive dir t
  if let (some folder, some cached) := (p.cache?, cached?) then
    let store : IO Unit := do
      IO.FS.createDirAll folder
      let tmp := folder / s!"{t.objectSha}.tmp.{← IO.Process.getPID}.{← IO.monoNanosNow}"
      IO.FS.writeBinFile tmp bytes
      IO.FS.rename tmp cached
    -- where nothing can be stored the next build compiles again
    let _ ← store.toBaseIO
  return bytes

/-- The objects with their names, or the reason not to use them. Needs nothing of the program. -/
def prepare (p : Place) : IO (Except String (List (String × ByteArray))) := do
  let make : ExceptT String IO (List (String × ByteArray)) := do
    let some pin := p.pins.find? fun q => q.githash == p.githash && q.triple == p.triple
      | throw s!"no bitcode is known for Lean {p.githash} on {p.triple}"
    let archive := p.sysroot / "lib" / "lean" / "libleanrt.a"
    let found ← Par.sha256Of archive.toString
    unless found == pin.archiveSha do throw s!"{archive} is not the one of this version of Lean (sha256 {found})"
    let tasks ← pin.texts.mapM fun t => IO.asTask (prio := .dedicated) <| withPrivateDir fun dir => (object p archive dir t).run
    -- waits for all before it reports an error of one
    let made ← tasks.mapM fun t => IO.wait t
    (pin.texts.zip made).mapM fun (t, r) => do
      let object : Except String ByteArray ← (ofExcept r : IO _)
      return (t.name, ← object)
  try make.run catch e => return .error s!"{e}"

initialize started : IO.Ref (Option (Task (Except IO.Error (Except String (List (String × ByteArray)))))) ← IO.mkRef none

/-- Starts `prepare` in its own thread. `build-exe` does that beside the elaboration of the source file. -/
def start : IO Unit := do
  started.set (some (← IO.asTask (prio := .dedicated) (do prepare (← here))))

/-- Waits for what `start` began: a process that exits before would leave a folder behind. -/
def wait : IO Unit := do
  if let some task ← started.get then let _ ← IO.wait task

/-- What became of the option. -/
inductive Outcome where
  /-- Linked with these objects: name and SHA-256. -/
  | used (objects : List (String × String))
  | notUsed (why : String)

/-- The field `runtime_bitcode` of a receipt. -/
def Outcome.json : Outcome → Lean.Json
  | .used objects => .mkObj [("used", .bool true), ("objects", .mkObj (objects.map fun (n, sha) => (n, .str sha)))]
  | .notUsed why => .mkObj [("used", .bool false), ("why", .str why)]

/-- The policy digest of a build. One that was linked as without the option keeps the digest of such a build. -/
def Outcome.policy (policy : String) : Outcome → String
  | .used objects => ArtifactCache.blake3Str s!"{policy}|runtime-bitcode{linkFlags TargetArch.hostDefault.triple}{String.join (objects.map fun (n, sha) => s!"|{n}:{sha}")}"
  | .notUsed _ => policy

/-- What is wrong with a link, by LLD's `--trace`, which names each file it links: every object must be there, and no member of
`libleanrt.a` that one of them replaces. -/
def wrongLink? (trace : String) (objects members : List String) : Option String :=
  let lines := trace.splitOn "\n"
  if let some o := objects.find? (!lines.contains ·) then some s!"the linker did not take {o}"
  else (members.find? fun m => lines.any (·.endsWith s!"libleanrt.a({m})")).map fun m => s!"the linker also took {m} of libleanrt.a"

/-- Links `args` with the objects of `prepared`, which are written to `dir`, or as without the option when they or this link are not
right. The result are the arguments of the link that made the program, and `outcome` tells which it was. -/
def linkWith (prepared : IO (Except String (List (String × ByteArray)))) (outcome : IO.Ref (Option Outcome))
    (dir : System.FilePath) (link : Array String → IO String) (args : Array String) : IO (Array String) := do
  let withObjects : IO (Except String (Array String × Outcome)) := do
    let objects ← match ← prepared with | .ok os => pure os | .error why => return .error why
    let files ← objects.mapM fun (name, bytes) => do
      let file := (dir / s!"runtime-{name}.o").toString
      IO.FS.writeBinFile file bytes
      return (name, file)
    let all := args ++ (files.map (·.2)).toArray ++ linkFlags TargetArch.hostDefault.triple
    if let some why := wrongLink? (← link (all.push "-Wl,--trace")) (files.map (·.2)) (files.map (·.1 ++ ".cpp.o")) then
      return .error why
    return .ok (all, .used (← files.mapM fun (name, file) => return (name, ← Par.sha256Of file)))
  match ← try withObjects catch e => pure (.error (((toString e).splitOn "]): ").getLast?.getD "")) with
  | .ok (all, used) =>
    outcome.set (some used)
    return all
  | .error why =>
    let why := (why.replace "\n" " ").take 600 |>.toString
    IO.eprintln s!"[lean-native] {flagName}: linked without it: {why}"
    outcome.set (some (.notUsed why))
    let _ ← link args
    return args

/-- Why a build cannot use the option at all, whatever the objects are. `libleanshared.so` has an allocator of its own, and a program
must not have two. Without ThinLTO of the whole program nothing would be inlined. -/
def unfit? (static fatLto : Bool) : Option String :=
  if !static then some "this program is not linked from the toolchain's static libraries"
  else if !fatLto then some "this build does not use --lto=thin with the toolchain's clang"
  else none

/-- The link of a `build-exe --runtime-bitcode`. -/
def forBuild (outcome : IO.Ref (Option Outcome)) (static : Bool) (arch : TargetArch) (ltoMode : String) :
    IO (System.FilePath → (Array String → IO String) → Array String → IO (Array String)) := do
  let sysroot ← resolveLeanSysroot
  let leanc? ← staticLink? sysroot (← resolveClangBin sysroot) arch static
  let fatLto ← if ltoMode == "thin" then canFatLto arch else pure false
  let prepared : IO (Except String (List (String × ByteArray))) := do
    if let some why := unfit? leanc?.isSome fatLto then return .error why
    match ← started.get with | some task => ofExcept (← IO.wait task) | none => prepare (← here)
  return linkWith prepared outcome

end LeanNative.Driver.RuntimeBitcode
