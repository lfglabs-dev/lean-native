/-
Copyright (c) 2027 LFG Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanNative.Tests.StockCodegenPrograms

/-!
# `build-exe --runtime-bitcode`

What is refused, and that a refusal gives the program of a build without the option, byte for byte. These tests need no text of
Lean's runtime: they bring small texts of their own, or none. The last ones build programs with the real texts. Those are not in the
repository (`scripts/runtime_bitcode.py` makes them); without them in a runtime folder these tests say so and check nothing.
-/
namespace LeanNative.Tests.RuntimeBitcode
open Lean LeanNative.IR LeanNative.Driver LeanNative.Driver.BuildExe LeanNative.Driver.RuntimeBitcode LeanNative.Tests.StockCodegen

private def has (s part : String) : Bool := (s.splitOn part).length > 1
private def host := TargetArch.hostDefault
/-- Where the option can be used at all: fat LTO objects and the static link. -/
private def able : IO Bool := canFatLto host

/-! ## The comparison of symbols, the trace and the digest -/

private def symbols : List (String × String) := [("T", "f"), ("D", "global"), ("B", "zero"), ("W", "inline"), ("U", "extern")]

#guard symbolDifference symbols symbols == []
#guard symbolDifference symbols.reverse symbols == []
-- a function or a global that is missing, is one more, or is of another kind; a local one is not seen by the linker
#guard symbols.dropLast.all fun s => symbolDifference (symbols.erase s) symbols == [s!"only the member defines {s.2} ({s.1})"]
#guard symbolDifference (("T", "g") :: symbols) symbols == ["only ours defines g (T)"]
#guard (symbolDifference (("D", "f") :: symbols.erase ("T", "f")) symbols).length == 2
#guard symbolDifference (("t", "local") :: symbols) (("d", "other") :: symbols) == []
-- what ours needs and the member does not; the other direction does no harm
#guard symbolDifference (("U", "fromNowhere") :: symbols) symbols == ["only ours needs fromNowhere (U)"]
#guard symbolDifference (symbols.erase ("U", "extern")) symbols == []

private def trace := "crt1.o\n/b/runtime-mimalloc.o\n/b/runtime-object.o\n/t/lib/lean/libleanrt.a(io.cpp.o)\n"
private def wrong (trace : String) := wrongLink? trace ["/b/runtime-mimalloc.o", "/b/runtime-object.o"] ["mimalloc.cpp.o", "object.cpp.o"]
#guard wrong trace == none
#guard (wrong "").any (has · "did not take /b/runtime-mimalloc.o")
#guard (wrong (trace.replace "/b/runtime-object.o\n" "")).any (has · "did not take /b/runtime-object.o")
#guard (wrong (trace ++ "/t/lib/lean/libleanrt.a(object.cpp.o)\n")).any (has · "also took object.cpp.o")

#guard unfit? true true == none
#guard (unfit? false true).isSome && (unfit? true false).isSome
#guard (Outcome.notUsed "x").policy "p" == "p"
#guard ["p", (Outcome.used [("a", "1")]).policy "p", (Outcome.used [("a", "2")]).policy "p", (Outcome.used [("b", "1")]).policy "p",
  (Outcome.used [("a", "1")]).policy "q"].eraseDups.length == 5
-- the flag is no input file
#guard positionalInput? [flagName, "a.lean"] == some "a.lean"
-- every pin has two texts with digests of the right length, and there is one pin for a build of Lean on a target
#guard pins.all fun p => p.texts.map (·.name) == ["mimalloc", "object"] && p.archiveSha.length == 64 &&
  p.texts.all fun t => t.textSha.length == 64 && t.objectSha.length == 64
#guard (pins.map fun p => (p.githash, p.triple)).eraseDups.length == pins.length

/-! ## Each reason not to use an object -/

private def shaOf (dir : System.FilePath) (text : String) : IO String := do
  IO.FS.writeFile (dir / "sha") text
  Par.sha256Of (dir / "sha").toString

private def withTexts (dir : System.FilePath) (texts : List (String × String)) : IO Unit := do
  IO.FS.createDirAll (dir / "bitcode" / host.triple)
  for (name, text) in texts do IO.FS.writeFile (dir / "bitcode" / host.triple / s!"{name}.ii") text

/- A text of one line in the place of `object.cpp`, and a pin for it. Each step that can fail is made to fail, and the reason names it. -/
run_cmd withHarness fun h => do
  unless ← able do return
  let p ← here
  let dir := h.dir / "texts"
  let text := "extern \"C\" int mine(int x) { return x + 1; }\n"
  withTexts dir [("object", text)]
  let archive := p.sysroot / "lib" / "lean" / "libleanrt.a"
  let pin : Pin := { githash := Lean.githash, triple := host.triple, archiveSha := ← Par.sha256Of archive.toString
                     texts := [{ name := "object", textSha := ← shaOf h.dir text, objectSha := "another" }] }
  let p := { p with dirs := [dir], cache? := some (h.dir / "objects"), pins := [pin] }
  let refused (what why : String) (p : Place) : IO String := do
    match ← prepare p with
    | .ok _ => h.fail s!"{what}: not refused"; return ""
    | .error e => unless has e why do h.fail s!"{what}: {e}"
                  return e
  let _ ← refused "other target" "no bitcode is known for Lean" { p with triple := "riscv64-unknown-linux-gnu" }
  let _ ← refused "other Lean" "no bitcode is known for Lean" { p with githash := "0000" }
  let _ ← refused "other library" "is not the one of this version of Lean" { p with pins := [{ pin with archiveSha := "another" }] }
  let _ ← refused "no library" "No such file" { p with sysroot := h.dir }
  let _ ← refused "no text" "is in no runtime folder" { p with dirs := [h.dir] }
  withTexts (h.dir / "damaged") [("object", text.replace "1" "2")]
  let _ ← refused "damaged text" "is not the text that this version knows" { p with dirs := [h.dir / "damaged"] }
  withTexts (h.dir / "empty") [("object", "")]
  let _ ← refused "empty text" "is not the text that this version knows" { p with dirs := [h.dir / "empty"] }
  let _ ← refused "no compiler" "no such file" { p with clang := h.path "clang" }
  let notC := "this is no C++\n"
  withTexts (h.dir / "notC") [("object", notC)]
  let _ ← refused "a text that does not compile" "failed for object"
    { p with dirs := [h.dir / "notC"], pins := [{ pin with texts := [{ name := "object", textSha := ← shaOf h.dir notC, objectSha := "" }] }] }
  -- another LLVM writes another object: its digest is not the pinned one. The message has the digest of what was made
  let other ← refused "other compiler" "makes another object" p
  let made := ((other.splitOn "(sha256 ")[1]?.getD "").takeWhile (· != ')') |>.toString
  let known := { p with pins := [{ pin with texts := pin.texts.map ({ · with objectSha := made }) }] }
  -- an object whose digest is right, but not its symbols
  let _ ← refused "other symbols" "the symbols of object and object.cpp.o differ: only ours defines mine (T)" known
  -- the same version with one other flag stands for the same source and another compiler
  IO.FS.writeFile (h.path "clang") s!"#!/bin/sh\nexec {p.clang} \"$@\" -fno-inline\n"
  IO.setAccessRights (h.path "clang") { user := { read := true, write := true, execution := true } }
  let _ ← refused "other compiler, right pin" "makes another object" { known with clang := h.path "clang" }
  if ← (h.dir / "objects").pathExists then h.fail "a refused object was stored"

/-! ## The link and the command line -/

private def program := "
def main (args : List String) : IO Unit := do
  let n := (args[0]?.bind String.toNat?).getD 0
  IO.println s!\"{((List.range (n * 100)).map (· * 3)).foldl (· + ·) n} {2 ^ (n * 20) % 1000007}\"
"

/- Objects that are not those of the two members. One that defines nothing leaves the member to the linker, which the trace shows; one that
defines a part of it gives a symbol twice, which the linker refuses. The program is then that of a build without the option. -/
run_cmd withHarness fun h => do
  unless ← able do return
  let src := h.path "P.lean"
  IO.FS.writeFile src program
  let clang ← resolveClangBin (← resolveLeanSysroot)
  let (mod, receipt, stockC) ← classifyAndEmitSource src .hybrid host (strict := true)
  -- the same path for each: the program has the name of the folder of its objects nowhere, but this is not what is tested here
  let exe := h.path "exe"
  let build (link : Option (System.FilePath → (Array String → IO String) → Array String → IO (Array String))) : IO ByteArray := do
    let _ ← buildExecutableFromClassified mod receipt stockC exe host (ltoMode := "thin")
      (linkWith := link.getD fun _ link args => do let _ ← link args; return args)
    IO.FS.readBinFile exe
  let plain ← build none
  for (what, c, why) in [("empty", "extern int nothing;", "also took object.cpp.o"),
      ("twice", "void lean_mark_mt(void *o) { (void)o; }", "duplicate symbol")] do
    IO.FS.writeFile (h.path "o.c") c
    let _ ← runCheckedCmd clang (#["-c", "-O3", "-fPIC"] ++ fatLtoFlags ++ #[h.path "o.c", "-o", h.path "o.o"])
    let bytes ← IO.FS.readBinFile (h.path "o.o")
    let outcome ← IO.mkRef none
    let got ← build (some (linkWith (return .ok [("object", bytes)]) outcome))
    unless got == plain do h.fail s!"{what}: another program than without the option"
    match ← outcome.get with
    | some (.notUsed e) => unless has e why do h.fail s!"{what}: {e}"
    | _ => h.fail s!"{what}: used"
  -- the same objects do not come in when the build does not fit
  let outcome ← IO.mkRef none
  let linked ← build (some (← forBuild outcome false host "thin"))
  unless linked == plain && (← outcome.get) matches some (.notUsed _) do h.fail "a program without the static link got the bitcode"

/-- A build through the command line: the program, its two receipts and what it says on stderr. -/
private def build (h : Harness) (src : String) (flags : List String) : IO (ByteArray × Json × Json × String) := do
  let r ← h.build ([src, "--backend-receipt", h.path "r.json", "--receipt-out", h.path "s.json"] ++ flags) "exe" false
  unless r.exitCode == 0 do throw <| IO.userError s!"{flags}: {r.stderr.take 900}"
  let json (f : String) : IO Json := do IO.ofExcept (Json.parse (← IO.FS.readFile (h.path f)))
  return (← IO.FS.readBinFile (h.path "exe"), ← json "r.json", ← json "s.json", r.stderr)

private def outcome? (j : Json) : Option (Bool × String) := do
  let o ← (j.getObjVal? "runtime_bitcode").toOption
  return (← (o.getObjValAs? Bool "used").toOption, (o.getObjValAs? String "why").toOption.getD "")

/- Without the texts, also with an option that gives machine code alone, the program and the keys are those of a build without the option. -/
run_cmd withHarness fun h => do
  let src := h.path "P.lean"
  IO.FS.writeFile src program
  IO.FS.createDirAll (h.dir / "rt")
  IO.FS.writeFile (h.dir / "rt" / "lean_native_rt.c") (← IO.FS.readFile "runtime/lean_native_rt.c")
  let key (j : Json) := (j.getObjValAs? String "receipt_key").toOption
  for flags in ([[], ["--lto=off"]] : List (List String)) do
    let (exe, rec0, stage0, _) ← build h src flags
    let (exe', rec1, stage1, err) ← build h src (flags ++ [flagName])
    unless exe' == exe do h.fail s!"{flags}: another program than without the option"
    unless outcome? rec0 == none && (key stage0).isSome && key stage1 == key stage0 do h.fail s!"{flags}: {stage0.compress} {stage1.compress}"
    let some (false, why) := outcome? rec1 | h.fail s!"{flags}: {rec1.compress}"
    unless (if flags.isEmpty && (← able) then has why "no bitcode is known" || has why "is in no runtime folder" else has why "this ") &&
      has err s!"[lean-native] {flagName}: linked without it: {why}" do h.fail s!"{flags}: {why}; {err.take 600}"
  for (command, flags, why) in [("build-exe", [s!"{flagName}=yes"], "takes no value"), ("emit-llvm", [flagName], "an option of build-exe only"),
      ("build-exe", [flagName, "--enable-dataflow", "--dataflow-workers=2"], "do not go together")] do
    let r ← IO.Process.output { cmd := h.lean, env := h.env, args := (["--run", h.path "Cli.lean", command, src, "--backend=hybrid",
      "-o", h.path "no"] ++ flags).toArray }
    unless r.exitCode != 0 && has r.stderr why do h.fail s!"{command} {flags}: {r.exitCode} {r.stderr.take 300}"
    if ← (h.dir / "no").pathExists then h.fail s!"{command} {flags}: wrote a program"

/-! ## With the real texts -/

/-- The folder with the real texts for this build of Lean, if there is one. -/
private def texts? : IO (Option System.FilePath) := do
  let p ← here
  let some pin := p.pins.find? fun q => q.githash == p.githash && q.triple == p.triple | return none
  p.dirs.findM? fun d => pin.texts.allM fun t => present (d / "bitcode" / p.triple / s!"{t.name}.ii")

/-- Runs `exercise` with the folder of the real texts and a harness whose builds find them. -/
private def withReal (what : String) (exercise : System.FilePath → Harness → IO Unit) : Elab.Command.CommandElabM Unit := do
  let some dir ← texts? | logInfo s!"NOT CHECKED: {what}: the texts for {Lean.versionString} on {host.triple} are in no runtime folder"
  let act (h : Harness) : IO Unit := do
    let env := h.env.filter (·.1 != "LEAN_NATIVE_RUNTIME_DIR") |>.push ("LEAN_NATIVE_RUNTIME_DIR", some dir.toString)
    exercise dir { h with env }
  withHarness act

/-- The names of the tests are those of the two things that one allocator per program must do right: memory that one thread allocates and another
frees, in both directions, and objects that are shared by tasks. `rss` is the memory of the process in pages, which must not grow with the rounds.
`big` has numbers of GMP in tasks: their layout is known to `object.cpp` and to other members of the library. -/
private def threads := "
@[noinline] def make (seed n : Nat) : Array (List Nat) := (Array.range n).map fun i => [i, i + seed, i * seed]
@[noinline] def total (a : Array (List Nat)) : Nat := a.foldl (fun s l => s + l.foldl (· + ·) 0) 0
def rss : IO Nat := do
  let s ← IO.FS.readFile \"/proc/self/statm\"
  return ((s.splitOn \" \")[1]?.bind String.toNat?).getD 0
/-- Made by tasks, freed by the main thread; then made here and freed by tasks. -/
def round (r n : Nat) : IO Nat := do
  let made := (List.range 4).map fun i => Task.spawn (prio := .dedicated) fun _ => make (r + i) n
  let mut s := 0
  for t in made do s := s + total (← IO.wait t)
  let mut uses := []
  for i in [0:4] do
    let a := make (r * i) n
    uses := (← IO.asTask (prio := .dedicated) (do return total a)) :: uses
  for t in uses do s := s + (← IO.ofExcept (← IO.wait t))
  return s
def fact (n : Nat) : Nat := (List.range n).foldl (fun a i => a * (i + 1)) 1
def big (k : Nat) : Nat := ((List.range 16).map fun i => Task.spawn fun _ => fact (k + i) / fact (k - i)).foldl (fun a t => a + t.get) 0
/-- One object that all tasks read, and count references of, at the same time. -/
def shared (n : Nat) : Nat :=
  let a := make 7 n
  ((List.range 64).map fun i => Task.spawn fun _ => (a.extract i n).foldl (fun s l => s + l.length) i).foldl (fun s t => s + t.get) 0
def chained (n : Nat) : Nat := Id.run do
  let mut t := Task.pure [0]
  for i in [0:n] do t := t.map fun l => (i :: l).take 50
  return t.get.foldl (· + ·) 0
def main (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind String.toNat?).getD 0 * 400
  let mut s := 0
  for r in [0:10] do s := s + (← round r n)
  let before ← rss
  for r in [0:120] do s := s + (← round r n)
  let after ← rss
  IO.println s!\"{s} {shared n} {chained n} {big 300 % 1000000007} {toString (big 200) |>.length}\"
  -- 120 rounds allocate more than 120 MB for each thread
  if after > before + 8192 then IO.eprintln s!\"memory grew from {before} to {after} pages\"; return 1
  return 0
"

private def ran (exe : String) : IO (UInt32 × String × String) := do
  let r ← IO.Process.output { cmd := exe, args := #["5"] }
  return (r.exitCode, r.stdout, r.stderr)

/- The programs give what they give without the option; the link has both objects and neither member; a second build gives the same bytes, from
compiled objects and from stored ones; a damaged one is made again; a damaged text is refused. -/
run_cmd withReal "programs with the bitcode" fun dir h => do
  let src := h.path "P.lean"
  for (name, text) in [("program", program), ("threads", threads)] do
    IO.FS.writeFile src text
    let (plain, _, stage0, _) ← build h src []
    let want ← ran (h.path "exe")
    let cached := h.dir / "cache" / "runtime-bitcode"
    let stored : IO (List System.FilePath) := return (← cached.readDir).toList.map (·.path)
    let (exe, rec1, stage1, err) ← build h src [flagName]
    unless outcome? rec1 == some (true, "") && !has err flagName do h.fail s!"{name}: {rec1.compress} {err}"
    if exe == plain || (stage0.getObjVal? "receipt_key").toOption == (stage1.getObjVal? "receipt_key").toOption then
      h.fail s!"{name}: the same as without the option"
    let got ← ran (h.path "exe")
    unless got == want && want.1 == 0 do h.fail s!"{name}: {got}, without the option {want}"
    unless (← stored).length == 2 do h.fail s!"{name}: stored {← stored}"
    let (again, _) ← build h src [flagName]
    unless again == exe do h.fail s!"{name}: another program from the stored objects"
    if name == "program" then
      for f in ← stored do IO.FS.writeBinFile f ((← IO.FS.readBinFile f).set! 5000 7)
      let (repaired, r, _) ← build h src [flagName]
      unless repaired == exe && outcome? r == some (true, "") do h.fail s!"a damaged object: {r.compress}"
      for f in ← stored do unless f.fileStem == some (← Par.sha256Of f.toString) do h.fail s!"{f} is still damaged"
      let off := { h with env := h.env.push ("LEAN_NATIVE_CACHE_DISABLE", some "1") }
      let (uncached, _) ← build off src [flagName]
      unless uncached == exe do h.fail "another program without caches"
      let (_, r, _) ← build h src [flagName, "--cpu=native"]
      unless outcome? r == some (true, "") && (← ran (h.path "exe")) == want do h.fail s!"--cpu=native: {r.compress}"
      -- one byte of a real text
      let p ← here
      let bad := h.dir / "bad" / "bitcode" / p.triple
      IO.FS.createDirAll bad
      for t in ["mimalloc.ii", "object.ii"] do
        IO.FS.writeBinFile (bad / t) ((← IO.FS.readBinFile (dir / "bitcode" / p.triple / t)).set! 100000 32)
      let damaged := { off with env := off.env.filter (·.1 != "LEAN_NATIVE_RUNTIME_DIR") |>.push ("LEAN_NATIVE_RUNTIME_DIR", some (h.path "bad")) }
      let (fallback, r, _) ← build damaged src [flagName]
      unless fallback == plain && (outcome? r).any (fun o => !o.1 && has o.2 "is not the text that this version knows") do
        h.fail s!"a damaged text: {r.compress}"

/- The purpose of the option: the allocator is inlined into native code. LLVM refuses that without a word when the two have other target
features, and the program is right all the same. So the linker's own remarks are read; without `linkFlags` they must show the refusal. -/
run_cmd withReal "the allocator is inlined into native code" fun _ h => do
  let src := h.path "P.lean"
  IO.FS.writeFile src "
inductive Chain where | stop | link (n : UInt64) (rest : Chain)
def extend (k : UInt64) : Chain → Chain
  | .stop => .link k .stop
  | .link n rest => .link (n + k) (extend k rest)
def total : Chain → UInt64 | .stop => 0 | .link n rest => n + total rest
def main : IO Unit := IO.println (total (extend 3 (extend 2 (extend 1 .stop))))
"
  let (mod, receipt, stockC) ← classifyAndEmitSource src .hybrid host (strict := true)
  unless mod.decls.any (·.name == "l_extend") do h.fail s!"l_extend is not native: {mod.decls.map (·.name)}"
  let objects ← IO.ofExcept (← prepare (← here))
  let remarks (flags : Bool) : IO String := do
    let dir := h.dir / s!"remarks-{flags}"
    IO.FS.createDir dir
    let ask := #[s!"-Wl,--opt-remarks-filename,{dir / "r.yaml"}", "-Wl,--opt-remarks-passes,inline"]
    let drop := linkFlags host.triple
    let outcome ← IO.mkRef none
    let _ ← buildExecutableFromClassified mod receipt stockC (h.path "exe") host (ltoMode := "thin")
      (linkWith := fun d link args => linkWith (return .ok objects) outcome d
        (fun all => link ((if flags then all else all.filter (!drop.contains ·)) ++ ask)) args)
    unless (← outcome.get) matches some (.used _) do h.fail s!"{flags}: not used"
    return String.join (← (← dir.readDir).toList.mapM fun f => IO.FS.readFile f.path)
  let about (remarks kind : String) : Bool := (remarks.splitOn "\n--- ").any fun r =>
    has r s!"!{kind}" && has r "lean_alloc_small_object_core" && has r "l_extend"
  let (used, without) := (← remarks true, ← remarks false)
  unless about used "Passed" && !has used "conflicting target features" do h.fail s!"not inlined: {used.take 2000}"
  if host.triple.startsWith "aarch64-" && !(about without "Missed" && has without "conflicting") then
    h.fail s!"linkFlags are not needed any more, or this test sees nothing: {without.take 2000}"

/- The comparison of symbols with the real text: one function under another name is found, in both directions. And `LEAN_USE_GMP` can not be lost
without a word: the functions for big numbers would be missing. -/
run_cmd withReal "the symbols of a changed text" fun dir h => do
  let p ← here
  let some pin := p.pins.find? fun q => q.githash == p.githash && q.triple == p.triple | return
  let text ← IO.FS.readFile (dir / "bitcode" / p.triple / "object.ii")
  for name in ["lean_mark_mt", "lean_alloc_mpz"] do
    unless has text name do h.fail s!"no {name} in the text"
    let changed := text.replace name "renamed_by_test"
    let place := h.dir / name
    withTexts place [("object", changed)]
    let pinned (sha : String) : Place := { p with
      dirs := [place], cache? := none
      pins := [{ pin with texts := [{ name := "object", textSha := sha, objectSha := "another" }] }] }
    let sha ← shaOf h.dir changed
    let .error e ← prepare (pinned sha) | h.fail s!"{name}: not refused"
    let made := ((e.splitOn "(sha256 ")[1]?.getD "").takeWhile (· != ')') |>.toString
    let q := pinned sha
    let .error e ← prepare { q with pins := q.pins.map fun r => { r with texts := r.texts.map ({ · with objectSha := made }) } }
      | h.fail s!"{name}: not refused with its own digest"
    unless has e "only ours defines renamed_by_test (T)" && has e s!"only the member defines {name} (T)" do h.fail s!"{name}: {e}"

end LeanNative.Tests.RuntimeBitcode
