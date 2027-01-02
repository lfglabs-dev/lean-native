import LeanNative.IR.ToolchainOrigin
import LeanNative.Driver.KernelBase
import LeanNative.Driver.KernelOffer

/-! # One function of the program replaced by a proved kernel

Two processes, because the one that decides runs no code of the program:
1. `build-exe` elaborates the source once and looks for an offer (`KernelOffer`). It writes the program and the theorem
   as two `.olean` files, and a table with their digests, the module it has ingested and stock's C text, and starts
2. `kernel-install`, which enables no initializer. It has the gate accept the theorem on private copies of these files,
   installs `lower f k` for the `k` the gate decoded, links, and writes the receipt.

The module comes from 1 and is not ingested again from the `.olean`: that file holds the code from before closed terms
are extracted, and going on from there gives another program around the kernel than the ordinary build.
So 2 does not authenticate the program: the proof is about the function in the hashed `.olean`, and it authorizes a
replacement in another artifact, the module and C text of 1. Nothing compares the two; the receipt says so.
2 links in a directory of its own and marks its work as done before it moves or writes any output that was asked for. A
refusal, an error, a signal or a limit before the mark leaves no output, and 1 goes on with the ordinary build. After the
mark the build is that of 2: an error in writing the outputs is the error of `build-exe`, as in the ordinary build.

The mark is the permit, a file that 1 makes before it starts 2, renamed by 2 with the digest of the linked program in it
(`begin`). Before 1 stops 2 it renames the permit too (`revoke`). Only one rename of a file succeeds, so either the mark is
there and no limit applies any more, or it can never come. If the rename of `revoke` fails for another reason, the limit
stops 2 all the same, and 1 looks for the mark when no process of 2 is left. -/

namespace LeanNative.Driver.KernelRoute
open Lean LeanNative.IR LeanNative.Replace

abbrev offFlag := "--no-kernel"

instance : ToJson (BitVec 64) := ⟨fun b => toJson b.toNat⟩
instance : FromJson (BitVec 64) := ⟨fun j => do
  let n : Nat ← fromJson? j
  if n < 2 ^ 64 then return .ofNat 64 n else throw "no word"⟩
deriving instance ToJson, FromJson for ScalarTy, LNIRType, LNIR0.Lit, LNIR0.PrimOp, LNIR0.GuardCond, LNIR0.Param
deriving instance ToJson, FromJson for LNIR0.Alt
deriving instance ToJson, FromJson for LNIR0.Code
deriving instance ToJson, FromJson for LNIR0.Decl, LNIR0.Module

/-- The program as the ordinary build has it. -/
structure Program where
  module : LNIR0.Module
  fallbacks : List (String × String)
  stockC : String
  staticRuntime : Bool := false
  /-- the receipt entries of `SourceRewrite` -/
  rewrites : List String := []
  deriving ToJson, FromJson

/-- What `build-exe` hands to `kernel-install`: names, the digests of the two files, and the program. -/
structure Table where
  fn : String
  thm : String
  main : String
  proof : String
  program : Program
  deriving ToJson, FromJson

def tableFile := "table.json"
def refusalFile := "refusal"
/-- SHA-256 as the gate takes it: `/usr/bin/sha256sum` without an environment, not the one in `PATH`. -/
def sha256Of (path : System.FilePath) : IO String := do return (← Gate.digests #[path])[0]!

/-- The mark: everything that can refuse the kernel is behind, and publishing begins. It holds the SHA-256 of the linked
    program. The remarks run of `--clang-remarks` comes after it, so its error is the error of the build and not a refusal. -/
def doneFile := "installed"
/-- What becomes the mark. 1 makes it, and 2 cannot. -/
def permitFile := "permit"
def revokedFile := "revoked"
/-- 2 says with it that the gate has accepted the theorem, and that the wider limit applies. -/
def acceptedFile := "accepted"
/-- Locked by 1 as long as it runs. 2 ends itself and its group when it gets the lock. -/
def aliveFile := "alive"
/-- Where 2 leaves the working directory if `LEAN_NATIVE_KEEP_WORK_DIR` asks for it. -/
def keepVar := "LEAN_NATIVE_KEEP_WORK_DIR"
def proofModule : Name := `KernelProof
def theoremName : Name := `KernelProof.equation

/-- The library this compiler was built with. -/
def libDir : IO System.FilePath := do
  let some build := (← IO.appPath).parent >>= (·.parent) | throw (.userError "no library beside the compiler")
  return build / "lib" / "lean"

/-! ## 1. In the process that elaborated the source -/

/-- Writes the module as elaborated, and a module that proves the equation. -/
def writeTable (dir : System.FilePath) (o : KernelOffer.Offer) (program : Program) : CoreM Unit := do
  let (main, proof) := (dir / "Main.olean", dir / "KernelProof.olean")
  writeModule (← getEnv) main
  let arts : NameMap ImportArtifacts := NameMap.insert {} `Main (.ofArrays #[#[main]])
  let arts := arts.insert Gate.kernelMod (.ofArrays #[#[(← libDir) / (Gate.kernelRel ++ ".olean")]])
  let env ← importModules (arts := arts) (loadExts := false) #[{ module := `Main }, { module := Gate.kernelMod }] {}
  -- checked here to stop early, and with a small part of the usual limit: a true equation needs no step of the loop, a
  -- false one can run it; the gate asks the kernel again
  let env ← match env.addDeclCore (Core.getMaxHeartbeats {} / 20).toUSize defaultMaxRecDepth.toUSize (.thmDecl
      { name := theoremName, levelParams := [], type := o.statement, value := o.proof }) none with
    | .ok env => pure env
    | .error _ => throwError "no proof"
  writeModule (env.setMainModule proofModule) proof
  let ds ← Gate.digests #[main, proof]
  let table : Table := { fn := toString o.fn, thm := toString theoremName, main := ds[0]!, proof := ds[1]!, program }
  IO.FS.writeFile (dir / tableFile) (toJson table).compress

export LeanNative.IR (present)

/-! ### The limits of `kernel-install`

They hold for its whole process group, with `clang`, `lld` and `sha256sum`, and only before the mark. -/

/-- Time, and resident and swapped memory. -/
structure Limit where
  seconds : Nat
  mib : Nat

/-- Measured on an ARM64 Linux machine with 14 cores: `divisor_sum` takes 0.4 s and 0.6 GiB until `clang` starts, and then
    0.2 s and 1.1 GiB until the mark; with 4000 more functions in the program it is 25 s and 1.2 GiB, then 25 s and 2.4 GiB.
    Pages that processes share count for each. -/
structure Limits where
  /-- until the gate has accepted the theorem -/
  gate : Limit := { seconds := 120, mib := 8192 }
  /-- from there to the mark: the rest of the program is compiled and linked -/
  link : Limit := { seconds := 1800, mib := 16384 }

/-- The program that decides, and its limits. The tests put others in place. -/
structure Child where
  cmd : Option String := none
  limits : Limits := {}

/-- A process that has not ended: its number, its group and its memory in KiB, or `none` if that cannot be read. -/
abbrev Proc := Nat × Nat × Option Nat

/-- Resident and swapped memory in KiB of the text of `/proc/<pid>/status`; `none` if one of their lines cannot be read.
    The number follows any white space: it is written in eight places, and from 10000000 kB on no blank is before it. -/
def kibOfStatus (text : String) : Option Nat := do
  let mut kib := 0
  for line in text.splitOn "\n" do
    if line.startsWith "VmRSS:" || line.startsWith "VmSwap:" then
      let words := (line.map fun c => if c.isWhitespace then ' ' else c).splitOn " "
      let [_, size, "kB"] := words.filter (!·.isEmpty) | none
      kib := kib + (← size.toNat?)
  return kib

/-- Linux. `group` is the only one whose memory is read. A process that is there, but whose memory cannot be read, is listed.
    One that the system hides from this user is another user's and is not listed. Any other error is an error of the list. -/
def procsOfProc (group : Nat) (root : System.FilePath := "/proc") : IO (Array Proc) := do
  let mut found := #[]
  for entry in ← root.readDir do
    let some pid := entry.fileName.toNat? | continue
    try
      -- `pid (name) state parent group …`, and the name is any bytes
      let stat ← IO.FS.readBinFile (entry.path / "stat")
      let rest := (List.range stat.size).reverse.find? (stat[·]! == ')'.toUInt8)
      let some text := String.fromUTF8? (stat.extract (rest.getD 0 + 2) stat.size) | continue
      let state :: _ :: pgrp :: _ := text.splitOn " " | continue
      if state == "Z" || state == "X" then continue
      let some pgrp := pgrp.toNat? | continue
      let mut kib := some 0
      if pgrp == group then
        -- byte by byte, for the name of the process is any bytes
        kib ← try
            let status ← IO.FS.readBinFile (entry.path / "status")
            pure (kibOfStatus (String.ofList (status.toList.map fun b => Char.ofNat b.toNat)))
          catch _ =>
            -- an error here too if it has ended: then it is not listed
            let _ ← IO.FS.readBinFile (entry.path / "stat")
            pure none
      found := found.push (pid, pgrp, kib)
    catch
      | .noFileOrDirectory .. | .noSuchThing .. => continue -- it has ended
      | .permissionDenied .. => continue
      | e => throw e
  return found

/-- The lines of `ps -o pid=,pgid=,rss=,stat=`. -/
def procsOfPsText (text : String) : Array Proc :=
  (text.splitOn "\n").toArray.filterMap fun line => do
    let [pid, pgrp, kib, state] := (line.splitOn " ").filter (!·.isEmpty) | none
    if state.startsWith "Z" then none else return (← pid.toNat?, ← pgrp.toNat?, kib.toNat?)

/-- The same from `ps`, for a system without `/proc`. Swapped memory does not count there. -/
def procsOfPs (cmd : String := "ps") : IO (Array Proc) := do
  let out ← IO.Process.output { cmd, args := #["-A", "-o", "pid=,pgid=,rss=,stat="] }
  unless out.exitCode == 0 do throw (.userError s!"{cmd}: exit code {out.exitCode}")
  return procsOfPsText out.stdout

/-- The way to list the processes of a group with their memory, if there is one: the list has to show this process. -/
def lister? : IO (Option (Nat → IO (Array (Option Nat)))) := do
  let self := (← IO.Process.getPID).toNat
  for list in [procsOfProc, fun _ => procsOfPs] do
    if (← try list self catch _ => pure #[]).any (·.1 == self) then
      return some fun group => return (← list group).filterMap fun (_, pgrp, kib) => if pgrp == group then some kib else none
  return none

/-- What `supervise` asks the system. The tests put others in place. A member with no number: its memory cannot be read. -/
structure Probe where
  lister : IO (Option (Nat → IO (Array (Option Nat)))) := lister?
  clock : IO Nat := IO.monoMsNow

/-- Takes the permit away. `true`: this call did it, so there is no mark and there never will be. `false`: the mark is made,
    or it may still come. -/
def revoke (dir : System.FilePath) : IO Bool := do
  try IO.FS.rename (dir / permitFile) (dir / revokedFile); return true
  catch _ => return false

/-- SIGKILL to the group of `child`, only if a process of the group has just been listed, or if the first process has not
    been collected. In the second case the number is surely its own. In the first it is, unless all processes of the group
    have ended and the system has already given the number to a new group. -/
def killListed {cfg} (child : IO.Process.Child cfg) (list? : Option (Nat → IO (Array (Option Nat)))) : IO Unit := do
  let group := child.pid.toNat
  let listed ← match list? with
    | none => pure false
    | some list => try pure !(← list group).isEmpty catch _ => pure false
  if listed then child.kill
  else if (← child.tryWait).isNone then child.kill

/-- Runs `kernel-install` as `spawn` says, in a process group of its own, and ends when no process of the group is left.
    The first part of the result is the limit that stopped it. Where the processes cannot be listed only the time is limited
    and only the first process is waited for; what it leaves behind is not signalled, for its number may then be another's.
    The same holds if the list fails again and again after the first process. Both are said on standard error.
    A memory that cannot be read is said, on standard error and with the limit; the memory of the other processes counts. -/
def supervise (dir : System.FilePath) (limits : Limits) (spawn : IO.Process.SpawnArgs) (probe : Probe := {}) :
    IO (Option String × Except IO.Error IO.Process.Output) := do
  IO.FS.writeFile (dir / permitFile) ""
  let alive ← IO.FS.Handle.mk (dir / aliveFile) .write
  -- a file system without locks: then 2 does not see the end of this process
  let locked ← try alive.lock; pure true catch _ => pure false
  unless locked do IO.FS.removeFile (dir / aliveFile)
  let list? ← probe.lister
  let child ← IO.Process.spawn { spawn with stdin := .null, stdout := .piped, stderr := .piped, setsid := true }
  let group := child.pid.toNat
  try
    let mut stopped := none
    let stdout ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
    let stderr ← IO.asTask (prio := .dedicated) child.stderr.readToEnd
    let mut (limit, what) := (limits.gate, "the gate")
    let mut start ← probe.clock
    let mut nextLook := start
    let mut code? ← child.tryWait
    let mut unread := false
    while code?.isNone && stopped.isNone do
      if ← (dir / doneFile).pathExists then
        -- no limit after the mark
        code? := some (← child.wait)
        break
      if what == "the gate" && (← (dir / acceptedFile).pathExists) then
        (limit, what, start) := (limits.link, "the link", ← probe.clock)
      let now ← probe.clock
      let mut over := none
      if now - start > limit.seconds * 1000 then over := some s!"{limit.seconds} s"
      else if let some list := list? then
        if now ≥ nextLook then
          let memory ← try list group catch _ => pure #[none]
          if memory.contains none && !unread then
            unread := true
            IO.eprintln "[lean-native] the memory of a process of kernel-install cannot be read; it is not limited"
          if (memory.map (·.getD 0)).sum > limit.mib * 1024 then
            -- the gate may have accepted while the memory was read: then it is held against the limit of the link
            unless what == "the gate" && (← (dir / acceptedFile).pathExists) do over := some s!"{limit.mib} MiB"
          -- a long list of processes must not slow the build down
          let after ← probe.clock
          nextLook := after + max 100 (20 * (after - now))
      if let some bound := over then
        -- the limit holds also if the permit cannot be taken away: `outcome` looks for the mark when all have ended
        if (← revoke dir) || !((← (present (dir / doneFile)).toBaseIO) matches .ok true) then
          stopped := some (s!"limit: {what} took more than {bound}" ++
            if list?.isNone then "; memory was not limited, for the processes cannot be listed"
            else if unread then "; the memory of a process could not be read" else "")
          break
      IO.sleep 5
      code? ← child.tryWait
    if stopped.isSome then killListed child list?
    let code ← match code? with | some code => pure code | none => child.wait
    return (stopped, ← collect dir child list? group code stdout stderr)
  catch e =>
    -- nothing may live on after an error here either
    let _ ← revoke dir
    killListed child list?
    let _ ← child.wait
    throw e
  finally if locked then alive.unlock
where
  /-- After the first process: the rest of the group, and the output. -/
  collect {cfg} (dir : System.FilePath) (child : IO.Process.Child cfg) (list? : Option (Nat → IO (Array (Option Nat))))
      (group : Nat)
      (code : UInt32) (stdout stderr : Task (Except IO.Error String)) : IO (Except IO.Error IO.Process.Output) := do
    let _ ← revoke dir
    -- without a list no signal: the first process is collected, and its number may be another's
    let mut looked := false
    if let some list := list? then
      -- the group counts as empty when two looks in a row find nothing, for a process that starts another and ends can
      -- be missed once. A signal is sent only right after a look that found a process
      let mut empty := 0
      let mut failed := 0
      while empty < 2 && failed < 20 do
        match ← (list group).toBaseIO with
        | .ok members =>
          if members.isEmpty then empty := empty + 1
          else
            empty := 0
            child.kill
            IO.sleep 5
        | .error _ =>
          -- no signal without a look. The work of the first process is done, so this is not its error
          empty := 0
          failed := failed + 1
          IO.sleep 5
      looked := empty == 2
    unless looked do
      IO.eprintln "[lean-native] the processes cannot be listed; what kernel-install left behind, if anything, is not ended"
    -- only a process that has left the group can still hold the pipes
    for _ in [0:2000] do
      if (← IO.hasFinished stdout) && (← IO.hasFinished stderr) then
        return do return { exitCode := code, stdout := ← stdout.get, stderr := ← stderr.get }
      IO.sleep 5
    return .error (.userError "[lean-native] the output of kernel-install has no end: a process outside its group holds it")

/-- What is wrong with the program at `outBin`, which the mark names by its digest. -/
def fault? (dir : System.FilePath) (outBin : String) : IO (Option String) := do
  let digest ← IO.FS.readFile (dir / doneFile)
  unless digest.length == 64 && digest.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    return some "the mark of kernel-install is damaged"
  unless ← present outBin do return some s!"{outBin} is missing after kernel-install marked its work as done"
  unless (← sha256Of outBin) == digest do return some s!"{outBin} is not the program that kernel-install linked"
  return none

/-- The mark is there: `out` is what `build-exe` passes on. A success needs the program of the mark at `outBin`. An error of
    `kernel-install` stays as it is, with what is known about the program. -/
def checked (dir : System.FilePath) (outBin : String) (out : IO.Process.Output) : IO IO.Process.Output := do
  let fault := (← fault? dir outBin).map (s!"[lean-native] {·}\n")
  if out.exitCode == 0 then
    if let some fault := fault then throw (.userError (fault ++ "No other build was made; the outputs are not to be used."))
    return out
  let ended := if out.exitCode ≥ 128 then s!"[lean-native] kernel-install ended with exit code {out.exitCode} after its mark\n" else ""
  return { out with stderr := out.stderr ++ ended ++ fault.getD "" }

/-- After `kernel-install`. `.ok`: the mark is there, so the kernel stays, whether or not the output of `kernel-install`
    could be read and its program is in place. An outcome that is not known counts as this, with the error: the outputs may
    be written already. -/
def outcome (dir : System.FilePath) (outBin : String) (stopped : Option String) (ended : Except IO.Error IO.Process.Output) :
    IO (Except String (Except IO.Error IO.Process.Output)) := do
  match ← (present (dir / doneFile)).toBaseIO with
  | .error e => return .ok (.error e)
  | .ok true => return .ok (← (do checked dir outBin (← EIO.ofExcept ended)).toBaseIO)
  | .ok false =>
    if let some why := stopped then return .error why
    let out ← EIO.ofExcept ended
    return .error (← try IO.FS.readFile (dir / refusalFile)
      catch _ => pure s!"kernel-install failed: exit code {out.exitCode}")

/-- Runs `act` with a new directory `stage`. One that was there before is an error and is not touched. -/
def withStage {α} (stage : System.FilePath) (act : CoreM α) : CoreM α := do
  IO.FS.createDir stage
  try act finally try IO.FS.removeDirAll stage catch _ => pure ()

/-- Tries the replacement in the program just ingested, for the executable `outBin`. An exit code: the build with the kernel
    is over, and `build-exe` ends with it. Otherwise the reason why the caller goes on as if nothing had been tried: no error
    leaves here before the kernel stays, no output was touched, and the steps of the search are not counted. Once it stays,
    an error is an error of the build. -/
def attempt (args : List String) (outBin : String) (program : Program)
    (child : Child := {}) : CoreM (Except String UInt32) := do
  let steps ← IO.getNumHeartbeats
  try withCurrHeartbeats do
    let o ← match ← tryCatchRuntimeEx (KernelOffer.find program.module program.stockC)
        fun e => return .error s!"search: {← e.toMessageData.toString}" with
      | .ok o => pure o
      | .error why => return .error why
    let ended ← match ← tryCatchRuntimeEx (handOver o) fun e => return .error s!"offer: {← e.toMessageData.toString}" with
      | .ok ended => pure ended
      | .error why => return .error why
    -- the kernel stays: from here on nothing may lead to the ordinary build
    let out ← (EIO.ofExcept ended : IO _)
    IO.print out.stdout
    IO.eprint out.stderr
    return .ok out.exitCode
  finally IO.setNumHeartbeats steps
where
  handOver (o : KernelOffer.Offer) : CoreM (Except String (Except IO.Error IO.Process.Output)) := do
    let dir ← IO.FS.createTempDir
    try
      writeTable dir o program
      -- beside the executable, so that a rename puts it in place
      let stage := System.FilePath.mk s!"{outBin}.stage-{← IO.monoNanosNow}"
      withStage stage do
        let keep ← IO.getEnv keepVar
        let cmd ← child.cmd.getDM (return (← IO.appPath).toString)
        let ran ← EIO.toBaseIO <| supervise dir child.limits {
          cmd
          args := #["kernel-install", dir.toString, stage.toString] ++ args
          env := #[("LEAN_ABORT_ON_PANIC", "1"), (keepVar, keep.map fun _ => (dir / "work").toString)] }
        let r ← outcome dir outBin (ran.toOption.bind (·.1)) (ran.bind (·.2))
        if r matches .ok _ then
          if let some d := keep then try IO.FS.rename (dir / "work") d catch _ => pure ()
        return r
    finally try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 2. In the process that decides -/

/-- Makes the mark, once: the permit is then gone. An error if there is none, or if 1 has taken it. -/
def begin (dir : System.FilePath) (digest : String) : IO Unit := do
  -- this mode does not create a file
  let permit ← IO.FS.Handle.mk (dir / permitFile) .readWrite
  permit.putStr digest
  permit.flush
  IO.FS.rename (dir / permitFile) (dir / doneFile)

/-- SIGKILL to every process of `group`, by the shell `shell`. What failed, if it did. -/
def killGroup (group : Nat) (shell : Array String := #["sh"]) : IO (Option String) := do
  let some cmd := shell[0]? | return some "no shell"
  -- without `--`: the `kill` of dash takes it for a number, and with `-s KILL` that of busybox refuses it
  let out ← IO.Process.output
    { cmd, args := shell.extract 1 shell.size ++ #["-c", "kill -KILL \"-$1\"", "sh", toString group] }
  if out.exitCode == 0 then return none
  return some s!"{cmd}: kill ended with exit code {out.exitCode}: {out.stderr.trimAscii}"

/-- The group of the process `pid`, if a list shows it. -/
def groupOf (pid : Nat) : IO (Option Nat) := do
  for list in [procsOfProc 0, procsOfPs] do
    if let some (_, group, _) := (← try list catch _ => pure #[]).find? (·.1 == pid) then return some group
  return none

/-- SIGKILL to the group of the process `pid`, whose group is `group`, only if it leads it. What failed, if it did. -/
def endGroup (pid : Nat) (group : Option Nat) (shell : Array String := #["sh"]) : IO (Option String) := do
  unless group == some pid do return some s!"process {pid} is not known to lead its group"
  killGroup pid shell

/-- A process group of its own gets no Ctrl-C from the terminal, and no one limits it when `build-exe` is gone. So it
    watches `build-exe`, and ends with all its processes. Not so on a file system without locks, where it does not see the end of
    `build-exe`, and where no list shows that it leads its group: then only it ends, and says so. -/
def endWithParent (dir : System.FilePath) : IO Unit := do
  unless ← (dir / aliveFile).pathExists do return
  let alive ← IO.FS.Handle.mk (dir / aliveFile) .readWrite
  let _ ← IO.asTask (prio := .dedicated) do
    repeat
      if ← alive.tryLock then
        let pid := (← IO.Process.getPID).toNat
        let why ← try endGroup pid (← groupOf pid) catch e => pure (some (toString e))
        -- a success ends this process too. No one may be left to read this
        if let some why := why then
          try IO.eprintln s!"[lean-native] build-exe is gone, and the other processes of kernel-install are not ended: {why}"
          catch _ => pure ()
        IO.Process.exit 1
      IO.sleep 250

/-- An error is the reason for the receipt. -/
abbrev Install := ExceptT String IO

/-- In every receipt of a replacement: what the proof does not cover. -/
def handover : List (String × Json) := [("program_authenticated", false),
  ("not_checked", "kernel-install does not authenticate the program that build-exe handed over: " ++
    "a valid proof about one artifact (Main in table) authorizes the replacement in another (the module and C text handed over)")]

/-- What goes to the linker, with the fields of the receipt known before that. -/
structure Installed where
  module : LNIR0.Module
  receipt : BackendReceipt
  stockC : String
  text : String
  fields : List (String × Json)

def install (dir : System.FilePath) (srcPath : String) (arch : IR.TargetArch) (ltoMode : String)
    (facts : Option OptFacts.Sink := none) (accepted : IO Unit := pure ()) : Install Installed := do
  searchPathRef.set []
  let table : Table ← ExceptT.mk (return Json.parse (← IO.FS.readFile (dir / tableFile)) >>= fromJson?)
  let own ← IO.FS.createTempDir
  try
    -- 0700 whatever the umask says (A3.1 of the gate's contract)
    IO.setAccessRights own { user := { read := true, write := true, execution := true } }
    -- the gate, on private copies
    let (toolchain, manifest) := KernelBase.recorded
    IO.FS.writeFile (own / "manifest") manifest
    IO.FS.writeFile (own / "table") s!"Main\t{dir / "Main.olean"}\t{table.main}\n{proofModule}\t{dir / "KernelProof.olean"}\t{table.proof}\n"
    let a ← ExceptT.mk <| Gate.accept
      { toolchain, lib := ← libDir, manifest := own / "manifest", table := own / "table", fn := table.fn, thm := table.thm } own
    accepted
    let fn := table.fn.toName
    let f := LCNFIngest.mangleDeclName "" fn
    let p := table.program
    if let some why := Gate.programRefusal a fn f p.module (p.fallbacks.map (·.1)) p.stockC then throw why
    -- the mark keeps the optimizer from copying the body into callers; `lower f k` goes in after it
    let marked := { p.module with decls := p.module.decls.map fun d => if d.name == f then { d with «recursive» := true } else d }
    let (closed, receipt) ← BuildExe.classifyFromIngested srcPath marked p.fallbacks .hybrid arch ltoMode
      (unmark := fun m => (Replace.install m f a.k).getD m) (facts := facts)
    if let some why := Gate.closedRefusal f a.k closed then throw why
    let calls := KernelOffer.callers f closed p.stockC
    if calls.isEmpty then throw "install: no call is left"
    let some text := LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr? closed arch | throw "llvm: not lowered"
    if let some why := Gate.textRefusal f closed arch text then throw why
    return {
      module := closed, receipt := { receipt with staticRuntime := p.staticRuntime, rewrites := p.rewrites }, stockC := p.stockC, text
      fields := handover.append [("path", "kernel"), ("decl", f), ("source", toString fn), ("theorem", table.thm),
        ("statement", toString a.statement), ("k", (repr a.k).pretty 1000000), ("calls", toJson calls),
        ("table", Json.mkObj [("Main", table.main), (toString proofModule, table.proof)]),
        ("source_sha256", ← sha256Of srcPath),
        ("lnir0_blake3", ArtifactCache.blake3Str (reprStr (lower f a.k))), ("llvm_blake3", ArtifactCache.blake3Str text)] }
  finally try IO.FS.removeDirAll own catch _ => pure ()

/-! ## The receipts -/

/-- What `build-exe` reports about the replacement: the fields of an installed kernel, or why there is none. -/
abbrev Outcome := Except String (List (String × Json))

/-- Changes whenever the conditions of a replacement do. -/
def policyVersion := "1"

/-- The policy digest of the stage-4 receipt. With a kernel it also stands for the rules of the replacement and for the
    fields of the kernel. Without one the build is that of `--no-kernel`, and so is the digest. -/
def policyDigest (policy : String) : Option Outcome → String
  | some (.ok fields) => ArtifactCache.blake3Str s!"{policy}\nkernel={policyVersion}\n{(Json.mkObj fields).compress}"
  | _ => policy

/-- The field `kernel` of a receipt: the installed kernel, or why there is none. -/
def receiptField (json : String) (fields : List (String × Json)) : String :=
  (json.dropEnd 1).toString ++ s!",\"kernel\":{(Json.mkObj fields).compress}}"

def ordinary (why : String) : List (String × Json) := [("path", "ordinary"), ("reason", why)]

end LeanNative.Driver.KernelRoute
