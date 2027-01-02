import LeanNative.Driver.KernelRoute
import LeanNative.Proofs.Replace.CallersProof

/-! # What `install` leaves to its caller, on the route of `build-exe`

`install` looks at one declaration. That the rest of the program reaches the kernel, and with one word for each
parameter, is checked by the functions below, which are in `ReplaceGate`. `verification/first-kernel/check.py` tests the same on whole programs. -/

namespace LeanNative.Tests.KernelRoute
open Lean LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Replace LeanNative.Driver

/-! ## Callers pass one word for each parameter: `callsWithWords`, and `assembleModule` for LLVM types -/

/-- The module of `sample_run` with one more caller, after `install`. -/
def withCaller (xs : List Nat) (out : LNIRType := i64) (body := LNIR0.Code.call 2 out "l_f" xs (.ret 2)) : Option LNIR0.Module :=
  let caller : LNIR0.Decl :=
    { name := "l_h"
      params := [{ id := 0, ty := i64 }, { id := 1, ty := .obj }, { id := 3, ty := .scalar .usize }]
      retTy := out
      body }
  install (sample wordParam [caller] [i64]) "l_f" divisorK

def assembles (m : Option LNIR0.Module) : Bool := (m.bind (Backend.LLVMLower.assembleModule ·)).isSome

-- `install` takes all of them
#guard [withCaller [0], withCaller [], withCaller [0, 0], withCaller [1], withCaller [0] .obj].all (·.isSome)
#guard assembles (withCaller [0])
-- no argument, one too many, an object in place of the word, an object as the result
#guard [withCaller [], withCaller [0, 0], withCaller [1], withCaller [0] .obj].all (!assembles ·)

def words (m : Option LNIR0.Module) : Bool := m.any (Gate.callsWithWords "l_f" divisorK)

#guard words (withCaller [0])
#guard [withCaller [], withCaller [0, 0], withCaller [1], withCaller [0] .obj].all (!words ·)
-- a `usize` for the word: LLVM has one type for both, so only `callsWithWords` refuses it; so for the result
#guard [withCaller [3], withCaller [0] (.scalar .usize)].all fun m => assembles m && !words m

/-- The call where `x` is bound in another way than as a parameter of the declaration. -/
def callOf (x : Nat) : LNIR0.Code := .call 2 i64 "l_f" [x] (.ret 2)
def usize : LNIRType := .scalar .usize

/-- Does the module with this code of the caller pass, with `more` functions? `assembleModule` takes every one of them: the
    types are the same for LLVM. -/
def passes (body : LNIR0.Code) (more : List LNIR0.Decl := []) (outside : List (String × List LNIRType × LNIRType) := [])
    (out : LNIRType := i64) : Option Bool :=
  let m := (withCaller [] out body).map fun m => { m with decls := m.decls ++ more, externSigs := m.externSigs ++ outside }
  if assembles m then some (words m) else none

/-! Each row is one way to bind a variable or to hand a value on, first with the declared type and then with the other one of
the two that LLVM does not tell apart. The value goes on to a call of `l_f`. -/

-- a parameter of a join point: declared `usize`; declared `i64`, and the jump passes a `usize`
#guard [i64, usize].map (fun ty => passes (.jp 0 [{ id := 5, ty }] (callOf 5) (.jmp 0 [0]))) == [some true, some false]
#guard [0, 3].map (fun x => passes (.jp 0 [{ id := 5, ty := i64 }] (callOf 5) (.jmp 0 [x]))) == [some true, some false]
-- the same from the body of the join point itself, and of an inner one, and with the name of an outer one used again
#guard [5, 3].map (fun x => passes (.jp 0 [{ id := 5, ty := i64 }] (.guard (.nonZero .i64 5) (.jmp 0 [x]) (callOf 5)) (.jmp 0 [0]))) ==
  [some true, some false]
#guard [6, 3].map (fun x => passes (.jp 0 [{ id := 5, ty := i64 }] (callOf 5)
  (.jp 1 [{ id := 6, ty := i64 }] (.jmp 0 [x]) (.jmp 1 [0])))) == [some true, some false]
#guard [0, 3].map (fun x => passes (.jp 0 [{ id := 5, ty := usize }] (.ret 0)
  (.jp 0 [{ id := 5, ty := i64 }] (callOf 5) (.jmp 0 [x])))) == [some true, some false]
-- a constructor field
#guard [.i64, .usize].map (fun t => passes (.cases 1 [.ctorAlt 0 [6] [(5, t)] (callOf 5)] none)) == [some true, some false]
-- a literal and operations: LLVM code is made only where the type is that of the result, but `words` does not rely on it
#guard [i64, usize].map (fun ty => words (withCaller [] (body := .letLit 0 ty (.word .i64 0) (callOf 0)))) == [true, false]
#guard [.i64, .usize].map (fun s => words (withCaller [] (body := .letLit 0 i64 (.word s 0) (callOf 0)))) == [true, false]
#guard [0, 3].map (fun x => words (withCaller [] (body := .letOp 5 i64 .copy [x] (callOf 5)))) == [true, false]
#guard [.i64, .usize].map (fun s => words (withCaller [] (body := .letOp 5 i64 (.zext .i32 s) [0] (callOf 5)))) == [true, false]
#guard [.i64, .usize].map (fun s => words (withCaller [] (body := .letOp 5 i64 (.projScalar 0 s) [1] (callOf 5)))) == [true, false]
-- a field read as `usize` and declared so; the runtime has one function for both types, the `LNIR0` type still differs
#guard [.i64, .usize].map (fun s => passes (.letOp 5 (.scalar s) (.projScalar 0 s) [1] (callOf 5))) == [some true, some false]
-- the argument, the result and the declared result of another function of the module
def other (inTy outTy : LNIRType) (x : Nat := 0) : List LNIR0.Decl :=
  [{ name := "l_o", params := [{ id := 0, ty := inTy }, { id := 3, ty := usize }], retTy := outTy, body := .ret x }]
def viaOther : LNIR0.Code := .call 5 i64 "l_o" [0, 3] (callOf 5)
#guard [other i64 i64, other usize i64 3, other i64 usize, other i64 i64 3].map (passes viaOther ·) ==
  [some true, some false, some false, some false]
-- the caller itself returns something else than it declares
#guard [0, 3].map (fun x => passes (.ret x)) == [some true, some false]
-- a function outside the module and the runtime: the result, then an argument
#guard [i64, usize].map (fun ty => passes (.call 5 i64 "l_e" [0] (callOf 5)) [] [("l_e", [i64], ty)]) == [some true, some false]
#guard [i64, usize].map (fun ty => passes (.call 5 i64 "l_e" [0] (callOf 5)) [] [("l_e", [ty], i64)]) == [some true, some false]
#guard ["uint64_of_nat", "usize_of_nat", "unbox_uint64", "unbox_usize"].map (fun g =>
  passes (.call 5 i64 ("lean_native_rt_" ++ g) [1] (callOf 5))) == [some true, some false, some true, some false]
#guard ["box_uint64", "box_usize", "uint64_to_nat", "usize_to_nat"].map (fun g =>
  passes (.call 5 .obj ("lean_native_rt_" ++ g) [0] (callOf 0))) == [some true, some false, some true, some false]

/-! The four ways of the second review, each with the reason that `kernel-install` gives. -/

/-- The reason for the module with this code of the caller. -/
def why (body : LNIR0.Code) (more : List LNIR0.Decl := []) : Option String := do
  let m ← withCaller [] (body := body)
  let m : LNIR0.Module := { m with decls := m.decls ++ more }
  if assembles (some m) then Gate.closedRefusal "l_f" divisorK m else some "LLVM types"
def noType := some "install: a value without its declared type"
/-- `l_g (p : ty) := l_f p` -/
def helper (ty : LNIRType) : List LNIR0.Decl := [{ name := "l_g", params := [{ id := 0, ty }], retTy := i64, body := callOf 0 }]

-- (a) a jump
#guard [0, 3].map (fun x => why (.jp 0 [{ id := 5, ty := i64 }] (callOf 5) (.jmp 0 [x]))) == [none, noType]
-- (b) a helper that hands its parameter on: called with a `usize`, or declared with one
#guard [(0, i64), (3, i64), (3, usize)].map (fun (x, ty) => why (.call 5 i64 "l_g" [x] (.ret 5)) (helper ty)) == [none, noType, noType]
-- (c) the result of a call
#guard ["unbox_uint64", "unbox_usize"].map (fun g => why (.call 5 i64 ("lean_native_rt_" ++ g) [1] (callOf 5))) == [none, noType]
-- (d) the return of another function: only its own `.ret` is wrong
#guard [0, 3].map (fun x => why viaOther (other i64 i64 x)) == [none, noType]
-- two bindings of one name: the last one counts
#guard passes (.jp 0 [{ id := 5, ty := i64 }, { id := 5, ty := usize }] (callOf 5) (.jmp 0 [0, 3])) != some true
#guard !words (withCaller [] (body := .cases 1 [.ctorAlt 0 [] [(5, .i64), (5, .usize)] (callOf 5)] none))
-- an object, a join point or variable that is not in scope, too few arguments of a jump, an unknown function
#guard !words (withCaller [] (body := .alloc 0 0 [] [] (callOf 0)))
#guard !words (withCaller [] (body := .cases 1 [.ctorAlt 0 [0] [] (callOf 0)] none))
#guard !words (withCaller [] (body := .jmp 0 [0]))
#guard !words (withCaller [] (body := .jp 0 [{ id := 5, ty := i64 }] (.jp 1 [] (.ret 5) (.ret 5)) (.jmp 1 [])))
#guard !words (withCaller [] (body := .jp 0 [{ id := 5, ty := i64 }] (.ret 5) (.jmp 0 [])))
#guard !words (withCaller [] (body := .jp 0 [{ id := 5, ty := i64 }] (.ret 5) (callOf 5)))
#guard !words (withCaller [] (body := .call 5 i64 "l_unknown" [0] (callOf 5)))
-- a call is found in each branch
#guard !words (withCaller [] (body := .cases 1 [.ctorAlt 0 [] [] (callOf 0), .litAlt .unit (callOf 3)] none))
#guard !words (withCaller [] (body := .cases 1 [] (some (callOf 3))))
#guard !words (withCaller [] (body := .guard (.constBool true) (callOf 0) (callOf 3)))

-- no function of the runtime with an `i64` for LLVM is left without one of the two types
#guard Backend.RuntimeAbi.allRuntimeShimAbis.all fun s => (Gate.runtimeSig? s.symbol).isSome

/-! ## Stock C loses the old function -/

/-- As `EmitC` prints it: the function, its boxed form, a constant that the initializer computes with it. -/
def stockC : String := "LEAN_EXPORT uint64_t l_f(uint64_t x_1){
_start:
{
return x_1;
}
}
LEAN_EXPORT lean_object* l_f___boxed(lean_object* x_1){
_start:
{
return lean_box_uint64(l_f(lean_unbox_uint64(x_1)));
}
}
LEAN_EXPORT lean_object* initialize_Main(uint8_t builtin) {
l_c = l_f(5);
}"

#guard (stockC.splitOn "\n").filterMap BuildExe.extractExportedDefSym? == ["l_f", "l_f___boxed", "initialize_Main"]
-- a prototype is left: the boxed form and the initializer call the symbol that the native module defines
#guard BuildExe.stripOverriddenCDefs stockC ["l_f"] ==
  "LEAN_EXPORT uint64_t l_f(uint64_t x_1);\n" ++ String.intercalate "\n" ((stockC.splitOn "\n").drop 6)

/-! ## Names -/

def accepted (names : Array Name := #[]) (cNames : Array (String × Name) := #[]) (patterns : Array Name := #[]) :
    Gate.Accepted := { k := divisorK, statement := .const `True [], names, cNames, patterns }

def refusal (a : Gate.Accepted) (fn : Name := `f) (f : String := "l_f") : Option String :=
  Gate.nameRefusal a fn f (sample wordParam [] [i64])

#guard refusal (accepted #[`f, `run]) == none
#guard refusal accepted `main "_lean_main" == some "name: reserved"
#guard refusal accepted `lean_native_rt_dec "lean_native_rt_dec" == some "name: reserved"
#guard refusal accepted `ln_pool_sumsq "ln_pool_sumsq" == some "name: reserved"
#guard refusal accepted `f._boxed "l_f___boxed" == some "name: reserved"
#guard refusal (accepted (cNames := #[("my_f", `f)])) == some "name: an export or extern has the symbol of a declaration"
#guard refusal (accepted (cNames := #[("l_f", `h)])) == some "name: an export or extern has the symbol of a declaration"
#guard refusal (accepted (patterns := #[`h])) == some "name: an extern with a C pattern"

-- a function of the program that has the name of a runtime function gets another symbol
#guard LCNFIngest.mangleDeclName "" `lean_native_rt_dec == "l_lean__native__rt__dec"
#guard Backend.RuntimeAbi.allRuntimeShimAbis.all fun s => !s.symbol.startsWith "l_"

/-- The functions that a C file defines, by the lines that start with a type and end with `{`. -/
def defined (c : String) : List String :=
  (c.splitOn "\n").filterMap fun l =>
    if l.startsWith " " || l.startsWith "/" || l.startsWith "#" || !l.contains '(' then none
    else ((l.splitOn "(").head!.splitOn " ").getLast?.map fun s => (s.dropWhile (· == '*')).toString

run_cmd
  let names := defined (← IO.FS.readFile "runtime/lean_native_rt.c") ++
    defined (← IO.FS.readFile "runtime/lean_native_par_rt.c")
  for n in ["lean_native_rt_dec", "ln_pool_sumsq", "ln_pool_eqwork", "ln_eqwork_chunk"] do
    unless names.contains n do throwError "{n} is not found: {names}"
  if let some n := names.find? (·.startsWith "l_") then throwError "the runtime defines {n}"

/-! ## The digest of the stage-4 receipt: another one for each kernel, and the present one for a build without -/

def digestOf := KernelRoute.policyDigest "policy"

#guard digestOf none == "policy" && digestOf (some (.error "calls")) == "policy"
#guard digestOf (some (.ok [("k", "1")])) != "policy" && digestOf (some (.ok [("k", "1")])) != digestOf (some (.ok [("k", "2")]))

/-- The summary of an emitted receipt has the fields of the kernel, and a signature over it does not hold for others. -/
def emitted (kernel : List (String × Json)) : IO ArtifactCache.Stage4Receipt := do
  let dir ← IO.FS.createTempDir
  try ArtifactCache.emitStage4Receipt "t" "p" default {} (cacheDirOverride? := some dir) (kernel := kernel)
  finally IO.FS.removeDirAll dir

run_cmd
  let kernelOf (r : ArtifactCache.Stage4Receipt) := ((Json.parse r.summaryJson).bind (·.getObjVal? "kernel")).toOption
  let (bare, one, two) := (← emitted [], ← emitted [("k", "1")], ← emitted [("k", "2")])
  unless (kernelOf bare).isNone && kernelOf one == some (Json.mkObj [("k", "1")]) do throwError "the kernel is not in the summary"
  unless one.signingPayload != two.signingPayload && one.signingPayload != bare.signingPayload do throwError "not signed"

/-! ## The mark of `kernel-install`, and the directory for the outputs -/

run_cmd Elab.Command.liftCoreM do
  let dir ← IO.FS.createTempDir
  try
    let file := (dir / "program").toString
    let ended (code : UInt32) : Except IO.Error IO.Process.Output := .ok { exitCode := code, stdout := "out", stderr := "said\n" }
    let none' : Except IO.Error IO.Process.Output := .error (.userError "no output")
    let kind (d : System.FilePath) (e := ended 0) (stopped : Option String := none) : CoreM String := do
      match ← (KernelRoute.outcome d file stopped e).toBaseIO with
      | .ok (.ok (.ok o)) => return s!"installed {o.exitCode} {o.stdout} {o.stderr.replace dir.toString ""}"
      | .ok (.ok (.error e)) => return s!"error of the build: {(toString e).replace dir.toString ""}"
      | .ok (.error why) => return s!"ordinary build: {why}"
      | .error _ => return "ordinary build after an error"
    let want (what expected : String) := unless what.startsWith expected do throwError "{what}, not {expected}"
    want (← kind dir) "ordinary build: kernel-install failed: exit code 0"
    want (← kind dir (ended 139)) "ordinary build: kernel-install failed: exit code 139"
    want (← kind dir none') "ordinary build after an error"
    want (← kind dir none' (some "limit: x")) "ordinary build: limit: x"
    IO.FS.writeFile (dir / KernelRoute.refusalFile) "no"
    want (← kind dir) "ordinary build: no"
    -- a lookup that fails for another reason than a missing file: `pathExists` says `false` here too
    if ← (dir / KernelRoute.refusalFile / KernelRoute.doneFile).pathExists then throwError "a file below a file"
    want (← kind (dir / KernelRoute.refusalFile)) "error of the build"
    want (← kind (dir / KernelRoute.refusalFile) none') "error of the build"
    -- the mark has to be a digest, and that of the program in place. With an error of its own 2 need not have moved it
    let mark := IO.FS.writeFile (dir / KernelRoute.doneFile)
    IO.FS.writeFile file "program"
    let digest ← Par.sha256Of file
    for text in ["", (digest.dropEnd 1).toString, digest.toUpper, digest ++ "\n"] do
      mark text
      want (← kind dir) "error of the build: [lean-native] the mark of kernel-install is damaged"
    mark digest
    want (← kind dir) "installed 0 out said\n"
    want (← kind dir (ended 1)) "installed 1 out said\n"
    want (← kind dir (ended 137)) "installed 137 out said\n[lean-native] kernel-install ended with exit code 137 after its mark\n"
    want (← kind dir none') "error of the build: no output"
    IO.FS.writeFile file "another"
    want (← kind dir) "error of the build: [lean-native] /program is not the program that kernel-install linked"
    want (← kind dir (ended 1)) "installed 1 out said\n[lean-native] /program is not the program that kernel-install linked"
    IO.FS.removeFile file
    want (← kind dir) "error of the build: [lean-native] /program is missing"
    -- a directory that was there before is neither used nor removed; a new one is removed, also after an error
    let stage := dir / "stage"
    let tried (act : CoreM Unit) : CoreM Bool := try KernelRoute.withStage stage act; pure true catch _ => pure false
    IO.FS.createDir stage
    IO.FS.writeFile (stage / "mine") ""
    if ← tried (pure ()) then throwError "used"
    unless ← (stage / "mine").pathExists do throwError "removed"
    IO.FS.removeDirAll stage
    for (act, ok) in [((pure () : CoreM Unit), true), (throwError "x", false)] do
      let here : CoreM Unit := do
        unless ← stage.pathExists do throwError "not created"
        IO.FS.writeFile (dir / "ran") ""
        act
      unless (← tried here) == ok && (← (dir / "ran").pathExists) && !(← stage.pathExists) do throwError "stage"
      IO.FS.removeFile (dir / "ran")
  finally IO.FS.removeDirAll dir

/-! ## The permit, and the limits -/

/-- Runs `act` in a new directory. -/
def within {α} (act : System.FilePath → IO α) : IO α := do
  let dir ← IO.FS.createTempDir
  try act dir finally IO.FS.removeDirAll dir

def fails (act : IO Unit) : IO Bool := do return (← act.toBaseIO) matches .error _

-- the mark is made once, not without the permit, and not after it was taken away; no file is made instead
run_cmd
  within fun dir => do
    let ensure (b : Bool) (what : String) := unless b do throw (IO.userError what)
    ensure (← fails (KernelRoute.begin dir "a")) "a mark without a permit"
    ensure (← dir.readDir).isEmpty "a file without a permit"
    IO.FS.writeFile (dir / KernelRoute.permitFile) ""
    KernelRoute.begin dir "a"
    ensure ((← IO.FS.readFile (dir / KernelRoute.doneFile)) == "a") "another mark"
    ensure (← fails (KernelRoute.begin dir "b")) "two marks"
    ensure (!(← KernelRoute.revoke dir)) "taken away after the mark"
    ensure ((← IO.FS.readFile (dir / KernelRoute.doneFile)) == "a") "the mark was changed"
  within fun dir => do
    let ensure (b : Bool) (what : String) := unless b do throw (IO.userError what)
    IO.FS.writeFile (dir / KernelRoute.permitFile) ""
    ensure (← KernelRoute.revoke dir) "not taken away"
    ensure (← fails (KernelRoute.begin dir "a")) "a mark after the permit was taken away"
    ensure (!(← (dir / KernelRoute.doneFile).pathExists)) "a mark"

-- both at once, many times: one of them wins, never both and never none
run_cmd
  for _ in [0:300] do
    within fun dir => do
      IO.FS.writeFile (dir / KernelRoute.permitFile) ""
      let mark ← IO.asTask (prio := .dedicated) (KernelRoute.begin dir "a")
      let revoked ← KernelRoute.revoke dir
      let marked := (← IO.wait mark) matches .ok _
      unless marked != revoked && marked == (← (dir / KernelRoute.doneFile).pathExists) do
        throw (IO.userError s!"marked {marked}, taken away {revoked}")

/-- What every limit says besides where the processes cannot be listed. -/
def unlisted : IO String := do
  return if (← KernelRoute.lister?).isSome then "" else "; memory was not limited, for the processes cannot be listed"

/-- `sh` in place of `kernel-install`, with `dir` as `$1`. -/
def shell (script : String) (gate link : KernelRoute.Limit := { seconds := 60, mib := 4096 })
    (probe : System.FilePath → KernelRoute.Probe := fun _ => {}) : IO (String × Bool) :=
  within fun dir => do
    let (stopped, out) ← KernelRoute.supervise dir { gate, link } { cmd := "sh", args := #["-c", script, "sh", dir.toString] }
      (probe dir)
    let out ← IO.ofExcept out
    return (stopped.getD s!"{out.exitCode} {out.stdout}{out.stderr}", ← (dir / KernelRoute.doneFile).pathExists)

run_cmd
  let none' : KernelRoute.Limit := { seconds := 0, mib := 4096 }
  let more ← unlisted
  for (got, want) in [
      (← shell "echo a; echo b >&2; exit 3", "3 a\nb\n", false),
      (← shell "kill -9 $$", "137 ", false),
      (← shell "sleep 100" (gate := none'), "limit: the gate took more than 0 s" ++ more, false),
      -- only the limit of its own part holds
      (← shell ": > $1/accepted; sleep 100" (link := none'), "limit: the link took more than 0 s" ++ more, false)] do
    unless got == want do throwError "{got}, not {want}"
  -- a process left behind holds the output open; it is ended, so its text does not come
  if (← KernelRoute.lister?).isSome then
    let (got, _) ← shell "(sleep 100; echo late) & echo early"
    unless got == "0 early\n" do throwError "{got}"

-- no limit after the mark: the clock here is far beyond every limit as soon as the mark is there
run_cmd
  let probe (dir : System.FilePath) : KernelRoute.Probe := { clock := do
    return (← IO.monoMsNow) + if ← (dir / KernelRoute.doneFile).pathExists then 10 ^ 9 else 0 }
  let wide : KernelRoute.Limit := { seconds := 600, mib := 4096 }
  let (got, marked) ← shell "sleep 0.2; mv $1/permit $1/installed; sleep 0.3; echo late" wide wide probe
  unless got == "0 late\n" && marked do throwError "{got}"

-- both ways to list the processes show this one and its memory. `ps` need not be there where `/proc` is, and a system
-- may have neither: then `supervise` has no list
run_cmd
  let self := (← IO.Process.getPID).toNat
  let proc ← System.FilePath.pathExists "/proc/self/stat"
  let ps := (← KernelRoute.procsOfPs.toBaseIO).toOption.getD #[]
  unless ps.isEmpty || ps.any (·.1 == self) do throwError "a list without this process"
  if proc then
    let some (_, group, _) := (← KernelRoute.procsOfProc 0).find? (·.1 == self) | throwError "a list without this process"
    unless (← KernelRoute.procsOfProc group).any (fun p => p.1 == self && p.2.2.any (· > 1000)) do throwError "no memory"
  unless (← KernelRoute.lister?).isSome == (proc || !ps.isEmpty) do throwError "the list of `supervise`"

/-! ## The memory of a process -/

-- as the kernel writes it: eight places, so from 10000000 kB on no blank is before the number
run_cmd
  let pad (n : Nat) := "".pushn ' ' (8 - (toString n).length) ++ toString n
  let status (rss swap : Nat) := s!"Name:\tx y\nVmPeak:\t 99 kB\nVmRSS:\t{pad rss} kB\nVmSwap:\t{pad swap} kB\nThreads:\t1\n"
  for (rss, swap) in [(5, 0), (1234567, 7), (12139080, 1), (123456789, 10000000)] do
    unless KernelRoute.kibOfStatus (status rss swap) == some (rss + swap) do
      throwError "{rss} and {swap} kB read as {KernelRoute.kibOfStatus (status rss swap)}"
  for bad in ["VmRSS:\t?? kB\n", "VmRSS:\t12\n", "VmRSS:\t12 MB\n", "VmRSS:\t12 kB\nVmSwap:\n"] do
    unless KernelRoute.kibOfStatus bad == none do throwError "read: {bad}"
  -- a thread of the kernel has no such line
  unless KernelRoute.kibOfStatus "Name:\tx\n" == some 0 do throwError "no memory"
  -- `ps` with a size that is no number: the process is listed, its memory is not known
  unless KernelRoute.procsOfPsText "  7  5  ?  S\n  8  5  12  R\n" == #[(7, 5, none), (8, 5, some 12)] do
    throwError "ps: {KernelRoute.procsOfPsText "  7  5  ?  S\n  8  5  12  R\n"}"

-- a process that is there stays in the list when its `status` cannot be read; one without `stat` has ended
run_cmd
  within fun dir => do
    for (pid, stat, status) in [(7, "7 (a ) b) S 1 5 5 0", none), (8, "8 (c) R 1 5 5 0", some "VmRSS:\t 12 kB\n"),
        (9, "9 (d) S 1 6 6 0", none), (10, "", some "VmRSS:\t 12 kB\n")] do
      let dir := dir / toString pid
      IO.FS.createDir dir
      if stat != "" then IO.FS.writeFile (dir / "stat") stat
      if let some status := status then IO.FS.writeFile (dir / "status") status
    let found := (← KernelRoute.procsOfProc 5 dir).qsort (·.1 < ·.1)
    unless found == #[(7, 5, none), (8, 5, some 12), (9, 6, some 0)] do throw (IO.userError s!"{found}")
    -- a `stat` that is there and cannot be read: the process may live, so there is no list
    IO.FS.createDirAll (dir / "11" / "stat")
    unless ← fails (discard <| KernelRoute.procsOfProc 5 dir) do throw (IO.userError "a list without a process that is there")

-- a `ps` that fails has not shown that there is no process
run_cmd
  unless ← fails (discard <| KernelRoute.procsOfPs "false") do throwError "the status of `ps` is not looked at"

-- a list that fails after a finished `kernel-install` does not make its success an error
run_cmd
  let probe (_ : System.FilePath) : KernelRoute.Probe := { lister := pure (some fun _ => throw (.userError "no list")) }
  let (got, marked) ← shell "mv $1/permit $1/installed; echo done" (probe := probe)
  unless got == "0 done\n" && marked do throwError "{got}"

-- a memory that cannot be read is said with the limit; the rest of the group still counts
run_cmd
  let list : Nat → IO (Array (Option Nat)) := fun group => do
    let members := (← KernelRoute.procsOfProc group).filter (·.2.1 == group)
    return if members.isEmpty then #[] else #[none, some 4096]
  if ← System.FilePath.pathExists "/proc/self/stat" then
    let (got, _) ← shell "sleep 100" (gate := { seconds := 60, mib := 1 }) (probe := fun _ => { lister := pure (some list) })
    unless got == "limit: the gate took more than 1 MiB; the memory of a process could not be read" do throwError "{got}"

-- the gate accepts while the memory is read: what is read then is held against the limit of the link
run_cmd
  let probe (dir : System.FilePath) : KernelRoute.Probe := { lister := pure <| some fun group => do
    if (← KernelRoute.procsOfProc group).any (·.2.1 == group) then
      IO.FS.writeFile (dir / KernelRoute.acceptedFile) ""
      return #[some (9 * 1024 * 1024)]
    else return #[] }
  if ← System.FilePath.pathExists "/proc/self/stat" then
    let (got, _) ← shell "sleep 1; echo ok" (gate := ({} : KernelRoute.Limits).gate) (link := ({} : KernelRoute.Limits).link) (probe := probe)
    unless got == "0 ok\n" do throwError "{got}"

/-! ## The end of a group -/

/-- Whether the process `pid` is there and has not ended. -/
def living (pid : Nat) : IO Bool := do
  let procs ← if ← System.FilePath.pathExists "/proc/self/stat" then KernelRoute.procsOfProc 0 else KernelRoute.procsOfPs
  return procs.any (·.1 == pid)

/-- Polls until `pid` has ended, for half a minute by the clock: the processes that must not live on would end by themselves
    after 100 seconds, and a look at all processes can take longer than the pause. -/
def ends (pid : Nat) : IO Bool := do
  let start ← IO.monoMsNow
  while (← IO.monoMsNow) < start + 30000 do
    unless ← living pid do return true
    IO.sleep 10
  return false

/-- Runs `act` with a process in a group of its own and a process below it, which would live on. -/
def withGroup {α} (act : (leader below : Nat) → IO α) : IO α := do
  let child ← IO.Process.spawn { cmd := "sh", args := #["-c", "sleep 100 >/dev/null 2>&1 & echo $!; wait"]
                                 stdin := .null, stdout := .piped, setsid := true }
  let some below := (← child.stdout.getLine).trimAscii.toString.toNat? | throw (.userError "no process below")
  try act child.pid.toNat below
  finally
    try child.kill catch _ => pure ()
    let _ ← child.wait

def shells : IO (List (Array String)) := do
  [#["busybox", "sh"], #["dash"], #["bash"], #["sh"]].filterM fun shell => do
    let out ← (IO.Process.output { cmd := shell[0]!, args := shell.extract 1 shell.size ++ #["-c", "exit 7"] }).toBaseIO
    return out matches .ok { exitCode := 7, .. }

-- every shell that this system has ends the whole group, and a status that says otherwise is not lost
run_cmd
  if (← KernelRoute.lister?).isSome then for shell in ← shells do
    withGroup fun leader below => do
      if let some why ← KernelRoute.killGroup leader shell then throw (IO.userError s!"{shell}: {why}")
      unless ← ends below do throw (IO.userError s!"{shell}: the process below lives on")
  if (← KernelRoute.killGroup 1999999999 #["false"]).isNone then throwError "the status of the shell is not looked at"

-- no signal unless the process leads the group
run_cmd
  if (← KernelRoute.lister?).isSome then withGroup fun leader below => do
    for group in [some (leader + 1), none] do
      if (← KernelRoute.endGroup leader group).isNone then
        throw (IO.userError s!"a signal, with group {group} of {leader}")
    IO.sleep 100
    unless ← living below do throw (IO.userError "the group of another was ended")

/-! ## Signals without a list of processes, and a mark that cannot be taken away -/

/-- Runs `supervise` without a list, or with a list that fails, over a command that leaves a process behind. Whether that
    process still lives, and that standard error says it. -/
def leftBehind (lister : IO (Option (Nat → IO (Array (Option Nat))))) : IO Bool :=
  within fun dir => do
    let script := "sleep 100 >/dev/null 2>&1 & echo $! > $1/pid; exit 0"
    let (said, _) ← IO.FS.withIsolatedStreams (isolateStderr := true)
      (KernelRoute.supervise dir {} { cmd := "sh", args := #["-c", script, "sh", dir.toString] } { lister }).toBaseIO
    if (said.splitOn "what kernel-install left behind").length != 2 then throw (.userError s!"not said: {said}")
    let some pid := (← IO.FS.readFile (dir / "pid")).trimAscii.toString.toNat? | throw (.userError "no process")
    IO.sleep 100
    let alive ← living pid
    if alive then let _ ← IO.Process.output { cmd := "sh", args := #["-c", "kill -KILL $1", "sh", toString pid] }
    return alive

-- after the leader was collected its number can be another's: without a list no signal is sent
run_cmd
  if (← KernelRoute.lister?).isSome then unless ← leftBehind (pure none) do throwError "a signal without a list"

run_cmd
  if (← KernelRoute.lister?).isSome then unless ← leftBehind (pure (some fun _ => throw (.userError "no list"))) do
    throwError "a signal without a list, after an error"

-- two looks that find nothing count only in a row: here an error is between them, and the third look finds the process
run_cmd
  if ← System.FilePath.pathExists "/proc/self/stat" then
    let looks ← IO.mkRef 0
    let list : Nat → IO (Array (Option Nat)) := fun group => do
      looks.modify (· + 1)
      match ← looks.get with
      | 1 => return #[]
      | 2 => throw (.userError "no list")
      | 3 => return #[]
      | _ => return ((← KernelRoute.procsOfProc group).filter (·.2.1 == group)).map (·.2.2)
    within fun dir => do
      let script := "sleep 100 >/dev/null 2>&1 & echo $! > $1/pid; mv $1/permit $1/installed"
      -- no look before the mark, for that one would count
      let clock : IO Nat := pure 0
      IO.FS.writeFile (dir / KernelRoute.doneFile) ""
      discard <| KernelRoute.supervise dir {} { cmd := "sh", args := #["-c", script, "sh", dir.toString] } { lister := pure (some list), clock }
      let some pid := (← IO.FS.readFile (dir / "pid")).trimAscii.toString.toNat? | throw (.userError "no process")
      unless ← ends pid do throw (IO.userError "two looks with an error between them count as two in a row")

-- a rename of the permit that fails for another reason than its absence: the mark can still come
run_cmd
  within fun dir => do
    let ensure (b : Bool) (what : String) := unless b do throw (IO.userError what)
    IO.FS.writeFile (dir / KernelRoute.permitFile) ""
    IO.FS.createDir (dir / KernelRoute.revokedFile)
    IO.FS.writeFile (dir / KernelRoute.revokedFile / "x") ""
    ensure (!(← KernelRoute.revoke dir)) "the permit is there, and no mark shall come"
    KernelRoute.begin dir "a"

-- the limit holds also when the permit cannot be taken away
run_cmd
  let (got, marked) ← within fun dir => do
    IO.FS.createDir (dir / KernelRoute.revokedFile)
    IO.FS.writeFile (dir / KernelRoute.revokedFile / "x") ""
    let (stopped, _) ← KernelRoute.supervise dir { gate := { seconds := 0, mib := 4096 } } { cmd := "sleep", args := #["100"] }
    return (stopped, ← (dir / KernelRoute.doneFile).pathExists)
  unless got == some ("limit: the gate took more than 0 s" ++ (← unlisted)) && !marked do throwError "{got}"

end LeanNative.Tests.KernelRoute
