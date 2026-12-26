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
    let ended : Except IO.Error IO.Process.Output := .ok { exitCode := 0, stdout := "out", stderr := "" }
    let kind (d : System.FilePath) (e := ended) : CoreM String := do
      match ← (KernelRoute.outcome d e).toBaseIO with
      | .ok (.ok (.ok o)) => return s!"installed {o.stdout}"
      | .ok (.ok (.error _)) => return "error of the build"
      | .ok (.error why) => return s!"ordinary build: {why}"
      | .error _ => return "ordinary build after an error"
    let want (what expected : String) := unless what == expected do throwError "{what}, not {expected}"
    want (← kind dir) "ordinary build: kernel-install failed"
    want (← kind dir (.error (.userError "no output"))) "ordinary build after an error"
    IO.FS.writeFile (dir / KernelRoute.refusalFile) "no"
    want (← kind dir) "ordinary build: no"
    -- a lookup that fails for another reason than a missing file: `pathExists` says `false` here too
    if ← (dir / KernelRoute.refusalFile / KernelRoute.doneFile).pathExists then throwError "a file below a file"
    want (← kind (dir / KernelRoute.refusalFile)) "error of the build"
    want (← kind (dir / KernelRoute.refusalFile) (.error (.userError "no output"))) "error of the build"
    IO.FS.writeFile (dir / KernelRoute.doneFile) ""
    want (← kind dir) "installed out"
    want (← kind dir (.error (.userError "no output"))) "error of the build"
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

end LeanNative.Tests.KernelRoute
