import LeanNative.Driver.KernelRoute
import LeanNative.Proofs.Replace.InstallProof

/-! # What `install` leaves to its caller, on the route of `build-exe`

`install` looks at one declaration. That the rest of the program reaches the kernel, and with one word for each
parameter, is checked by the functions below. `verification/first-kernel/check.py` tests the same on whole programs. -/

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

def words (m : Option LNIR0.Module) : Bool := m.any (KernelRoute.callsWithWords "l_f" divisorK)

#guard words (withCaller [0])
#guard [withCaller [], withCaller [0, 0], withCaller [1], withCaller [0] .obj].all (!words ·)
-- a `usize` for the word: LLVM has one type for both, so only `callsWithWords` refuses it; so for the result
#guard [withCaller [3], withCaller [0] (.scalar .usize)].all fun m => assembles m && !words m

/-- The call where `x` is bound in another way than as a parameter of the declaration. -/
def callOf (x : Nat) : LNIR0.Code := .call 2 i64 "l_f" [x] (.ret 2)
def usize : LNIRType := .scalar .usize

-- the type is that of the nearest binding: a parameter of a join point, a field, a literal, an operation, an object
#guard [i64, usize].map (fun ty => words (withCaller [] (body := .jp 0 [{ id := 5, ty }] (callOf 5) (.jmp 0 [0])))) == [true, false]
#guard [.i64, .usize].map (fun t => words (withCaller [] (body := .cases 1 [.ctorAlt 0 [6] [(5, t)] (callOf 5)] none))) == [true, false]
#guard [i64, usize].map (fun ty => words (withCaller [] (body := .letLit 0 ty .unit (callOf 0)))) == [true, false]
#guard [i64, usize].map (fun ty => words (withCaller [] (body := .letOp 0 ty .copy [3] (callOf 0)))) == [true, false]
#guard !words (withCaller [] (body := .alloc 0 0 [] [] (callOf 0)))
#guard !words (withCaller [] (body := .cases 1 [.ctorAlt 0 [0] [] (callOf 0)] none))
-- a call is found in each branch, and a variable that is not in scope is refused
#guard !words (withCaller [] (body := .cases 1 [.ctorAlt 0 [] [] (callOf 0), .litAlt .unit (callOf 3)] none))
#guard !words (withCaller [] (body := .cases 1 [] (some (callOf 3))))
#guard !words (withCaller [] (body := .guard (.constBool true) (callOf 0) (callOf 3)))
#guard !words (withCaller [] (body := .jp 0 [{ id := 5, ty := i64 }] (.ret 5) (callOf 5)))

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
  KernelRoute.nameRefusal a fn f (sample wordParam [] [i64])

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

end LeanNative.Tests.KernelRoute
