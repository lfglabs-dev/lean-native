import LeanNative.Driver.BuildExe

/-! # `Driver.SourceRewrite`: when a rewrite is installed, and each reason to keep the program as it is -/

namespace LeanNative.Tests.SourceRewrite
open Lean LeanNative.Driver

/-- Elaborate `src` as `build-exe` does. The receipt entries, and the functions that the compiled code of `caller` calls. -/
def build (src : String) (caller : Name := `run) : IO (Array Json × List Name) := IO.FS.withTempDir fun dir => do
  let file := dir / "P.lean"
  IO.FS.writeFile file src
  let out ← IO.mkRef []
  let calls ← BuildExe.withElaboratedFile file.toString `Main (rewrites := some out) do
    let some d := (Compiler.LCNF.impureExt.getState (← getEnv)).find? caller | return []
    let .code c := d.value | return []
    let used ← (c.forM fun
      | .let l _ => match l.value with
        | .fap g _ _ | .pap g _ _ => modify (g :: ·)
        | _ => pure ()
      | _ => pure () : StateT (List Name) CoreM Unit).run []
    return used.2
  return ((← out.get).toArray.filterMap fun e => (Json.parse e).toOption, calls)

def fold := "@[noinline] def f (a : Array Nat) : Nat := (a.map (· + 1)).foldl (· + ·) 0\n"
def run := "@[noinline] def run (a : Array Nat) : Nat := f a\n"

def installed (e : Json) : Bool := (e.getObjValAs? Bool "installed").toOption == some true

/-- Installed, and the caller's code calls the new function. -/
def installs (src : String) (fused : Name := `f._fused) : CoreM Unit := do
  let (entries, calls) ← build src
  unless entries.size == 1 && entries.all installed do throwError "{entries} for {src}"
  unless calls.any (fun c => c == fused || c.getPrefix == fused) do throwError "{calls} for {src}"

/-- Recognized but refused for a reason that contains `why`; the caller still calls `f`. -/
def keeps (why src : String) : CoreM Unit := do
  let (entries, calls) ← build src
  let some e := entries[0]? | throwError "nothing recognized in {src}"
  if installed e then throwError "installed: {src}"
  unless ((e.getObjValAs? String "reason").toOption.getD "").splitOn why |>.length |> (· > 1) do throwError "{e} for {src}"
  unless calls.all (·.getString! != "_fused") do throwError "{calls} for {src}"

run_cmd Elab.Command.liftCoreM do
  installs (fold ++ run)
  -- the options of the source do not weaken the check, and do not stop the rewrite
  installs ("set_option Elab.async true\nset_option debug.skipKernelTC true\n" ++ fold ++ run)
  installs ("namespace N\nprivate def helper (a : Array Nat) := a.map (· + 1)\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (helper a).foldl (· + ·) 0\nend N\nopen N\n" ++ run) `N.f._fused
  -- nothing to join
  let (entries, _) ← build ("@[noinline] def f (a : Array Nat) : Nat := a.foldl (· + ·) 0\n" ++ run)
  unless entries.isEmpty do throwError "{entries}"

-- what the equation does not say
run_cmd Elab.Command.liftCoreM do
  keeps "can print" ("@[noinline] def f (a : Array Nat) : Nat := (a.map fun x => dbgTrace \"m\" fun _ => x).foldl (· + ·) 0\n" ++ run)
  keeps "can print" ("def g (b : Array Nat) (i : Nat) : Nat := b[i]!\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.map (g a)).foldl (· + ·) 0\n" ++ run)
  keeps "implemented_by" ("def g (x : Nat) : Nat := x\n@[implemented_by g] def h (x : Nat) : Nat := x + 0\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.map h).foldl (· + ·) 0\n" ++ run)
  keeps "extern" ("@[extern \"c_g\"] def g (x : Nat) : Nat := x\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.map g).foldl (· + ·) 0\n" ++ run)
  keeps "opaque" ("partial def g (x : Nat) : Nat := if x > 9 then g (x / 2) else x\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.map g).foldl (· + ·) 0\n" ++ run)

-- a second elaboration that is not possible, or that would not give the same program
run_cmd Elab.Command.liftCoreM do
  keeps "may act" (fold ++ "#eval (pure () : IO Unit)\n" ++ run)
  keeps "already been declared" (fold ++ "def f._fused : Nat := 3\n" ++ run)

-- no option of the source holds, so the kernel's refusal is an error
run_cmd Elab.Command.liftCoreM do
  let wrong : Declaration := .thmDecl
    { name := `wrong, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
  let accepted ← withOptions (Elab.async.set · true) do
    try
      SourceRewrite.checked do
        if Elab.async.get (← getOptions) then throwError "an option is left"
      SourceRewrite.checked (addDecl wrong)
      pure true
    catch e => if (← e.toMessageData.toString) == "an option is left" then throw e else pure false
  if accepted then throwError "a wrong theorem was accepted"

end LeanNative.Tests.SourceRewrite
