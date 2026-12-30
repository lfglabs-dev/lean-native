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
  unless calls.any (fused.isPrefixOf ·) do throwError "{calls} for {src}"

/-- Recognized but refused for a reason that contains `why`; the caller still calls `f`. -/
def keeps (why src : String) : CoreM Unit := do
  let (entries, calls) ← build src
  let some e := entries[0]? | throwError "nothing recognized in {src}"
  if installed e then throwError "installed: {src}"
  unless ((e.getObjValAs? String "reason").toOption.getD "").splitOn why |>.length |> (· > 1) do throwError "{e} for {src}"
  unless calls.all (fun c => !(toString c).contains "_fused") do throwError "{calls} for {src}"

/-- What the program `src` prints, built with rewrites and without: the messages of its last command `#eval`. -/
unsafe def printsUnsafe (src : String) : IO (String × String) := do
  enableInitializersExecution
  let text (log : MessageLog) := return "\n".intercalate (← log.toList.mapM (·.data.toString))
  let (_, new, _) ← SourceRewrite.loop src "P.lean" `Main {}
  enableInitializersExecution
  let (header, state, messages) ← Parser.parseHeader (Parser.mkInputContext src "P.lean")
  let (env, messages) ← Elab.processHeader header {} messages (Parser.mkInputContext src "P.lean")
  let old ← Elab.IO.processCommands (Parser.mkInputContext src "P.lean") state (Elab.Command.mkState env messages {})
  return (← text new, ← text old.commandState.messages)

@[implemented_by printsUnsafe] opaque prints (src : String) : IO (String × String)

/-- Refused for a reason that contains `why`, and the output of `#eval show_` is as without rewrites. -/
def same (why src : String) : CoreM Unit := do
  keeps why (src ++ run)
  let (new, old) ← prints (src ++ "#eval f' #[3, 4]\n")
  unless new == old && new != "" do throwError "{new} is not {old} for {src}"

run_cmd Elab.Command.liftCoreM do
  installs (fold ++ run)
  -- the options of the source do not weaken the check, and do not stop the rewrite
  installs ("set_option Elab.async true\nset_option debug.skipKernelTC true\n" ++ fold ++ run)
  installs ("namespace N\nprivate def helper (a : Array Nat) := a.map (· + 1)\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (helper a).foldl (· + ·) 0\nend N\nopen N\n" ++ run) `N.f._fused
  -- commands with effects are no obstacle, each runs once; and the source may use the name
  installs (fold ++ "#eval (pure () : IO Unit)\ndef f._fused : Nat := 3\n" ++ run)
  -- an operator may do what it likes: its calls keep their order
  installs ("@[noinline] def f (a : Array Nat) : Nat := (a.map (· + 1)).foldl (fun s x => dbgTrace \"op\" fun _ => s + x) 0\n" ++ run)
  -- nothing to join
  let (entries, _) ← build ("@[noinline] def f (a : Array Nat) : Nat := a.foldl (· + ·) 0\n" ++ run)
  unless entries.isEmpty do throwError "{entries}"

-- what the equation does not say
run_cmd Elab.Command.liftCoreM do
  keeps "dbgTrace" ("@[noinline] def f (a : Array Nat) : Nat := (a.map fun x => dbgTrace \"m\" fun _ => x).foldl (· + ·) 0\n" ++ run)
  keeps "Array.get!Internal" ("def g (b : Array Nat) (i : Nat) : Nat := b[i]!\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.map (g a)).foldl (· + ·) 0\n" ++ run)
  keeps "implemented_by" ("def g (x : Nat) : Nat := x\n@[implemented_by g] def h (x : Nat) : Nat := x + 0\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.map h).foldl (· + ·) 0\n" ++ run)
  keeps "outside Lean" ("@[extern \"c_g\"] def g (x : Nat) : Nat := x\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.map g).foldl (· + ·) 0\n" ++ run)
  keeps "opaque" ("partial def g (x : Nat) : Nat := if x > 9 then g (x / 2) else x\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.map g).foldl (· + ·) 0\n" ++ run)
  -- one task after the other instead of all at once
  keeps "Task.spawn" ("@[noinline] def f (a : Array Nat) : Nat := (a.map fun x => Task.spawn fun _ => x + 1).foldl (fun s t => s + t.get) 0\n" ++ run)

-- effects that do not stand in `f`; also the output is compared
run_cmd Elab.Command.liftCoreM do
  -- from the caller: as a function, in an instance, in the elements
  same "from the caller" ("@[noinline] def h (g : Nat → Nat) (a : Array Nat) : Nat := (a.map g).foldl (fun s _ => s) 0\n" ++
    "def f (a : Array Nat) : Nat := h (fun x => dbgTrace (toString x) fun _ => x) a\ndef f' := f\n")
  same "from the caller" ("class C where g : Nat → Nat\n@[noinline] def h [C] (a : Array Nat) : Nat := (a.map C.g).foldl (· + ·) 0\n" ++
    "def f (a : Array Nat) : Nat := @h ⟨fun x => dbgTrace (toString x) fun _ => x⟩ a\ndef f' := f\n")
  same "may hold code" ("@[noinline] def h (a : Array (Thunk Nat)) : Nat := (a.map fun t => t.get + 1).foldl (fun s _ => s) 0\n" ++
    "def f (a : Array Nat) : Nat := h (a.map fun x => Thunk.mk fun _ => dbgTrace (toString x) fun _ => x)\ndef f' := f\n")
  -- from another equation of the program, for a function and for a helper that makes the array
  same "dbgTrace" ("def g (x : Nat) := x + 1\ndef g' (x : Nat) := dbgTrace \"g'\" fun _ => x + 1\n@[csimp] theorem gg : @g = @g' := rfl\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.map g).foldl (fun s _ => s) 0\ndef f' := f\n")
  let helper := "def g (a : Array Nat) := a.map (· + 1)\ndef g' (a : Array Nat) := dbgTrace \"g'\" fun _ => a.map (· + 1)\n" ++
    "@[csimp] theorem gg : @g = @g' := rfl\n@[noinline] def f (a : Array Nat) : Nat := (g a).foldl (· + ·) 0\ndef f' := f\n"
  let (entries, _) ← build (helper ++ run)
  let (new, old) ← prints (helper ++ "#eval f' #[3, 4]\n")
  unless entries.isEmpty && new == old do throwError "{entries} {new} {old}"

-- an instance of the program whose code is not its definition does not get into the joined loop
run_cmd Elab.Command.liftCoreM do
  let src := "unsafe def bad (b : Bool) : Decidable (b = true) := unsafeCast (Bool.decEq b false)\n" ++
    "@[implemented_by bad] def dec (b : Bool) : Decidable (b = true) := Bool.decEq b true\nattribute [instance 2000] dec\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.filter fun x => Nat.beq x 1).foldl Nat.add 0\n"
  installs (src ++ "@[noinline] def run (a : Array Nat) : Nat := f a\n")
  let (new, old) ← prints (src ++ "#eval f #[1, 2]\n")
  unless new == old && new == "1" do throwError "{new} is not {old}"

-- an error before the last command is an error
run_cmd Elab.Command.liftCoreM do
  for src in ["def bad : Nat := true\n", "theorem bad : 1 = 2 := by decide\n"] do
    let (env?, _, _) ← SourceRewrite.loop (src ++ fold ++ run) "P.lean" `Main {}
    if env?.isSome then throwError "accepted: {src}"

-- code that need not end, and a panic without `!` in the name
run_cmd Elab.Command.liftCoreM do
  let count g := g ++ "@[noinline] def f (a : Array Nat) : Nat := (a.map g).foldl (fun n _ => n + 1) 0\n" ++ run
  keeps "implemented_by" (count "def g (x : Nat) : Nat := Id.run do\n  let mut y := x\n  while y == 0 do y := 0\n  return y\n")
  keeps "may not end" (count "def g (x : Nat) : Nat := if x == 0 then g x else x\npartial_fixpoint\n")
  keeps "panicCore" (count "def g (x : Nat) : Nat := if x == 0 then outOfBounds else x\n")
  installs (count "def g (x : Nat) : Nat := if x < 2 then x else g (x / 2)\n")
  installs (count "def g : Nat → Nat\n  | 0 => 1\n  | n + 1 => g n * 2\n")

-- names of arrays, helpers and `let`s
run_cmd Elab.Command.liftCoreM do
  installs ("abbrev Arr := Array Nat\n@[noinline] def f (a : Arr) : Nat := (a.map (· + 1)).foldl (· + ·) 0\n" ++ run)
  installs ("def add (k : Nat) (a : Array Nat) := a.map (· + k)\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (add 3 (a.filter (· > 1))).foldl (· + ·) 0\n" ++ run)
  -- an argument that takes work is not moved into the loop, and an array that others read is made once
  for body in ["(add (heavy a.size) a).foldl (· + ·) 0", "let b := a.map (· + 1); b.foldl (· + ·) 0 + size b 0 b.size",
      "let b := a.map (· + 1); let c := dbgTrace \"c\" fun _ => a.size; b.foldl (· + ·) 0 + size b 0 c"] do
    let (entries, _) ← build ("@[noinline] def heavy (n : Nat) : Nat := (Array.range n).foldl (· + ·) 0\n" ++
      "def add (k : Nat) (a : Array Nat) := a.map (· + k)\n@[noinline] def size (b : Array Nat) (i j : Nat) := b.size + i + j\n" ++
      s!"@[noinline] def f (a : Array Nat) : Nat := {body}\n" ++ run)
    unless entries.isEmpty do throwError "{entries} for {body}"
  -- work that others can see keeps its place: the array is made before `c`
  let src := "@[noinline] def mk (n : Nat) : Array Nat := dbgTrace \"mk\" fun _ => Array.range n\n" ++
    "@[noinline] def f (n : Nat) : Nat := let b := (mk n).map (· + 1); let c := dbgTrace \"c\" fun _ => n; b.foldl (· + ·) c\n#eval f 3\n"
  let (new, old) ← prints src
  unless new == old && new.contains "mk" do throwError "{new} is not {old}"

-- the receipt says what happened
run_cmd Elab.Command.liftCoreM do
  -- a `let` that cannot be joined is no joined fold
  let (entries, _) ← build ("@[noinline] def f (a : Array Nat) : Σ n : Nat, PLift (n = n) :=\n" ++
    "  let x := (a.map (· + 1)).foldl (· + ·) 0\n  ⟨x, .up rfl⟩\n@[noinline] def run (a : Array Nat) := (f a).1\n")
  unless entries.all (!installed ·) do throwError "{entries}"
  let (entries, _) ← build ("def run (a : Array Nat) : Nat := g a + 1\n" ++
    "where @[noinline] g (a : Array Nat) : Nat := (a.map (· + 1)).foldl (· + ·) 0\n")
  unless entries.any (toString · |>.contains "the same command") do throwError "{entries}"

-- names of the source cannot meet ours, and without the toolchain's `Init` nothing is rewritten
run_cmd Elab.Command.liftCoreM do
  let (new, old) ← prints ("namespace A\ndef x._fused (_ : Array Nat) : Nat := 999\nend A\nnamespace B\n" ++
    "def x (a : Array Nat) : Nat := (a.map (· + 1)).foldl (· + ·) 0\nopen A\nprivate def t (a : Array Nat) : Nat := x._fused a\n#eval t #[1]\nend B\n")
  unless new == old && new == "999" do throwError "{new} is not {old}"
  let part := "import Init.Data.Array.Lemmas\n" ++ fold ++ run
  let (entries, _) ← build ("prelude\n" ++ part)
  unless entries.isEmpty do throwError "{entries}"

-- a later mark of the source holds for the callers after it
run_cmd Elab.Command.liftCoreM do
  let (_, calls) ← build (fold ++ "@[noinline] def other (a : Array Nat) : Nat := a.size\nattribute [implemented_by other] f\n" ++ run)
  unless calls.contains `other do throwError "{calls}"
  let (_, calls) ← build ("namespace N\n" ++ fold ++ "@[noinline] def other (a : Array Nat) : Nat := a.size\n" ++
    "attribute [implemented_by other] f\nend N\nopen N\n" ++ run)
  unless calls.contains `N.other do throwError "{calls}"
  let (new, old) ← prints (fold ++ "def f2 (_ : Array Nat) : Nat := 7\nattribute [implemented_by f2] f\n#eval f #[1]\n")
  unless new == old do throwError "{new} is not {old}"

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
