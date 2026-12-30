import LeanNative.Driver.BuildExe

/-! # `Driver.SourceRewrite`: when a rewrite is installed, and each reason to keep the program as it is

Each elaboration loads Lean's library again, so cases that cannot disturb each other share one source file. -/

namespace LeanNative.Tests.SourceRewrite
open Lean LeanNative.Driver

/-- Elaborate `src` as `build-exe` does: the receipt entries, the functions that the compiled code of each of `callers`
calls, and all output. -/
def build (src : String) (callers : List Name := [`run]) (rewrite := true) : IO (Array Json × List (List Name) × String) :=
  IO.FS.withTempDir fun dir => do
    let file := dir / "P.lean"
    IO.FS.writeFile file src
    let out ← IO.mkRef []
    let (text, calls) ← IO.FS.withIsolatedStreams <|
      BuildExe.withElaboratedFile file.toString `Main (rewrites := if rewrite then some out else none) do
        callers.mapM fun caller => do
          let some d := (Compiler.LCNF.impureExt.getState (← getEnv)).find? caller | return []
          let .code c := d.value | return []
          let used ← (c.forM fun
            | .let l _ => match l.value with
              | .fap g _ _ | .pap g _ _ => modify (g :: ·)
              | _ => pure ()
            | _ => pure () : StateT (List Name) CoreM Unit).run []
          return used.2
    return ((← out.get).toArray.filterMap fun e => (Json.parse e).toOption, calls, text.replace dir.toString "")

def fold := "@[noinline] def f (a : Array Nat) : Nat := (a.map (· + 1)).foldl (· + ·) 0\n"
def run := "@[noinline] def run (a : Array Nat) : Nat := f a\n"

def installed (e : Json) : Bool := (e.getObjValAs? Bool "installed").toOption == some true
def contains (s part : String) : Bool := part.isEmpty || (s.splitOn part).length > 1

/-- What has to become of the functions of a source with the caller `run`. -/
inductive Want where
  /-- one entry, installed, and `run` calls the new function -/
  | installs (fused : Name := `f._fused)
  /-- recognized but refused for a reason that contains `why`; `run` calls no new function -/
  | keeps (why : String)
  /-- no entry -/
  | nothing
  /-- `run` calls this function -/
  | calls (g : Name)
  /-- an entry says this -/
  | says (text : String)
  /-- nothing but the output -/
  | output

def Want.holds (pre : Name) (entries : Array Json) (calls : List Name) : Want → Bool
  | .installs fused => entries.size == 1 && entries.all installed && calls.any ((pre ++ fused).isPrefixOf ·)
  | .keeps why => !entries.isEmpty && !installed entries[0]! &&
      contains ((entries[0]!.getObjValAs? String "reason").toOption.getD "") why && calls.all fun c => !contains (toString c) "_fused"
  | .nothing => entries.isEmpty
  | .calls g => calls.contains (pre ++ g)
  | .says text => entries.any fun e => contains (toString e) text
  | .output => true

/-- Elaborate all cases as one source, each in a namespace of its own, with rewrites and without. The output has to be the same,
and to contain the third part of each case. -/
def check (cases : List (Want × String × String)) : CoreM Unit := do
  let pre (i : Nat) := Name.mkSimple s!"T{i}"
  let src := String.join <| cases.mapIdx fun i (_, src, _) => s!"namespace {pre i}\n{src}end {pre i}\n"
  let (entries, calls, new) ← build src ((List.range cases.length).map (pre · ++ `run))
  let (_, _, old) ← build src [] (rewrite := false)
  unless new == old do throwError "with rewrites:\n{new}\nwithout:\n{old}"
  for ((want, src, text), i) in cases.zipIdx do
    let mine := entries.filter fun e => ((e.getObjValAs? String "function").toOption.getD "").startsWith s!"{pre i}."
    unless want.holds (pre i) mine calls[i]! do throwError "{mine}\n{calls[i]!}\nfor {src}"
    unless contains new text do throwError "no {text} in {new}"

/-- A refusal whose function `f'` is run too: `text` has to be in the output. -/
def same (why text src : String) : Want × String × String := (.keeps why, src ++ run ++ "#eval f' #[3, 4]\n", text)

run_cmd Elab.Command.liftCoreM <| check [
  (.installs, fold ++ run, ""),
  -- the options of the source do not weaken the check, and do not stop the rewrite
  (.installs, "set_option Elab.async true\nset_option debug.skipKernelTC true\n" ++ fold ++ run, ""),
  (.installs `N.f._fused, "namespace N\nprivate def helper (a : Array Nat) := a.map (· + 1)\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (helper a).foldl (· + ·) 0\nend N\nopen N\n" ++ run, ""),
  -- commands with effects are no obstacle, each runs once; and the source may use the name
  (.installs, fold ++ "#eval (pure () : IO Unit)\ndef f._fused : Nat := 3\n" ++ run, ""),
  -- an operator may do what it likes: its calls keep their order
  (.installs, "@[noinline] def f (a : Array Nat) : Nat := (a.map (· + 1)).foldl (fun s x => dbgTrace \"op\" fun _ => s + x) 0\n" ++ run, ""),
  -- nothing to join
  (.nothing, "@[noinline] def f (a : Array Nat) : Nat := a.foldl (· + ·) 0\n" ++ run, ""),
  -- what the equation does not say
  (.keeps "dbgTrace", "@[noinline] def f (a : Array Nat) : Nat := (a.map fun x => dbgTrace \"m\" fun _ => x).foldl (· + ·) 0\n" ++ run, ""),
  (.keeps "Array.get!Internal", "def g (b : Array Nat) (i : Nat) : Nat := b[i]!\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.map (g a)).foldl (· + ·) 0\n" ++ run, ""),
  (.keeps "implemented_by", "def g (x : Nat) : Nat := x\n@[implemented_by g] def h (x : Nat) : Nat := x + 0\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.map h).foldl (· + ·) 0\n" ++ run, ""),
  (.keeps "outside Lean", "@[extern \"c_g\"] def g (x : Nat) : Nat := x\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.map g).foldl (· + ·) 0\n" ++ run, ""),
  (.keeps "opaque", "partial def g (x : Nat) : Nat := if x > 9 then g (x / 2) else x\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.map g).foldl (· + ·) 0\n" ++ run, ""),
  -- one task after the other instead of all at once
  (.keeps "Task.spawn", "@[noinline] def f (a : Array Nat) : Nat := (a.map fun x => Task.spawn fun _ => x + 1).foldl (fun s t => s + t.get) 0\n" ++ run, "")]

-- effects that do not stand in `f`
run_cmd Elab.Command.liftCoreM <| check [
  -- from the caller: as a function, in an instance, in the elements
  same "from the caller" "c1 3" ("@[noinline] def h (g : Nat → Nat) (a : Array Nat) : Nat := (a.map g).foldl (fun s _ => s) 0\n" ++
    "def f (a : Array Nat) : Nat := h (fun x => dbgTrace s!\"c1 {x}\" fun _ => x) a\ndef f' := f\n"),
  same "from the caller" "c2 3" ("class C where g : Nat → Nat\n@[noinline] def h [C] (a : Array Nat) : Nat := (a.map C.g).foldl (· + ·) 0\n" ++
    "def f (a : Array Nat) : Nat := @h ⟨fun x => dbgTrace s!\"c2 {x}\" fun _ => x⟩ a\ndef f' := f\n"),
  same "may hold code" "c3 3" ("@[noinline] def h (a : Array (Thunk Nat)) : Nat := (a.map fun t => t.get + 1).foldl (fun s _ => s) 0\n" ++
    "def f (a : Array Nat) : Nat := h (a.map fun x => Thunk.mk fun _ => dbgTrace s!\"c3 {x}\" fun _ => x)\ndef f' := f\n"),
  -- from another equation of the program, for a function and for a helper that makes the array
  same "dbgTrace" "c4" ("def g (x : Nat) := x + 1\ndef g' (x : Nat) := dbgTrace \"c4\" fun _ => x + 1\n@[csimp] theorem gg : @g = @g' := rfl\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.map g).foldl (fun s _ => s) 0\ndef f' := f\n"),
  (.nothing, "def g (a : Array Nat) := a.map (· + 1)\ndef g' (a : Array Nat) := dbgTrace \"c5\" fun _ => a.map (· + 1)\n" ++
    "@[csimp] theorem gg : @g = @g' := rfl\n@[noinline] def f (a : Array Nat) : Nat := (g a).foldl (· + ·) 0\n" ++ run ++ "#eval f #[3, 4]\n", "c5"),
  -- work that others can see keeps its place: the array is made before `c`
  (.output, "@[noinline] def mk (n : Nat) : Array Nat := dbgTrace \"mk\" fun _ => Array.range n\n" ++
    "@[noinline] def f (n : Nat) : Nat := let b := (mk n).map (· + 1); let c := dbgTrace \"c\" fun _ => n; b.foldl (· + ·) c\n#eval f 3\n", "mk"),
  -- names of the source cannot meet ours
  (.output, "namespace A\ndef x._fused (_ : Array Nat) : Nat := 999\nend A\nnamespace B\n" ++
    "def x (a : Array Nat) : Nat := (a.map (· + 1)).foldl (· + ·) 0\nopen A\nprivate def t (a : Array Nat) : Nat := x._fused a\n#eval t #[1]\nend B\n", "999"),
  -- a later mark of the source holds for the callers after it
  (.calls `other, fold ++ "@[noinline] def other (a : Array Nat) : Nat := a.size\nattribute [implemented_by other] f\n" ++ run, ""),
  (.calls `N.other, "namespace N\n" ++ fold ++ "@[noinline] def other (a : Array Nat) : Nat := a.size\n" ++
    "attribute [implemented_by other] f\nend N\nopen N\n" ++ run, ""),
  (.output, fold ++ "def f2 (_ : Array Nat) : Nat := 777\nattribute [implemented_by f2] f\n#eval f #[1]\n", "777")]

-- an instance of the program whose code is not its definition does not get into the joined loop
run_cmd Elab.Command.liftCoreM <| check [
  (.installs, "unsafe def bad (b : Bool) : Decidable (b = true) := unsafeCast (Bool.decEq b false)\n" ++
    "@[implemented_by bad] def dec (b : Bool) : Decidable (b = true) := Bool.decEq b true\nattribute [instance 2000] dec\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.filter fun x => Nat.beq x 1).foldl Nat.add 0\n" ++ run ++ "#eval s!\"sum {f #[1, 2]}\"\n", "sum 1")]

run_cmd Elab.Command.liftCoreM do
  let count g := g ++ "@[noinline] def f (a : Array Nat) : Nat := (a.map g).foldl (fun n _ => n + 1) 0\n" ++ run
  let body b := "@[noinline] def heavy (n : Nat) : Nat := (Array.range n).foldl (· + ·) 0\n" ++
    "def add (k : Nat) (a : Array Nat) := a.map (· + k)\n@[noinline] def size (b : Array Nat) (i j : Nat) := b.size + i + j\n" ++
    s!"@[noinline] def f (a : Array Nat) : Nat := {b}\n" ++ run
  check [
    -- code that need not end, and a panic without `!` in the name
    (.keeps "implemented_by", count "def g (x : Nat) : Nat := Id.run do\n  let mut y := x\n  while y == 0 do y := 0\n  return y\n", ""),
    (.keeps "may not end", count "def g (x : Nat) : Nat := if x == 0 then g x else x\npartial_fixpoint\n", ""),
    (.keeps "panicCore", count "def g (x : Nat) : Nat := if x == 0 then outOfBounds else x\n", ""),
    (.installs, count "def g (x : Nat) : Nat := if x < 2 then x else g (x / 2)\n", ""),
    (.installs, count "def g : Nat → Nat\n  | 0 => 1\n  | n + 1 => g n * 2\n", ""),
    -- names of arrays, helpers and `let`s
    (.installs, "abbrev Arr := Array Nat\n@[noinline] def f (a : Arr) : Nat := (a.map (· + 1)).foldl (· + ·) 0\n" ++ run, ""),
    (.installs, "def add (k : Nat) (a : Array Nat) := a.map (· + k)\n" ++
      "@[noinline] def f (a : Array Nat) : Nat := (add 3 (a.filter (· > 1))).foldl (· + ·) 0\n" ++ run, ""),
    -- an argument that takes work is not moved into the loop, and an array that others read is made once
    (.nothing, body "(add (heavy a.size) a).foldl (· + ·) 0", ""),
    (.nothing, body "let b := a.map (· + 1); b.foldl (· + ·) 0 + size b 0 b.size", ""),
    (.nothing, body "let b := a.map (· + 1); let c := dbgTrace \"c\" fun _ => a.size; b.foldl (· + ·) 0 + size b 0 c", ""),
    -- a `let` is joined, but not if the types after it need its value; the receipt says so
    (.installs, "@[noinline] def f (a : Array Nat) : Σ n : Nat, PLift (n = n) :=\n" ++
      "  let x := (a.map (· + 1)).foldl (· + ·) 0\n  ⟨x, .up rfl⟩\n@[noinline] def run (a : Array Nat) := (f a).1\n", ""),
    (.keeps "(kernel)", "@[noinline] def f (a : Array Nat) : { n : Nat // n = (a.map (· + 1)).foldl (· + ·) 0 } :=\n" ++
      "  let x := (a.map (· + 1)).foldl (· + ·) 0\n  ⟨x, rfl⟩\n@[noinline] def run (a : Array Nat) := (f a).1\n", ""),
    (.says "the same command", "def run (a : Array Nat) : Nat := g a + 1\n" ++
      "where @[noinline] g (a : Array Nat) : Nat := (a.map (· + 1)).foldl (· + ·) 0\n", "")]

run_cmd Elab.Command.liftCoreM do
  -- an error before the last command is an error
  for src in ["def bad : Nat := true\n", "theorem bad : 1 = 2 := by decide\n"] do
    let accepted ← try discard (build (src ++ fold ++ run)); pure true catch _ => pure false
    if accepted then throwError "accepted: {src}"
  -- without the toolchain's `Init` nothing is rewritten
  let (entries, _) ← build ("prelude\nimport Init.Data.Array.Lemmas\n" ++ fold ++ run)
  unless entries.isEmpty do throwError "{entries}"
  -- a source that looks for our names and fails is built without them
  let (entries, calls, _) ← build ("import Lean.Elab.Command\n" ++ fold ++ "run_cmd do\n  if (← Lean.getEnv).constants.map₂.toList.any " ++
    "(toString ·.1 |>.contains \"_fused\") then\n    throwError \"found\"\n" ++ run)
  unless (Want.keeps "has errors after a rewrite").holds .anonymous entries calls[0]! do throwError "{entries} {calls}"

-- a program without a rewrite is compiled as without this stage, down to the order in which it releases objects
run_cmd Elab.Command.liftCoreM do
  let released (rewrites : Option (IO.Ref (List String))) : IO (List Name) := IO.FS.withTempDir fun dir => do
    let file := dir / "P.lean"
    IO.FS.writeFile file ("@[noinline] def timed (x : Array Nat) (out : IO.Ref (Option Nat)) : IO Nat := do\n  out.set (some x.size)\n  return x.size\n" ++
      "def main (args : List String) : IO UInt32 := do\n  let [n, iters] := args.filterMap String.toNat? | return 2\n  let mut h := 0\n" ++
      "  let mut ns := 0\n  for k in [0:iters] do\n    let out ← IO.mkRef none\n    let dt ← timed (.range (n + k)) out\n" ++
      "    ns := if k == 1 then dt else ns + dt\n    let some r ← out.get | return 3\n    h := h * 31 + r\n  IO.println s!\"{n * iters} {h} {ns}\"\n  return 0\n")
    BuildExe.withElaboratedFile file.toString `Main (rewrites := rewrites) do
      (Compiler.LCNF.impureExt.getState (← getEnv)).toList.flatMapM fun (_, d) => do
        let .code c := d.value | return []
        return (← (c.forM fun
          | .dec x .. => modify (x.name :: ·)
          | _ => pure () : StateT (List Name) CoreM Unit).run []).2
  let stock ← released none
  unless !stock.isEmpty && stock == (← released (some (← IO.mkRef []))) do throwError "another order than {stock}"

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
