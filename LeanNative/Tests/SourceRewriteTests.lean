import LeanNative.Driver.BuildExe

/-! # `Driver.SourceRewrite`: when a rewrite is installed, and each reason to keep the program as it is

Each elaboration loads Lean's library again, so cases that cannot disturb each other share one source file. -/

namespace LeanNative.Tests.SourceRewrite
open Lean LeanNative.Driver

/-- Elaborate `src` as `build-exe` does: the receipt entries, the functions that the compiled code of each of `callers`
calls, and all output. A source with `dbgTrace` is not `wanted`; it is rewritten here all the same, for that is how a test sees when
something is computed. -/
def build (src : String) (callers : List Name := [`run]) (rewrite := true) : IO (Array Json × List (List Name) × String) :=
  IO.FS.withTempDir fun dir => do
    let file := dir / "P.lean"
    IO.FS.writeFile file src
    let out ← IO.mkRef []
    let (text, calls) ← IO.FS.withIsolatedStreams <|
      BuildExe.withElaboratedFile file.toString `Main (rewrites := if rewrite then some out else none)
        (wanted := fun src => (SourceRewrite.mentions src "dbgTrace" || ·) <$> SourceRewrite.wanted src) do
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
  /-- an entry says this -/
  | says (text : String)
  /-- nothing but the output -/
  | output

def Want.holds (pre : Name) (entries : Array Json) (calls : List Name) : Want → Bool
  | .installs fused => entries.size == 1 && entries.all installed && calls.any ((pre ++ fused).isPrefixOf ·)
  | .keeps why => !entries.isEmpty && !installed entries[0]! &&
      contains ((entries[0]!.getObjValAs? String "reason").toOption.getD "") why && calls.all fun c => !contains (toString c) "_fused"
  | .nothing => entries.isEmpty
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
  (.installs, "set_option Elab.async true\n" ++ fold ++ run, ""),
  (.installs `N.f._fused, "namespace N\nprivate def helper (a : Array Nat) := a.map (· + 1)\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (helper a).foldl (· + ·) 0\nend N\nopen N\n" ++ run, ""),
  -- commands with effects are no obstacle, each runs once; and the source may use the name
  (.installs, fold ++ "#eval (pure () : IO Unit)\ndef f._fused : Nat := 3\n" ++ run, ""),
  -- nor in the operator, whose calls keep their order: all of the function has to be silent
  (.keeps "dbgTrace", "@[noinline] def f (a : Array Nat) : Nat := (a.map (· + 1)).foldl (fun s x => dbgTrace \"op\" fun _ => s + x) 0\n" ++ run, ""),
  -- nothing to join
  (.nothing, "@[noinline] def f (a : Array Nat) : Nat := a.foldl (· + ·) 0\n" ++ run, ""),
  -- what the equation does not say
  (.keeps "dbgTrace", "@[noinline] def f (a : Array Nat) : Nat := (a.map fun x => dbgTrace \"m\" fun _ => x).foldl (· + ·) 0\n" ++ run, ""),
  (.keeps "Array.get!Internal", "def g (b : Array Nat) (i : Nat) : Nat := b[i]!\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.map (g a)).foldl (· + ·) 0\n" ++ run, ""),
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
  -- work that others can see keeps its place: the array is made before `c`
  (.output, "@[noinline] def mk (n : Nat) : Array Nat := dbgTrace \"mk\" fun _ => Array.range n\n" ++
    "@[noinline] def f (n : Nat) : Nat := let b := (mk n).map (· + 1); let c := dbgTrace \"c\" fun _ => n; b.foldl (· + ·) c\n#eval f 3\n", "mk"),
  -- names of the source cannot meet ours
  (.output, "namespace A\ndef x._fused (_ : Array Nat) : Nat := 999\nend A\nnamespace B\n" ++
    "def x (a : Array Nat) : Nat := (a.map (· + 1)).foldl (· + ·) 0\nopen A\nprivate def t (a : Array Nat) : Nat := x._fused a\n#eval t #[1]\nend B\n", "999"),
  -- a proof can say what a type variable is
  (.keeps "may hold code", "@[noinline] def h {β : Type} (e : β = (Nat → Nat)) (k : β) (a : Array Nat) : Nat := (a.map fun x => cast e k x).foldl (fun n _ => n + 1) 0\n" ++
    "@[noinline] def run (a : Array Nat) : Nat := h rfl (fun x => dbgTrace s!\"c6 {x}\" fun _ => x) a\n#eval run #[3]\n", "c6 3"),
  (.keeps "may hold code", "structure Pack where\n  α : Type\n  val : α\n  eq : α = (Nat → Nat)\n" ++
    "@[noinline] def h (a : List Pack) : Nat := (a.map fun p => (cast p.eq p.val) 3).foldl (fun s _ => s) 0\n" ++
    "@[noinline] def run (_ : Array Nat) : Nat := h [⟨Nat → Nat, fun x => dbgTrace \"c7\" fun _ => x, rfl⟩]\n#eval run #[]\n", "c7"),
  -- what is computed once to get the operator or the function of a producer stays one computation
  (.keeps "done once", "@[noinline] def heavy (a : Array Nat) : Nat := dbgTrace \"c8\" fun _ => a.size\n@[noinline] def combine (k s x : Nat) := s + x + k\n" ++
    "@[noinline] def f (a : Array Nat) : Nat := (a.map Nat.succ).foldl (combine (heavy a)) 0\n" ++ run ++ "#eval f #[1, 2, 3]\n", "c8"),
  -- the argument of an applied function comes before its body, and what an instance does is no value
  (.output, "@[noinline] def heavy (a : List Nat) : Nat := dbgTrace \"heavy\" fun _ => a.length\n@[noinline] def first (n : Nat) : Nat := dbgTrace \"first\" fun _ => n\n" ++
    "@[noinline] def f (a : List Nat) : Nat := ((fun k => (List.range (first a.length + k)).map Nat.succ) (heavy a)).foldl Nat.add 0\n#eval f [1, 2, 3]\n", "heavy\nfirst"),
  (.output, "@[noinline, nospecialize] def helper {p : Prop} (d : Decidable p) (a : Array Nat) : Array Nat :=\n" ++
    "  (if a.size == 999999 then (@ite _ p d #[1] #[2]) else a).map (· + 1)\n" ++
    "@[noinline] def f (n : Nat) (a : Array Nat) : Nat :=\n  (helper (@Nat.decidableBallLT n (fun _ _ => True) (fun k _ => dbgTrace s!\"BALL:{k}\" fun () => .isTrue trivial)) a).foldl (· + ·) 0\n" ++
    "#eval f 3 #[10, 20]\n", "BALL:2")]

-- a source that can give a function other code than its definition, or that has metaprograms, is left to stock Lean
run_cmd Elab.Command.liftCoreM do
  unless ← SourceRewrite.wanted (fold ++ run) do throwError "not wanted"
  unless ← SourceRewrite.wanted ("import Std.Data.HashMap\n" ++ fold) do throwError "not wanted"
  for src in ["def g (x : Nat) := x\n@[implemented_by g] def h (x : Nat) := x + 0\n", "@[extern \"c_g\"] def g (x : Nat) : Nat := x\n",
      "theorem gg : @g = @g' := rfl\nattribute [local csimp] gg in\ndef h := g\n", "attribute [implemented_by other] f in\ndef h := f\n",
      -- effects in code that says it has none, and a term that copies `f` although it is `noinline`
      "def g (x : Nat) := dbgTrace \"g\" fun _ => x\n", "def g (a : Array Nat) := a.markLinear\n", "def g (a : Array Nat) := inline (f a)\n",
      -- a caller that sees whether two values are one object, or how many objects were made
      "def g (a b : Nat × Nat) := withPtrEq a b (fun _ => !(panic! \"distinct\" : Bool)) (by intro; rfl)\n",
      "def g (a : Nat × Nat) := withPtrAddr a (fun _ => 0) (by intros; rfl)\n",
      "def g (a : Nat × Nat) := withIsExclusive a (fun b => if b then 0 else (panic! \"shared\" : Nat)) rfl\n",
      "def g (a b : IO.Ref Nat) : IO Bool := a.ptrEq b\n", "def g : IO Nat := IO.getNumHeartbeats\n",
      -- its lookups are code of the program, and which of them run depends on that too
      "def g (a : ShareCommon.StateFactoryImpl) := ShareCommon.StateFactory.mk a\n", "open ShareCommon in\ndef g (a : Nat) : ShareCommonM f Nat := shareCommonM a\n",

      "macro \"mark\" : command => `(attribute [inline] f)\n", "@[export lean_nat_add] def g (a b : Nat) := a * b\n",
      -- names as Lean's compiler makes them, by which `Silent` knows its functions
      "def f._at_ : Nat := 7\n", "def f._lam_0 : Nat := 7\n", "def f._closed_1 : Nat := 7\n", "namespace f\ndef _redArg : Nat := 7\nend f\n"] do
    if ← SourceRewrite.wanted (fold ++ src ++ run) then throwError "wanted: {src}"
  -- a constant that is computed when the program starts, also if the source says so later; and lists that hide it
  for src in ["@[init g, noinline] def h : Nat := 0\n", "attribute [init g] f\n", "attribute [inline, init g] f\n", "attribute\n  [init g] f\n",
      "attribute /- ] -/ [init g] f\n", "@[inline /- ] -/, init g] def h : Nat := 0\n", "@[builtin_init g] def h : Nat := 0\n", "@[«init» g] def h : Nat := 0\n",
      "def h (a : List Nat) := List.mapTR.loop (· + 1) a a\n", "@[computed_field] def h : Nat := 0\n", "initialize h : Nat ← return f #[1]\n", "attribute [inherit_doc «x]», init g] f\n", "@[inline -- ]\n, init g] def h : Nat := 0\n",
      "@[deprecated \"]\", init g] def h : Nat := 0\n", "@[never_extract] def h : Nat := 0\n"] do
    if ← SourceRewrite.wanted (fold ++ src ++ run) then throwError "wanted: {src}"
  for src in ["@[simp, inline] def h : Nat := 0\n", "attribute [local instance, -simp] h\n", "@[specialize 1] def h : Nat := 0\n"] do
    unless ← SourceRewrite.wanted (fold ++ src ++ run) do throwError "not wanted: {src}"
  for src in ["set_option compiler.extract_closed false\n", "set_option /- -/ compiler.extract_closed false\n", "set_option «compiler».small 9 in\n",
      "set_option weak.compiler.small 9\n", "set_option trace.Compiler.result true in\n", "set_option trace.Compiler true\n", "set_option trace true\n",
      "set_option profiler true\n", "set_option debug.skipKernelTC true\n", "set_option diagnostics true\n", "set_option linterx true\n"] do
    if ← SourceRewrite.wanted (src ++ fold ++ run) then throwError "wanted: {src}"
  for name in ["maxRecDepth 900", "linter.unusedVariables false", "autoImplicit true"] do
    unless ← SourceRewrite.wanted (s!"set_option {name}\n" ++ fold ++ run) do throwError "not wanted: {name}"
  for command in ["#dump_async_env_state\n", "#where\n", "#info_trees in\n"] do
    if ← SourceRewrite.wanted (fold ++ command ++ run) then throwError "wanted: {command}"
  unless ← SourceRewrite.wanted (fold ++ run ++ "#eval #v[1].size\n#print axioms f\n") do throwError "not wanted"
  for head in ["import Lean\n", "import Init\nimport Lean.Elab.Command\n", "import Mine\n"] do
    if ← SourceRewrite.wanted (head ++ fold) then throwError "wanted: {head}"
  if ← SourceRewrite.wanted "def f (a : Array Nat) : Nat := a.size\n" then throwError "wanted without a fold"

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
    -- an exponent that is too big stops the program
    (.keeps "Nat.shiftLeft", count "def g (x : Nat) : Nat := Nat.shiftLeft 1 x\n", ""),
    (.keeps "Nat.powMod", count "def g (x : Nat) : Nat := Nat.powMod 2 x 0\n", ""),
    (.keeps "Nat.shiftRight", count "def g (x : Nat) : Nat := x >>> x\n", ""),
    (.keeps "Nat.pow", count "def g (x : Nat) : Nat := (1 : BitVec x).toNat\n", ""),
    (.installs, count "def g (x : Nat) : Nat := if x < 2 then x else g (x / 2)\n", ""),
    (.installs, count "def g : Nat → Nat\n  | 0 => 1\n  | n + 1 => g n * 2\n", ""),
    -- names of arrays, helpers and `let`s
    (.installs, "abbrev Arr := Array Nat\n@[noinline] def f (a : Arr) : Nat := (a.map (· + 1)).foldl (· + ·) 0\n" ++ run, ""),
    (.installs, "def add (k : Nat) (a : Array Nat) := a.map (· + k)\n" ++
      "@[noinline] def f (a : Array Nat) : Nat := (add 3 (a.filter (· > 1))).foldl (· + ·) 0\n" ++ run, ""),
    -- an argument that takes work stays before the loop, and an array that others read is made once
    (.installs, body "(add (heavy a.size) a).foldl (· + ·) 0", ""),
    (.nothing, body "let b := a.map (· + 1); b.foldl (· + ·) 0 + size b 0 b.size", ""),
    (.nothing, body "let b := a.map (· + 1); let c := dbgTrace \"c\" fun _ => a.size; b.foldl (· + ·) 0 + size b 0 c", ""),
    -- a `let` is joined, but not if the types after it need its value; the receipt says so
    (.installs, "@[noinline] def f (a : Array Nat) : Σ n : Nat, PLift (n = n) :=\n" ++
      "  let x := (a.map (· + 1)).foldl (· + ·) 0\n  ⟨x, .up rfl⟩\n@[noinline] def run (a : Array Nat) := (f a).1\n", ""),
    (.keeps "(kernel)", "@[noinline] def f (a : Array Nat) : { n : Nat // n = (a.map (· + 1)).foldl (· + ·) 0 } :=\n" ++
      "  let x := (a.map (· + 1)).foldl (· + ·) 0\n  ⟨x, rfl⟩\n@[noinline] def run (a : Array Nat) := (f a).1\n", ""),
    (.keeps "compiled before", "local notation \"total\" b => Array.foldl (· + ·) 0 b 0 (Array.size b)\n@[noinline] def f (a : Array Nat) : Nat := total (a.map (· + 1))\n" ++
      "@[inline] opaque g (a : Array Nat) : Nat := f a\n@[noinline] def run (a : Array Nat) : Nat := g a + f a + a.foldl (· + ·) 0\n", ""),
    (.keeps "compiled before", "def run (a : Array Nat) : Nat := g a + 1\n" ++
      "where @[noinline] g (a : Array Nat) : Nat := (a.map (· + 1)).foldl (· + ·) 0\n", "")]

-- what the callers of `f` compute, and what Lean computes once for the whole program
run_cmd Elab.Command.liftCoreM do
  let heavy := "@[noinline] def heavy (a : Array Nat) : Nat := dbgTrace \"heavy\" fun _ => a.size\n"
  let sum := "sum (use : Bool) (k : Nat) (a : Array Nat) := if use then (a.map Nat.succ).foldl Nat.add k else 0\n"
  let costly := "@[noinline] def costly (x : Nat) := (List.range x).foldl Nat.add 0\n"
  let moved := "class Offset where\n  offset : Nat\n@[noinline] def heavy (n : Nat) : Offset := ⟨costly n⟩\n" ++
    "def move (p : Offset × Nat) (a : Array Nat) : Array Nat := a.map (· + p.1.offset + p.2)\n"
  let mutually := "mutual\n@[noinline] def first : Nat → Nat\n  | 0 => (List.range 1000).foldl Nat.add 0\n  | k + 1 => second k + 1\n" ++
    "@[noinline] def second : Nat → Nat\n  | 0 => 0\n  | k + 1 => first k + 2\nend\ndef tab := first 3\n"
  let caller := "@[noinline] def run (a : Array Nat) : Nat := g (heavy a) a\n#eval run #[1, 2, 3]\n"
  let table (f : String) := s!"@[noinline] def {f} (a : Array Nat) : Nat := (helper a.size).foldl Nat.add a.size\n"
  check [
    -- Lean drops the argument when it copies `sum` into `run`
    (.keeps "copied", heavy ++ "@[inline] def " ++ sum ++ "@[noinline] def run (a : Array Nat) : Nat := sum false (heavy a) a\n#eval run #[1]\n", ""),
    (.keeps "copied", heavy ++ "abbrev " ++ sum ++ "@[noinline] def run (a : Array Nat) : Nat := sum false (heavy a) a\n#eval run #[1]\n", ""),
    (.keeps "copied", heavy ++ "@[specialize] def " ++ sum ++ "@[noinline] def run (a : Array Nat) : Nat := sum true (heavy a) a\n#eval run #[1]\n", ""),
    (.keeps "copied", "class C where k : Nat\n@[noinline, instance_reducible] def loud (a : Array Nat) : C := dbgTrace \"loud\" fun _ => ⟨a.size⟩\n" ++
      "def g [C] (a : Array Nat) := (a.map (· + C.k)).foldl Nat.add 0\n@[noinline] def run (a : Array Nat) : Nat := @g (loud a) a\n#eval run #[1, 2]\n", "loud"),
    -- the joined loop does not need the argument, and neither does Lean, which drops it in both
    (.keeps "other arguments", heavy ++ "def g (n : Nat) (a : Array Nat) := (a.map (n + ·)).foldl (fun s _ => s + 1) 0\n" ++ caller, "heavy"),
    (.keeps "other arguments", heavy ++ "def g (n : Nat) (a : Array Nat) := (a.map ((·, n))).foldl (fun s p => s + p.1) 0\n" ++ caller, "heavy"),
    (.installs `g._fused, heavy ++ "def g (_ : Nat) (a : Array Nat) := (a.map Nat.succ).foldl Nat.add 0\n" ++ caller, ""),
    -- a value before the loop that the loop does not need any more, or that Lean computes in it
    (.keeps "dbgTrace", heavy ++ "@[noinline] def run (a : Array Nat) := let n := heavy a; (a.map (n + ·)).foldl (fun s _ => s + 1) 0\n#eval run #[1]\n", "heavy"),
    (.keeps "dbgTrace", "@[noinline] def test (a : Array Nat) : Decidable (a = #[]) := dbgTrace \"test\" fun _ => inferInstance\n" ++
      "@[noinline] def run (a : Array Nat) := let t := @decide _ (test a); (a.map fun x => if t then x + 1 else x).foldl Nat.add 0\n#eval run #[1, 2]\n", "test"),
    -- no variable is left after `helper`, or after Lean's simplifier
    (.keeps "computed once", costly ++ "@[noinline] def helper (_ : Nat) := (List.range 1000).map costly\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := (helper a.size).foldl Nat.add a.size\n", ""),
    (.keeps "computed once", costly ++ "@[noinline] def run (a : Array Nat) : Nat := ((List.range 1000).map fun x => (costly x, a).1).foldl Nat.add a.size\n", ""),
    (.keeps "computed once", costly ++ "@[noinline] def run (a : Array Nat) : Nat := ((List.range 1000).map fun x => costly x + 0 * a.size).foldl Nat.add a.size\n", ""),
    -- the same, but Lean names it after the function that has it first
    (.keeps "computed once", costly ++ "@[noinline] def helper (_ : Nat) := (List.range 1000).map costly\ndef first (n : Nat) := (helper n).length\n" ++ table "run", ""),
    -- another branch still reads the constant, or calls as much anyway
    (.keeps "computed once", costly ++ "@[noinline] def helper (_ : Nat) := (List.range 1000).map costly\n@[noinline] def run (a : Array Nat) : Nat :=\n" ++
      "  if a.size % 3 == 0 then a.foldl (fun s x => s + costly x + x + x + x) 0 else if a.size % 3 == 1 then (helper a.size).foldl Nat.add 0 else (helper a.size).length\n", ""),
    (.keeps "more", costly ++ "@[noinline] def run (a : Array Nat) : Nat :=\n  if a.size % 3 == 0 then a.foldl (fun s x => s + costly x + costly (x + 1) + x + x) 0\n" ++
      "  else if a.size % 3 == 1 then (a.map costly).foldl Nat.add 0 + (a.map costly).foldl Nat.max 0 else 0\n", ""),
    -- a call that the rule drops hides one that is made twice, before the loop and as its first value, and `f` makes the same in each round
    (.keeps "in each round", "@[noinline] def tag (n : Nat) := n % 7\n@[noinline] def f (n : Nat) (a : List Nat) : Nat := let e := tag n; " ++
      "(a.map fun x => (x + e, List.range x)).foldl (fun s q => s + q.1 + (List.range n).length) (List.range n).length\n@[noinline] def run (a : Array Nat) : Nat := f a.size a.toList\n", ""),
    (.keeps "two places", costly ++ "@[noinline] def left (n : Nat) := costly n + 1\n@[noinline] def right (n : Nat) := costly n + 2\n" ++
      "@[noinline] def f (a b : List Nat) : Nat := (a.map left).foldl Nat.add 0 + (b.map right).foldl Nat.add 0\n@[noinline] def run (a : Array Nat) : Nat := f a.toList [a.size]\n", ""),
    -- in `f` both helpers become the same call, and in the new function too, since it knows as much about `u` and `v`
    (.installs, costly ++ "@[inline_if_reduce] def left (b : Bool) (n : Nat) : Nat := match b with | true => costly n | false => 0\n" ++
      "@[inline_if_reduce] def right (b : Bool) (n : Nat) : Nat := match b with | true => costly n | false => 0\n" ++
      "@[noinline] def f (n : Nat) (a : List Nat) : Nat :=\n  if n == 0 then 0 else\n  let u := true; let v := true\n" ++
      "  ((a.map fun x => (x + 1, left (x == x) x + right (x == x) (x + 1))).map (·.1)).foldl Nat.add (left u n) + (a.map (· + 1)).foldl Nat.add (right v n)\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := f a.size a.toList\n", ""),
    -- a function in a pair
    (.keeps "a stored function", costly ++ "@[noinline] def pack (n : Nat) : Nat × (Nat → Nat) := (n, fun m => costly (m + n))\n@[noinline] def f (n : Nat) (a : List Nat) : Nat :=\n" ++
      "  if n == 0 then 0 else\n  let p := pack n\n  ((a.map fun x => (x + 1, (pack x).2 x + (pack x).2 (x + 1))).map (·.1)).foldl Nat.add (p.2 n) + p.2 n\n@[noinline] def run (a : Array Nat) : Nat := f a.size a.toList\n", ""),
    -- two loops for which Lean's compiler makes one function: `f` maps once for both
    (.keeps "two places", costly ++ "@[noinline] def f (a : List Nat) : Nat := let k := a.length; (a.map costly).foldl Nat.add k + (a.map costly).foldl Nat.add (k + 1) + " ++
      "(a.map fun x => (x, costly (x % 3))).foldl (fun s p => s + p.1) 0\n@[noinline] def run (a : Array Nat) : Nat := f a.toList\n", ""),
    -- the same in one function: `f` knows `u` and `v`, so `l` and `m` are one list there
    (.installs, costly ++ "@[noinline] def f (n : Nat) (a : List Nat) : Nat :=\n  if n == 0 then 0 else\n  let u := true; let v := true\n" ++
      "  ((a.map fun x => (x + 1, costly x + costly (x + 1))).map (·.1)).foldl Nat.add (let l := (if u then a else []).map costly; let m := (if v then a else [0]).map costly; " ++
      "l.headD 0 + m.headD 0)\n@[noinline] def run (a : Array Nat) : Nat := f a.size a.toList\n", ""),
    -- a call of the library with what the loop changes, twice in one round
    (.installs, "@[noinline] def f (n : Nat) (a : List Nat) : Nat :=\n  if n == 0 then 0 else\n  let u := true; let v := true\n" ++
      "  ((a.map fun x => (x + 1, " ++ String.join ((List.range 30).map (s!"x * {·} + ")) ++ "(List.replicate x x).length + (List.replicate (x + 1) x).length + (List.replicate (x + 2) x).length)).map (·.1)).foldl (fun s x =>\n" ++
      "    let l := List.replicate (if u then n else 1) s; let m := List.replicate (if v then n else 2) s; (s + x + l.headD 0 + m.headD 0) % 1000) 1\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := f a.size a.toList\n", ""),
    -- the same in two loops: `f` makes one list for both
    (.keeps "two places", "@[noinline] def f (a b : List Nat) : Nat :=\n  let k := a.length\n  (a.map Nat.succ).foldl (fun s x => (List.replicate s x).headD 0 + x) k +\n" ++
      "  (b.map Nat.succ).foldl (fun s x => (List.replicate s x).headD 0 + x + 1) k\n@[noinline] def run (a : Array Nat) : Nat := f a.toList [a.size]\n", ""),
    -- `f` calls `helper n a` once; `new` has the code of the first and calls the second, and both run `costly`
    (.keeps "two places", "@[noinline] def costly (_ : Bool) (n : Nat) (_ : List Nat) : Nat := (List.range n).foldl Nat.add 0\n" ++
      "@[noinline] def helper (n : Nat) (a : List Nat) := (if costly true n a == 7 then a.reverse else a).map (· + 1)\n" ++
      "@[noinline] def f (b : Bool) (n : Nat) (a : List Nat) : Nat := if b then (((helper n a).map fun x => (x + 1, (helper x a).headD 0 + costly true x a + x * 3 + x * 5 + 7)).map (·.1)).foldl Nat.add 0 +\n" ++
      "  (helper n a).headD 0 else 0\n@[noinline] def run (a : Array Nat) : Nat := f true a.size a.toList\n", ""),
    -- the function for `List.modify` is a constant in `new`, for `k` is known there
    (.keeps "two places", costly ++ "@[noinline] def helper (k : Nat) (b a : List Nat) : List Nat := let t := (b.modify 0 fun x => costly (x + k)).headD 0; a.map (· + t + 1)\n" ++
      "@[noinline] def f (c : Bool) (b a : List Nat) : Nat := if c then (((helper 0 b a).map fun x => (x + 1, ([x].modify 0 fun y => costly (y + x)).headD 0 + (helper x [] []).headD 0 + costly x +\n" ++
      "  (if x == 0 then x * 3 + 7 else x * 5 + 11))).map (·.1)).foldl Nat.add 0 + (helper 0 b a).headD 0 else 0\n@[noinline] def run (a : Array Nat) : Nat := f true a.toList a.toList\n", ""),
    -- a reversal in each round, in the version of the loop that both folds use: `f` maps once for both
    (.keeps "List.reverse", "@[inline] def score (seed a : List Nat) := a.foldl (fun s x => x :: s.reverse) seed\n@[noinline] def f (seed : List Nat) (a : List (List Nat)) : Nat :=\n" ++
      "  (a.map (score seed)).foldl (fun s p => s + p.headD 0) 0 + (a.map (score seed)).foldl (fun s p => s + p.headD 0) 1 +\n  (a.map fun x => (x.headD 0, score [] x)).foldl (fun s p => s + p.1) 0\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := f a.toList [a.toList]\n", ""),
    -- the function for `List.map` reverses, not its loop
    (.keeps "List.reverse", "@[noinline] def f (a : List Nat) (b : List (List Nat)) := ((a.map Nat.succ).foldl Nat.add 0, b.map fun x => x.reverse, b.map fun x => 1 :: x.reverse)\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := let (n, b, c) := f a.toList [a.toList]; n + (b ++ c).length\n", ""),
    -- only one branch runs; but one of them and the code after both do
    (.installs, costly ++ "@[noinline] def f (n : Nat) (a : List Nat) : Nat := let s := (a.map Nat.succ).foldl Nat.add 0; if s % 3 == 0 then costly s else if s % 3 == 1 then costly n + 1 else 5\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := f a.size a.toList\n", ""),
    (.keeps "two places", costly ++ "@[noinline] def f (n : Nat) (a : List Nat) : Nat := let s := (a.map Nat.succ).foldl Nat.add 0; (if s % 3 == 0 then costly s else if s % 3 == 1 then s * s else 5) + costly n\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := f a.size a.toList\n", ""),
    -- each `List.map` that stays reverses its own list
    (.installs, "@[noinline] def f (a : List Nat) : Nat × List Nat × List Nat := ((a.map Nat.succ).foldl Nat.add 0, a.map (· * 2), a.map (· * 3))\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := let (n, b, c) := f a.toList; n + b.headD 0 + c.headD 0\n", ""),
    -- a relation can be made by code that panics or does not end
    (.keeps "Array.get!Internal", "instance : Inhabited (LT Nat) := ⟨⟨Nat.lt⟩⟩\n@[noinline] def bad (a : Array Nat) : LT Nat := (Array.mkEmpty a.size : Array (LT Nat))[0]!\n" ++
      "@[noinline] def test (a : Array Nat) : Decidable (((Array.mkEmpty (a.size + 1) : Array (LT Nat)).push (bad a)).size = 1) := inferInstance\n" ++
      "@[noinline] def f (b : Bool) (a : Array Nat) : Nat := if b then let t := @decide _ (test a); (a.map fun x => if t then x + 1 else x).foldl Nat.add 0 else 0\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := f (a.size > 99) a\n", ""),
    -- a relation of the program that is one at once is no reason
    (.installs, "structure P where\n  x : Nat\ninstance : LT P := ⟨fun a b => a.x < b.x⟩\ninstance (a b : P) : Decidable (a < b) := inferInstanceAs (Decidable (a.x < b.x))\n" ++
      "@[noinline] def f (a : Array Nat) : Nat := (a.map P.mk).foldl (fun s p => if P.mk 3 < p then s + p.x else s) 0\n" ++ run, ""),
    -- what Lean's compiler shares within one call: a producer of two folds, and a value that is the first of the fold too
    (.keeps "more", costly ++ "@[noinline] def run (a : Array Nat) : Nat := (a.map costly).foldl Nat.add 0 + (a.map costly).foldl Nat.max 0\n", ""),
    (.installs, costly ++ "@[noinline] def f (n : Nat) (a : List Nat) : Nat := let k := costly n; (a.map (· + k)).foldl Nat.add (costly n)\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := f a.size a.toList\n", ""),
    -- Lean would compute an instance or a test in each round that `f` computes once, and the rule drops another call of the same function
    (.keeps "in each round", "class Offset where\n  offset : Nat\n@[noinline] def heavy (n : Nat) : Offset := ⟨(List.replicate n n).length⟩\n" ++
      "def move (p : Offset × Nat) (a : Array Nat) : Array Nat := a.map (· + p.1.offset + p.2)\n@[noinline] def f (n : Nat) (a : Array Nat) : Nat :=\n" ++
      "  (move (heavy n, 0) ((a.map fun x => (x, (heavy x).offset)).map (·.1))).foldl Nat.add 0\n@[noinline] def run (a : Array Nat) : Nat := f a.size a\n", ""),
    (.keeps "in each round", costly ++ "class Offset where\n  offset : Nat\n@[instance_reducible] def mkOffset (n : Nat) : Offset := ⟨costly n⟩\n" ++
      "def move (p : Offset × Nat) (a : Array Nat) : Array Nat := (a.map fun x => (costly (x % 2), x + p.1.offset + p.2)).map (·.2)\n" ++
      "@[noinline] def f (n : Nat) (a : Array Nat) : Nat := (move (mkOffset n, 0) a).foldl (· + ·) 0\n@[noinline] def run (a : Array Nat) : Nat := f a.size a\n", ""),
    (.keeps "in each round", "def move {p : Prop} (d : Decidable p × Nat) (a : List Nat) : List Nat := (a.map fun x => (decide ([x] = [x]), if @decide p d.1 then x + d.2 else x)).map (·.2)\n" ++
      "@[noinline] def f (l1 l2 a : List Nat) : Nat := (move ((inferInstance : Decidable (l1 = l2)), 1) a).foldl (· + ·) 0\n@[noinline] def run (a : Array Nat) : Nat := f a.toList a.toList a.toList\n", ""),
    (.keeps "in each round", "def pick (t : Bool) (a : Array Nat) : Array Nat := a.map fun x => if t then x + 1 else x\n" ++
      "@[noinline] def f (b c : Nat) (a : Array Nat) : Nat := (pick (b = c) a).foldl (· + ·) 0\n@[noinline] def run (a : Array Nat) : Nat := f a.size 3 a\n", ""),
    -- `n` in two ways, a loop in a loop, and another loop of `f` that does the same
    (.keeps "in each round", costly ++ moved ++ "@[noinline] def f (n : Nat) (a : Array Nat) : Nat := (move (heavy (if n == 0 then 1 else n), 0) ((a.map fun x => (x, (heavy x).offset)).map (·.1))).foldl Nat.add 0\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := f a.size a\n", ""),
    (.keeps "in each round", costly ++ moved ++ "@[noinline] def f (ns : Array (Nat × Array Nat)) : Array Nat :=\n" ++
      "  ns.map fun p => (move (heavy p.1, 0) ((p.2.map fun x => (x, (heavy x).offset)).map (·.1))).foldl Nat.add 0\n@[noinline] def run (a : Array Nat) : Nat := (f #[(a.size, a)]).size\n", ""),
    (.keeps "in each round", costly ++ moved ++ "@[noinline] def f (n : Nat) (a b : Array Nat) : Nat :=\n" ++
      "  (move (heavy n, 0) a).foldl Nat.add 0 + ((b.map fun x => (x, (heavy n).offset)).map (·.1)).foldl Nat.add 0\n@[noinline] def run (a : Array Nat) : Nat := f a.size a #[]\n", ""),
    -- a small step that takes long: an array that is shared is copied
    (.keeps "in each round", "class Offset where\n  offset : Nat\n@[instance_reducible] def mkOffset (b : Array Nat) : Offset := ⟨(b.push 1).size⟩\n" ++
      "def move (p : Offset × Nat) (a : Array Nat) : Array Nat := a.map (· + p.1.offset + p.2)\n" ++
      "@[noinline] def f (b a : Array Nat) : Nat := (move (mkOffset b, 0) a).foldl (· + ·) 0\n@[noinline] def run (a : Array Nat) : Nat := f a a\n", ""),
    (.keeps "in each round", "def pick (t : Bool) (a : Array Nat) : Array Nat := a.map fun x => if t then x + 1 else x\n@[noinline] def f (b c : Nat) (tiny a : Array Nat) : Nat :=\n" ++
      "  tiny.foldl (fun s y => if b = c then s + y else s) 0 + (pick (b = c) a).foldl (· + ·) 0\n@[noinline] def run (a : Array Nat) : Nat := f a.size 3 #[1] a\n", ""),
    -- the test stays before the loop and is in the loop too; in the second and third the rule drops another call of the same function
    (.keeps "in each round", "def pick (t : Bool) (a : Array Nat) : Array Nat := a.map fun x => if t then x + 1 else x\n@[noinline] def f (b c : Nat) (a : Array Nat) : Bool × Nat :=\n" ++
      "  let t := b == c\n  (t, (pick t a).foldl Nat.add 0)\n@[noinline] def run (a : Array Nat) : Nat := (f a.size 3 a).2\n", ""),
    (.keeps "in each round", "def pick (t : Bool) (a : Array Nat) : Array Nat := (a.map fun x => (x == 7 * x, if t then x + 1 else x)).map (·.2)\n@[noinline] def f (b c : Nat) (a : Array Nat) : Bool × Nat :=\n" ++
      "  let t := b == c\n  (t, (pick t a).foldl Nat.add 0)\n@[noinline] def run (a : Array Nat) : Nat := (f a.size 3 a).2\n", ""),
    (.keeps "in each round", "def pick (t : Bool) (a : Array String) : Array Nat := (a.map fun x => (x == x ++ x, if t then x.length + 1 else 0)).map (·.2)\n" ++
      "@[noinline] def f (b c : String) (a : Array String) : Bool × Nat :=\n  let t := b == c\n  (t, (pick t a).foldl Nat.add 0)\n@[noinline] def run (a : Array Nat) : Nat := (f (toString a.size) \"3\" (a.map toString)).2\n", ""),
    (.keeps "in each round", "def pick (t : Bool) (a : Array Nat) : Array Nat := a.map fun x => if t then x + 1 else x\n" ++
      "@[noinline] def f (b c : Nat) (a : Array Nat) : Nat := (pick (b ≤ c) a).foldl (· + ·) 0 + (if b ≤ c then 1 else 0)\n@[noinline] def run (a : Array Nat) : Nat := f a.size 3 a\n", ""),
    -- a function that is handed on and called once before the loop
    (.keeps "in each round", "def pick (q : Unit → Bool) (a : Array Nat) : Array Nat := let t := q (); a.map fun x => if t then x + 1 else x\n" ++
      "@[noinline] def f (b c : Nat) (a : Array Nat) : Nat := (pick (fun _ => b == c) a).foldl Nat.add 0\n@[noinline] def run (a : Array Nat) : Nat := f a.size 3 a\n", ""),
    (.keeps "in each round", "def pick (q : Unit → Bool) (a : Array Nat) : Array Nat := let t := q (); a.map fun x => if t then x + 1 else x\n" ++
      "@[noinline] def f (b c : String) (a : Array Nat) : Nat := (pick (fun _ => b == c) a).foldl Nat.add 0\n@[noinline] def run (a : Array Nat) : Nat := f (toString a.size) \"3\" a\n", ""),
    -- a thousand calls before the loop
    (.keeps "in each round", "@[noinline] def h0 (x : Nat) := (x == 3).toUInt8\n" ++ String.join ((List.range 9).map fun i => s!"@[noinline] def h{i + 1} (x : Nat) := h{i} x + h{i} (x + 1)\n") ++
      "@[noinline] def mask (x : Nat) := h0 (x + 0) + h1 (x + 1) + h2 (x + 2) + h5 (x + 5) + h6 (x + 6) + h7 (x + 7) + h8 (x + 8) + h9 (x + 9)\n" ++
      "def pick (t : Bool) (a : Array Nat) : Array Nat := a.map fun x => if t then x + 1 else x\n@[noinline] def f (m b c : Nat) (a : Array Nat) : UInt8 × Bool × Nat :=\n" ++
      "  let t := b == c\n  (mask m, t, (pick t a).foldl Nat.add 0)\n@[noinline] def run (a : Array Nat) : Nat := (f 1 a.size 3 a).2.2\n", ""),
    -- functions that call each other in a circle are one loop, wherever `f` enters it, and the comparison is in the last one
    (.keeps "in each round", "mutual\n@[noinline] def left (n : List Nat) (b c : Nat) : Bool := match n with | [] => false | _ :: k => !(right k b c)\n" ++
      "@[noinline] def right (n : List Nat) (b c : Nat) : Bool := match n with | [] => false | _ :: k => if b == c then true else !(left k b c)\nend\n" ++
      "@[noinline] def f (n : List Nat) (b c : Nat) (a : Array (Array Nat)) : Bool × Nat :=\n" ++
      "  (left n b c, (a.map fun xs => xs.foldl (fun s x => if b == c then s + x else s) 0).foldl Nat.add 0)\n@[noinline] def run (a : Array Nat) : Nat := (f a.toList a.size 3 #[a, a]).2\n", ""),
    (.keeps "in each round", "mutual\n@[noinline] def one (n : List Nat) (b c : Nat) : Bool := match n with | [] => false | _ :: k => !(two k b c)\n" ++
      "@[noinline] def two (n : List Nat) (b c : Nat) : Bool := match n with | [] => true | _ :: k => !(three k b c)\n" ++
      "@[noinline] def three (n : List Nat) (b c : Nat) : Bool := match n with | [] => false | _ :: k => if b == c then true else !(one k b c)\nend\n" ++
      "@[noinline] def f (n : List Nat) (b c : Nat) (a : Array (Array Nat)) : Bool × Nat :=\n" ++
      "  (one n b c, (a.map fun xs => xs.foldl (fun s x => if b == c then s + x else s) 0).foldl Nat.add 0)\n@[noinline] def run (a : Array Nat) : Nat := (f a.toList a.size 3 #[a, a]).2\n", ""),
    -- nor does a loop that such a circle calls hide it
    (.keeps "in each round", "@[noinline] def same (l : List Nat) (b c : Nat) : Nat := l.foldl (fun s x => if b == c then s + x else s) 0\n" ++
      "mutual\n@[noinline] def left (n : List Nat) (b c : Nat) : Nat := match n with | [] => 0 | _ :: k => right k b c + 1\n" ++
      "@[noinline] def right (n : List Nat) (b c : Nat) : Nat := match n with | [] => 0 | _ :: k => same n b c + left k b c\nend\n" ++
      "@[noinline] def f (n : List Nat) (b c : Nat) (a : Array (Array Nat)) : Nat × Nat :=\n" ++
      "  (left n b c, (a.map fun xs => xs.foldl (fun s x => if b == c then s + x else s) 0).foldl Nat.add 0)\n@[noinline] def run (a : Array Nat) : Nat := (f a.toList a.size 3 #[a, a]).2\n", ""),
    -- a function that calls itself runs its last branch once, and Lean leaves only this branch where it knows the argument
    (.keeps "in each round", costly ++ "class Offset where\n  offset : Nat\n@[inline_if_reduce] def last (n : Nat) : List Unit → Nat\n  | [] => costly n\n  | _ :: ks => last n ks + costly ks.length\n" ++
      "@[instance_reducible] def mkOffset (ks : List Unit) (n : Nat) : Offset := ⟨last n ks⟩\n" ++
      "def move (p : Offset × Nat) (a : Array Nat) : Array Nat := (a.map fun x => (costly (x % 2), x + p.1.offset + p.2)).map (·.2)\n" ++
      "@[noinline] def helper (ks : List Unit) (n : Nat) (a : Array Nat) : Array Nat := move (mkOffset ks n, 0) a\n" ++
      "@[noinline] def f (n : Nat) (a : Array Nat) : Nat := (helper [] n a).foldl (· + ·) 0\n@[noinline] def run (a : Array Nat) : Nat := f a.size a\n", ""),
    -- the same with one round before it, which does the work
    (.keeps "in each round", costly ++ "class Offset where\n  offset : Nat\n@[inline_if_reduce] def first (n : Nat) : List Unit → Nat\n  | [] => 0\n  | _ :: ks => costly n + first n ks\n" ++
      "@[instance_reducible] def mkOffset (ks : List Unit) (n : Nat) : Offset := ⟨first n ks⟩\n" ++
      "def move (p : Offset × Nat) (a : Array Nat) : Array Nat := (a.map fun x => (costly (x % 2), x + p.1.offset + p.2)).map (·.2)\n" ++
      "@[noinline] def helper (ks : List Unit) (n : Nat) (a : Array Nat) : Array Nat := move (mkOffset ks n, 0) a\n" ++
      "@[noinline] def f (n : Nat) (a : Array Nat) : Nat := (helper [()] n a).foldl (· + ·) 0\n@[noinline] def run (a : Array Nat) : Nat := f a.size a\n", ""),
    -- two functions, of which one stays
    (.keeps "in each round", costly ++ "class Offset where\n  offset : Nat\nmutual\n@[inline_if_reduce] def ping (n : Nat) : List Unit → Nat\n  | [] => pong n []\n  | _ :: ks => pong n ks + costly ks.length\n" ++
      "@[noinline] def pong (n : Nat) : List Unit → Nat\n  | [] => costly n\n  | _ :: ks => ping n ks + costly ks.length\nend\n" ++
      "@[instance_reducible] def mkOffset (ks : List Unit) (n : Nat) : Offset := ⟨ping n ks⟩\n" ++
      "def move (p : Offset × Nat) (a : Array Nat) : Array Nat := (a.map fun x => (pong (x % 2) [], x + p.1.offset + p.2)).map (·.2)\n" ++
      "@[noinline] def helper (ks : List Unit) (n : Nat) (a : Array Nat) : Array Nat := move (mkOffset ks n, 0) a\n" ++
      "@[noinline] def f (n : Nat) (a : Array Nat) : Nat := (helper [] n a).foldl (· + ·) 0\n@[noinline] def run (a : Array Nat) : Nat := f a.size a\n", ""),
    -- the call is in a version of a helper of the program that Lean makes for the instance
    (.keeps "in each round", "class Same where\n  same : Bool\n@[instance_reducible] def mkSame (b c : Nat) : Same := ⟨b == c⟩\n" ++
      "def add [o : Same] (s x : Nat) : Nat :=\n  let a1 := s + x\n  let a2 := (a1 ^^^ 1) + (x ^^^ 2)\n  let a3 := (a2 ^^^ 3) + (x ^^^ 4)\n  let a4 := (a3 ^^^ 5) + (x ^^^ 6)\n  let a5 := (a4 ^^^ 7) + (x ^^^ 8)\n  if o.same then a5 + 1 else a5\n" ++
      "def wrap (o : Same) (a : Array Nat) : Array Nat := a.map fun x => @add o 0 x\n" ++
      "@[noinline] def f (b c : Nat) (a : Array Nat) : Nat := let o := mkSame b c; (wrap o (a.map (· + 1))).foldl (· + ·) 0\n@[noinline] def run (a : Array Nat) : Nat := f a.size 3 a\n", ""),
    (.keeps "in each round", costly ++ "class Offset where\n  offset : Nat\n@[instance_reducible] def mkOffset (n : Nat) : Offset := ⟨costly n⟩\n" ++
      "def add [o : Offset] (s x : Nat) : Nat :=\n  let a1 := s + x\n  let a2 := (a1 ^^^ 1) + (x ^^^ 2)\n  let a3 := (a2 ^^^ 3) + (x ^^^ 4)\n  let a4 := (a3 ^^^ 5) + (x ^^^ 6)\n  let a5 := (a4 ^^^ 7) + (x ^^^ 8)\n  a5 + o.offset\n" ++
      "def wrap (o : Offset) (a : Array Nat) : Array Nat := (a.map fun x => (costly (x % 2), @add o 0 x)).map (·.2)\n" ++
      "@[noinline] def f (n : Nat) (a : Array Nat) : Nat := let o := mkOffset n; (wrap o (a.map (· + 1))).foldl (· + ·) 0\n@[noinline] def run (a : Array Nat) : Nat := f a.size a\n", ""),
    -- the call is in a `fun` that Lean made for `seed`, and takes again because it is the same
    (.keeps "in each round", costly ++ "class Offset where\n  offset : UInt16\n@[instance_reducible] def mkOffset (n : Nat) : Offset := ⟨(costly n).toUInt16⟩\n" ++
      "@[noinline] def seed (n : Nat) (k z x : UInt16) : UInt16 × UInt16 :=\n  let p := (z, x + k)\n  (p.1, (Option.merge (fun _ _ =>\n    let r : UInt16 := (costly n).toUInt16\n    let a1 := p.2 ^^^ k\n    let a2 := (a1 ^^^ p.2) + (p.2 ^^^ k)\n    let a3 := (a2 ^^^ p.2) + (a1 ^^^ k)\n    let a4 := (a3 ^^^ a2) + (a1 ^^^ p.2)\n    a4 + r + z) (some z) (some z)).getD z)\n" ++
      "@[noinline] def stage (n : Nat) (k z : UInt16) (ps : List (Bool × UInt16)) : List UInt16 := ps.map fun p => if p.1 then (seed n k z p.2).2 else p.2 + k\n" ++
      "@[noinline] def wrap (o : Offset) (k z : UInt16) (ys : List UInt16) : List UInt16 := ys.map fun y =>\n  (Option.merge (fun _ _ =>\n    let r : UInt16 := o.offset\n    let a1 := y ^^^ k\n    let a2 := (a1 ^^^ y) + (y ^^^ k)\n    let a3 := (a2 ^^^ y) + (a1 ^^^ k)\n    let a4 := (a3 ^^^ a2) + (a1 ^^^ y)\n    a4 + r + z) (some z) (some z)).getD z\n" ++
      "@[noinline] def f (k : UInt16) (n : Nat) (z init : UInt16) (a : List UInt16) : Nat × UInt16 :=\n  let o := mkOffset n\n  (n, (wrap o k z (stage n k z (a.map fun x => (false, x)))).foldl (· + ·) init)\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := (f 3 a.size 1 2 (a.toList.map (·.toUInt16))).2.toNat\n", ""),
    -- a constant that Lean made for `seed` holds a function of the library, which `f` calls once
    (.keeps "two places", "@[noinline] def seed (o : Option Int) : Option Int := Option.merge (Int.Cooper.resolve_left_inv 0) o o\n@[noinline] def keepFirst (_ : UInt16) (a _ : Int) : Int := a\n" ++
      "@[noinline] def stage (ps : List (Bool × UInt16)) : List (UInt16 × UInt16) := ps.map fun p =>\n  if p.1 then\n    let v : Int := Int.Cooper.resolve_left_inv (Int.ofNat p.2.toNat) (Int.ofNat p.2.toNat) (Int.ofNat p.2.toNat)\n" ++
      "    let m := Option.merge (keepFirst p.2) (some v) (some v)\n    (0, ((Option.merge (keepFirst p.2) m m).getD 0).toNat.toUInt16)\n  else (0, p.2 + 1)\n" ++
      "@[noinline] def wrap (qs : List (UInt16 × UInt16)) : List UInt16 := qs.map fun q =>\n  let v : Int := Int.ofNat q.2.toNat\n  ((Option.merge (Int.Cooper.resolve_left_inv (Int.ofNat q.1.toNat)) (some v) (some v)).getD 0).toNat.toUInt16 + q.2\n" ++
      "@[noinline] def f (k : Int) (init : UInt16) (a : List UInt16) : UInt16 :=\n  let s := (wrap (stage (a.map fun x => (false, x)))).foldl (· + ·) init\n  if Int.Cooper.resolve_left_inv k k k == k then s else s + 1\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := (f 3 2 (a.toList.map (·.toUInt16))).toNat\n", ""),
    -- such a version without work of its own
    (.installs, "def sumOf {α : Type} [Add α] [Mul α] (s x : α) : α :=\n  let y := x * x\n  let z := s + y * x\n  let u := z * y + s\n  let v := u * z + y\n  v * u + z * v + u * u + x * v\n" ++
      "@[noinline] def f (a : Array Nat) : Nat := (a.map (· + 1)).foldl (fun s x => sumOf s x % 1000) 0\n@[noinline] def run (a : Array Nat) : Nat := f a\n", ""),
    -- two calls of one version, also if a declaration has a name with which that of the version starts
    (.keeps "two places", "def sumOf {α : Type} [Add α] [Mul α] (s x : α) : α :=\n  let y := x * x\n  let z := s + y * x\n  let u := z * y + s\n  let v := u * z + y\n  v * u + z * v + u * u + x * v\n" ++
      "namespace sumOf\ndeclare_syntax_cat _at\nsyntax ident : _at\nend sumOf\n" ++
      "@[noinline] def f (a : Array Nat) : Nat := (a.map (· + 1)).foldl (fun s x => (sumOf s x + sumOf x s) % 1000) 0\n@[noinline] def run (a : Array Nat) : Nat := f a\n", ""),
    -- constructors that are C functions
    (.keeps "in each round", "class Offset where\n  offset : Nat\n@[instance_reducible] def mkOffset (l : List Nat) : Offset := ⟨(Array.mk l).size⟩\n" ++
      "def move (p : Offset × Nat) (a : Array Nat) : Array Nat := a.map (· + p.1.offset + p.2)\n" ++
      "@[noinline] def f (l : List Nat) (a : Array Nat) : Nat := (move (mkOffset l, 0) a).foldl (· + ·) 0\n@[noinline] def run (a : Array Nat) : Nat := f a.toList a\n", ""),
    (.keeps "in each round", "class Offset where\n  offset : Nat\n@[instance_reducible] def mkOffset (b : Array UInt8) : Offset := ⟨(ByteArray.mk b).size⟩\n" ++
      "def move (p : Offset × Nat) (a : Array Nat) : Array Nat := a.map (· + p.1.offset + p.2)\n" ++
      "@[noinline] def f (b : Array UInt8) (a : Array Nat) : Nat := (move (mkOffset b, 0) a).foldl (· + ·) 0\n@[noinline] def run (a : Array Nat) : Nat := f (a.map (·.toUInt8)) a\n", ""),
    -- an array of arrays, with loops of one kind outside and inside
    (.installs, "@[noinline] def f (a : Array (Array Nat)) : Nat := (((a.map fun r => r.map (· + 1)).filter fun r => r.size > 0).map fun r => r.foldl (· + ·) 0).foldl (· + ·) 0\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := f #[a, a]\n", ""),
    -- `f` does the same in each round too
    (.installs, costly ++ "@[noinline] def f (n : Nat) (a : Array Nat) : Nat := (a.map fun x => x + costly n + n * 2).foldl Nat.add 0\n@[noinline] def run (a : Array Nat) : Nat := f a.size a\n", ""),
    -- a loop in a loop that depends on the outer one is no such call
    (.installs, "@[noinline] def f (b a : Array Nat) : Nat := (a.map fun x => b.foldl (fun s y => s + x * y) 0).foldl Nat.add 0\n@[noinline] def run (a : Array Nat) : Nat := f a a\n", ""),
    -- Lean knows `ord` in both functions, so neither maps `big`
    (.installs, "@[noinline] def f (a big : List Nat) : Nat × List Nat :=\n  let ord := Ordering.lt\n  ((a.map (· + 1)).foldl (· + ·) (let q := match big.map (· * 3) with | [] => 1 | x :: _ => x\n" ++
      "    match ord with | .lt => 0 | .eq => q | .gt => q + 1), big)\n@[noinline] def run (a : Array Nat) := f a.toList a.toList\n", ""),
    -- names of the source that look like what is counted, or like a part of `f`
    (.keeps "more", "@[noinline] def small (n : Nat) := (Array.range n).size\n@[noinline] def f (_ : Nat) (a : List Nat) : Nat := (a.map small).foldl Nat.add 0 + (a.map small).foldl Nat.max 0\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := f a.size a.toList\n", ""),
    (.keeps "more", "@[noinline] def f._heavy (n : Nat) := (Array.range n).size\n@[noinline] def f (_ : Nat) (a : List Nat) : Nat := (a.map f._heavy).foldl Nat.add 0 + (a.map f._heavy).foldl Nat.max 0\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := f a.size a.toList\n", ""),
    -- a function of the toolchain that takes long with a big argument
    (.keeps "Array.range", "@[noinline] def f (n : Nat) (a : Array Nat) : Nat := (a.map fun x => (Array.range (x + n)).size).foldl Nat.add 0 + (a.map fun x => (Array.range (x + n)).size).foldl Nat.max 0\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := f a.size a\n", ""),
    -- a constant of the source that both read is no reason, but one that Lean made of the same term is
    (.installs, costly ++ "def tab : List Nat := (List.range 1000).map costly\n@[noinline] def f (n : Nat) : Nat := (tab.filter (· > n)).foldl Nat.add n\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := f a.size\n", ""),
    (.keeps "computed once", costly ++ "def tab : List Nat := (List.range 1000).map costly\n@[noinline] def helper (_ : Nat) := (List.range 1000).map costly\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := (tab.filter (· > a.size)).foldl Nat.add 0 + (helper a.size).foldl Nat.add 0\n", ""),
    -- the recursion comes to the same term from both sides, once inside of a constant and once outside, in either order
    (.keeps "computed once", mutually ++ "@[noinline] def run (a : Array Nat) : Nat := tab + second a.size + (a.map Nat.succ).foldl Nat.add 0\n", ""),
    (.keeps "computed once", mutually ++ "@[noinline] def run (a : Array Nat) : Nat := second a.size + tab + (a.map Nat.succ).foldl Nat.add 0\n", ""),
    -- a constant that holds a function: what this one reads is no part of the constant
    (.keeps "computed once", costly ++ "@[noinline] def helper (n : Nat) := n + costly 1000\n@[noinline] def box : Nat × (Nat → Nat) := (7, helper)\n" ++
      "@[noinline] def run (a : Array Nat) : Nat := (a.map fun x => box.2 x).foldl (fun s _ => s + 1) box.1\n", ""),
    -- also if its own first value takes the work, and not a term that Lean takes out of it
    (.keeps "box is computed once", costly ++ "@[noinline] def mk (n : Nat) : Nat × (Nat → Nat) := let k := costly n; (k, fun x => x + k)\n@[noinline] def seed : Nat × Nat := (991, 9)\n" ++
      "@[noinline] def box := match seed with | (a, b) => mk (a + b)\n@[noinline] def run (a : Array Nat) : Nat := (a.map fun x => box.2 x).foldl Nat.add box.1\n", ""),
    -- each constant reads the two before it: looked at once each, not once for each way to it
    (.installs, "@[noinline] def mix (a b : Nat) := (a + b) % 10000\ndef c0 := (List.range 1000).length\ndef c1 := mix c0 1\n" ++
      String.join ((List.range 40).map fun i => s!"def c{i + 2} := mix c{i + 1} c{i}\n") ++
      "@[noinline] def f (a : Array Nat) : Nat := (a.map Nat.succ).foldl Nat.add c41\n" ++ run, "")]

-- two branches of one case; a join point, its own branches, and those of the case that jumps to it
#guard !Silent.together [.inr 0] [.inr 1, .inr 0] && !Silent.together [.inl `j, .inr 0] [.inl `j, .inr 1]
#guard Silent.together [.inr 0] [] && Silent.together [.inr 0, .inr 1] [.inr 0] && Silent.together [.inl `j, .inr 0] [.inr 1] && Silent.together [.inl `j, .inr 0] [.inl `k, .inr 1]

-- the new function has to borrow the same arguments, and Lean has to know the same about the values that it returns
@[noinline] def borrows (a : Array Nat) : Nat := a.size
@[noinline] def takes (a : Array Nat) : Array Nat := a.push 1
@[noinline] def never (a : Array Nat) : Option Nat := if a.size > 3 then none else none
@[noinline] def perhaps (a : Array Nat) : Option Nat := a[0]?
run_cmd Elab.Command.liftCoreM do
  for (f, new, same) in [(``takes, ``borrows, false), (``borrows, ``borrows, true), (``borrows, ``takes, false), (``perhaps, ``never, false), (``never, ``perhaps, false)] do
    unless (← Silent.sameToCallers f new) == same do throwError "{f}, {new}"

-- two functions that call each other: what one calls does not depend on which was looked at before
run_cmd Elab.Command.liftCoreM <| IO.FS.withTempDir fun dir => do
  IO.FS.writeFile (dir / "P.lean") ("@[noinline] def h (n : Nat) := n * n\nmutual\n@[noinline] def g : Nat → Nat → Nat\n  | 0, m => h m\n  | n + 1, m => k n m + k n (m + 1)\n" ++
    "@[noinline] def k : Nat → Nat → Nat\n  | 0, _ => 0\n  | n + 1, m => g n m + 2\nend\n@[noinline] def own : Nat → Nat → Nat\n  | 0, m => h m\n  | n + 1, m => own n m + 1\n")
  BuildExe.withElaboratedFile (dir / "P.lean").toString `Main do
    let tangled ← Silent.tangled [`g, `own]
    let count (first : List Name) (n : Name) : CoreM Silent.Calls := do
      let act := do for n in first do discard (Silent.callsOf n)
                    Silent.callsOf n
      act.run' { root := `f, choose := max, tangled }
    for n in [`g, `k] do
      let (a, b, c) := (← count [] n, ← count [`g] n, ← count [`k] n)
      unless a.toList == b.toList && a.toList == c.toList && a.getD (.function n) 0 == 1 do throwError "{n}: {a.toList}, {b.toList}, {c.toList}"
    unless (← count [] `own).getD (.function `h) 0 == 1000 do throwError "{(← count [] `own).toList}"

-- `f` uses its array up, so Lean computes `k` in `run` before the test; also with the new function, which would only borrow it
run_cmd Elab.Command.liftCoreM do
  let src := fold ++ "@[noinline] def loud (a : Array Nat) : Nat := a[7]!\n@[noinline] def other (n : Nat) : Bool := #[true][n]!\n" ++
    "@[noinline] def run (n : Nat) (a : Array Nat) : Nat := let k := loud a; let s := f a; if other n then s else k + s\n"
  let order (calls : List (List Name)) := calls.map (·.filter [`loud, `other].contains)
  let (entries, new, _) ← build src
  let (_, old, _) ← build src (rewrite := false)
  unless entries.size == 1 && entries.all installed && order old == [[`other, `loud]] && order new == order old do throwError "{entries}, {old}, {new}"

-- the identity that takes its argument: Lean's compiler gives its parameter away, and nobody sees the attribute that makes it so
run_cmd Elab.Command.liftCoreM <| IO.FS.withTempDir fun dir => do
  IO.FS.writeFile (dir / "P.lean") (fold ++ run)
  BuildExe.withElaboratedFile (dir / "P.lean").toString `Main (rewrites := some (← IO.mkRef [])) do
    let id := SourceRewrite.takesName `f
    for n in [id, id ++ `_redArg] do
      let some d ← Compiler.LCNF.getImpureSignature? n | throwError "no {n}"
      if d.params.any (·.borrow) || (getExportNameFor? (← getEnv) n).isSome then throwError "{n} borrows or is exported"

run_cmd Elab.Command.liftCoreM do
  -- an error before the last command is an error
  for src in ["def bad : Nat := true\n" ++ fold ++ run, fold ++ "theorem bad : 1 = 2 := by decide\n" ++ run,
      "local attribute [inline]\n" ++ fold ++ run, fold ++ run ++ "def bad : Nat := )\n"] do
    let accepted ← try discard (build src); pure true catch _ => pure false
    if accepted then throwError "accepted: {src}"
  -- also in the header, with the messages of stock Lean
  let printed (rewrites : Option (IO.Ref (List String))) : IO String := IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "P.lean") ("import Std.Missing\n" ++ fold)
    let (text, accepted) ← IO.FS.withIsolatedStreams do
      try BuildExe.withElaboratedFile (dir / "P.lean").toString `Main (rewrites := rewrites) (pure true) catch _ => pure false
    if accepted then throw <| IO.userError "accepted"
    return text.replace dir.toString ""
  let text ← printed (some (← IO.mkRef []))
  unless contains text "Missing" && text == (← printed none) do throwError "other messages: {text}"
  -- without the toolchain's `Init` nothing is rewritten
  let (entries, _) ← build ("prelude\nimport Init.Data.Array.Lemmas\n" ++ fold ++ run)
  unless entries.isEmpty do throwError "{entries}"
  -- an error after a rewrite is reported once, and each command ran once
  let file ← IO.FS.withTempDir fun dir => do
    let mark := dir / "ran"
    let src := fold ++ s!"#eval (do (← IO.FS.Handle.mk {repr mark.toString} .append).putStrLn \"x\" : IO Unit)\ndef bad : Bool := 3\n"
    if ← (try discard (build src); pure true catch _ => pure false) then throwError "accepted"
    IO.FS.lines mark
  unless file.size == 1 do throwError "{file}"

-- what is computed once stays out of the code of the loop, also where Lean's compiler copies the value of a `let`
run_cmd Elab.Command.liftCoreM do
  let offset := "class Offset where\n  offset : Nat\n@[noinline] def heavy (n : Nat) : Offset := ⟨(List.range n).length⟩\n"
  let move := "def move (p : Offset × Nat) (a : Array Nat) : Array Nat := a.map (· + p.1.offset + p.2)\n"
  let add := "def add (k : Nat) (a : Array Nat) : Array Nat := a.map (· + k)\n"
  let f body := s!"@[noinline] def f (n : Nat) (a : Array Nat) : Nat := {body}\n"
  for (src, yes) in [(offset ++ move ++ f "(move (heavy n, 0) a).foldl (· + ·) 0", false), (offset ++ add ++ f "let c := heavy n; let k := c.offset; (add k a).foldl (· + ·) 0", true),
      (offset ++ add ++ f "let g := fun k => (add k a).foldl (· + ·) 0; g (heavy n).offset", true)] do
    IO.FS.withTempDir fun dir => do
      IO.FS.writeFile (dir / "P.lean") src
      let out ← IO.mkRef []
      let users ← BuildExe.withElaboratedFile (dir / "P.lean").toString `Main (rewrites := some out) do
        (Compiler.LCNF.impureExt.getState (← getEnv)).toList.filterMapM fun (n, d) => do
          let .code c := d.value | return none
          let calls := (← (c.forM fun
            | .let l _ => match l.value with
              | .fap g _ _ | .pap g _ _ => modify (g :: ·)
              | _ => pure ()
            | _ => pure () : StateT (List Name) CoreM Unit).run []).2
          return if calls.contains `heavy then some n else none
      unless users.all [`f, .num `f._fused 1].contains && contains (toString (← out.get)) s!"\"installed\":{yes}" do throwError "{users} call heavy in {src}\n{← out.get}"

-- a program without a rewrite is compiled as without this stage, down to the order in which it releases objects
run_cmd Elab.Command.liftCoreM do
  let released (rewrites : Option (IO.Ref (List String))) : IO (List Name) := IO.FS.withTempDir fun dir => do
    let file := dir / "P.lean"
    IO.FS.writeFile file ("def sum (a : Array Nat) := a.foldl Nat.add 0\n@[noinline] def timed (x : Array Nat) (out : IO.Ref (Option Nat)) : IO Nat := do\n  out.set (some x.size)\n  return x.size\n" ++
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
