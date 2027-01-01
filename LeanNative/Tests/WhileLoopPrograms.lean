import LeanNative.Driver.Optimize
import LeanNative.Tests.StockCodegenPrograms

/-!
# The toolchain's `while` loop on the native backend

This module holds the programs and what the tests share. `WhileLoopTests` runs `cases`, `WhileLoopNameTests` has
programs with a function under a name of the toolchain, `WhileLoopToolchainTests` runs
`toolchains` and `forged`, `WhileLoopRunTests` compares with stock Lean and `WhileLoopEndlessTests` runs the loops that do not end. Each module has
its own time limit. Each imports the one before, so that they run one after the other: a process that `whileCopies` runs in can take 6 GB.

`BuildExe.whileCopies` lets the compiler's copies of the toolchain's `while` loop through, though Lean marks them as unsafe, when a
fresh compile of a safe definition gives the same code. `cases`, `toolchains` and `forged` pin what it takes, and for each refusal
the reason. Two reasons have no test, because we know no input for them: a loop of that name in another module, and a program without
all of `Init`. The rest compares loops with stock Lean: with effects, scans, theorems for the compiler, code that a loop shares with
an `unsafe` function, and loops that do not end.
For those the proofs say nothing, because the semantics describes only runs that end. `copied` keeps the range stage from copying a
loop where that does not pay, and `split` keeps the parts of a refused loop on stock C where they contain no direct allocation,
reuse or box.
-/
namespace LeanNative.Tests.WhileLoop
open Lean LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

/-- Lean's syntax does not allow the exact names of the loop and its copies: `rename` declares `old` again as `new`, `forge` writes only
the compiled code of `old` as `new`. Needs `whileName`. -/
def helpers := "
def rename (old new : Name) (specialize := false) : CoreM Unit := do
  let .defnInfo v ← getConstInfo old | throwError \"no definition\"
  let value := v.value.replace fun e => if e.isConstOf old then some (.const new e.constLevels!) else none
  addDecl (.mutualDefnDecl [{ v with name := new, value }])
  if specialize then Attribute.add new `specialize (← `(attr| specialize))
  compileDecls #[new]
  modifyEnv fun env => (Compiler.implementedByAttr.setParam env (.str .anonymous \"front\") new).toOption.getD env
def forge (old new : Name) : CoreM Unit := do
  let some d := (Compiler.LCNF.impureExt.getState (← getEnv)).find? old | throwError \"no code\"
  modifyEnv (Compiler.LCNF.impureExt.modifyState · (·.insert new { d with name := new }))
elab \"erased!\" : term => return .const whileName [← Meta.mkFreshLevelMVar, ← Meta.mkFreshLevelMVar]
"

def imports := "import LeanNative.Driver.BuildExe
open Lean LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Driver.BuildExe
"

/-- Prints for each declaration of the file that Lean marks as unsafe whether ingest takes it, or both reasons why not: the one of
`whileCopies` and the one that ingest gives. -/
def report := "def report : CoreM Unit := do
  let copies ← whileCopies
  let (m, refused) ← ingestLocalImpureModule (loops := ← acceptedCopies)
  IO.println s!\"loop {(← whileRefusal?).getD \"accepted\"}\"
  for (_, d) in (Compiler.LCNF.impureExt.getState (← getEnv)).toList do
    if !d.safe then
      IO.println s!\"{d.name}: {((copies.lookup d.name).getD \"no copy\").getD \"accepted\"}; {(refused.lookup (mangleDeclName \"\" d.name)).getD (if m.decls.any (·.name == mangleDeclName \"\" d.name) then \"native\" else \"not read\")}\"
"

/-- A program that reports on itself. -/
def probe (decls : String) : String := imports ++ helpers ++ decls ++ report ++ "run_cmd Elab.Command.liftCoreM report\n"

/-- A program that a build could have: it imports no module of ours. -/
def plain (decls : String) : String := s!"import Lean\nopen Lean\ndef whileName : Name := mkPrivateNameCore `Init.While `repeatM.erased\n{helpers}{decls}"

/-- Elaborates each of the given files and reports on it after a line with the name of the file. They all import only `Lean`, and that is
loaded once: it takes far longer than a case. The environment is the one that `withElaboratedFile` gives, which `WhileLoopNameTests` uses. -/
def reporter := imports ++ report ++ "def check (messages : MessageLog) : IO Unit := do
  if messages.hasErrors then
    for m in messages.toList do IO.println (← m.toString)
    throw <| IO.userError \"errors\"
def main (files : List String) : IO Unit := do
  initSearchPath (← resolveLeanSysroot) (← oleanSearchDirs)
  unsafe enableInitializersExecution
  let modules := Elab.headerToImports (← Parser.parseHeader (Parser.mkInputContext \"import Lean\" \"\")).1
  let lean := (← importModules modules {} (loadExts := true)).setMainModule `Probe
  let base := importedOnlyExt.setState lean (some <| .ofKernelEnv lean.toKernelEnv)
  for file in files do
    IO.println file
    let text ← IO.FS.readFile file
    let input := Parser.mkInputContext text file
    let (header, state, messages) ← Parser.parseHeader input
    check messages
    unless (Elab.headerToImports header).map (·.module) == modules.map (·.module) do throw <| IO.userError \"other imports\"
    let final := (← Elab.IO.processCommands input state (Elab.Command.mkState base messages)).commandState
    check final.messages
    let context := { fileName := file, fileMap := text.toFileMap, snap? := none, cancelTk? := none }
    let (_, reported) ← ((Elab.Command.withLoggingExceptions (Elab.Command.liftCoreM report)) context |>.run final).toIO fun _ => IO.userError \"the report failed\"
    let later : Language.SnapshotTree := { element := { diagnostics := .empty }, children := reported.snapshotTasks }
    check <| later.getAll.foldl (· ++ ·.diagnostics.msgLog) reported.messages
"

/-- What the build makes of `Stale.olean`, and then of its source: the reasons, and whether the loop is native. -/
def hydrate := "import LeanNative.Driver.BuildExe
open Lean LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Driver.BuildExe
def say (how : String) : CoreM Unit := do
  for (n, reason) in ← whileCopies do IO.println s!\"{how} {n}: {reason.getD \"accepted\"}\"
def build (how : String) (fromOlean? : Option Name) : IO Unit := do
  let isSource ← IO.mkRef false
  let (m, _, _) ← classifyAndEmitSource \"Stale.lean\" .hybrid (fromOlean? := fromOlean?) (inspect := fun _ _ _ => isSource.set true)
  let loops := m.decls.filter fun d => (d.name.splitOn \"repeatM_erased\").length > 1
  IO.println s!\"{how} build: source {← isSource.get}, native loop {!loops.isEmpty}\"
def main : IO Unit := do
  withImportedOlean `Stale fun _ _ _ => say \"import\"
  build \"import\" (some `Stale)
  withElaboratedFile \"Stale.lean\" `Again (say \"source\")
  build \"source\" none
"

def policy := "unsafe declaration excluded by policy"

/-- The text of `repeatM.erased`, and a check that `whileRefusal?` expects the code of this text, up to the name. -/
def sameText := "
section
variable {α : Type u} {m : Type u → Type v} [Monad m]
@[specialize] partial def again [Nonempty β] (f : α → m (α ⊕ β)) (a : α) : m β :=
  repeatM.body f (again f ·) a
end
run_cmd do
  let env ← getEnv
  let code := (baseCode? env `again).map (·.replace fun e => if e.isConstOf `again then some (.const whileName e.constLevels!) else none)
  unless code == some expectedWhileCode do throwError \"{code}\\n{expectedWhileCode}\"
"

/-- A function with a `while` loop. -/
def halves (head : String) (step := "x / 2") := s!"{head} (n : Nat) : Nat := Id.run do
  let mut x := n
  let mut c := 0
  while x != 0 do
    x := {step}
    c := c + 1
  return c
"

def at' := "_private.Init.While.0.repeatM.erased._at_."
def copyOf (f : String) (n := 0) := s!"{at'}{f}.spec_{n}._redArg"

/-- A user's unsafe function, and a safe one in front of it that `rename` turns to the new name. -/
def own := "unsafe def mine (f : Nat → Nat) (n : Nat) : Nat := if n == 0 then unsafeCast n else f (mine f (n / 2))
@[noinline] def front (_ : Nat → Nat) (n : Nat) : Nat := n
"

/-- A loop with a bounds check that the compiler splits off as `_lam_0`, and a tuple that it builds in `_lam_1`. -/
def total (head : String) (last := "sum") := s!"{head} (b : ByteArray) : Nat × UInt64 := Id.run do
  let mut i := 0
  let mut sum : UInt64 := 0
  while i < b.size do
    let c := b[i]!
    let mut v : UInt64 := 0
    if c < 100 then
      v := c.toUInt64
      i := i + 1
    else
      v := c.toUInt64 + b[i+1]!.toUInt64
      i := i + 2
    sum := sum * 31 + v
  return (i, {last})
"

/-- An `unsafe` function with the same bounds check: the compiler keeps one copy of the lifted code for both. -/
def direct := "@[noinline] unsafe def direct (b : ByteArray) (i : Nat) : UInt8 := if b[i]! < 100 then b[i+1]! else b[i+2]!\n"

def nested (head : String) := s!"{head} (n m : Nat) : IO Unit := do
  let mut i := 0
  while i < n do
    let mut j := m
    while j < i do
      j := j + 1
      IO.println j
    i := i + 1
"

/-- A safe loop in a function that is specialized for `outer`: the copy of the loop is made for a copy, which Lean marks as safe. -/
def through (head : String) := s!"@[specialize] def inner [Monad m] (n : Nat) (act : Nat → m Unit) : m Unit := do
  let mut j := 0
  while j < n do
    act j
    j := j + 1
{head} (n : Nat) : IO Unit := do
  let mut i := 0
  while i < n do
    inner i fun j => IO.println j
    i := i + 1
"

/-- A loop with a call of `step`, which something can turn into another function. -/
def stepped (before after : String) := "@[noinline] def step (x : Nat) : Nat := x / 2\n" ++ before ++ halves "def f" "step x" ++ after
def unsafeStep := "unsafe def evil (x : Nat) : Nat := x / 3 + unsafeCast 0\n"

/-- Another unsafe loop of the toolchain (outside the closed `loopTemplates` table): a copy of it has the code that a fresh compile makes, too. -/
def arrayLoop := "def f (xs : FloatArray) : Nat := Id.run do\n  let mut s := 0\n  for x in xs do if x == 0.0 then s := s + 1\n  return s\n"
def arrayCopy := "_private.Init.Data.FloatArray.Basic.0.FloatArray.forInUnsafe.loop._at_.f.spec_0"

/-- Gives the only unsafe code of the file a name of the `while` loop, everywhere. -/
def renamed := "run_cmd Elab.Command.liftCoreM do
  let ds := (Compiler.LCNF.impureExt.getState (← getEnv)).toList.map (·.2)
  let some old := (ds.find? (!·.safe)).map (·.name) | throwError \"no unsafe code\"
  let some sig ← Compiler.LCNF.getImpureSignature? old | throwError \"no signature\"
  let new := whileName ++ `_at_.f.spec_0
  let to := fun n => if n == old then new else n
  modifyEnv (Compiler.LCNF.impureSigExt.modifyState · (·.insert new { sig with name := new }))
  for d in ds do
    let value ← d.value.mapCodeM (mapCallees fun n => return to n)
    modifyEnv (Compiler.LCNF.impureExt.modifyState · (·.insert (to d.name) { d with name := to d.name, value }))
"

/-- Puts the code of `evil` in the compiler's table as a part of the loop, still under the key `evil`. -/
def misplaced := "run_cmd do
  let some d := (Compiler.LCNF.impureExt.getState (← getEnv)).find? `evil | throwError \"no code\"
  modifyEnv (Compiler.LCNF.impureExt.modifyState · (·.insert `evil { d with name := whileName ++ `_at_.f.spec_0._lam_x }))
"

/-- Changes something about a part of the copy for `f`, after it was made. -/
def redirect (how : String) := total "def f" ++ "run_cmd modifyEnv fun env => " ++ how ++ "\n"

/-- A loop with a call of `step`, a match with a case for all other constructors. For such a match Lean makes a function by recursion and
marks it for the compiler, which reads the cases from its type and never looks at its value. -/
def sparse (step : String) := s!"inductive T (α : Type) | a | b (x : α) (n : Nat) | c (t : T α)\n{step}\n" ++ "def f (t : T Nat) : Nat := Id.run do
  let mut x := t
  let mut c := 0
  while step x > c do
    x := .c x
    c := c + 1
  return c
"

/-- The function of such a match by hand, with the mark: it takes the last case always, and the compiler believes its type. -/
def handmade (shape : String) := sparse <| "def pick (motive : T Nat → Type) (t : T Nat) (_ : (x n : Nat) → motive (.b x n)) (other : t.ctorIdx = t.ctorIdx → motive t) : motive t := other rfl
open Lean in
elab \"shapes!\" : term => return .const (mkPrivateNameCore `Lean.Meta.Constructions.SparseCasesOn `Lean.Meta.sparseCasesOnInfoExt) []
run_cmd modifyEnv (markSparseCasesOn · `pick)
" ++ shape ++ "def step (t : T Nat) : Nat := pick (fun _ => Nat) t (fun x n => x + n) (fun _ => 3)"

/-- Lean's own function under another name, with its type and the right entry in the table; only the value is other: a call of the first. -/
def wrapped := sparse "open Lean in
elab \"shapes!\" : term => return .const (mkPrivateNameCore `Lean.Meta.Constructions.SparseCasesOn `Lean.Meta.sparseCasesOnInfoExt) []
open Lean Elab Command in
run_cmd liftTermElabM do
  let own ← getConstInfoDefn (← Meta.mkSparseCasesOn `T #[`T.b])
  addDecl (.defnDecl { own with name := `pick, value := .const own.name (own.levelParams.map .param) })
  modifyEnv ((shapes!).insert · `pick { indName := `T, majorPos := 2, arity := 5, insterestingCtors := #[`T.b] })
  modifyEnv (markSparseCasesOn · `pick)
def step (t : T Nat) : Nat := @pick Nat (fun _ => Nat) t (fun x n => x + n) (fun _ => 3)"

/-- `(what is tried, declarations, unsafe declarations that ingest takes, unsafe declarations that it refuses with the reason)`. Those of
`selfReporting` use functions of ours, so their files import them. With the copies that nobody calls (`unused`) the lists hold every unsafe declaration. The first line of a pair of cases is the control: it
differs only in the condition. -/
def selfReporting : List (String × String × List String × List (String × String)) :=
  [ ("the text of the loop", sameText, [], ["again", "again._redArg", "again._redArg._lam_0"].map (·, "no copy"))
  , ("another unsafe loop under the name of the `while` loop", arrayLoop ++ renamed, [],
      [(arrayCopy, "no copy"), (at' ++ "f.spec_0", "copy: f reaches other code under a name of the loop")]) ]

@[inherit_doc selfReporting]
def cases : List (String × String × List String × List (String × String)) :=
  let no := "no copy"
  let nobody := "copy: of no safe definition"
  let other (f : String) := s!"copy: {f} compiles to other code"
  let whole (f : String) (n := 0) := [copyOf f n]
  let lams (f : String) := [copyOf f ++ "._lam_0", copyOf f ++ "._lam_1"]
  let all (reason : String) (names : List String) := names.map (·, reason)
  -- Lean's own function that gives the number of a constructor
  let index := all no ["T.ctorIdx._impl", "T.ctorIdx._impl._redArg"]
  let nestedNames := whole "f" 1 ++ whole "f" 2
  let throughNames := s!"{at'}inner._at_.outer.spec_1.spec_1._redArg" :: whole "outer" 2
  [ ("a loop of a safe function", halves "def f", whole "f", [])
  , ("a loop of a private function", halves "private def f" ++ "def g := f\n", whole "_private.Probe.0.f", [])
  , ("an unsafe function", halves "unsafe def f", [], ("f", no) :: all nobody (whole "f"))
  , ("a function without a proof that it ends", halves "partial def f" "if x > 9 then f (x / 2) else x / 2", [], ("f", no) :: all nobody (whole "f"))
  , ("a loop in a loop", nested "def f", nestedNames, [])
  , ("a loop in a loop, unsafe", nested "unsafe def f", [], ("f", no) :: all nobody nestedNames)
  , ("a loop in a loop, partial", (nested "partial def f").replace "IO.println j" "f j 0", [], ("f", no) :: all nobody (whole "f" ++ whole "f" 1))
  , ("a loop through a copy", through "def outer", throughNames, [])
  , ("a loop through a copy, unsafe", through "unsafe def outer", [], ("outer", no) :: all nobody throughNames)
  -- what the function uses goes into the fresh environment too, if it can
  , ("a type of the file", "structure P where\n  a : Nat\n  b : Nat\n" ++ "def f (n : Nat) : Nat := Id.run do
  let mut x : P := ⟨n, 0⟩
  while x.a > 5 do x := { x with a := x.a / 2, b := x.b + 1 }
  return x.b\n", whole "f", [])
  , ("a function marked `inline`", "@[inline] def step (x : Nat) : Nat := (x + 1) / 3 * (x + 2) / (x + 5)\n" ++ halves "def f" "step x", whole "f", [])
  , ("a recursive function", "def step : Nat → Nat\n  | 0 => 0\n  | n + 1 => step n\n" ++ halves "def f" "step x", [],
      all "copy: f does not compile alone" (whole "f"))
  , ("a function without code to look at", "opaque step (x : Nat) : Nat\n" ++ halves "def f" "step x", [],
      all "copy: f uses step, which is neither the toolchain's nor a safe definition of the file" (whole "f"))
  , ("a match with a case for the rest", sparse "def step : T Nat → Nat\n  | .b x n => x + n\n  | _ => 3", whole "f", index)
  , ("such a match with a wrong function", handmade "run_cmd modifyEnv ((shapes!).insert · `pick { indName := `T, majorPos := 1, arity := 4, insterestingCtors := #[`T.b] })\n", [],
      index ++ all "copy: f does not compile alone" (whole "f"))
  , ("such a match with a function that is not in Lean's table", handmade "", [], index ++ all (other "f") (whole "f"))
  , ("such a match with Lean's type and another value", wrapped, [], index ++ all "copy: f does not compile alone" (whole "f"))
  , ("such a match on one of two types that use each other", "mutual\ninductive A | a | b (n : Nat) | c (x : B)\ninductive B | a | b (x : A)\nend\n" ++
      "def step : A → Nat\n  | .b n => n\n  | _ => 3\n" ++ halves "def f" "step (.b (x / 2))", whole "f", all no ["A.ctorIdx._impl", "B.ctorIdx._impl"])
  -- the proof uses `T.b.elim`, which has the mark, too, but is no function for such a match
  , ("a proof by the constructors of a type", "inductive T | a | b (n : Nat) | c
theorem same {m n k : Nat} (h : T.b m = T.b n) (less : n < k) : m < k := by injection h with h; exact h ▸ less
def f (xs : Array Nat) : Nat := Id.run do
  let mut i := 0
  let mut sum := 0
  while h : i < xs.size do
    sum := sum + xs[i]'(same rfl h)
    i := i + 1
  return sum\n", whole "f", all no ["T.ctorIdx._impl"])
  -- the compiler puts other code in the place of a function that the loop calls
  , ("a function in the loop", stepped "" "", whole "f", [])
  , ("an unsafe implementation of it", unsafeStep ++ stepped "attribute [implemented_by evil] step\n" "", [], ("evil", no) :: all (other "f") (whole "f"))
  , ("an unsafe theorem for it", unsafeStep ++ stepped "unsafe axiom u : @step = @evil\nattribute [csimp] u\n" "", [],
      ("evil", no) :: all (other "f") (whole "f"))
  , ("a local unsafe theorem for it", unsafeStep ++ stepped "unsafe axiom u : @step = @evil\nsection\nattribute [local csimp] u\n" "end\n", [],
      ("evil", no) :: all (other "f") (whole "f"))
  , ("an unsafe theorem that comes late", unsafeStep ++ stepped "" "unsafe axiom u : @step = @evil\nattribute [csimp] u\n", whole "f", [("evil", no)])
  , ("other code under the name of the copy", unsafeStep ++ stepped "" "run_cmd Elab.Command.liftCoreM <| forge `evil (whileName ++ `_at_.f.spec_0._redArg)\n",
      [], ("evil", no) :: all (other "f") (whole "f"))
  , ("a part of the copy under another key", unsafeStep ++ stepped "" misplaced, [],
      all s!"copy: the compiler's code of '{at'}f.spec_0._lam_x' is stored under the name 'evil'" (s!"{at'}f.spec_0._lam_x" :: whole "f"))
  -- real hits in the compiler's cache of lifted functions, and of copies: the code decides, not for whom it was made first
  , ("parts", total "def f", whole "f" ++ lams "f", [])
  , ("a part that an unsafe function uses later", total "def f" ++ direct, whole "f" ++ lams "f", [("direct", no)])
  , ("a part that an unsafe function had first", direct ++ total "def f", whole "f" ++ [copyOf "f" ++ "._lam_1"], [("direct", no), ("direct._lam_0", no)])
  , ("a loop that an unsafe function uses later", total "def f" ++ total "unsafe def g" "sum + 1", whole "f" ++ lams "f", [("g", no)])
  , ("a loop that an unsafe function had first", halves "unsafe def g" ++ halves "def f", whole "g", [("g", no)])
  -- the constant tuple in front of the loop is stored with the name of the function that had it first, and that is compared
  , ("a loop and a constant that an unsafe function had first", total "unsafe def g" "sum + 1" ++ total "def f", [],
      ("g", no) :: all (other "f") (whole "g" ++ lams "g"))
  , ("a function of the same name", own ++ "run_cmd Elab.Command.liftCoreM <| rename `mine (whileName ++ `_at_.mine)\n" ++
      "def g (n : Nat) : Nat := front (· + 3) n\n", [], [(s!"{at'}mine", nobody), ("mine", no)])
  , ("a function under the name of a part", own ++ halves "def f" ++
      "run_cmd Elab.Command.liftCoreM <| rename `mine (whileName ++ `_at_.f.spec_0._lam_7)\n" ++
      "def g (n : Nat) : Nat := front (· + 3) n\n", whole "f", [(s!"{at'}f.spec_0._lam_7", nobody), ("mine", no)])
  , ("code that nobody calls", own ++ halves "def f" ++
      "run_cmd Elab.Command.liftCoreM <| forge `mine (whileName ++ `_at_.f.spec_0._lam_x)\n", whole "f",
      [(s!"{at'}f.spec_0._lam_x", nobody), ("mine", no)])
  , ("a copy of a function of the same name", own ++ "run_cmd Elab.Command.liftCoreM <| rename `mine (whileName ++ `_at_.mine) true\n" ++
      "def g (n : Nat) : Nat := front (· + 3) n\n", [],
      [(s!"{at'}mine", nobody), (s!"{at'}mine._at_.g.spec_0", nobody), ("mine", no)])
  -- after the code was made, only a C name changes what stock prints
  ] ++ [("the copy", "(whileName ++ `_at_.f.spec_0._redArg)"), ("a part", "(whileName ++ `_at_.f.spec_0._redArg._lam_0)")].flatMap (fun (what, part) =>
  [ (s!"a late implementation for {what}", redirect s!"(Compiler.implementedByAttr.setParam env {part} `other).toOption.getD env", whole "f" ++ lams "f", [])
  , (s!"a late theorem for {what}", redirect s!"Compiler.CSimp.ext.addEntry env \{ fromDeclName := {part}, toDeclName := `other, thmName := `t }",
      whole "f" ++ lams "f", [])
  , (s!"a C function for {what}", redirect s!"(externAttr.setParam env {part} \{ entries := [.standard `all \"mine\"] }).toOption.getD env",
      [], all (other "f") (whole "f" ++ lams "f")) ]) ++
  [ ("a function with `_unsafe_rec` of its own", "partial def f (n : Nat) : Nat := if n == 0 then 0 else f (n / 2)\n", [], [("f", no)])
  , ("another unsafe loop of the toolchain", arrayLoop, [], [(arrayCopy, no)])
  -- a theorem `@loop = @other`: local, it is gone when we look, and has touched no `while`, because `Loop.forIn` is compiled already
  , ("a local theorem for the loop", loopTheorem ++ "section\nattribute [local csimp] t\n" ++ halves "def f" ++ "end\n" ++ halves "def g" "x / 3",
      whole "f" ++ whole "g", [])
  , ("a theorem for the loop", loopTheorem ++ "attribute [csimp] t\n" ++ halves "def f", [], all "loop: csimp" (whole "f"))
  , ("a theorem for the loop that comes late", loopTheorem ++ halves "def f" ++ "attribute [csimp] t\n", [], all "loop: csimp" (whole "f")) ]
where
  loopTheorem := "universe u v
@[noinline] def other {α : Type u} {m : Type u → Type v} [Monad m] {β : Type u} [Nonempty β] (f : α → m (α ⊕ β)) (a : α) : m β :=
  erased! f a
theorem t : @(erased!) = @other := rfl
"

/-- The compiler calls the copy with fewer arguments, `_redArg`. The one that it was made from has no caller and is refused. -/
def unused (names : List String) (reason : String) : List (String × String) :=
  names.filterMap fun f => if f.startsWith at' && f.endsWith "._redArg" then
    some ((f.dropEnd "._redArg".length).toString, reason) else none

/-- `(what is tried, change of the source of Init/While.lean, in the toolchain's directory, what the probe must say of the loop)`.
The module is always one that we compiled ourselves. An attribute comes after the definition, so the code stays the same. -/
def toolchains : List (String × (String → String) × Bool × String) :=
  let line := "  repeatM.body f (repeatM.erased f ·) a\n"
  let other := "partial def repeatM.other [Nonempty β] (f : α → m (α ⊕ β)) (a : α) : m β := repeatM.body f (repeatM.other f ·) a\n"
  let after (text : String) : String → String := (·.replace line (line ++ text))
  [ ("the same text in the toolchain", id, true, "accepted")
  , ("the same text elsewhere", id, false, "loop: not in the toolchain")
  , ("another body", (·.replace line "  repeatM.body f (fun a => repeatM.body f (repeatM.erased f ·) a) a\n"), true, "loop: other code")
  , ("another implementation", after (other ++ "attribute [implemented_by repeatM.other] repeatM.erased\n"), true, "loop: implemented_by")
  , ("a C function", after "attribute [extern \"mine\"] repeatM.erased\n", true, "loop: extern")
  , ("another name", (·.replace "repeatM.erased" "repeatM.gone"), true, "loop: not imported") ]

/-- `(what it is, change of the source of Init/While.lean)`, for the module that a program is compiled against and which is then put back. -/
def forged : List (String × (String → String)) :=
  [ ("an older loop", (·.replace "| .inr b => pure b" "| .inr b => (fun _ => pure b) (recur a)"))
  , ("a loop with unsafe code", fun text => (text.replace "@[specialize] partial def repeatM.erased" "@[inline] unsafe def repeatM.evil (_ : β) (a : α) : β := unsafeCast a
@[implemented_by repeatM.evil] def repeatM.mild (b : β) (_ : α) : β := b
@[specialize] partial def repeatM.erased").replace "  repeatM.body f (repeatM.erased f ·) a\n"
      "  do match ← f a with\n  | .inl a => repeatM.erased f a\n  | .inr b => pure (repeatM.mild b a)\n") ]

/-- Loops in functions other than `main`, which always stays on stock C: `(what it is, program, function with the loop)`. -/
def effects := "def told (n : Nat) (sum : IO.Ref Nat) : IO Nat := do
  let mut a := 0
  let mut i := 0
  while i < n do
    IO.println s!\"round {i} {a}\"
    IO.eprintln s!\"seen {← sum.get}\"
    sum.modify (· * 3 + i)
    if i == 5 then throw <| IO.userError s!\"stopped at {a}\"
    a := a + i
    i := i + 1
  return a
def main : IO Unit := do
  let sum ← IO.mkRef 1
  IO.println s!\"{← told 4 sum} {← sum.get}\"
  try discard <| told 9 sum catch e => IO.println s!\"{e} {← sum.get}\"
  discard <| told 7 sum
"

/-- Ten million rounds of a loop that touches no memory. Without `musttail` each round took a stack frame at `-O0`. -/
def long := "def f (n : UInt64) : UInt64 := Id.run do
  let mut a := n
  while a != 0 do a := a - 1
  return a
def main (args : List String) : IO Unit := IO.println s!\"end {f (args.length.toUInt64 + 10000000)}\"
"

/-- Theorems for the compiler that are local. `half` runs other code than it says, and `stop` ends after at most two rounds: the output
shows what is called. `f` calls `half`, `g` does not; the loop of `h` stays, but `k`, which calls `repeatM` itself, gets `stop`. -/
def theorems := "def halfImpl (x : Nat) : Nat := x / 3
@[implemented_by halfImpl] def half (x : Nat) : Nat := x / 2
@[noinline] def slow (x : Nat) : Nat := x / 2
theorem slow_eq : @slow = @half := rfl
@[noinline] def stopImpl {α : Type u} {m : Type u → Type v} [Monad m] {β : Type u} [Nonempty β] (f : α → m (α ⊕ β)) (a : α) : m β :=
  repeatM (fun a => do match ← f a with
    | .inl a => f a
    | .inr b => pure (.inr b)) a
@[implemented_by stopImpl] def stop {α : Type u} {m : Type u → Type v} [Monad m] {β : Type u} [Nonempty β] (f : α → m (α ⊕ β)) (a : α) : m β :=
  repeatM f a
theorem stop_eq : @repeatM = @stop := rfl
section
attribute [local csimp] slow_eq
" ++ halves "def f" "slow x" ++ "end\n" ++ halves "def g" "slow x" ++ "section
attribute [local csimp] stop_eq
" ++ halves "def h" ++ "def k (n : Nat) : Nat := Id.run (repeatM (fun (x, c) => pure (if x == 0 then .inr c else .inl (x / 2, c + 1))) (n, 0))
end
def main (args : List String) : IO Unit := do
  let n := 1000 + args.length
  IO.println s!\"{f n} {g n} {h n} {k n}\"
"

/-- The loops of `f` and `g` and the function `direct` share parts: `f` has them first, and then the `unsafe` ones, or the other way round. -/
def shared (safeFirst : Bool) := (if safeFirst then total "def f" ++ direct ++ total "unsafe def g" "sum + 1"
    else direct ++ total "unsafe def g" "sum + 1" ++ total "def f") ++ "unsafe def runImpl (args : List String) : IO Unit := do
  let b := \"abcxyz~\".toUTF8
  IO.println s!\"{f b} {g b} {direct b args.length}\"
@[implemented_by runImpl] def run (args : List String) : IO Unit := IO.println s!\"{f args.toString.toUTF8}\"
def main (args : List String) : IO Unit := run args
"

/-- `(what it is, program, lines to read)`: programs that never end. -/
def endless : List (String × String × Nat) :=
  [ ("prints in each round", "def f (step : Nat) : IO Nat := do
  let mut a := 0
  let mut b := 1
  while true do
    IO.println s!\"{a}\"
    (a, b) := (b, (a + b) % 1000 + step)
  return a
def main : IO Unit := do IO.println s!\"end {← f 2}\"
", 300)
  , ("prints before the loop only", "def f (n : Nat) : Nat := Id.run do
  let mut a := n
  while a != 0 do a := a % 1000 + 1
  return a
def main (args : List String) : IO Unit := do
  IO.println \"start\"
  (← IO.getStdout).flush
  IO.println s!\"end {f (args.length + 1)}\"
", 1)
  , ("touches no memory", "def f (n : UInt64) : UInt64 := Id.run do
  let mut a := n
  while a != 0 do a := a % 1000 + 1
  return a
def main (args : List String) : IO Unit := do
  IO.println \"start\"
  (← IO.getStdout).flush
  IO.println s!\"end {f (args.length.toUInt64 + 1)}\"
", 1)
  , ("many rounds between two lines", "def f (n : Nat) : IO Nat := do
  let mut a := n
  let mut c := 0
  while a != 0 do
    a := a % 1000 + 1
    c := c + 1
    if c % 4000000 == 0 then
      IO.println s!\"{c} {a}\"
      (← IO.getStdout).flush
  return c
def main (args : List String) : IO Unit := do IO.println s!\"end {← f (args.length + 1)}\"
", 10) ]

/-- Two scans over bytes. In `skip` the range stage saves more than it adds, in `blanks` its copy of the round costs more. -/
def scans := "def skip (b : ByteArray) (i : Nat) : Nat := Id.run do
  let mut i := i
  while i < b.size && b[i]! == 32 do i := i + 1
  return i
def blanks (b : ByteArray) (i : Nat) : Nat := Id.run do
  let mut i := i
  while i < b.size && (b[i]! == 32 || b[i]! == 10) do i := i + 1
  return i
def main (args : List String) : IO Unit := do
  let b := \"      \\n x\".toUTF8
  IO.println s!\"{skip b args.length} {blanks b args.length}\"
"

open LeanNative.IR in
/-- Code around an instruction in each place where code can stand. -/
def places (c : LNIR0.Code) : List LNIR0.Code :=
  [c, .rcInc 0 1 c, .jp 0 [] c (.ret 0), .jp 0 [] (.ret 0) c, .guard (.constBool true) c (.ret 0), .guard (.constBool true) (.ret 0) c,
    .cases 0 [.litAlt (.imm 0) (.ret 0), .ctorAlt 1 [] [] c] none, .cases 0 [.litAlt (.imm 0) c] none, .cases 0 [] (some c)]

open LeanNative.IR LeanNative.IR.IngestValidate in
#guard [.alloc 1 0 [0] [] (.ret 1), .reuse 1 0 0 [] [] (.ret 1), .letOp 1 .obj (.box .i64) [0] (.ret 1)].all fun c => (places c).all buildsObject
open LeanNative.IR LeanNative.IR.IngestValidate in
#guard (places (.call 1 .obj "f" [0] (.letOp 2 (.scalar .i64) .ctorTag [1] (.ret 2)))).all (!buildsObject ·)

/-- Ingest refuses the loop of `total` (which performs a `Float` operation delegated to stock C), and takes only the part that builds an object. `_lam_0` compares two numbers, `_lam_1` builds the tuple. -/
def split := "def total (b : ByteArray) : Nat × UInt64 := Id.run do
  let mut i := 0
  let mut sum : UInt64 := 0
  while i < b.size do
    let c := b[i]!
    let mut v : UInt64 := 0
    if c < 100 then
      v := if (Float.ofNat i) >= 0.0 then c.toUInt64 else 0
      i := i + 1
    else
      v := c.toUInt64 + b[i+1]!.toUInt64
      i := i + 2
    sum := sum * 31 + v
  return (i, sum)
def main (args : List String) : IO Unit := do
  let b := \"abcxyz~\".toUTF8
  let (n, s) := total b
  IO.println s!\"{n + args.length} {s}\"
"

/-- A program with a stack of 8 MB and 60 seconds of CPU time. -/
def bounded (exe : String) : IO.Process.SpawnArgs :=
  { cmd := "sh", args := #["-c", "ulimit -s 8192; ulimit -t 60; exec \"$0\"", exe]
    env := #[("LEAN_STACK_SIZE_KB", some "8192"), ("LEAN_BACKTRACE", some "0")] } -- addresses differ

/-- The first `n` lines of a program, and whether it still runs half a second later. -/
def start (exe : String) (n : Nat) : IO (List String × Bool) := do
  let c ← IO.Process.spawn { bounded exe with stdout := .piped }
  let mut out := []
  for _ in [0:n] do out := out ++ [← c.stdout.getLine]
  IO.sleep 500
  -- a program that prints fills the pipe and waits: it runs still
  let runs := (← c.tryWait).isNone
  if runs then c.kill
  discard c.wait
  return (out, runs)

/-- `dir/Main.lean` as stock Lean compiles and links it: `h.path out`. -/
def stockBuild (h : Harness) (dir src out : String) : IO Unit := do
  let c := h.path s!"{out}.c"
  let r ← IO.Process.output { cmd := h.lean, env := h.env, args := #["-R", dir, src, "-c", c] }
  unless r.exitCode == 0 do throw <| IO.userError s!"stock, {src}: {r.stdout}{r.stderr}"
  let l ← IO.Process.output { cmd := s!"{← resolveLeanSysroot}/bin/leanc", env := h.env, args := #["-o", h.path out, c] }
  unless l.exitCode == 0 do throw <| IO.userError s!"stock, {src}: {l.stdout}{l.stderr}"

/-- `[]` is the default build. At `-O0` LLVM turns no call into a jump on its own. -/
def modes : List (List String) := [[], ["--opt=-O0", "--lto=off"], ["--opt=-O0", "--lto=thin"]]

/-- Builds `src` with our compiler. -/
def ours (h : Harness) (src out : String) (mode : List String) : IO IO.Process.Output :=
  if mode.isEmpty then h.build [src] out (dataflow := false)
  else IO.Process.output { cmd := h.lean, env := h.env, args := #["--run", h.path "Cli.lean", "build-exe", src, "--backend=hybrid", "-o", h.path out] ++ mode }

/-- Builds `text` with both compilers and compares output and exit code. `sign` is a part of the output. -/
def compare (h : Harness) (label out text sign : String) (modes : List (List String) := [[]]) : IO Unit := do
  let dir := h.path s!"{out}-src"
  IO.FS.createDirAll dir
  let src := s!"{dir}/Main.lean" -- both compilers take the name of the module from here
  IO.FS.writeFile src text
  stockBuild h dir src s!"{out}-stock"
  let b ← IO.Process.output (bounded (h.path s!"{out}-stock"))
  unless ((b.stderr ++ b.stdout).splitOn sign).length > 1 do h.fail s!"{label}: the program does not show it: {b.stderr}{b.stdout}"
  for mode in modes do
    let r ← ours h src out mode
    unless r.exitCode == 0 do h.fail s!"{label} {mode}: {r.stderr.take 2000}"; return
    let a ← IO.Process.output (bounded (h.path out))
    unless a.exitCode == b.exitCode && a.stdout == b.stdout && a.stderr == b.stderr do
      h.fail s!"{label} {mode}: {a.exitCode} {a.stdout}{a.stderr}\nstock: {b.exitCode} {b.stdout}{b.stderr}"

open LeanNative.IR.IngestValidate LeanNative.IR.LCNFIngest in
/-- What `partsOfStockLoops` gives for the loops of `f` and `g` and a loop that is no copy, when `refused` is refused. -/
def partsFor (refused : List String) : List String :=
  let info (whileCopy : Bool) : CalleeInfo := { (default : CalleeInfo) with whileCopy }
  let names (f : Name) := [f, f ++ `_redArg, f ++ `_redArg._lam_0]
  let table := (names `f ++ names `g).map (·, info true) ++ (names `other).map (·, info false)
  (partsOfStockLoops table fun n => refused.contains n.toString).map (·.toString)

-- the whole copy follows its loop, and only its own; a refused part alone, or a loop that is no copy, changes nothing
#guard partsFor ["f._redArg"] == ["f", "f._redArg", "f._redArg._lam_0"]
#guard partsFor ["g"] == ["g", "g._redArg", "g._redArg._lam_0"]
#guard partsFor ["f._redArg._lam_0"] == []
#guard partsFor ["other._redArg"] == []
#guard partsFor [] == []

/-- The native code of the program holds a loop of `f`. -/
def native (h : Harness) (label out f : String) : IO Unit := do
  let ll ← IO.FS.readFile (h.path s!"{out}.lnir.ll")
  unless (ll.splitOn "\n").any fun l => l.startsWith "define" && (l.splitOn s!"repeatM_erased___at___00{f}_spec").length > 1 do
    h.fail s!"{label}: the loop of {f} is not native"

/-- Whether the native loop of `f` has a copy for small numbers: only that one tests its argument. -/
def copied (h : Harness) (out f : String) : IO Bool := do
  let ll ← IO.FS.readFile (h.path s!"{out}.lnir.ll")
  return (ll.splitOn "\ndefine ").any fun d => ((d.splitOn "\n").headD "" |>.splitOn s!"repeatM_erased___at___00{f}_spec").length > 1 &&
    (d.splitOn "@lean_native_rt_is_scalar(").length > 1

/-- Compares what `report` printed for a case with `takes` and `refuses`. -/
def judge (h : Harness) (label out : String) (takes : List String) (refuses : List (String × String)) : IO Unit := do
  let lines := (out.splitOn "\n").filter fun l => (l.splitOn "; ").length == 2
  -- ingest can refuse the code of a copy for another reason, as in any function
  let taken := lines.filter fun l => (l.splitOn ": accepted; ").length == 2 && !l.endsWith policy
  -- a reason for the whole file, or for the loop itself, holds for the unused copy, too
  let whole := ((refuses.map (·.2)).find? fun r => r == "loop: csimp" || r.startsWith "copy: the compiler's ").getD "copy: of no safe definition"
  let refuses := refuses ++ unused (takes ++ refuses.map (·.1)) whole
  unless lines.length == takes.length + refuses.length && taken.length == takes.length &&
      (takes.all fun f => taken.any (·.startsWith s!"{f}: ")) &&
      refuses.all fun (f, reason) => lines.contains s!"{f}: {reason}; {policy}" || lines.contains s!"{f}: {reason}; not read" do h.fail s!"{label}: {out}"

end LeanNative.Tests.WhileLoop
