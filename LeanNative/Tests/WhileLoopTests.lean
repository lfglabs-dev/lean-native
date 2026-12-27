import LeanNative.Tests.StockCodegenPrograms

/-!
# The toolchain's `while` loop on the native backend

`LCNFIngest.whileCopy?` lets the compiler's copies of the toolchain's `while` loop through, though Lean marks them as
unsafe. `cases` and `toolchains` are what it must not let through. The rest compares loops with stock Lean: one with
effects, two scans, and three that do not end. For those the proofs say nothing, because the semantics describes only runs
that end. `copied` keeps the range stage from copying a loop where that does not pay, and `split` keeps the parts of a
refused loop on stock C where they build no object.
-/
namespace LeanNative.Tests.WhileLoop
open Lean LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

/-- Prints for each declaration that Lean marks as unsafe what `whileCopy?` says, and whether ingest takes it or why not.
Lean's syntax does not allow the exact names of the loop and its copies: `rename` declares `old` again as `new`. -/
def probe (decls : String) : String := "import Lean\nimport LeanNative.IR.LCNFIngest\n" ++
  "open Lean LeanNative.IR LeanNative.IR.LCNFIngest\n" ++ "
def rename (old new : Name) (specialize := false) : CoreM Unit := do
  let .defnInfo v ← getConstInfo old | throwError \"no definition\"
  let value := v.value.replace fun e => if e.isConstOf old then some (.const new e.constLevels!) else none
  addDecl (.mutualDefnDecl [{ v with name := new, value }])
  if specialize then Attribute.add new `specialize (← `(attr| specialize))
  compileDecls #[new]
  modifyEnv fun env => (Compiler.implementedByAttr.setParam env (.str .anonymous \"front\") new).toOption.getD env
" ++ decls ++ "
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let (_, refused) ← ingestLocalImpureModule
  IO.println s!\"origin={← isToolchainModule `Init.While} code={baseCode? env whileName == some expectedWhileCode} redirected={redirected env whileName}\"
  for (_, d) in (Compiler.LCNF.impureExt.getState env).toList do
    if !d.safe then IO.println s!\"{d.name}: {← whileCopy? d.name} {(refused.lookup (mangleDeclName \"\" d.name)).getD \"native\"}\"
"

def policy := "unsafe declaration excluded by policy"

/-- The text of `repeatM.erased`, and a check that `whileCopy?` expects the code of this text, up to the name. -/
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
def copyOf (f : String) := s!"_private.Init.While.0.repeatM.erased._at_.{f}.spec_0._redArg"

/-- A user's unsafe function, and a safe one in front of it that `rename` turns to the new name. -/
def own := "unsafe def mine (f : Nat → Nat) (n : Nat) : Nat := if n == 0 then unsafeCast n else f (mine f (n / 2))
@[noinline] def front (_ : Nat → Nat) (n : Nat) : Nat := n
"

/-- `(what is tried, declarations, unsafe declarations that ingest takes, unsafe declarations that it must refuse)` -/
def cases : List (String × String × List String × List String) :=
  [ ("the text of the loop", sameText, [], ["again"])
  , ("a loop of a safe function", halves "def f", [copyOf "f"], [])
  , ("an unsafe function", halves "unsafe def f" "unsafeCast (x / 2)", [], [copyOf "f", "f"])
  , ("a function without a proof that it ends", halves "partial def f" "if x > 9 then f (x / 2) else x / 2", [], [copyOf "f", "f"])
  , ("a function of the same name", own ++ "run_cmd Elab.Command.liftCoreM <| rename `mine (whileName ++ `_at_.mine)\n" ++
      "def g (n : Nat) : Nat := front (· + 3) n\n", [], [s!"{at'}mine", "mine"])
  , ("a function under the name of a copy", own ++ halves "def f" ++
      "run_cmd Elab.Command.liftCoreM <| rename `mine (whileName ++ `_at_.f.spec_0._lam_7)\n" ++
      "def g (n : Nat) : Nat := front (· + 3) n\n", [copyOf "f"], [s!"{at'}f.spec_0._lam_7", "mine"])
  , ("a copy of a function of the same name", own ++ "run_cmd Elab.Command.liftCoreM <| rename `mine (whileName ++ `_at_.mine) true\n" ++
      "def g (n : Nat) : Nat := front (· + 3) n\n", [], [s!"{at'}mine", s!"{at'}mine._at_.g.spec_0", "mine"])
  , ("a function with `_unsafe_rec` of its own", "partial def f (n : Nat) : Nat := if n == 0 then 0 else f (n / 2)\n", [], ["f"])
  , ("another unsafe loop of the toolchain", "def f (xs : Array Nat) : Nat := Id.run do\n  let mut s := 0\n  for x in xs do s := s + x\n  return s\n",
      [], ["_private.Init.Data.Array.Basic.0.Array.forIn'Unsafe.loop._at_.f.spec_0"])
  , ("a theorem for the compiler",
      s!"run_cmd modifyEnv fun env => Compiler.CSimp.ext.addEntry env \{ fromDeclName := whileName, toDeclName := `other, thmName := `t }\n" ++
      "run_cmd modifyEnv fun env => env\n" ++ halves "def f", [], [])
  , ("a theorem for the compiler that comes late", halves "def f" ++
      "run_cmd modifyEnv fun env => Compiler.CSimp.ext.addEntry env { fromDeclName := whileName, toDeclName := `other, thmName := `t }\n",
      [], [copyOf "f"]) ]

/-- `(what is tried, change of the source of Init/While.lean, in the toolchain's directory, what the probe must print first)`.
The module is always one that we compiled ourselves. -/
def toolchains : List (String × (String × String) × Bool × String) :=
  let line := "  repeatM.body f (repeatM.erased f ·) a\n"
  let head := "@[specialize] partial def repeatM.erased"
  let other := "partial def repeatM.other [Nonempty β] (f : α → m (α ⊕ β)) (a : α) : m β := repeatM.body f (repeatM.other f ·) a\n"
  [ ("the same text in the toolchain", ("", ""), true, "origin=true code=true redirected=false")
  , ("the same text elsewhere", ("", ""), false, "origin=false code=true redirected=false")
  , ("another body", (line, "  repeatM.body f (fun a => repeatM.body f (repeatM.erased f ·) a) a\n"), true,
      "origin=true code=false redirected=false")
  , ("another implementation", (head, other ++ "@[specialize, implemented_by repeatM.other] partial def repeatM.erased"), true,
      "origin=true code=false redirected=true")
  , ("a C function", (head, "@[specialize, extern \"mine\"] partial def repeatM.erased"), true,
      "origin=true code=false redirected=true") ]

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

/-- Ingest refuses the loop of `total`, and takes the two parts that the compiler split off. `_lam_0` compares two numbers, `_lam_1` builds the tuple. -/
def split := "def total (b : ByteArray) : Nat × UInt64 := Id.run do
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
  return (i, sum)
def main (args : List String) : IO Unit := do
  let b := \"abcxyz~\".toUTF8
  let (n, s) := total b
  IO.println s!\"{n + args.length} {s}\"
"

/-- The first `n` lines of a program, and whether it still runs half a second later. -/
def start (exe : String) (n : Nat) : IO (List String × Bool) := do
  let c ← IO.Process.spawn { cmd := exe, stdout := .piped }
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

/-- Builds `text` with both compilers and compares output and exit code. `sign` is a part of the output. -/
def compare (h : Harness) (label out text sign : String) : IO Unit := do
  let dir := h.path s!"{out}-src"
  IO.FS.createDirAll dir
  let src := s!"{dir}/Main.lean" -- both compilers take the name of the module from here
  IO.FS.writeFile src text
  stockBuild h dir src s!"{out}-stock"
  let r ← h.build [src] out (dataflow := false)
  unless r.exitCode == 0 do h.fail s!"{label}: {r.stderr.take 2000}"; return
  let quiet := #[("LEAN_BACKTRACE", some "0")] -- addresses differ
  let a ← IO.Process.output { cmd := h.path out, env := quiet }
  let b ← IO.Process.output { cmd := h.path s!"{out}-stock", env := quiet }
  unless a.exitCode == b.exitCode && a.stdout == b.stdout && a.stderr == b.stderr do
    h.fail s!"{label}: {a.exitCode} {a.stdout}{a.stderr}\nstock: {b.exitCode} {b.stdout}{b.stderr}"
  unless ((b.stderr ++ b.stdout).splitOn sign).length > 1 do h.fail s!"{label}: the program does not show it: {b.stderr}{b.stdout}"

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

run_cmd withHarness fun h => do
  for (label, decls, takes, refuses) in cases do
    IO.FS.writeFile (h.path "Probe.lean") (probe decls)
    let r ← IO.Process.output { cmd := h.lean, env := h.env, args := #[h.path "Probe.lean"] }
    let lines := r.stdout.splitOn "\n"
    let native := lines.filter (·.endsWith " native")
    unless r.exitCode == 0 && native == takes.map (s!"{·}: true native") &&
        refuses.all fun f => lines.contains s!"{f}: false {policy}" do h.fail s!"{label}: {r.stdout}{r.stderr}"

run_cmd withHarness fun h => do
  let root ← resolveLeanSysroot
  let lib := h.path "lib/lean"
  IO.FS.createDirAll lib
  let run (cmd : String) (args : Array String) (env := h.env) := do
    let r ← IO.Process.output { cmd, args, env, cwd := some h.dir }
    unless r.exitCode == 0 do throw <| IO.userError s!"{cmd} {args}: {r.stdout}{r.stderr}"
    return r.stdout
  let roots := (← (root / "lib/lean").readDir).filter fun e => e.fileName.startsWith "Init"
  discard <| run "cp" (#["-rs"] ++ roots.map (·.path.toString) ++ #[lib])
  for f in ["olean", "olean.server", "olean.private", "ir", "ir.sig", "ilean"] do
    if ← (System.FilePath.mk s!"{lib}/Init/While.{f}").pathExists then IO.FS.removeFile s!"{lib}/Init/While.{f}"
  IO.FS.createDirAll (h.path "Init")
  let text ← IO.FS.readFile (root / "src/lean/Init/While.lean")
  IO.FS.writeFile (h.path "Probe.lean") (probe (halves "def f"))
  for (label, (old, new), inside, first) in toolchains do
    unless old.isEmpty || (text.splitOn old).length == 2 do throw <| IO.userError s!"{label}: the source has changed"
    IO.FS.writeFile (h.path "Init/While.lean") (if old.isEmpty then text else text.replace old new)
    discard <| run h.lean #["-R", h.path "", "-o", s!"{lib}/Init/While.olean", h.path "Init/While.lean"] #[]
    let env := #[("LEAN_PATH", some s!"{lib}:{root}/lib/lean:{(← IO.getEnv "LEAN_PATH").getD ""}")] ++
      (if inside then #[("LEAN_SYSROOT", some h.dir.toString)] else #[])
    let out ← run h.lean #[h.path "Probe.lean"] env
    let taken := (out.splitOn "\n").filter (·.endsWith " native")
    unless out.startsWith first && taken.isEmpty == (first != "origin=true code=true redirected=false") do h.fail s!"{label}: {out}"

run_cmd withHarness fun h => do
  compare h "effects" "effects" effects "stopped at 10"
  native h "effects" "effects" "told"
  compare h "scans" "scans" scans "6 8"
  for (f, pays) in [("skip", true), ("blanks", false)] do
    native h "scans" "scans" f
    unless (← copied h "scans" f) == pays do h.fail s!"scans: {f} should {if pays then "" else "not "}have a copy for small numbers"
  compare h "split" "split" split "7 "
  let ll ← IO.FS.readFile (h.path "split.lnir.ll")
  for (part, isNative) in [("", false), ("___redArg", false), ("___redArg___lam__0", false), ("___redArg___lam__1", true)] do
    unless (ll.splitOn "\n").any (fun l => l.startsWith "define" && (l.splitOn s!"___00total_spec__0{part}(").length > 1) == isNative do
      h.fail s!"split: {part} should {if isNative then "" else "not "}be native"
  for (label, text, n) in endless, i in [0:9] do
    let out := s!"E{i}"
    let dir := h.path s!"{out}-src"
    IO.FS.createDirAll dir
    let src := s!"{dir}/Main.lean"
    IO.FS.writeFile src text
    stockBuild h dir src s!"{out}-stock"
    let r ← h.build [src] out (dataflow := false)
    unless r.exitCode == 0 do throw <| IO.userError s!"{label}: {r.stderr.take 2000}"
    native h label out "f"
    let (a, runs) ← start (h.path out) n
    let (b, runsStock) ← start (h.path s!"{out}-stock") n
    unless a == b && runs && runsStock && a.all (·.endsWith "\n") do h.fail s!"{label}: {a} {runs}, stock: {b} {runsStock}"

end LeanNative.Tests.WhileLoop
