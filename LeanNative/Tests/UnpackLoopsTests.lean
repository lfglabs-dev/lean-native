import LeanNative.Tests.StockCodegenPrograms
import LeanNative.Proofs.Passes.UnpackWitness

/-!
# Unpacked loops against stock Lean

The stage `unpackLoops` works on code that Lean has already compiled, so what decides which code a definition gets has
decided before. Each program prints what stock's prints, to both streams, with the same exit code. In the programs of
`lessons` an attribute or an effect makes the compiled code differ from the definition, and `sign` is the part of the output
that shows it: a compiler that made its code from the definition would not print it.
-/
namespace LeanNative.Tests.UnpackLoops
open Lean LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

/-! `OmniEval` has no types, so the theorem about the stage says nothing of the types that a plan gives to a worker.
The lowering compares each call, jump and return with the signature. -/
section
open LeanNative.Proofs.Passes.UnpackLoopsPass LeanNative.Transform.UnpackLoops LeanNative.Backend.LLVMLower

/-- Does the stage make a worker with these types, and does the lowering take the module? -/
def typed (pats : List Pat) (retTy : Option LeanNative.IR.LNIRType) : Bool × Bool :=
  match build { loopPlan with workers := [{ name := "go.w", fn := "go", pats, retTy }] } loopModule with
  | some m => (true, (lowerModuleChecked m).isSome)
  | none => (false, false)

#guard typed [.cell 0 [] [.i64]] none == (true, true)
#guard typed [.any .obj] none == (true, true)
#guard typed [.any (.scalar .i64)] none == (true, false)
#guard typed [.cell 0 [] [.i64]] (some .obj) == (true, false)

/-! The search splits a loop only if a round then makes fewer cells, counted after the later stages. With stages that
remove every cell of the old code themselves there is nothing to save, and the plan is empty though the same workers fit. -/
section
open LeanNative.IR.LNIR0 LeanNative.Analysis.UnpackPlan
open LeanNative.Transform (optimizeModuleCore)

def noCells : Code → Code
  | .alloc _ _ _ _ k => noCells k
  | .letLit x t l k => .letLit x t l (noCells k)
  | .letOp x t op as k => .letOp x t op as (noCells k)
  | .rcDec x n k => .rcDec x n (noCells k)
  | .cases x as (some d) => .cases x as (some (noCells d))
  | c => c

/-- Whether the search finds workers that fit, and whether the plan has some. -/
def split (later : LeanNative.IR.LNIR0.Module → LeanNative.IR.LNIR0.Module) : Bool × Bool :=
  let P := search loopModule 200 [] ["go"]
  (!P.workers.isEmpty && (build P loopModule).isSome, !(plan later loopModule).workers.isEmpty)

#guard split optimizeModuleCore == (true, true)
#guard split (fun m => { m with decls := m.decls.map fun d => { d with body := noCells d.body } }) == (true, false)
end
end

/-- `dir/Main.lean` as stock Lean compiles and links it: `h.path out`. -/
def stockBuild (h : Harness) (dir src out : String) : IO Unit := do
  let c := h.path s!"{out}.c"
  let r ← IO.Process.output { cmd := h.lean, env := h.env, args := #["-R", dir, src, "-c", c] }
  unless r.exitCode == 0 do throw <| IO.userError s!"stock, {src}: {r.stdout}{r.stderr}"
  let l ← IO.Process.output { cmd := s!"{← resolveLeanSysroot}/bin/leanc", env := h.env, args := #["-o", h.path out, c] }
  unless l.exitCode == 0 do throw <| IO.userError s!"stock, {src}: {l.stdout}{l.stderr}"

def program := "
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def two (n : Nat) : Nat × UInt64 := Id.run do
  let mut a := 0
  let mut s : UInt64 := 1
  for i in [0:n] do
    s := next s
    a := a + i * (s >>> 60).toNat
  return (a, s)

def after (n a : Nat) : Nat × UInt64 := Id.run do
  let r := [a:n]
  let mut b := a
  let mut s : UInt64 := a.toUInt64
  for i in r do
    s := next s
    b := b + i * (s >>> 59).toNat
  return (b + r.stop, s)

def three (lo hi : Nat) : String := Id.run do
  let mut a : UInt64 := 0
  let mut x : Float := 0.5
  let mut text := \"\"
  for i in [lo:hi:3] do
    if i % 4 == 1 then continue
    a := a + i.toUInt64
    x := x * 1.5 + a.toFloat
    text := text ++ toString i ++ \",\"
    if text.length > 40 then break
  return s!\"{a} {x} {text}\"

def early (d : ByteArray) (want : UInt8) : Option Nat := Id.run do
  let mut seen := 0
  let mut sum : UInt64 := 0
  for i in [0:d.size] do
    sum := sum + d[i]!.toUInt64
    if d[i]! == want then return some (i + 1000 * seen + sum.toNat)
    if sum % 2 == 0 then seen := seen + 1
  return none

def collatz (n : Nat) : Nat × Nat × UInt64 := Id.run do
  let mut x := n
  let mut steps := 0
  let mut mix : UInt64 := 7
  while x != 1 do
    if x % 2 == 0 then x := x / 2 else x := 3 * x + 1
    steps := steps + 1
    mix := mix * 31 + x.toUInt64
    if steps > 1000 then break
  return (x, steps, mix)

def nested (n : Nat) : Array Nat × Nat := Id.run do
  let mut out := #[]
  let mut total := 0
  let mut i := 0
  while i < n do
    let mut j := i
    let mut acc := 0
    while j > 0 do
      acc := acc + j
      j := j - 2
    out := out.push acc
    total := total + acc
    i := i + 1
  return (out, total)

def rows (n : Nat) : Nat × Nat := Id.run do
  let mut total := 1
  let mut last := 0
  for i in [0:n] do
    last := 0
    for j in [0:i] do last := last * 2 + total % (j + 2)
    total := total + last
  return (total, last)

def ten (n : Nat) : List Nat := Id.run do
  let mut a := 0; let mut b := 1; let mut c := 2; let mut d := 3; let mut e := 4
  let mut f := 5; let mut g := 6; let mut h := 7; let mut i := 8; let mut j := 9
  for k in [0:n] do
    (a, b, c, d, e, f, g, h, i, j) := (b, c + k, d, e, f, g, h, i, j, a)
  return [a, b, c, d, e, f, g, h, i, j]

def effects (n : Nat) : IO Nat := do
  let mut a := 0
  let mut b := 1
  for i in [0:n] do
    IO.println s!\"round {i} {a} {b}\"
    if i == 5 then throw <| IO.userError s!\"stopped at {a}\"
    (a, b) := (b, a + b)
  return a

def told (n : Nat) (sum : IO.Ref Nat) : IO Nat := do
  let mut a := 0
  let mut b := 1
  for i in [0:n] do
    IO.println s!\"told {i} {a}\"
    sum.modify (· * 3 + a)
    (a, b) := (b, a + b)
  return a

def stops (n : Nat) (sum : IO.Ref Nat) : IO Nat := do
  let mut a := 0
  let mut b := 1
  for i in [0:n] do
    if i == 5 then throw (IO.userError \"stops\")
    sum.modify (· * 3 + a)
    (a, b) := (b, a + b)
  return a

def checked (n : Nat) : ExceptT String (StateM Nat) Nat := do
  let mut a := 0
  let mut b := 1
  for i in [2:n:2] do
    modify (· + i)
    if i > 9 then throw s!\"{i} {a} {b}\"
    (a, b) := (b + i, a)
  return a + b

def shared (n : Nat) : Array Nat × Array Nat := Id.run do
  let mut a := Array.range 4
  let mut b := a
  for i in [0:n] do
    let t := a
    a := b.set! (i % 4) i
    b := t
  return (a, b)

def overArray (xs : Array Float) (stop : Float) : IO (Float × Nat) := do
  let mut sum : Float := 0
  let mut count := 0
  for x in xs do
    if x == stop then break
    IO.println s!\"{x} {sum}\"
    sum := sum + x * count.toFloat
    count := count + 1
  return (sum, count)

def overList (xs : List String) : Option (String × UInt64) := do
  let mut text := \"\"
  let mut hash : UInt64 := 3
  let mut last := none
  for x in xs do
    if x == \"skip\" then continue
    if last == some x then failure
    text := x ++ text
    hash := hash * 31 + x.length.toUInt64
    last := some x
  return (text, hash)

@[inline] def inlined (n : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for _ in [0:n] do (a, b) := (b, a + b)
  return a

def recursive : Nat → Nat
  | 0 => 0
  | n + 1 => Id.run do
    let mut a := recursive n
    let mut b := 1
    for _ in [0:n] do (a, b) := (b, a + b % 7)
    return a

partial def unproved (n : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := if n > 9 then unproved (n / 2) else 1
  for _ in [0:n] do (a, b) := (b, a + b % 5)
  return a

def folded (n : Nat) (xs : Array Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for i in [0:n] do
    let mut k := i
    while k > 3 do k := k / 2
    (a, b) := (b, a + xs.foldl (· * 3 + ·) k)
  return a

def folded2 (n : Nat) (xs : Array Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for i in [0:n] do
    let mut k := i
    while k > 3 do k := k / 2
    (a, b) := (b, a + xs.foldl (· * 4 + ·) k)
  return a

def main : IO Unit := do
  for n in [0:7] do IO.println s!\"{folded n #[n, 1, 2]} {folded2 n #[n, 1, 2]} {two n} {after n 1} {collatz (n + 1)} {nested n} {rows n} {ten n} {shared n}\"
  IO.println s!\"{three 0 100}|{three 7 8}|{three 9 9}|{three 9 2}|{collatz 27}\"
  IO.println s!\"{early \"hello world\".toUTF8 119} {early \"hello\".toUTF8 119} {inlined 30} {recursive 9} {unproved 40}\"
  IO.println s!\"{← effects 3} {repr ((checked 7).run.run 3)} {repr ((checked 20).run.run 3)}\"
  IO.println s!\"{← overArray #[1, 2, 3.5, 4] 4} {← overArray #[] 1} {← overArray #[5, 6] 7}\"
  IO.println s!\"{overList [\"a\", \"skip\", \"bcd\"]} {overList [\"a\", \"skip\", \"a\", \"b\"]} {overList []}\"
  let sum ← IO.mkRef 1
  IO.println s!\"{← told 4 sum} {← sum.get}\"
  try discard <| stops 9 sum catch e => IO.println s!\"{e} {← sum.get}\"
  discard <| effects 9
"

/-- A definition with a loop whose step uses `by'`. The pair `c` costs a cell in every round, so the loop is
worth a worker. -/
def loop (f : String) (by' := "") : String := s!"def {f} (n : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := 1
  let mut c := (0, 0)
  for i in [0:n] do
    (a, b) := (b, {by'} (a + b))
    c := (i, a)
  return a + c.1 - c.1
"

def mainOf (what : String) := s!"def main : IO Unit := IO.println s!\"\{{what}}\"\n"

/-- `(what could go wrong, program, sign, function with a worker)`; the last is empty where the stage leaves the loop alone.
A module with `dbgTrace` fails `ObjTypes.typed` before and after, so the stage does not change it. -/
def lessons : List (String × String × String × String) :=
  let lean := "import Lean\nopen Lean Compiler\n"
  [ ("a name of the future", lean ++ "def g (_ : Nat) : Nat := 777\n" ++
      "run_cmd modifyEnv fun env => (implementedByAttr.setParam env `f `g).toOption.getD env\n" ++ loop "k" ++
      "run_cmd modifyEnv fun env => (implementedByAttr.setParam env (.str `k \"_unpacked0\") `g).toOption.getD env\n" ++
      loop "f" ++ mainOf "(f 10, k 10)", "777, 55", "_00k_")
  , ("a theorem for the compiler that comes late",
      "def beta (n : Nat) : Nat := n + 200\n@[noinline] def aa_1 (n : Nat) : Nat := n + 1\n" ++
      "@[noinline, implemented_by beta] def aa_2 (n : Nat) : Nat := n + 1\n" ++ loop "first" "aa_1" ++
      "@[csimp] theorem late : @aa_1 = @aa_2 := rfl\n" ++ loop "second" "aa_1" ++ mainOf "(first 5, second 5)", "(12, 1", "_00second_")
  , ("a local theorem for the compiler",
      "def beta (n : Nat) : Nat := dbgTrace \"beta\" fun _ => n + 1\n@[noinline] def aa_1 (n : Nat) : Nat := n + 1\n" ++
      "theorem here : @aa_1 = @beta := rfl\nsection\nattribute [local csimp] here\n" ++ loop "first" "aa_1" ++
      "end\n" ++ loop "second" "aa_1" ++ mainOf "(first 5, second 5)", "beta", "")
  , ("an implementation that comes late", "def alpha (n : Nat) : Nat := n + 100\n@[noinline] def tA (n : Nat) : Nat := n + 1\n" ++
      loop "first" "tA" ++ "attribute [implemented_by alpha] tA\n" ++ loop "second" "tA" ++ mainOf "(first 5, second 5)", "(12, ", "_00second_")
  , ("startup", "def startup : IO Unit := do\n  let mut a := 0\n  let mut b := 1\n  for i in [0:3] do\n    IO.println s!\"start {i} {a}\"\n" ++
      "    (a, b) := (b, a + b)\nattribute [init] startup\n" ++ loop "k" ++ mainOf "k 10", "start 2 1\n55", "_00k_")
  , ("a value made at the start", "def mkVal : IO Nat := do\n  let mut a := 0\n  let mut b := 1\n  for i in [0:3] do\n    IO.println s!\"make {i}\"\n" ++
      "    (a, b) := (b, a + b)\n  return a\n@[init mkVal] opaque g : Nat\n" ++ (loop "f").replace "let mut b := 1" "let mut b := g" ++
      mainOf "(g, f 10)", "make 2\n(2, 110)", "_00f_")
  , ("a C name for a helper", "@[noinline, export step_in_c] def step (n : Nat) : Nat := n + 1\n@[extern \"step_in_c\"] opaque h (n : Nat) : Nat\n" ++
      loop "f" "h" ++ mainOf "f 5", "12", "_00f_")
  , ("an effect in the step", "@[noinline] def said (n : Nat) : Nat := dbgTrace s!\"said {n}\" fun _ => n\n" ++ loop "f" "said" ++
      mainOf "f 4", "said 1\nsaid 2\nsaid 3\nsaid 5\n3", "")
  , ("a panic in the step", "@[noinline] def bad (n : Nat) : Nat := if n > 2 then panic! s!\"bad {n}\" else n\n" ++ loop "f" "bad" ++
      mainOf "f 5", "bad 3", "_00f_")
  , ("an instance with an implementation of its own",
      "def noisy (r : Std.Legacy.Range) (b : Nat × Nat) (f : Nat → Nat × Nat → Id (ForInStep (Nat × Nat))) : Id (Nat × Nat) :=\n" ++
      "  dbgTrace \"mine\" fun _ => forIn r b f\n@[implemented_by noisy] def quietly (r : Std.Legacy.Range) (b : Nat × Nat)\n" ++
      "  (f : Nat → Nat × Nat → Id (ForInStep (Nat × Nat))) : Id (Nat × Nat) := forIn r b f\n" ++ loop "k" ++
      "def f (n : Nat) : Nat := (Id.run (quietly [0:n] (0, 1) fun _ s => .yield (s.2, s.1 + s.2))).1\n" ++ mainOf "(f 10, k 10)",
      "mine\n(55, 55)", "")
  , ("an argument with an effect", "@[never_extract, noinline] def start (n : Nat) : Nat := dbgTrace \"start\" fun _ => n\n" ++
      "def f (n : Nat) : Nat := Id.run do\n  let mut s := (start n, start (n + 1))\n  let mut c := (0, 0)\n" ++
      "  for i in [0:n] do\n    s := (s.2 + s.2, s.1 + i)\n    c := (i, s.1)\n  return s.1 + c.1 - c.1\n" ++
      mainOf "f 3", "start\nstart\n", "")
  , ("the name of a function of the toolchain", "namespace Mine\n" ++
      "def Nat.add (a b : Nat) : Nat := a * b + 1\ndef Std.Legacy.Range.forIn (_ : Nat) : Nat := 5\n" ++
      loop "f" "Nat.add 2" ++ "end Mine\n" ++ mainOf "(Mine.f 4, Mine.Std.Legacy.Range.forIn 1)", "(25, 5)", "_00Mine_f_") ]

/-- Builds `text` with both compilers and compares. The LLVM text has a worker for each of `workers` and for none of `whole`,
and the functions `callers` call a worker. -/
def compare (h : Harness) (label out text sign : String) (workers : List String) (whole callers : List String := []) :
    IO Unit := do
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
  let ll ← IO.FS.readFile (h.path s!"{out}.lnir.ll")
  let made := (ll.splitOn "\n").filter fun l => l.startsWith "define" && (l.splitOn "._unpacked").length > 1
  for w in workers do
    unless made.any fun l => (l.splitOn w).length > 1 do h.fail s!"{label}: no worker for {w}: {made}"
  for w in whole do
    if made.any fun l => (l.splitOn w).length > 1 then h.fail s!"{label}: a worker for {w}: {made}"
  for f in callers do
    let body := ((ll.splitOn s!"@{f}(").filterMap fun p =>
      let head := (p.splitOn "\n").headD ""
      if head.endsWith "\u007b" then (p.splitOn "\n}").head? else none).headD ""
    unless (body.splitOn "._unpacked").length > 1 do h.fail s!"{label}: {f} calls no worker: {body}"

run_cmd withHarness fun h => do
  compare h "program" "program" program "stopped at" ["_00two_", "_00after_"] ["_00rows_", "_00shared_"] ["l_after"]
  for (label, text, sign, worker) in lessons, i in [0:100] do
    compare h label s!"L{i}" text sign (if worker.isEmpty then [] else [worker])

end LeanNative.Tests.UnpackLoops
