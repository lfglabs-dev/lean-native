import LeanNative.Driver.BuildExe
import LeanNative.Tests.StockCodegenPrograms

/-! `FlatLoops`: loop variables as arguments. The program built with it prints what stock Lean prints; the definitions
that must keep their compiled form do; the loops of every shape are proved; and a wrong loop is refused. -/
namespace LeanNative.Tests.FlatLoops
open Lean LeanNative.Driver LeanNative.Driver.BuildExe LeanNative.Driver.FlatLoops LeanNative.Tests.StockCodegen

def program := "
def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def two (n : Nat) : Nat × UInt64 := Id.run do
  let mut a := 0
  let mut s : UInt64 := 1
  for i in [0:n] do
    s := next s
    a := a + i * (s >>> 60).toNat
  return (a, s)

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

def main : IO Unit := do
  for n in [0:7] do IO.println s!\"{two n} {collatz (n + 1)} {nested n} {ten n} {shared n}\"
  IO.println s!\"{three 0 100}|{three 7 8}|{three 9 9}|{three 9 2}|{collatz 27}\"
  IO.println s!\"{early \"hello world\".toUTF8 119} {early \"hello\".toUTF8 119} {inlined 30} {recursive 9} {unproved 40}\"
  IO.println s!\"{← effects 3} {repr ((checked 7).run.run 3)} {repr ((checked 20).run.run 3)}\"
  IO.println s!\"{← overArray #[1, 2, 3.5, 4] 4} {← overArray #[] 1} {← overArray #[5, 6] 7}\"
  IO.println s!\"{overList [\"a\", \"skip\", \"bcd\"]} {overList [\"a\", \"skip\", \"a\", \"b\"]} {overList []}\"
  discard <| effects 9
"

/-- `(name, program, the flat definitions)`: definitions that must keep the code they have. -/
def refusals : List (String × String × List Name) :=
  let loop (f : String) := s!"def {f} (n : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for _ in [0:n] do (a, b) := (b, a + b)
  return a
"
  [ ("plain", loop "f", [`f])
  , ("no loop", "def f (n : Nat) : Nat := n -- for \n", [])
  , ("compiler imported", "import Lean\n" ++ loop "f", [])
  , ("attributes", "@[specialize] " ++ loop "f" ++ "@[export g_c] " ++ loop "g" ++ "@[never_extract] " ++ loop "h" ++
      "@[noinline] " ++ loop "i" ++ "@[reducible] " ++ loop "j" ++ loop "k", [`k])
  , ("implemented by, before", "def g (n : Nat) := n\n@[implemented_by g] " ++ loop "f" ++ loop "k", [`k])
  , ("implemented by, after", loop "f" ++ "def g (n : Nat) := n\nattribute [implemented_by g] f\n", [])
  , ("replaced already", loop "g" ++ "def f (n : Nat) : Nat := g n\n@[csimp] theorem f_eq : @f = @g := rfl\n", [`g])
  , ("name taken", "def f._flat := 0\n" ++ loop "f" ++ loop "k", [`k])
  , ("library name taken", "def LeanNative.Flat.range2P := 0\ndef LeanNative.Flat.range2M := 0\n" ++ loop "f", [])
  , ("program with an error", loop "f" ++ "def g : Nat := \"\"\n" ++ loop "h", [])
  , ("program that does not parse", loop "f" ++ "def g : Nat := )\n" ++ loop "h", []) ]

/-- The definitions that get a flat form when the driver elaborates `src`; none if it reports an error. -/
def flatOf (src : String) : IO (List Name) := IO.FS.withTempFile fun _ path => do
  IO.FS.writeFile path src
  let add (found : List Name) (n : Name) (_ : ConstantInfo) : List Name :=
    match n with
    | .str f "_flat_eq" => f :: found
    | _ => found
  let names : CoreM (List Name) := do return (← getEnv).constants.foldStage2 (s := []) add
  try withElaboratedFile path.toString (act := names) (flatLoops := true) catch _ => return []

def shapes : List Shape :=
  [.while, .range, .array, .list].flatMap fun kind => [true, false].flatMap fun isMProd =>
    (List.range (maxVars - 1)).map fun i => { kind, isMProd, vars := i + 2 }

/-- Every shape is proved with Lean's own axioms, and four wrong loops are not. -/
def checkShapes : IO Unit := IO.FS.withTempFile fun _ path => do
  let env ← withElaboratedFile path.toString (act := getEnv)
  let all ← elabText env (newText #[] shapes.toArray)
  let ctx : Core.Context := { fileName := "<test>", fileMap := default }
  for s in shapes do
    let (axioms, _) ← (collectAxioms s.eqName : CoreM (Array Name)).toIO ctx { env := all }
    unless axioms.all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throw <| IO.userError s!"{s.eqName}: {axioms}"
  let wrong (s : Shape) (old new : String) := do
    let text := shapeText s
    unless (text.splitOn old).length == 2 do throw <| IO.userError s!"{old} is not there once"
    match ← (elabText env (s.kind.text ++ text.replace old new)).toBaseIO with
    | .ok _ => throw <| IO.userError s!"accepted {new} for {old}"
    | .error _ => pure ()
  wrong { kind := .range, isMProd := false, vars := 2 } "range2P r f b0 b1 (i + r.step)" "range2P r f b0 b1 (i + r.step + 1)"
  wrong { kind := .while, isMProd := true, vars := 2 } "| .done s => ⟨s," "| .done s => ⟨⟨a0, a1⟩,"
  wrong { kind := .array, isMProd := false, vars := 2 } "array2P r f a0 a1 0 := by" "array2P r f a0 a1 1 := by"
  wrong { kind := .list, isMProd := false, vars := 2 } "| .done s => pure s" "| .done _ => pure ⟨a0, a1⟩"

def checkFlat : IO Unit := do
  let all := [`two, `three, `early, `collatz, `nested, `ten, `effects, `checked, `shared, `overArray, `overList]
  for (name, src, want) in ("the program", program, all) :: refusals do
    let got ← flatOf src
    unless got.length == want.length && want.all got.contains do
      throw <| IO.userError s!"{name}: flat are {got}, not {want}"

/-- Exit code, output and errors of the build, with and without flat loops, are those of `lean --run`. -/
def checkProgram : IO Unit := withHarness fun h => do
  let src := h.path "Loops.lean"
  IO.FS.writeFile src program
  let stock ← IO.Process.output { cmd := h.lean, args := #["--run", src] }
  unless (stock.stdout.splitOn "round 5 5 8").length == 2 do h.fail s!"stock: {stock.stdout}{stock.stderr}"
  for (out, args) in [("flat", []), ("ordinary", [offFlag])] do
    let r ← h.build ([src] ++ args) out (dataflow := false)
    unless r.exitCode == 0 do h.fail s!"{out}: {r.stderr}"; continue
    let run ← IO.Process.output { cmd := h.path out }
    unless run.exitCode == stock.exitCode && run.stdout == stock.stdout && run.stderr == stock.stderr do
      h.fail s!"{out}: {run.exitCode} {run.stdout}{run.stderr}\nstock: {stock.exitCode} {stock.stdout}{stock.stderr}"
    let text ← IO.FS.readFile (h.path s!"{out}.lnir.ll")
    unless ((text.splitOn "_flat").length > 1) == (out == "flat") do h.fail s!"{out}: the names in the LLVM text"

#eval checkShapes
#eval checkFlat
#eval checkProgram

end LeanNative.Tests.FlatLoops
