import LeanNative.Driver.FreshResults
import LeanNative.Tests.StockCodegenPrograms

/-! `FreshResults`: a function that takes a result apart gets the body of a new function, equal to it, in which the result is
not made. Each program here is run as Lean runs it, and built with and without this step: output, messages and exit code are the
same. The cases 1 to 8 are the ones by which a second compile of the program (flat loops, #420) was refused. -/
namespace LeanNative.Tests.FreshResults
open Lean Compiler LCNF LeanNative.Driver LeanNative.Driver.FreshResults
open LeanNative.Tests.StockCodegen

/-- `half` makes a pair and `f` takes it apart. -/
def pair := "
def half (n : Nat) : Nat × Nat := (n / 2 + 1, n % 7)

def f (n : Nat) : Nat :=
  let (a, b) := half n
  a * 10 + b
"

/-- A program, what the receipt says of it, and the functions that have a new body. -/
structure Case where
  name : String
  text : String
  replaced : List String := []
  says : String := "\"path\":\"ordinary\""

def main' (values : String) : String := s!"\ndef main : IO Unit := IO.println s!\"{values}\"\n"

/-- Exceptions, a state, recursion, a loop in `main`, big numbers, arrays that are shared or too short, and an exit code. -/
def program := "
inductive Problem where
  | small (n : Nat)
  | odd

def check (n : Nat) : Except Problem Nat := do
  if n < 2 then throw (.small n)
  if n % 5 == 3 then throw .odd
  return n * 3

def price (n : Nat) : Except Problem Nat := do
  let k ← check n
  if k % 7 == 0 then throw (.small k)
  return k + 1

def handle (n : Nat) : Nat :=
  match price n with
  | .ok v => v
  | .error (.small k) => k + 100
  | .error .odd => 1

abbrev Counter := StateM Nat

def tick (k : Nat) : Counter Nat := do
  let s ← get
  set (s * 31 % 1000003 + k)
  return s % 10

def steps : Nat → Counter Nat
  | 0 => return 0
  | n + 1 => do
    let a ← tick n
    let b ← tick (a + 1)
    let c ← steps n
    return a + b + c

def split (n : Nat) (xs : Array Nat) : Nat × Array Nat := (n + 1, xs.push n)

def down (n : Nat) (acc : Nat) (xs : Array Nat) : Nat × Nat :=
  match n with
  | 0 => (acc, xs.size)
  | n + 1 =>
    let (k, ys) := split n xs
    down n (acc + k) (if ys.size > 5 then #[] else ys)

def twice (xs : Array Nat) : Nat :=
  let (_, ys) := split 4 xs
  let (_, zs) := split 5 xs
  xs.size * 100 + ys.size * 10 + zs.size + ys.getD 0 0 + zs.getD 9 77

def main (args : List String) : IO UInt32 := do
  let mut total := 0
  for n in [0, 1, 2, 3, 15, 16, 17, 2 ^ 63 - 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 10 ^ 40] do
    IO.println s!\"{n} {handle n}\"
    total := total + handle n
  for n in [0, 1, 2, 15, 16, 17, 1000] do
    let xs := Array.range n
    IO.println s!\"{(steps n).run (n + 2 ^ 70)} {down n 0 xs} {twice xs} {xs.size}\"
  IO.println s!\"{down 1000000 0 #[]}\"
  for n in [0:args.length + 20] do
    match price n with
    | .ok v => total := total + v
    | .error (.small k) => total := total + 2 * k
    | .error .odd => total := total + 3
  IO.println s!\"{total}\"
  if total % 2 == 0 then throw <| IO.userError s!\"even {total}\"
  return 7
"

/-- Messages beside the call: each must come as often and in the order in which stock's code gives it. -/
def messages := pair ++ "
def loud (xs : Array Nat) (i : Nat) : Nat × Nat := (xs[i]!, i)
def traced (i : Nat) : Nat × Nat := dbgTrace s!\"trace {i}\" fun _ => (i, i + 1)
def given (v i : Nat) : Nat × Nat := (v, i * 2)
def onlyLoud (xs : Array Nat) (i : Nat) : Nat := (loud xs i).2
def onlyTraced (i : Nat) : Nat := (traced i).1 + 3
def onlyGiven (xs : Array Nat) (i : Nat) : Nat := let (_, b) := given xs[i]! i; b + 1
def sunk (xs : Array Nat) (i : Nat) : Nat :=
  let v := xs[i + 1]!
  let (a, b) := given v i
  if b > 3 then a else b
def stops (i : Nat) : Nat := let (a, b) := given i 4; if i > 2 then panic! s!\"stop {a}\" else b
def printed (i : Nat) : IO Nat := do
  let (a, b) := half (i * 9)
  IO.eprintln s!\"printed {a}\"
  if i == 3 then throw <| IO.userError s!\"at {b}\"
  return a + b

def main : IO Unit := do
  for i in [0:4] do
    IO.println s!\"{onlyLoud #[7, 8] i} {onlyTraced i} {onlyGiven #[7, 8] i} {sunk #[7, 8] i} {stops i} {f i}\"
    IO.println s!\"{← printed i}\"
"

def cases : List Case :=
  [ { name := "Pair", text := pair ++ main' "{f 0} {f 1} {f 17} {f (2 ^ 80)}", replaced := ["l_f"], says := "helpers" }
  , { name := "Program", text := program, replaced := ["l_price", "l_handle", "l_steps", "l_down", "l_twice", "_lean_main"], says := "helpers" }
  , { name := "Messages", text := messages, replaced := ["l_f", "l_printed"], says := "can write a message" }
  -- 1. an attribute planted on the name of the new function before there is one; `refusals` has it with the right name
  , { name := "Planted", says := "imports", text := "import Lean\nopen Lean Compiler\n" ++ pair ++ "def fake (n : Nat) : Nat := 777 + n\n" ++
      "run_cmd do\n  let some env := (implementedByAttr.setParam (← getEnv) (`f._fresh.h0) ``fake).toOption | throwError \"no\"\n" ++
      "  setEnv env\n" ++ main' "{f 9}" }
  -- 2. an attribute that comes after the code was made, on constants with the same type
  , { name := "LateCsimp", says := "aa_1 has csimp", replaced := ["l_second"], text :=
      "@[noinline] def aa_1 (n : Nat) : Nat := n + 100\n@[noinline] def aa_2 (n : Nat) : Nat := 100 + n\n" ++
      "def one (n : Nat) : Nat × Nat := (aa_1 n, n + 1)\ndef two (n : Nat) : Nat × Nat := (aa_2 n, n + 2)\n" ++
      "def first (n : Nat) : Nat := let (a, b) := one n; a * b\ndef second (n : Nat) : Nat := let (a, b) := two n; a * b\n" ++
      "@[csimp] theorem aa : @aa_1 = @aa_2 := by funext n; simp [aa_1, aa_2, Nat.add_comm]\n" ++ main' "{first 5} {second 5}" }
  , { name := "LateImplementedBy", says := "has implemented_by", text :=
      "@[inline] def tA (n : Nat) : Nat := n + 100\n@[inline] def tB (n : Nat) : Nat := n + 200\n" ++
      "@[noinline] def alpha (n : Nat) : Nat := n + 100\n@[noinline] def beta (n : Nat) : Nat := n + 200\n" ++
      "def one (n : Nat) : Nat × Nat := (tA n, n + 1)\ndef two (n : Nat) : Nat × Nat := (tB n, n + 2)\n" ++
      "def first (n : Nat) : Nat := let (a, _) := one n; a\ndef second (n : Nat) : Nat := let (a, _) := two n; a\n" ++
      "attribute [implemented_by beta] tA\nattribute [implemented_by alpha] tB\n" ++ pair ++ main' "{first 5} {second 5} {f 5}",
      replaced := ["l_f"] }
  -- 3. an attribute planted on a function that Lean made for `g`
  , { name := "PlantedExtern", says := "imports", text := "import Lean\nopen Lean Compiler\n" ++ pair ++
      "@[noinline] def g (n : Nat) (_ : Nat) : Nat := let (a, b) := half n; a + b\n@[export l_other] def other (n : Nat) : Nat := n + 900\n" ++
      "run_cmd do\n  let some env := (externAttr.setParam (← getEnv) (`g._redArg) { entries := [.standard `all \"l_other\"] }).toOption" ++
      " | throwError \"no\"\n  setEnv env\n" ++ main' "{g 9 1}" }
  -- 4. actions and constants that run before `main`
  , { name := "Starts", says := "helpers", replaced := ["l_f", "l_count"], text := pair ++
      "def count (n : Nat) : Nat := Id.run do\n  let mut s := 0\n  for i in [0:n] do\n    let (a, b) := half i\n    s := s + a * b\n  return s\n" ++
      "initialize cell : IO.Ref Nat ← IO.mkRef (count 20)\n@[noinline] def mk : IO Nat := return f 41\n@[init mk] opaque made : Nat\n" ++
      "@[init] def startup : IO Unit := do\n  for i in [0:3] do IO.println s!\"start {f i} {count i}\"\n" ++
      "def table : Nat := f 13 + count 9\n\ndef main : IO Unit := do IO.println s!\"{← cell.get} {made} {table} {f 5}\"\n" }
  , { name := "Early", says := "it runs before", text :=
      "def g (a : Nat) : Nat × List Nat := (a, [a, a + 1])\ndef c (x : Nat) : Nat :=\n  let (a, l) := g 5\n  a + l.length + x + l.getLast?.getD 3\n" ++
      "def early : Nat := c 3\n" ++ main' "{early} {c 4}" }
  -- 5. the symbols of the program are used by name
  , { name := "Symbols", says := "helpers", replaced := ["l_f"], text := pair ++
      "@[extern \"l_f\"] opaque h (n : Nat) : Nat\n@[extern \"l_half\"] opaque k (n : Nat) : Nat × Nat\n" ++ main' "{h 30} {f 31} {k 32}" }
  -- 6. an instance with an implementation of its own
  , { name := "Instance", says := "has implemented_by", text :=
      "structure W (α : Type) where\n  val : α\n  log : Nat\n" ++
      "@[noinline] def bindTraced {α β : Type} (x : W α) (g : α → W β) : W β := let one := dbgTrace \"bind\" fun _ => 1; let y := g x.val; ⟨y.val, y.log + x.log + one⟩\n" ++
      "@[reducible, implemented_by bindTraced] def bindW {α β : Type} (x : W α) (g : α → W β) : W β := let y := g x.val; ⟨y.val, y.log + x.log⟩\n" ++
      "@[reducible] instance : Monad W where\n  pure a := ⟨a, 0⟩\n  bind := bindW\n" ++
      "def say (n : Nat) : W Nat := ⟨n + 1, n⟩\ndef both (n : Nat) : W Nat := do\n  let a ← say n\n  let b ← say a\n  return a * b\n" ++
      "def f (n : Nat) : Nat := let r := both n; r.val * 100 + r.log\n" ++ main' "{f 1} {f 2}" }
  -- 7. an argument that writes a message, used twice or not at all
  , { name := "Argument", says := "can write a message", replaced := ["l_f", "l_v"], text := pair ++
      "def same (a : Nat) : Nat × Nat := (a, a + a)\ndef drops (_ b : Nat) : Nat × Nat := (b, b + 1)\n" ++
      "def u (n : Nat) : Nat := let (a, b) := same (dbgTrace s!\"twice {n}\" fun _ => n); a + b\n" ++
      "def v (n : Nat) : Nat := let (a, b) := drops (dbgTrace s!\"never {n}\" fun _ => n) n; a + b\n" ++
      "def w (n : Nat) : Nat := let (a, b) := half (dbgTrace s!\"once {n}\" fun _ => n); a + b\n" ++
      main' "{u 3} {v 4} {w 5} {f 6} {f (dbgTrace \"outside\" fun _ => 7)}" }
  -- 8. Lean promises nothing about the address of an object. One pair that is returned twice stays one.
  , { name := "Address", says := "helpers", replaced := ["l_f", "l_both"], text := pair ++
      "def both (n : Nat) : (Nat × Nat) × (Nat × Nat) :=\n  let p := half n\n  if p.1 > 3 then (p, p) else ((p.2, p.1), p)\n" ++
      "unsafe def eqImpl (a b : Nat × Nat) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b\n" ++
      "@[implemented_by eqImpl] def eq (a b : Nat × Nat) : Bool := a == b\n" ++
      "def ask (n : Nat) : Bool := let (a, b) := both n; eq a b\n" ++ main' "{ask 90} {both 1} {f 3}" }
  -- a function that Lean compiles without one of its arguments
  , { name := "Arguments", says := "helpers", replaced := ["l_f", "l_g", "l_g___redArg"], text := pair ++
      "@[noinline] def g (_ : Nat) (n : Nat) (_ : String) : Nat := let (a, b) := half n; a * b\n" ++ main' "{g 1 20 \"\"} {[1, 9].map (g 5 · \"x\")}" }
  , { name := "Module", says := "module system", text := "module\n" ++ pair ++ "public def main : IO Unit := IO.println s!\"{f 9}\"\n" }
  , { name := "Partial", says := "helpers", replaced := ["l_f"], text := pair ++
      "partial def g (n : Nat) : Nat := let (a, b) := half n; if n > 1 then g (a - 1) + b else b\n" ++ main' "{g 99}" } ]

/-- What the receipt says of this step. -/
def field (stdout : String) : String := ((stdout.splitOn "\"fresh_results\":")[1]?.getD "").takeWhile (· != '\n') |>.toString

def checkCase (h : Harness) (c : Case) : IO Unit := do
  let src := h.path s!"{c.name}.lean"
  IO.FS.writeFile src c.text
  let quiet := #[("LEAN_BACKTRACE", some "0")]
  -- the interpreter knows no symbols and no initializers of the file, so stock is the program that Lean and `leanc` build
  let made ← IO.Process.output { cmd := h.lean, env := h.env, args := #["-R", h.dir.toString, "-c", h.path "stock.c", src] }
  let linked ← IO.Process.output { cmd := (System.FilePath.mk h.lean).withFileName "leanc" |>.toString, args := #["-O1", "-o", h.path "stock", h.path "stock.c"] }
  unless made.exitCode == 0 && linked.exitCode == 0 do h.fail s!"{c.name}: stock: {made.stdout}{made.stderr}{linked.stderr}"; return
  let stock ← IO.Process.output { cmd := h.path "stock", env := quiet }
  -- a panic says the name of the module
  let stock := { stock with stderr := stock.stderr.replace s!" {c.name}:" " Main:" }
  if stock.stdout.isEmpty then h.fail s!"{c.name}: stock: {stock.stderr}"
  let builds := [(c.name, [])] ++ if c.replaced.isEmpty then [] else [(s!"{c.name}-ordinary", [offFlag])]
  for (out, args) in builds do
    let r ← h.build ([src] ++ args) out (dataflow := false)
    unless r.exitCode == 0 do h.fail s!"{out}: {r.stdout}{r.stderr}"; continue
    if args.isEmpty then
      let says := field r.stdout
      unless (says.splitOn c.says).length > 1 do h.fail s!"{out}: the receipt says {says}"
      let names := (says.splitOn "\"decl\":\"").drop 1 |>.map fun s => (s.takeWhile (· != '"')).toString
      unless names.length == c.replaced.length && c.replaced.all names.contains do h.fail s!"{out}: replaced are {names}: {says}"
    let run ← IO.Process.output { cmd := h.path out, env := quiet }
    unless run.exitCode == stock.exitCode && run.stdout == stock.stdout && run.stderr == stock.stderr do
      h.fail s!"{out}: {run.exitCode} {run.stdout}{run.stderr}\nstock: {stock.exitCode} {stock.stdout}{stock.stderr}"

/-! ## The checks one by one, in an environment where a file can do more than the step allows -/

def inFile (text : String) (act : CoreM Unit) : IO Unit := IO.FS.withTempFile fun _ path => do
  IO.FS.writeFile path text
  BuildExe.withElaboratedFile path.toString `Main act

/-- `f` keeps stock's code for the reason `why`; with no reason it has a new body. -/
def refuses (label text : String) (why : Option String) (mutate : Expr → Expr := id) : IO Unit :=
  inFile text do
    let added ← extend (find (← getEnv)) "h0" mutate
    let reason := (added.kept.find? (·.1 == `f)).map (·.2)
    let got := added.replaced.any (·.1 == `f)
    unless got == why.isNone && (why.all fun w => reason.any fun r => (r.splitOn w).length > 1) do
      throwError "{label}: {got} {reason}"

def plant (command : String) : String := "import Lean\nopen Lean Compiler\n" ++ pair ++
  "def fake (n : Nat) : Nat := 777 + n\nrun_cmd do\n  let r := " ++ command ++
  "\n  match r with\n  | .ok env => setEnv env\n  | .error e => throwError e\n"

#eval refuses "nothing planted" (plant "(.ok (← getEnv) : Except String Environment)") none
#eval refuses "implemented_by on the new name" (plant "implementedByAttr.setParam (← getEnv) `f._fresh.h0 ``fake") "is taken"
#eval refuses "extern on the new name" (plant "externAttr.setParam (← getEnv) `f._fresh.h0 { entries := [.standard `all \"l_fake\"] }") "is taken"
-- the proof in `f` is about `half` by its definition: only the values are equal
#eval refuses "nothing, with a proof about what is replaced" ("def half (n : Nat) : Nat × Nat := (n / 2 + 1, n % 7)\n" ++
  "def f (n : Nat) : Nat :=\n  let r := half n\n  (⟨r.1 + r.2, Nat.lt_of_lt_of_le (Nat.succ_pos (n / 2)) (Nat.le_add_right _ _)⟩ : { k : Nat // 0 < k }).1\n") none
#eval refuses "an axiom" ("def half (n : Nat) : Nat × Nat := (n / 2, n % 7)\naxiom less (n m : Nat) : n < m\ndef f (n : Nat) : Nat :=\n" ++
  "  if n < 2 then n else\n  let (a, b) := half n\n  f a * 10 + b\ntermination_by n\ndecreasing_by exact less _ _\n") "rests on less"
#eval refuses "a theorem with the name" (pair ++ "theorem f._fresh.h0.eq : 1 = 1 := rfl\n") "already"
#eval refuses "a definition with the name" (pair ++ "def f._fresh.h0 (n : Nat) := n\n") "is taken"
-- on a function that is made for the new one: `_boxed` exists as soon as a word is an argument
#eval refuses "extern on a function made for it" (("import Lean\nopen Lean Compiler\n" ++ pair).replace "def f (n : Nat)" "def f (_ : Nat) (n : Nat)" ++
  "run_cmd do\n  match externAttr.setParam (← getEnv) `f._fresh.h0._redArg { entries := [.standard `all \"l_fake\"] } with\n" ++
  "  | .ok env => setEnv env\n  | .error e => throwError e\n") "has extern"
#eval refuses "extern on a function that stock made for f" (("import Lean\nopen Lean Compiler\n" ++ pair).replace "def f (n : Nat)" "def f (_ : Nat) (n : Nat)" ++
  "run_cmd do\n  match externAttr.setParam (← getEnv) `f._redArg { entries := [.standard `all \"l_fake\"] } with\n" ++
  "  | .ok env => setEnv env\n  | .error e => throwError e\n") "compiled again, it has other code"

-- another function with the types of `f`: it is accepted and compiled, and the kernel refuses only the equation
def wrong (e : Expr) : Expr := e.replace fun
  | .lit (.natVal 10) => some (.lit (.natVal 11))
  | _ => none
#eval refuses "a wrong function" pair "type mismatch" wrong

-- The equation says nothing about termination: `f = fun n => f n` holds, and as a body of `f` it would not end. That the new
-- body calls `f` only where the old one does comes from how `extend` makes it.

-- a panic is no exception, and neither is a message: both keep stock's code
#eval inFile pair do
  let some why ← alone (do
      let n ← IO.monoNanosNow
      if (#[] : Array Nat)[n]! == n then throwError "x") | throwError "a panic passed"
  unless (why.splitOn "index out of bounds").length > 1 do throwError why
  let some _ ← alone (logError "x") | throwError "a message passed"
  let some _ ← alone (throwError "x") | throwError "an error passed"
  let .none ← alone (addDecl (.defnDecl { name := `x, levelParams := [], type := mkConst ``Nat, value := mkNatLit 1, hints := .abbrev, safety := .safe }))
    | throwError "refused"
  unless (← getEnv).contains `x && !(← Core.getMessageLog).hasErrors do throwError "not isolated"

set_option Elab.async false in
run_cmd withHarness fun h => do for c in cases do checkCase h c

end LeanNative.Tests.FreshResults
