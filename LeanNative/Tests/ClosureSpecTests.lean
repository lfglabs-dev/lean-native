import LeanNative.Tests.StockCodegenPrograms
import LeanNative.Driver.ClosureSpec

/-! Functions specialised at known function arguments (`LeanNative.Driver.ClosureSpec`): each program must print
what stock Lean's interpreter prints, and get copies of exactly the functions named here. -/
namespace LeanNative.Tests.ClosureSpec
open LeanNative.Tests.StockCodegen

def main' (body : String) := "def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 9
" ++ body

/-- Shared, escaping and wide closures, over- and under-application, mutual recursion, effects, each kind of
    target. -/
def edge := r#"set_option linter.unusedVariables false
def sumBy (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => sumBy f n (acc + f n)
-- a closure shared by two calls, with a captured object; and one that is stored as well as called
def shared (xs : Array Nat) (n : Nat) : Nat :=
  let f := fun i => xs.getD i 7 + xs.size
  sumBy f n 0 + sumBy f (n / 2) xs.size
structure Box where
  f : Nat → Nat
  seen : Nat
def keep (f : Nat → Nat) (n : Nat) : Box := ⟨f, f n⟩
def escape (xs : List Nat) (n : Nat) : Nat :=
  let b := keep (fun i => i + xs.length) n
  b.f b.seen + (keep (fun i => i * xs.length) n).f 3
-- over- and under-application
def over (f : Nat → Nat → Nat) (n : Nat) : Nat → Nat := if n % 2 == 0 then f n else fun x => f x n
def chooser (k : Nat) : Nat → Nat → Nat := if k > 3 then Nat.add else fun a b => a * k + b
def under (f : Nat → Nat → Nat) (xs : List Nat) : List (Nat → Nat) :=
  match xs with | [] => [] | x :: xs => f x :: under f xs
def callAll (fs : List (Nat → Nat)) (x : Nat) : Nat := fs.foldl (fun a f => a * 3 + f x) 1
-- mutual recursion, and an argument that changes in the recursion
mutual
def even (step : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => odd step n (acc + step n)
def odd (step : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc + 1
  | n+1, acc => even step n (acc * 2 % 1000003 + step acc)
end
def grow (f : Nat → Nat) : Nat → Nat
  | 0 => f 1
  | n+1 => grow (fun x => f (x + n)) n + f n
mutual
def chainA (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => chainB (fun x => f x + n) n
def chainB (f : Nat → Nat) : Nat → Nat
  | 0 => f 1
  | n+1 => chainA (fun x => f (x + 1)) n + f n
end
-- effects keep their order
def each (f : Nat → IO Unit) : Nat → IO Unit
  | 0 => IO.println "end"
  | n+1 => do f n; each f n; f (n + 100)
def tryEach (f : Nat → ExceptT String (StateM (List Nat)) Nat) : Nat → ExceptT String (StateM (List Nat)) Nat
  | 0 => pure 0
  | n+1 => do
    let a ← f n
    let b ← try tryEach f n catch e => do modify (e.length :: ·); pure 5
    return a + b
def body (lim : Nat) (n : Nat) : ExceptT String (StateM (List Nat)) Nat := do
  modify (n :: ·); if n % lim == 3 then throw s!"bad{n}" else pure (n * 2)
def withM {m : Type → Type} [Monad m] (f : Nat → m Nat) : Nat → m Nat
  | 0 => pure 1
  | n+1 => do let a ← f n; let b ← withM f n; pure (a + b)
-- unique and shared arrays through the function
def fill (f : Array Nat → Nat → Array Nat) : Nat → Array Nat → Array Nat
  | 0, a => a
  | n+1, a => fill f n (f a n)
-- more than 16 parameters
def wide (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (a b c d : Nat) : Nat → Nat
  | 0 => f a b c d 5 6 7 8 9 10 11 12 13 14 15 16 17
  | n+1 => wide f b c d (a + n) n + f 1 2 3 a b c d n n n n n n n 0 1 2
def captureMany (a b c d e g h i j k l m n o p q r s : Nat) (n : Nat) : Nat :=
  sumBy (fun x => (x + a * b + c * d + e * g + h * i + j * k + l * m + n * o + p * q + r * s) % 9973) n 0
-- targets and functions of every kind
@[noinline] def slow (x : Nat) : Nat := x * x + 1
partial def collatz (x : Nat) : Nat := if x ≤ 1 then 0 else 1 + collatz (if x % 2 == 0 then x / 2 else 3 * x + 1)
unsafe def rawImpl (x : Nat) : Nat := x + 41
@[implemented_by rawImpl] def raw (x : Nat) : Nat := x + 41
def lg := @Nat.log2
@[noinline] def kept (f : Nat → Nat) (n : Nat) : Nat := f n + f (n + 1)
partial def untilP (p : Nat → Bool) (n : Nat) : Nat := if p n then n else untilP p (n + 1)
unsafe def usum (f : USize → UInt64) (n : USize) (acc : UInt64) : UInt64 := if n == 0 then acc else usum f (n - 1) (acc + f n)
@[implemented_by usum] opaque usumSafe (f : USize → UInt64) (n : USize) (acc : UInt64) : UInt64
def flt (f : Float → Float) (g : UInt8 → UInt32) : Nat → Float → UInt32 → Float × UInt32
  | 0, x, y => (x, y)
  | n+1, x, y => flt f g n (f x) (y + g n.toUInt8)
def big (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => big f n (f a)
def oob (f : Nat → UInt8) : Nat → List UInt8
  | 0 => []
  | n+1 => f n :: oob f n
@[never_extract] def traced (f : Nat → Nat) (n : Nat) : Nat := dbgTrace s!"traced {f n}" fun _ => f n
def main (args : List String) : IO UInt32 := do
  let n := (args.head? >>= String.toNat?).getD 9
  let xs := Array.range n
  IO.println s!"shared {shared xs n} {shared #[] n} {shared (Array.range 15) 17} {shared (Array.range 16) 16}"
  IO.println s!"escape {escape xs.toList n} over {over (chooser 2) n 5} {over (fun a b => a + 2 * b) (n+1) 7}"
  IO.println s!"under {callAll (under (fun a b => a * b + n) xs.toList) 4} {callAll (under (chooser n) xs.toList) 4}"
  IO.println s!"mutual {even (· + n) n 0} {odd (· * n) n 1} grow {grow (· + n) n} chain {chainA (· * n) n} {chainB (· + 1) n}"
  each (fun i => IO.println s!"step {i} of {n}") (n % 5)
  each (fun i => IO.eprintln s!"err {i}") 2
  let r := (tryEach (body 7) n).run []
  IO.println s!"{r.1.toOption} {r.2}"
  let cnt ← IO.mkRef 0
  IO.println s!"withM {← withM (fun i => do cnt.modify (· + i); cnt.get) n} {withM (m := Option) (fun i => if i == 50 then none else some i) n}"
  let a := fill (fun a i => a.push (i + n)) n #[]
  let b := fill (fun a i => a.setIfInBounds i (a.getD (i + 1) 0 + 1)) (a.size + 2) a
  IO.println s!"fill {a} {b} {fill (fun _ i => a.push i) 2 a}"
  IO.println s!"wide {wide (fun a b c d e f g h i j k l m o p q r => a+2*b+3*c+4*d+5*e+f*g+h*i+j*k+l*m+o*p+q*r+n) 1 2 3 4 n}"
  IO.println s!"many {captureMany n 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 n}"
  IO.println s!"kinds {sumBy slow n 0} {sumBy collatz n 0} {sumBy raw n 0} {sumBy lg n 0} {kept slow n} {kept (· * 3) n}"
  IO.println s!"partial {untilP (· > n * 3) 0} {usumSafe (fun x => x.toUInt64 * 3) n.toUSize 1}"
  let (x, y) := flt (fun x => x * 1.5 + n.toFloat) (fun b => b.toUInt32 * 3) n 1.0 1
  IO.println s!"flt {x} {y} big {big (fun a => a * a + n) 7 (n + 3)}"
  let bs := ByteArray.mk #[1, 2, 3]
  IO.println s!"oob {oob (fun i => bs.get! i) 2} {oob (fun i => bs.data.getD i 9) 5} {oob (fun i => bs[i]!) 4}"
  IO.println s!"traced {traced (· + 1) n} {traced (· + 1) n}"
  return 0
"#

def sumBy := "def sumBy (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => sumBy f n (acc + f n)
"

def calls (count : Nat) : String :=
  "\n".intercalate <| (List.range count).map fun i => s!"  IO.println (sumBy (fun x => x * n + {i}) n {i})"

/-- The argument grows with each call, so it is never the same function. -/
def chain := "def nest (f : Nat → Nat) : Nat → Nat
  | 0 => f 1
  | n+1 => nest (fun x => f (x + n)) n
"

/-- What is printed depends on whether the array is shared, which a copy can change: no copies at all. -/
def unique := "def build (f : Array Nat → Nat → Array Nat) : Nat → Array Nat → Array Nat
  | 0, a => a
  | n+1, a => build f n (f a n)
def made (n : Nat) (seen : Array Nat) : Nat :=
  let a := build (fun a i => (dbgTraceIfShared \"shared\" a).push (i + seen.size)) n #[]
  a.size + seen.size + a[0]!
"

/-- Calls that print a message without an `IO` token. A copy of `before` or `given` would not use their results, so
they would be dropped with the messages: no copy. A copy of `inside` still makes the call. -/
def messages := "def inside (f : Nat → Nat → Nat) : Nat → Array Nat → Nat → Nat
  | 0, _, acc => acc
  | n+1, a, acc => inside f n (a.set! (n + 100) 1) (acc + f n a.size)
def before (f : Nat → Nat → Nat) (k : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => before f k n (acc + f k n)
def given (f : Nat → Nat × Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => given f n (acc + (f n).1)
def quiet (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => quiet f n (acc + f n)
@[noinline] def viaInside (n : Nat) : Nat := inside (fun i _ => i * 2) n #[] 0
@[noinline] def viaBefore (a : Array Nat) (n : Nat) : Nat := before (fun _ i => i * 3) (a[n + 7]!) n 0
@[noinline] def viaGiven (a : Array Nat) (n : Nat) : Nat := given (fun i => (i, a[i + 9]!)) n 0
"

/-- Closures that print, which reach the call through memory, a task or a promise. No copy of `before`. -/
def memory := r#"def before (f : Nat → Nat → Nat) (k : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => before f k n (acc + f k n)
structure Ops where
  get : Nat → Nat
  tag : Nat
@[noinline] def viaRef (r : IO.Ref (Nat → Nat)) (n : Nat) : IO Nat := do
  let g ← r.get
  return before (fun _ i => i * 3) (g n) n 0
@[noinline] def viaOps (r : IO.Ref (Option Ops)) (n : Nat) : IO Nat := do
  match ← r.get with
  | some o => return before (fun _ i => i * 5) (o.get n) n o.tag
  | none => return 0
@[noinline] def viaTask (t : Task (Nat → Nat)) (n : Nat) : Nat := before (fun _ i => i * 7) (t.get n) n 0
@[noinline] def viaPromise (p : IO.Promise (Nat → Nat)) (n : Nat) : IO Nat := do
  let some g := p.result?.get | return 1
  return before (fun _ i => i * 9) (g n) n 0
@[noinline] def viaSwap (r : IO.Ref (Array (Nat → Nat))) (put : (Nat → Nat) → BaseIO Unit) (a : Array Nat) (n : Nat) : IO Nat := do
  put fun i => a[i + 50]!
  let g := (← r.get)[0]?.getD id
  return before (fun _ i => i * 11) (g n) n 0
def main (args : List String) : IO Unit := do
  let n := (args[0]? >>= String.toNat?).getD 9
  let a := Array.range n
  let r ← IO.mkRef fun i => a[i + 10]!
  IO.println s!"{← viaRef r n}"
  let o ← IO.mkRef none
  o.set (some ⟨fun i => a[i + 20]!, 3⟩)
  IO.println s!"{← viaOps o n}"
  IO.println s!"{viaTask (Task.spawn fun _ => fun i => a[i + 30]!) n}"
  let p ← IO.Promise.new
  p.resolve fun i => a[i + 40]!
  IO.println s!"{← viaPromise p n}"
  let s ← IO.mkRef #[]
  IO.println s!"{← viaSwap s (fun f => s.modify (·.push f)) a n}"
"#

/-- Few enough copies, but of a function so large that together they pass the limit on growth. -/
def large := "def sumBy (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => sumBy f n (acc" ++ String.join ((List.range 90).map fun i => s!" + f (n + {i}) % {i + 2}") ++ ")\n"

/-- A compiler pass of the user's changes `slow` in both runs of the compiler. -/
def pass := "import Lean
open Lean Compiler LCNF
run_cmd modifyEnv fun env => passManagerExt.setState env ([], { builtinPassManager with
  monoPasses := builtinPassManager.monoPasses.push <| .mkPerDeclaration `changes .mono fun d =>
    if d.name == `slow then return { d with value := .code (.return d.params[0]!.fvarId) } else return d })
@[noinline] def slow (x : Nat) : Nat := x * x + 1
"

/-- `(name, source, functions that must have a copy, functions that must have none)` -/
def programs : List (String × String × List String × List String) :=
  [ ("Edge", edge, ["sumBy", "even", "odd", "each", "wide", "fill", "flt", "usum"], ["grow", "chainA", "chainB", "kept", "slow"])
  , ("AtLimit", sumBy ++ main' (calls 16), ["sumBy"], [])
  , ("OverLimit", sumBy ++ main' (calls 17), [], ["sumBy"])
  , ("Large", large ++ main' (calls 15), [], ["sumBy"])
  , ("Pass", pass ++ sumBy ++ main' "  IO.println (sumBy slow n 0)", ["sumBy"], [])
  , ("Chain", sumBy ++ chain ++ main' "  IO.println (nest (· * n) n + sumBy (· + n) n 0)", ["sumBy"], ["nest"])
  , ("Nospecialize", "@[nospecialize] " ++ sumBy ++ main' (calls 2), [], ["sumBy"])
  , ("Unique", unique ++ main' "  IO.println (made (n + 1) (Array.range n))", [], ["build"])
  , ("Messages", messages ++ main' "  let a := Array.range n
  IO.println (viaInside n + viaBefore a n + viaGiven a n + quiet (· * n) n 0 + quiet (· + n) n a[n / 2]!)",
      ["quiet", "inside"], ["before", "given"])
  , ("Memory", memory, [], ["before"]) ]

run_cmd withHarness fun h => do
  for (name, src, copied, kept) in programs do
    let file := h.path s!"{name}.lean"
    IO.FS.writeFile file src
    let r ← h.build [file] name (dataflow := false)
    if r.exitCode != 0 then h.fail s!"{name}: build failed: {r.stderr.take 600}"
    else
      let hasCopy (g : String) := ((r.stdout ++ r.stderr).splitOn s!"\"l_{g}___at___").length > 1
      for g in copied do unless hasCopy g do h.fail s!"{name}: {g} has no copy"
      for g in kept do if hasCopy g then h.fail s!"{name}: {g} has a copy"
      for n in ["0", "1", "15", "16", "17"] do
        let stock ← IO.Process.output {
          cmd := h.lean, env := h.env.push ("LEAN_BACKTRACE", some "0"), args := #["--run", file, n] }
        h.printsAs s!"{name} {n}" name (stock.stderr ++ stock.stdout) n

end LeanNative.Tests.ClosureSpec
