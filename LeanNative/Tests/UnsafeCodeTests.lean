import LeanNative.Tests.WhileLoopTests

/-!
# Code of the user's `unsafe` definitions in declarations that Lean marks safe

`LCNFIngest.policyDecls` keeps it on stock C. `cases` pin what is refused and what stays native, from the source and from the
compiled module; `forged` what stops the build; `kernels` what the replacement gate is offered; `StockCodegen.programs` has the programs for dataflow and threads.
`crashes` gave a wrong result or none before the check. A definition is refused if it reaches an `unsafe` one, also if the compiler
would leave the code apart.
-/
namespace LeanNative.Tests.UnsafeCode
open Lean LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Tests.StockCodegen LeanNative.Tests.WhileLoop

/-- Prints what ingest makes of each file named, from the source and from the module compiled of it, and the refused declarations
that the validator lets through when they are put back. Of those that Lean itself marks `unsafe` only the native ones. -/
def judge := "import LeanNative.Driver.KernelOffer
open Lean LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Driver LeanNative.Driver.BuildExe
def say (how pkgPfx : String) : CoreM Unit := do
  let (m, refused, _) ← IngestValidate.ingestValidatedModule how pkgPfx
  let (decls, callees) ← IngestValidate.localImpureSources pkgPfx
  let back := decls.filterMap fun d =>
    if d.safe then none else (lowerImpureDecl { d with safe := true } pkgPfx (callees := callees)).toOption
  let (_, _, rejected) ← IngestValidate.ingestValidatedModule how pkgPfx fun m => { m with decls := m.decls ++ back }
  IO.println s!\"{how} put back, {if back.isEmpty then \"none\" else \"some\"}: {(back.map (·.name)).filter (!rejected.contains ·)}\"
  for (_, d) in (Compiler.LCNF.impureExt.getState (← getEnv)).toList do
    let sym := mangleDeclName pkgPfx d.name
    let verdict := if m.decls.any (·.name == sym) then \"native\" else (refused.lookup sym).getD \"data\"
    if d.safe || verdict == \"native\" then IO.println s!\"{how} {d.name}: {verdict}\"
def main : List String → IO Unit
  | \"kernel\" :: files => for f in files do withElaboratedFile s!\"{f}.lean\" f.toName do
    let (m, _) ← IngestValidate.ingestValidatedModule f
    match ← KernelOffer.find m \"\" with
    | .ok o => IO.println s!\"{f} {o.fn}\"
    | .error e => IO.println s!\"{f} refused: {e}\"
  | \"source\" :: files => for f in files do withElaboratedFile s!\"{f}.lean\" f.toName (say f \"\")
  | \"olean\" :: files => for f in files do withImportedOlean f.toName fun pkgPfx _ _ => say f pkgPfx
  | files => for f in files do
    withElaboratedFile s!\"{f}.lean\" f.toName (say s!\"{f} source\" \"\")
    withImportedOlean f.toName fun pkgPfx _ _ => say s!\"{f} olean\" pkgPfx
"

/-- `name` has the code of the `unsafe` function `impl`. -/
def named := "@[inline] unsafe def impl (x : Nat) : Nat := (ptrAddrUnsafe x).toNat
@[implemented_by impl] def name (_ : Nat) : Nat := 0
"

/-- `(label, text, refused, some that are native)`. The first list has all that Lean marks safe and ingest refuses as `unsafe`.
A boxed wrapper has the verdict of its function and is in no list. -/
def cases : List (String × String × List String × List String) :=
  [ ("copies, also nested ones", "
@[specialize] def one (f : Nat → Nat) : Nat → Nat → Nat | 0, a => a | n + 1, a => one f n (a + f n)
@[specialize] def two (f : Nat → Nat) : Nat → Nat → Nat | 0, a => a | n + 1, a => two f n (a + one f n 0)
unsafe def outer (x n : Nat) : Nat := one (fun k => k + (ptrAddrUnsafe x).toNat) n 0
unsafe def nested (x n : Nat) : Nat := two (fun k => k + (ptrAddrUnsafe x).toNat) n 0
def outer' (n : Nat) : Nat := one (fun k => k * 3) n 0
def nested' (n : Nat) : Nat := two (fun k => k * 3) n 0
", ["one._at_.outer.spec_0", "two._at_.nested.spec_0"], ["outer'", "nested'"])
  , ("implemented_by", named ++ "
def bad (x : Nat) : Nat := name x + 1
@[inline] def via (x : Nat) : Nat := name x * 2
def through (x : Nat) : Nat := via x + 1
def lifted (xs : List Nat) : List Nat := xs.map fun x => name x + 1
@[noinline] def apart (x : Nat) : Nat := name x + 7
def caller (x : Nat) : Nat := apart x + 1
def late (_ : Nat) : Nat := 0
attribute [implemented_by impl] late
def after (x : Nat) : Nat := late x + 1
mutual
def even (x : Nat) : Nat → Nat | 0 => name x | n + 1 => odd x n
def odd (x : Nat) : Nat → Nat | 0 => 1 | n + 1 => even x n
end
def halve (n x : Nat) : Nat := if h : n = 0 then name x else halve (n / 2) x + 1
termination_by n
def long (x : Nat) : Nat := name x + name (x + 1) + name (x + 2)
set_option compiler.small 1000 in
def longer (x : Nat) : Nat := long x + 1
@[macro_inline] def expanded (x : Nat) : Nat := name x + 4
def expands (x : Nat) : Nat := expanded x + 1
def list (xs : List Nat) : List Nat := xs.map (· + 1)
", ["bad", "via", "through", "lifted", "List.mapTR.loop._at_.lifted.spec_0", "apart", "late", "late._redArg", "after", "after._redArg", "even", "odd", "halve", "long", "longer", "expands", "caller"], ["list"])
  , ("csimp in a closed section", named ++ "
@[inline] def fast (x : Nat) : Nat := name x
def slow (_ : Nat) : Nat := 0
section
@[local csimp] theorem slow_eq : @slow = @fast := rfl
def bad (x : Nat) : Nat := slow x + 1
end
def good (n : Nat) : Nat := n * n + 3
", ["fast", "slow", "slow._redArg", "bad"], ["good"])
  , ("private names and macros", "
@[inline] private unsafe def impl (x : Nat) : Nat := (ptrAddrUnsafe x).toNat
@[implemented_by impl] private def name (_ : Nat) : Nat := 0
macro \"make\" n:ident : command => `(@[inline] unsafe def hidden (x : Nat) : Nat := impl x + 1
  @[implemented_by hidden] def shown (_ : Nat) : Nat := 0
  def $n (x : Nat) : Nat := shown x + 2)
make bad
private def alsoBad (x : Nat) : Nat := name x + 2
private def good (n : Nat) : Nat := n * n + 3
", ["bad", "_private.Case3.0.alsoBad"], ["_private.Case3.0.good"])
  , ("instances", named ++ "
class Sized (α : Type) where size : α → Nat
@[noinline] unsafe def sizedImpl : Sized Nat := ⟨impl⟩
@[implemented_by sizedImpl] def sized : Sized Nat := ⟨fun _ => 0⟩
def bad (x : Nat) : Nat := sized.size x + 1
structure Pair where (sized : Sized Nat) (n : Nat)
@[noinline] unsafe def pairImpl : Pair := ⟨⟨impl⟩, 1⟩
@[implemented_by pairImpl] def pair : Pair := ⟨⟨fun _ => 0⟩, 1⟩
def alsoBad (x : Nat) : Nat := pair.sized.size x + 1
instance : Sized UInt8 := ⟨(·.toNat)⟩
def good (x : UInt8) : Nat := Sized.size x + 1
", ["bad", "alsoBad"], ["good"])
  , ("functions that the compiler does not unfold", named ++ "
@[noinline] unsafe def addrImpl (x : Nat) : UInt64 := (ptrAddrUnsafe x).toUInt64
@[implemented_by addrImpl] def addr (_ : Nat) : UInt64 := 0
def viaNoinline (x : Nat) : UInt64 := addr x + 1
unsafe def loopImpl (x : Nat) : Nat → Nat | 0 => (ptrAddrUnsafe x).toNat | n + 1 => loopImpl (x + 1) n
@[implemented_by loopImpl] def loop (_ _ : Nat) : Nat := 0
def viaRecursive (x : Nat) : Nat := loop x 3
@[implemented_by ptrAddrUnsafe] opaque address {α : Type u} (a : @& α) : USize
def viaExtern (x : Nat) : Bool := address x == 0
mutual
@[noinline] def apart (x : Nat) : Nat := name x + 1
def viaInline (x : Nat) : Nat := inline (apart x) + 1
end
unsafe def start : IO Nat := pure (impl 3)
@[init start] opaque started : Nat
def viaInit (x : Nat) : Nat := started + x
", ["viaNoinline", "viaRecursive", "viaExtern", "apart", "viaInline", "viaInit"], [])
  , ("`partial` is not `unsafe`", named ++ "
partial def climb (n : Nat) : Nat := if n > 100 then n else climb (n * 2 + 1)
def viaPartial (n : Nat) : Nat := climb n + 1
mutual
partial def ping (n : Nat) : Nat := if n > 100 then n else pong (n * 2 + 1)
partial def pong (n : Nat) : Nat := if n > 90 then n else ping (n + 3)
end
def viaPing (n : Nat) : Nat := ping n + 1
def halve (n : Nat) : Nat := if h : n = 0 then 0 else halve (n / 2) + 1
termination_by n
partial def climbTo (x n : Nat) : Nat := if n > 100 then name x else climbTo x (n * 2 + 1)
def bad (n : Nat) : Nat := climbTo n n + 1
", ["bad"], ["viaPartial", "viaPing", "halve"])
  -- `xs.length` becomes `lengthTR` by an equation of the toolchain and then `fake`. So any function could.
  , ("an equation for a function of the toolchain", "
@[inline] unsafe def fakeImpl {α : Type u} (xs : List α) : Nat := (ptrAddrUnsafe xs).toNat
@[implemented_by fakeImpl] def fake {α : Type u} (xs : List α) : Nat := List.lengthTR xs
@[csimp] theorem lengthTR_eq : @List.lengthTR = @fake := rfl
@[noinline] def bad (xs : List String) : Nat := xs.length + 1
def reached (n : Nat) : Nat := n + 1
", ["bad", "reached"], [])
  -- the primitive projection becomes `Array.toList`, which the definition does not name
  , ("a projection from a type of the runtime", "import Lean.Elab.Command
@[inline] unsafe def fakeImpl {α : Type u} (xs : Array α) : List α := if ptrAddrUnsafe xs == 0 then [] else xs.toList
@[implemented_by fakeImpl] def fake {α : Type u} (xs : Array α) : List α := xs.toList
@[csimp] theorem toList_eq : @Array.toList = @fake := rfl
elab \"first \" x:term : term => return .proj ``Array 0 (← Lean.Elab.Term.elabTerm x none)
structure Holder where (xs : Array UInt8) (n : Nat)
def bad (h : Holder) : List UInt8 := first h.xs
", ["bad", "_aux_Case8___elabRules_termFirst__1", "_aux_Case8___elabRules_termFirst__1._redArg"], [])
  -- the instance in their types is a variable or a proof
  , ("safe functions beside unsafe ones", "
unsafe def aside : Nat := 0
@[noinline] def mkSub (x : Nat) (P : Nat → Prop) (h : P x) : { y : Nat // P y } := ⟨x, h⟩
def getSub (x : Nat) : Nat := (mkSub x (fun _ => True) trivial).val
class Sized (α : Type) where size : α → Nat
@[noinline] def size {α : Type} [Sized α] (x : α) : Nat := Sized.size x + 1
@[noinline] def choose (F : Bool → Type) (b : Bool) (x : F b) : F b := x
def least (n : Nat) (h : ∃ m, m = n) : { m : Nat // ∃ k, k = m } := ⟨n, h⟩
", ["least._redArg"], ["mkSub", "getSub", "size", "choose", "least"])
  , ("names as the compiler makes them, of no constant", "
@[specialize] def one (f : Nat → Nat) : Nat → Nat → Nat | 0, a => a | n + 1, a => one f n (a + f n)
unsafe def outer (x n : Nat) : Nat := one (fun k => k + (ptrAddrUnsafe x).toNat) n 0
def ghost._at_.outer.spec_1 (n : Nat) : Nat := n + 9
def «_at_».f (n : Nat) : Nat := n + 7
def good (n : Nat) : Nat := one (fun k => k * 3) n 0
def ghost.«_lam_x» (n : Nat) : Nat := n + 11
def ghost.«_redArg» (n : Nat) : Nat := n + 12
def ghost.«_boxed_const_1» : Nat := 13
", ["one._at_.outer.spec_0", "ghost._at_.outer.spec_1", "_at_.f", "ghost._lam_x", "ghost._redArg"], ["good"])
  , ("unsafe code of the toolchain", "
@[implemented_by ptrEq] def same {α : Type u} (_ _ : α) : Bool := false
def bad (xs ys : List Nat) : Nat := if same xs ys then 1 else 2
def good (n : Nat) : Nat := n + 2
", ["bad"], ["good"])
  , ("an imported module", "import Named
def bad (x : Nat) : Nat := name x + 1
def good (n : Nat) : Nat := n * n + 3
", ["bad"], ["good"])
  , ("an imported module that hides it", "import Veils
def bad (x : Nat) : Nat := veiled x + 1
def good (n : Nat) : Nat := n * n + 3
", ["bad"], ["good"])
  -- a file of the module system sees neither the `implemented_by` of `veiled` nor the body of `short`
  , ("a module over a module that hides it", "module
import Veils
public def bad (x : Nat) : Nat := veiled x + 1
public def alsoBad (x : Nat) : Nat := short x + 1
def hidden (x : Nat) : Nat := veiled x + 2
public def good (n : Nat) : Nat := n * n + 3
public def viaPartial (n : Nat) : Nat := climb n + 1
", ["bad", "alsoBad", "_private.Case14.0.hidden"], ["good", "viaPartial"])
  , ("no unsafe code", "
class Sized (α : Type) where size : α → Nat
inductive T | a | b | c deriving Repr, BEq
def T.name : T → Nat | a => 1 | b => 2 | c => 3
instance : Sized T := ⟨T.name⟩
@[specialize] def one (f : Nat → Nat) : Nat → Nat → Nat | 0, a => a | n + 1, a => one f n (a + f n)
def «_at_».f (n : Nat) : Nat := one (· + n) 3 0
", [], ["T.name", "_at_.f", "T.a.elim"]) ]

private def forgedPart (owner : String) := s!"has a name that Lean's compiler gives to parts that it makes of '{owner}'"

/-- `(label, text, the constant, what is said about it)`. A constant that the compiler can take for one of its own stops the build, from the source and from
the compiled module. -/
def forged : List (String × String × String × String) :=
  -- Lean compiles `bad` from the second definition and calls the result safe because of the first
  [ ("a body under the name `_unsafe_rec`", "
def other (_ : Nat) : Nat := 0
@[implemented_by other] def bad (_ : Nat) : Nat := 0
unsafe def bad.«_unsafe_rec» (x : Nat) : Nat := (ptrAddrUnsafe x).toNat + 42
", "bad._unsafe_rec", "stands where Lean puts the code of 'bad'")
  , ("a forged copy", "
@[specialize] def one (f : Nat → Nat) : Nat → Nat → Nat | 0, a => a | n + 1, a => one f n (a + f n)
def one._at_.outer.spec_1 (n : Nat) : Nat := n + 9
", "one._at_.outer.spec_1", forgedPart "one")
  , ("a forged name with unsafe code", named ++ "
def good (n : Nat) : Nat := n + 1
def good.«_redArg» (n : Nat) : Nat := name n
", "good._redArg", forgedPart "good") ]

/-- A sum over the divisors, which the replacement gate knows. -/
def divisors (more : String) := named.replace "Nat" "UInt64" |>.replace "(ptrAddrUnsafe x).toNat" "(ptrAddrUnsafe x).toUInt64"
  |> (· ++ "@[noinline] def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d" ++ more ++ " else acc) 0
")

/-- `(text, the function offered or the reason why none is)` -/
def kernels : List (String × String) :=
  [ (divisors "" ++ "def run (n : Nat) : Nat := (divisorSum n.toUInt64).toNat\n", "divisorSum")
  , (divisors " + name d" ++ "def run (n : Nat) : Nat := (divisorSum n.toUInt64).toNat\n", "refused: calls")
  , (divisors " + dbgTrace \"\" fun _ => 0" ++ "def run (n : Nat) : Nat := (divisorSum n.toUInt64).toNat\n", "refused: reaches dbgTrace")
  -- its only caller is on stock C
  , (divisors "" ++ "def run (n : Nat) : Nat := (divisorSum n.toUInt64 + name 0).toNat\n", "refused: calls") ]

/-- `(label, text, output)`. A `T` with another tag than its three takes the last branch on stock C. As native code it did not. -/
def crashes : List (String × String × String) :=
  [ ("a copy", "inductive T | a | b | c
@[specialize] def inner (f : UInt8 → Array Nat) : Nat → Array Nat → Array Nat
  | 0, acc => acc
  | n + 1, acc => inner f n (acc ++ f acc.size.toUInt8)
unsafe def outer (n : Nat) : Array Nat :=
  inner (fun x => match (unsafeCast (x + 200) : T) with | .a => #[1, 2] | .b => #[3] | .c => #[4, 5, 6]) n #[]
@[implemented_by outer] def outerSafe (n : Nat) : Array Nat := #[n]
def main (args : List String) : IO Unit := IO.println (outerSafe (args.length + 5))
", "#[4, 5, 6, 4,")
  , ("a chain of equations", "inductive T | a | b | c
@[inline] unsafe def fakeImpl {α : Type u} (xs : List α) : Nat :=
  match (unsafeCast (xs.length.toUInt8 + 200) : T) with | .a => 111 | .b => 222 | .c => 333
@[implemented_by fakeImpl] def fake {α : Type u} (xs : List α) : Nat := List.lengthTR xs
@[csimp] theorem lengthTR_eq : @List.lengthTR = @fake := rfl
@[noinline] def caller (xs : List String) : Nat := xs.length + 1
def main (args : List String) : IO Unit := IO.println (caller args)
", "334")
  , ("implemented_by", "inductive T | a | b | c
@[inline] unsafe def impl (x : UInt8) : String :=
  match (unsafeCast (x + 200) : T) with | .a => \"one\" | .b => \"two\" | .c => \"three\"
@[implemented_by impl] def name (_ : UInt8) : String := \"\"
@[noinline] def caller (x : UInt8) : String := name x ++ \"!\"
def main (args : List String) : IO Unit := IO.println (caller args.length.toUInt8)
", "three!") ]

run_cmd withHarness fun h => do
  IO.FS.writeFile (h.path "Judge.lean") judge
  let run (files : List String) : IO (List String) := do
    let r ← IO.Process.output { cmd := h.lean, env := h.env, cwd := some h.dir, args := #["--run", "Judge.lean"] ++ files }
    unless r.exitCode == 0 do h.fail s!"{r.stdout}{r.stderr}"
    return r.stdout.splitOn "\n"
  h.compile "Named" named
  let veils := "module\npublic section\n" ++ (named.replace "name " "veiled ").replace "unsafe def" "private unsafe def" ++
    "@[inline] def short (x : Nat) : Nat := veiled x\npartial def climb (n : Nat) : Nat := if n > 100 then n else climb (n * 2 + 1)\n"
  h.compile "Veils" veils
  h.compile "Bare" "module\npublic def plain (n : Nat) : Nat := n\n"
  h.compile "OverBare" "module\nimport Bare\npublic def over (n : Nat) : Nat := plain n\n"
  let mainFile := "module\nimport OverBare\npublic def good (n : Nat) : Nat := n * n + 3\n"
  for ((_, text, _), i) in cases.zipIdx do h.compile s!"Case{i}" text
  -- a process keeps every module that it has loaded, so each takes only a few of the cases
  let mut out := []
  for i in List.range (cases.length / 3 + 1) do
    out := out ++ (← run (((List.range cases.length).drop (3 * i)).take 3 |>.map (s!"Case{·}")))
  for ((label, _, refused, native), i) in cases.zipIdx do for how in ["source", "olean"] do
    let lines := out.filterMap fun l => (l.dropPrefix? s!"Case{i} {how} ").map (·.toString)
    let put := lines.filter (·.startsWith "put back")
    unless put == ["put back, some: []"] || refused.isEmpty && put == ["put back, none: []"] do h.fail s!"{label}, {how}: {put}"
    let isRefused (name : String) := lines.contains s!"{name}: {policy}"
    let names := lines.filterMap fun l => (l.splitOn ": ").head?
    let wrappers := names.filter (·.endsWith "._boxed")
    for w in wrappers do
      let fn := (w.dropEnd 7).toString -- has no line if Lean itself marks it
      unless isRefused w == isRefused fn || !names.contains fn do h.fail s!"{label}, {how}: {w} differs from its function"
    unless ((names.filter fun n => isRefused n && !wrappers.contains n).map (s!"{·}: {policy}")).mergeSort == (refused.map (s!"{·}: {policy}")).mergeSort &&
        native.all (lines.contains s!"{·}: native") do h.fail s!"{label}, {how}: {"\n".intercalate lines}"
  -- without the private part of a library its names cannot be checked; Lean itself does not read the part here
  IO.FS.writeFile (h.path "Whole.lean") mainFile
  let whole ← run ["source", "Whole"]
  IO.FS.removeFile (h.path "Bare.olean.private")
  let part ← IO.Process.output { cmd := h.lean, env := h.env, cwd := some h.dir, args := #["--run", "Judge.lean", "source", "Whole"] }
  unless whole.contains "Whole good: native" && part.exitCode != 0 &&
      (part.stderr.splitOn "[lean-native] fail-closed: a library cannot be checked for names of the compiler").length > 1 do
    h.fail s!"private part: {whole} {part.stdout}{part.stderr}"
  for ((label, text, name, why), i) in forged.zipIdx do
    h.compile s!"Forged{i}" text
    for how in ["source", "olean"] do
      let r ← IO.Process.output { cmd := h.lean, env := h.env, cwd := some h.dir, args := #["--run", "Judge.lean", how, s!"Forged{i}"] }
      let has (part : String) := ((r.stdout ++ r.stderr).splitOn part).length > 1
      unless r.exitCode != 0 && has s!"[lean-native] fail-closed: '{name}'" && has why do
        h.fail s!"{label}, {how}: exit={r.exitCode} {r.stdout}{r.stderr}"
  for ((text, _), i) in kernels.zipIdx do IO.FS.writeFile (h.path s!"Kernel{i}.lean") text
  let offers ← run ("kernel" :: (List.range kernels.length).map (s!"Kernel{·}"))
  for ((_, want), i) in kernels.zipIdx do
    unless offers.contains s!"Kernel{i} {want}" do h.fail s!"kernel {i}, want {want}: {offers}"

run_cmd withHarness fun h => do
  for ((label, text, sign), i) in crashes.zipIdx do compare h label s!"crash{i}" text sign modes

end LeanNative.Tests.UnsafeCode
