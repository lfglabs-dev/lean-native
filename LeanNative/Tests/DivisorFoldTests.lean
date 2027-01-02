import LeanNative.Tests.SourceRewriteTests

/-! # `Driver.DivisorFold`: which `O(n)` trial-division folds become `O(sqrt n)` paired folds, and which must stay -/

namespace LeanNative.Tests.DivisorFold
open Lean LeanNative.Driver SourceRewrite

/-- Paired divisor folds across types, range spellings, condition spellings, and right-commutative reducers. -/
def forms : String := "
@[noinline] def y1 (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0
@[noinline] def y2 (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := 1 + i.toUInt64
    if 0 == n % d then d + acc else acc) 0
@[noinline] def y3 (n : UInt32) : UInt32 :=
  n.toNat.fold (fun i _ acc =>
    let d := (i + 1).toUInt32
    if n % d != 0 then acc else acc ^^^ (d * d)) 9
@[noinline] def y4 (n : Nat) : Nat :=
  n.fold (fun i _ acc => if n % (i + 1) = 0 then acc + (i + 1) else acc) 0
@[noinline] def y5 (n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => if 0 = n % (1 + i) then acc + 1 else acc) 0
@[noinline] def y6 (n : Nat) (k : UInt32) : Nat :=
  (Array.range n).foldl (fun acc i => if n % (i + 1) == 0 then max acc ((i + 1) * k.toNat) else acc) 0
@[noinline] def y7 (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := (1 + i).toUInt64
    if n % d == 0 then acc * (d + 3) else acc) 1
def isDiv (n d : Nat) : Bool := n % d == 0
@[noinline] def y8 (n : Nat) : Int :=
  n.fold (fun i _ (acc : Int) => let d := i + 1; if isDiv n d then acc + Int.ofNat d else acc) 5
"

/-- Lookalikes for which `O(sqrt n)` pairing is algebraically invalid, observable, or bounded away from `n`. -/
def lookalikes : String := "
-- Non-right-commutative reducer (`acc - d` depends on divisor visit order):
@[noinline] def n1 (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc - d else acc) 1000
-- Partial prefix bound (`m != n` omits cofactors above `m`): silently skipped (no rewrite installed)
@[noinline] def n2 (n m : Nat) : Nat :=
  m.fold (fun i _ acc => if n % (i + 1) == 0 then acc + (i + 1) else acc) 0
-- Non-divisible branch also mutates accumulator:
@[noinline] def n3 (n : Nat) : Nat :=
  n.fold (fun i _ acc => if n % (i + 1) == 0 then acc + (i + 1) else acc + 1) 0
-- Candidate offset `i + 2` skips `d = 1` and tests `n + 1`:
@[noinline] def n4 (n : Nat) : Nat :=
  n.fold (fun i _ acc => if n % (i + 2) == 0 then acc + (i + 2) else acc) 0
-- Observable side effect inside weight:
@[noinline] def n5 (n : Nat) : Nat :=
  n.fold (fun i _ acc => if n % (i + 1) == 0 then dbgTrace \"div\" fun _ => acc + (i + 1) else acc) 0
-- Caller-supplied unknown reducer:
@[noinline] def n6 (op : Nat → Nat → Nat) (n : Nat) : Nat :=
  n.fold (fun i _ acc => if n % (i + 1) == 0 then op acc (i + 1) else acc) 0
-- Active branch uses raw index `i` outside `d = i + 1`:
@[noinline] def n7 (n : Nat) : Nat :=
  n.fold (fun i _ acc => let d := i + 1; if n % d == 0 then acc + d + i else acc) 0
-- Pre-loop partial-application work (`heavy k` evaluated once before `n.fold` in original code):
@[noinline] def heavy (k : Nat) : Nat := k.fold (fun i _ s => s + i + 1) 1
def stepOf (n w : Nat) (i : Nat) (_ : i < n) (acc : Nat) : Nat :=
  if n % (i + 1) == 0 then acc + w else acc
@[noinline] def n8 (n k : Nat) : Nat :=
  n.fold (stepOf n (heavy k)) 0
-- `let`-bound work inside active branch weight captured by an inner fold:
@[noinline] def n9 (n k : Nat) : Nat :=
  n.fold (fun i _ acc =>
    let d := i + 1
    if n % d == 0 then
      acc + (let w := heavy (k + d); (3 : Nat).fold (fun _ _ s => s + w) 0)
    else acc) 0
-- Non-scalar `let` hoisted before `ite` inside step:
@[noinline] def n10 (n : Nat) : Nat :=
  n.fold (fun i _ acc =>
    let d := i + 1
    let w := heavy n
    if n % d == 0 then acc + d * w else acc) 0
-- `let`-bound work at head of active branch before `+`:
@[noinline] def n11 (n k : Nat) : Nat :=
  n.fold (fun i _ acc =>
    let d := i + 1
    if n % d == 0 then
      let w := heavy (k + d)
      acc + (3 : Nat).fold (fun _ _ s => s + w) 0
    else acc) 0
-- Conditional `Nat.fold` hidden inside `Decidable` instance (`if m.fold ... == 0`):
@[noinline] def n12 (n m : Nat) : Nat :=
  n.fold (fun i _ acc =>
    if n % (i + 1) == 0 then
      acc + (if m.fold (fun _ _ z => z + 1) (i + 1) == 0 then 1 else 2)
    else acc) 0
-- `O(m)` structural `Array` equality (`xs == ys`) inside divisor weight:
@[noinline] def n13 (n : Nat) (xs ys : Array Nat) : Nat :=
  n.fold (fun i _ acc =>
    if n % (i + 1) == 0 then acc + (if xs == ys then i + 1 else 1) else acc) 0
-- Pre-loop non-atomic partial application on `(List.range n).foldl` and `(Array.range n).foldl`:
def stepListPre (n w acc i : Nat) : Nat :=
  if n % (i + 1) == 0 then acc + w else acc
@[noinline] def n14 (n x y : Nat) : Nat :=
  (List.range n).foldl (stepListPre n (x * y)) 0
@[noinline] def n15 (n x y : Nat) : Nat :=
  (Array.range n).foldl (stepListPre n (x * y)) 0
-- `O(m)` `List` indexing (`ls[0]'hl`) inside divisor weight (with bound proof passed directly as a parameter):
@[noinline] def n16 (n : Nat) (ls : List Nat) (hl : 0 < ls.length) : Nat :=
  n.fold (fun i _ acc =>
    if n % (i + 1) == 0 then
      acc + ls[0]'hl
    else acc) 0
-- Variable-cost `UInt64.pow` (`d.pow k`) and bounded `∀` (`Nat.decidableBallLT`) inside divisor weight:
@[noinline] def n17 (n : UInt64) (k : Nat) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + UInt64.pow d k else acc) 0
@[noinline] def n18 (n k : Nat) : Nat :=
  n.fold (fun i _ acc =>
    if n % (i + 1) == 0 then
      acc + (if ∀ m, m < k → m + 1 > 0 then i + 1 else 1)
    else acc) 0
-- Isolated runtime lambda / local typeclass instance (`@HMul.hMul ... ⟨fun ...⟩`) inside divisor weight:
@[noinline] def n19 (n k : Nat) : Nat :=
  n.fold (fun i _ acc =>
    if n % (i + 1) == 0 then
      acc + @HMul.hMul Nat Nat Nat ⟨fun x y => y.fold (fun _ _ z => z + x) 0⟩ (i + 1) k
    else acc) 0
-- Buried unused variable-cost `let` inside a user condition helper (`unfoldUserCond` fixed-cost guard):
def condWithHeavyLet (n i k : Nat) : Bool :=
  let _w := k.fold (fun _ _ z => z + 1) 0
  n % (i + 1) == 0
@[noinline] def n20 (n k : Nat) : Nat :=
  n.fold (fun i _ acc =>
    if condWithHeavyLet n i k then
      acc + (i + 1)
    else acc) 0
-- Unused non-scalar argument passed to a user condition helper (`R5-3` regression):
def condDropArg (n i _w : Nat) : Bool := n % (i + 1) == 0
@[noinline] def n21 (n k : Nat) : Nat :=
  n.fold (fun i _ acc =>
    if condDropArg n i (k.fold (fun _ _ z => z + 1) 0) then
      acc + (i + 1)
    else acc) k
-- Buried unused non-scalar `let` inside a comparison operand of an unfolded condition helper (`R5-4` regression):
def condBuriedOperand (n i k : Nat) : Bool :=
  n % (i + 1) == (let _w := k.fold (fun _ _ z => z + 1) 0; 0)
@[noinline] def n22 (n k : Nat) : Nat :=
  n.fold (fun i _ acc =>
    if condBuriedOperand n i k then acc + (i + 1) else acc) k
-- Arbitrary-precision `Nat` late big addend (`R5-1` regression: pairing moves `d = n` from last to iteration 1):
@[noinline] def n23 (n k : Nat) : Nat :=
  n.fold (fun i _ acc =>
    if n % (i + 1) == 0 then
      acc + (if i + 1 == n then k else 1)
    else acc) 0
-- Arbitrary-precision `Nat` divisor product (`R5-1` regression: multi-precision multiplication bit-width order):
@[noinline] def n24 (n : Nat) : Nat :=
  n.fold (fun i _ acc =>
    if n % (i + 1) == 0 then acc * (i + 1) else acc) 1
-- Arbitrary-precision `Nat` `max` over external multi-precision inputs (`R6-1` regression):
@[noinline] def n25 (n hi a b : Nat) : Nat :=
  n.fold (fun i _ acc =>
    if n % (i + 1) == 0 then
      max acc (if (i + 1) * (i + 1) == n then hi else if (i + 1) * (i + 1) > n then (if i + 1 == n then a else b) else 0)
    else acc) 0
-- Multi-argument curried beta-redex dropping non-scalar work in second argument (`R6-2` regression):
@[noinline] def n26 (n k : Nat) : Nat :=
  n.fold (fun i _ acc =>
    if n % (i + 1) == ((fun (_ _ : Nat) => 0) i (k.fold (fun _ _ z => z + 1) i)) then acc + (i + 1) else acc) k
-- Named helper inside comparison operand / candidate divisor unfolded by `isDefEq` (`R6-3` regression):
@[noinline] def dropNat (_w : Nat) : Nat := 0
def candDrop (i _w : Nat) : Nat := i + 1
@[noinline] def n27 (n k : Nat) : Nat :=
  n.fold (fun i _ acc =>
    if n % (i + 1) == dropNat (k.fold (fun _ _ z => z + 1) i) then acc + (i + 1) else acc) k
@[noinline] def n28 (n k : Nat) : Nat :=
  n.fold (fun i _ acc =>
    if n % candDrop i (k.fold (fun _ _ z => z + 1) i) == 0 then acc + (i + 1) else acc) k
-- Named helper inside active branch definitionally equal to candidate divisor (`R7-1` regression: refused before candidate abstraction!):
@[noinline] def keepNat (s _w : Nat) : Nat := s
@[noinline] def n29 (n k : Nat) : Nat :=
  n.fold (fun i _ acc =>
    if n % (i + 1) == 0 then
      acc + (keepNat i (k.fold (fun _ _ z => z + 1) i) + 1)
    else acc) k
@[noinline] def n30 (n k : Nat) : Nat :=
  n.fold (fun i _ acc =>
    if n % (i + 1) == 0 then
      acc + (i + keepNat 1 (k.fold (fun _ _ z => z + 1) i))
    else acc) k
-- Custom runtime `Decidable` helper hiding variable-cost `k.fold` in `ite` decision procedure (`R8-1` regression):
@[noinline] def chooseD {p : Prop} (d : Decidable p) (_ : Nat) : Decidable p := d
@[noinline] def n31 (n k : Nat) : Nat :=
  n.fold (fun i _ acc =>
    @ite Nat (n % (i + 1) = 0)
      (chooseD inferInstance (k.fold (fun _ _ z => z + 1) i))
      (acc + (i + 1)) acc) k
-- Projection of pair helper hiding variable-cost `k.fold` in `ite` `Decidable` argument (`s2` regression):
@[noinline] def mkDecPair {α β : Type} (x : α) (w : β) : α × β := (x, w)
@[noinline] def n32 (n k : Nat) : Nat :=
  n.fold (fun i _ acc =>
    @ite Nat (n % (i + 1) = 0)
      (mkDecPair (instDecidableEqNat (n % (i + 1)) 0) (k.fold (fun _ _ z => z + 1) i)).1
      (acc + (i + 1)) acc) k
-- Custom local `BEq` instance under `bne` hiding variable-cost `k.fold` (`r3` regression):
@[noinline] def n33 (n k : Nat) : Nat :=
  n.fold (fun i _ acc =>
    if @bne Nat ⟨fun x y => (mkDecPair x (k.fold (fun _ _ z => z + 1) i)).1 == y⟩ (n % (i + 1)) 0
    then acc else acc + (i + 1)) k
-- User-defined `Prop` predicate `Divides` with custom `Decidable` instance (`s1` regression: cleanly refused, never kernel mismatch):
def Divides (d n : Nat) : Prop := n % d = 0
instance (d n : Nat) : Decidable (Divides d n) := instDecidableEqNat (n % d) 0
@[noinline] def n34 (n : Nat) : Nat :=
  n.fold (fun i _ acc => if Divides (i + 1) n then acc + (i + 1) else acc) 0
"

/-- Evaluate all positive and negative cases across boundary inputs (`0`, `1`, primes, squares, even, odd). -/
def runs : String := "
#eval show IO Unit from do
  for v in [0, 1, 2, 3, 4, 6, 9, 12, 16, 25, 28, 36, 49, 60, 97, 100, 144] do
    let u64 := v.toUInt64
    let u32 := v.toUInt32
    IO.println s!\"{y1 u64} {y2 u64} {y3 u32} {y4 v} {y5 v} {y6 v 7} {y7 u64} {y8 v}\"
    IO.println s!\"{n1 u64} {n2 v (v / 2)} {n3 v} {n4 v} {n6 (· + ·) v} {n7 v}\"
  IO.println s!\"{n5 6} {n8 12 4} {n9 12 4} {n10 12} {n11 12 4} {n12 12 5} {n13 12 #[1, 2] #[1, 2]}\"
  IO.println s!\"{n14 12 3 4} {n15 12 3 4} {n16 12 [7, 8] (by decide)} {n17 12 3} {n18 12 4} {n19 12 3} {n20 12 3} {n21 12 3} {n22 12 3} {n23 12 99} {n24 12}\"
  IO.println s!\"{n25 16 1000 500 501} {n26 12 3} {n27 12 3} {n28 12 3} {n29 12 3} {n30 12 3} {n31 12 3} {n32 12 3} {n33 12 3} {n34 12}\"
"

def reasons : List (String × String) := [
  ("n1", "not right-commutative"),
  ("n3", "non-divisible branch"),
  ("n4", "not `i + 1`"),
  ("n5", "dbgTrace"),
  ("n6", "from the caller"),
  ("n7", "raw loop index"),
  ("n8", "step closure precomputes"),
  ("n9", "fixed-cost"),
  ("n10", "fixed-cost"),
  ("n12", "fixed-cost scalar"),
  ("n13", "fixed-cost scalar"),
  ("n14", "step closure precomputes"),
  ("n15", "step closure precomputes"),
  ("n16", "fixed-cost scalar"),
  ("n17", "fixed-cost scalar"),
  ("n18", "fixed-cost scalar"),
  ("n19", "fixed-cost scalar"),
  ("n20", "n % d == 0"),
  ("n21", "n % d == 0"),
  ("n22", "n % d == 0"),
  ("n23", "arbitrary-precision divisor weight"),
  ("n24", "not right-commutative"),
  ("n25", "arbitrary-precision divisor weight"),
  ("n26", "fixed-cost"),
  ("n27", "n % d == 0"),
  ("n28", "n % d == 0"),
  ("n29", "fixed-cost scalar"),
  ("n30", "fixed-cost scalar"),
  ("n31", "n % d == 0"),
  ("n32", "n % d == 0"),
  ("n33", "n % d == 0"),
  ("n34", "n % d == 0")]

run_cmd Elab.Command.liftCoreM do
  let (entries, _, new) ← build (forms ++ lookalikes ++ runs)
  let (_, _, old) ← build (forms ++ lookalikes ++ runs) (rewrite := false)
  unless new == old && !new.isEmpty do throwError "with rewrites:\n{new}\nwithout:\n{old}"
  let text (e : Json) (field : String) := (e.getObjValAs? String field).toOption.getD ""
  for i in List.range 8 do
    let some e := entries.find? (text · "function" == s!"y{i + 1}") | throwError "y{i + 1} was not recognized"
    unless installed e && contains (toString e) "divisor-fold" do throwError "{e}"
  for e in entries do
    if (text e "function").startsWith "n" && installed e then throwError "{e}"
  for (f, why) in reasons do
    unless entries.any fun e => text e "function" == f && contains (text e "reason") why do
      throwError "{f}: not refused because of '{why}' in {entries}"

/-- Two-sided regression witness 1 (square double-counting mutant): omitting `d == n / d` double-counts `sqrt n` on squares. -/
def buggyDoubleSquare (n : Nat) : Nat :=
  (Nat.sqrt n).fold (fun i _ acc =>
    let d := i + 1
    if n % d == 0 then acc + d + n / d else acc) 0

def exactTrialDiv (n : Nat) : Nat :=
  n.fold (fun i _ acc => if n % (i + 1) == 0 then acc + (i + 1) else acc) 0

#guard buggyDoubleSquare 9 != exactTrialDiv 9
#guard DivisorLaws.fastNat 9 (· + ·) 0 == exactTrialDiv 9
#guard DivisorLaws.fastNat 0 (· + ·) 42 == 42
#guard DivisorLaws.fastU64 0 (· + ·) 42 == 42

/-- Two-sided regression witness 2 (order-sensitive non-right-commutative mutant): `(b * 2 + d)` changes value under divisor pairing. -/
def orderSensitiveSlow (n : Nat) : Nat :=
  n.fold (fun i _ b => if n % (i + 1) == 0 then b * 2 + (i + 1) else b) 0

def orderSensitivePairedMutant (n : Nat) : Nat :=
  DivisorLaws.fastNat n (fun b d => b * 2 + d) 0

#guard orderSensitiveSlow 6 != orderSensitivePairedMutant 6

/-- Second-compilation `BuildExe.whileCopies` regression: a safe caller with toolchain `_at_` loop specializations
    invoking a `SourceRewrite`-installed function (both without `_takes` via `divisor-fold` and with `_takes` via
    `fold-fusion`) must have its `csimp` theorem replayed in `whileCopies` so every `_at_` copy is accepted (`none`). -/
def whileCopiesReplaySrc : String := "
@[noinline] def divSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0

@[noinline] def pipeSum (a : Array UInt64) : UInt64 :=
  ((a.map (· + 1)).filter (· % 2 == 0)).foldl (· + ·) 0

@[noinline] def sumDivsOverArr (xs : Array UInt64) : UInt64 :=
  xs.foldl (fun acc x => acc + divSum x) 0

@[noinline] def sumPipesOverArr (xss : Array (Array UInt64)) : UInt64 :=
  xss.foldl (fun acc xs => acc + pipeSum xs) 0
"

run_cmd Elab.Command.liftCoreM do
  let (entries, copies) ← IO.FS.withTempDir fun dir => do
    let file := dir / "Replay.lean"
    IO.FS.writeFile file whileCopiesReplaySrc
    let out ← IO.mkRef []
    let (_, copies) ← IO.FS.withIsolatedStreams <|
      BuildExe.withElaboratedFile file.toString `Main (rewrites := some out) do
        BuildExe.whileCopies
    return ((← out.get).toArray.filterMap fun e => (Json.parse e).toOption, copies)
  let text (e : Json) (field : String) := (e.getObjValAs? String field).toOption.getD ""
  for fn in ["divSum", "pipeSum"] do
    unless entries.any fun e => text e "function" == fn && installed e do
      throwError "expected {fn} rewrite installed, got {entries}"
  let divCopies := copies.filter fun (nm, _) => contains (toString nm) "sumDivsOverArr"
  let pipeCopies := copies.filter fun (nm, _) => contains (toString nm) "sumPipesOverArr"
  if divCopies.isEmpty || pipeCopies.isEmpty then
    throwError "expected `_at_` loop copies for BOTH callers in {copies.map Prod.fst}"
  for (nm, reason?) in divCopies ++ pipeCopies do
    if let some why := reason? then
      throwError "BuildExe.whileCopies rejected caller loop copy {nm}: {why}"

end LeanNative.Tests.DivisorFold
