import LeanNative.Tests.SourceRewriteTests

/-! # `Driver.SegmentScan`: which `O(n^2)` segment scans become 1-pass `O(n)` Kadane scans, and which must stay -/

namespace LeanNative.Tests.SegmentScan
open Lean LeanNative.Driver SourceRewrite

/-- Equivalent `O(n^2)` segment-maximum / segment-minimum scans across `Int32 -> Int64`, `Array Int64`, `ByteArray`, `Int`,
    recursive suffix helpers, nested `Nat.fold`s, `List.range`, and `Array.range`. -/
def forms : String := "
def bestFromI32 (a : Array Int32) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j].toInt64
    bestFromI32 a (j + 1) s (if s > best then s else best)
  else best
@[noinline] def y1 (a : Array Int32) : Int64 :=
  a.size.fold (fun i _ best => bestFromI32 a i 0 best) 0

def bestFromSwap (a : Array Int32) (k : Int32) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let x := (a[j] ^^^ k).toInt64
    let s1 := x + s
    bestFromSwap a k (1 + j) s1 (if best ≤ s1 then s1 else best)
  else best
@[noinline] def y2 (a : Array Int32) (k : Int32) : Int64 :=
  (Array.range a.size).foldl (fun best i => bestFromSwap a k i 0 best) (-50)

def bestFromI64 (a : Array Int64) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j]
    bestFromI64 a (j + 1) s (if s < best then best else s)
  else best
@[noinline] def y3 (a : Array Int64) : Int64 :=
  a.size.fold (fun i _ best => bestFromI64 a i 0 best) 0

def bestFromInt (a : Array Int) (j : Nat) (s best : Int) : Int :=
  if h : j < a.size then
    let s := s + a[j]
    bestFromInt a (j + 1) s (max s best)
  else best
@[noinline] def y4 (a : Array Int) (b0 : Int) : Int :=
  (List.range a.size).foldl (fun best i => bestFromInt a i 0 best) b0

def minFromInt (a : Array Int) (j : Nat) (s best : Int) : Int :=
  if h : j < a.size then
    let s := s + a[j]
    minFromInt a (j + 1) s (min best s)
  else best
@[noinline] def y5 (a : Array Int) : Int :=
  a.size.fold (fun i _ best => minFromInt a i 0 best) 0

@[noinline] def y6 (a : Array Int32) : Int64 :=
  a.size.fold (fun i hi best =>
    ((a.size - i).fold (fun d hd (p : Int64 × Int64) =>
      let x := (a[i + d]'(by omega)).toInt64
      (p.1 + x, if p.1 + x > p.2 then p.1 + x else p.2)) (0, best)).2) 0

@[noinline] def y7 (a : ByteArray) : Int64 :=
  a.size.fold (fun i hi best =>
    ((a.size - i).fold (fun d hd (p : Int64 × Int64) =>
      let x := (a[i + d]'(by omega)).toUInt64.toInt64
      (p.1 + x, if p.2 < p.1 + x then p.1 + x else p.2)) (0, best)).2) 0
"

/-- Lookalikes that violate Kadane preconditions (`s` not initialized to `0`, stride `j + 2`, `Int64` wraparound hazard
    with non-fixed user helper, observable side effects, or mutating base branch). -/
def lookalikes : String := "
-- Non-zero initial running sum `s = 5` shifts all segment sums by 5:
@[noinline] def n1 (a : Array Int32) : Int64 :=
  a.size.fold (fun i _ best => bestFromI32 a i 5 best) 0

-- Stride-2 suffix worker skips odd offsets:
def skip2 (a : Array Int32) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j].toInt64
    skip2 a (j + 2) s (if s > best then s else best)
  else best
@[noinline] def n2 (a : Array Int32) : Int64 :=
  a.size.fold (fun i _ best => skip2 a i 0 best) 0

-- Base branch returns `best + 1` instead of `best`:
def badBase (a : Array Int32) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j].toInt64
    badBase a (j + 1) s (if s > best then s else best)
  else best + 1
@[noinline] def n3 (a : Array Int32) : Int64 :=
  a.size.fold (fun i _ best => badBase a i 0 best) 0

-- Observable side effect in worker:
def loudFrom (a : Array Int) (j : Nat) (s best : Int) : Int :=
  if h : j < a.size then
    let s := s + (dbgTrace \"seg\" fun _ => a[j])
    loudFrom a (j + 1) s (max s best)
  else best
@[noinline] def n4 (a : Array Int) : Int :=
  a.size.fold (fun i _ best => loudFrom a i 0 best) 0

-- Nested fold bound `a.size - i - 1` omits final suffix element:
@[noinline] def n5 (a : Array Int32) : Int64 :=
  a.size.fold (fun i hi best =>
    ((a.size - i - 1).fold (fun d hd (p : Int64 × Int64) =>
      let x := (a[i + d]'(by omega)).toInt64
      (p.1 + x, if p.1 + x > p.2 then p.1 + x else p.2)) (0, best)).2) 0

-- Variable-cost `Nat.fold` inside `Int64` element projection (must be rejected by `onlyFixedToolchainOps`):
def varCostWorkerI64 (a : Array Int64) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + (a.size.fold (fun _ _ x => x * x + 1) a[j])
    varCostWorkerI64 a (j + 1) s (if s > best then s else best)
  else best
@[noinline] def n6 (a : Array Int64) : Int64 :=
  a.size.fold (fun i _ best => varCostWorkerI64 a i 0 best) 0

-- `let`-bound user helper inside `Int-max` worker captured by inner fold:
@[noinline] def heavyInt (k : Nat) (v : Int) : Int := k.fold (fun _ _ x => x + v + 1) v
def heavyWorkerInt (a : Array Int) (k : Nat) (j : Nat) (s best : Int) : Int :=
  if h : j < a.size then
    let x := heavyInt k a[j]
    let s := s + (2 : Nat).fold (fun _ _ acc => acc + x) 0
    heavyWorkerInt a k (j + 1) s (max s best)
  else best
@[noinline] def n7 (a : Array Int) (k : Nat) : Int :=
  a.size.fold (fun i _ best => heavyWorkerInt a k i 0 best) 0

-- `let`-bound user helper inside `Int64-bounded` (`Int32` array) nested fold:
@[noinline] def heavyI32 (k : Nat) (v : Int32) : Int32 := k.fold (fun _ _ x => x + v + 1) v
@[noinline] def n8 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i hi best =>
    ((a.size - i).fold (fun d hd (p : Int64 × Int64) =>
      let x := (heavyI32 k (a[i + d]'(by omega))).toInt64
      (p.1 + x, if p.1 + x > p.2 then p.1 + x else p.2)) (0, best)).2) 0

-- Conditional `Nat.fold` hidden inside `Decidable` instance (`if m.fold ... == 0`):
@[noinline] def n9 (a : Array Int64) (m : Nat) : Int64 :=
  a.size.fold (fun i hi best =>
    ((a.size - i).fold (fun d hd (p : Int64 × Int64) =>
      let x := if m.fold (fun _ _ (z : Int64) => z * 3 + 1) (a[i + d]'(by omega)) == 0 then 1 else 2
      (p.1 + x, if p.1 + x > p.2 then p.1 + x else p.2)) (0, best)).2) 0

-- Unused non-scalar `let` inside nested inner fold (must be caught BEFORE `zetaAll`!):
@[noinline] def n10 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i hi best =>
    ((a.size - i).fold (fun d hd (p : Int64 × Int64) =>
      let _w := k.fold (fun _ _ (z : Nat) => z + 1) d
      let x := (a[i + d]'(by omega)).toInt64
      (p.1 + x, if p.1 + x > p.2 then p.1 + x else p.2)) (0, best)).2) 0

-- Unused non-scalar `let` inside recursive worker `then` branch (must be caught BEFORE `zetaAll`!):
def wastedWorker (a : Array Int32) (k : Nat) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let _w := k.fold (fun _ _ (z : Nat) => z + 1) j
    let s := s + a[j].toInt64
    wastedWorker a k (j + 1) s (if s > best then s else best)
  else best
@[noinline] def n11 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i _ best => wastedWorker a k i 0 best) 0

-- `O(m)` `Array`/`String` equality, `Int64.pow`, `List` indexing, local instance lambda, and pre-loop `List.range`/`Array.range` partial application:
def arrEqWorker (a : Array Int64) (xs ys : Array Nat) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let x := if xs == ys then a[j] else a[j] + 1
    let s := s + x
    arrEqWorker a xs ys (j + 1) s (if s > best then s else best)
  else best
@[noinline] def n12 (a : Array Int64) (xs ys : Array Nat) : Int64 :=
  a.size.fold (fun i _ best => arrEqWorker a xs ys i 0 best) 0

def powWorker (a : Array Int64) (k : Nat) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + Int64.pow a[j] k
    powWorker a k (j + 1) s (if s > best then s else best)
  else best
@[noinline] def n13 (a : Array Int64) (k : Nat) : Int64 :=
  a.size.fold (fun i _ best => powWorker a k i 0 best) 0

def listIdxWorker (a : Array Int64) (ls : List Int64) (hl : 0 < ls.length) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let x := a[j] + ls[0]'hl
    let s := s + x
    listIdxWorker a ls hl (j + 1) s (if s > best then s else best)
  else best
@[noinline] def n14 (a : Array Int64) (ls : List Int64) (hl : 0 < ls.length) : Int64 :=
  a.size.fold (fun i _ best => listIdxWorker a ls hl i 0 best) 0

def localInstWorker (a : Array Int64) (k : Nat) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let x := @HMul.hMul Int64 Nat Int64 ⟨fun u m => m.fold (fun _ _ z => z + u) 0⟩ a[j] k
    let s := s + x
    localInstWorker a k (j + 1) s (if s > best then s else best)
  else best
@[noinline] def n15 (a : Array Int64) (k : Nat) : Int64 :=
  a.size.fold (fun i _ best => localInstWorker a k i 0 best) 0

def segRangePre (a : Array Int32) (_tag : Nat) (best : Int64) (i : Nat) : Int64 :=
  bestFromI32 a i 0 best
@[noinline] def n16 (a : Array Int32) (x y : Nat) : Int64 :=
  (List.range a.size).foldl (segRangePre a (x * y)) 0
@[noinline] def n17 (a : Array Int32) (x y : Nat) : Int64 :=
  (Array.range a.size).foldl (segRangePre a (x * y)) 0

-- Buried unused variable-cost `let` inside a subexpression operand of Shape-2 nested fold (`R3-1` regression):
@[noinline] def n18 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i hi best =>
    ((a.size - i).fold (fun d hd (p : Int64 × Int64) =>
      let x := (a[i + d]'(by omega)).toInt64
      (p.1 + (let _w := k.fold (fun _ _ z => z + 1) 0; x),
       if p.1 + x > p.2 then p.1 + x else p.2)) (0, best)).2) 0

-- Unused user lambda `let` (even with `_`-prefixed user name) inside a recursive worker where `k` is also used in the element:
def lamWorker (a : Array Int32) (k : Nat) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let _g := fun (u : Nat) => k.fold (fun _ _ z => z + u) 0
    let s := s + (a[j] ^^^ k.toUInt32.toInt32).toInt64
    lamWorker a k (j + 1) s (if s > best then s else best)
  else best
@[noinline] def n19 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i _ best => lamWorker a k i 0 best) 0

-- Buried unused variable-cost `let` inside an argument of a Shape-1 outer recursive-worker call (`R4-1` regression):
@[noinline] def n20 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i _ best =>
    bestFromI32 a i (let _w := k.fold (fun _ _ z => z + 1) 0; 0) best) 0

-- Non-scalar `let` inside nested Shape-2 `innerInit` (`R5-2` regression):
@[noinline] def n21 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i hi best =>
    ((a.size - i).fold (fun d hd (p : Int64 × Int64) =>
      let x := (a[i + d]'(by omega)).toInt64
      (p.1 + x, if p.1 + x > p.2 then p.1 + x else p.2))
      (let _w := k.fold (fun _ _ z => z + 1) 0; (0, best))).2) k.toInt64

-- Non-scalar `let` inside nested Shape-2 `innerBound` (`R5-2` regression):
@[noinline] def n22 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i hi best =>
    ((let _w := k.fold (fun _ _ z => z + 1) 0; a.size - i).fold (fun d hd (p : Int64 × Int64) =>
      let x := (a[i + d]'(by dsimp at hd; omega)).toInt64
      (p.1 + x, if p.1 + x > p.2 then p.1 + x else p.2)) (0, best)).2) k.toInt64

-- Literal beta-redex dropping a non-scalar argument inside an operand (`allLetsFixed` beta-redex guard):
@[noinline] def n23 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i hi best =>
    ((a.size - i).fold (fun d hd (p : Int64 × Int64) =>
      let x := (a[i + d]'(by omega)).toInt64
      (p.1 + ((fun _ => x) (k.fold (fun _ _ z => z + 1) 0)),
       if p.1 + x > p.2 then p.1 + x else p.2)) (0, best)).2) k.toInt64

-- Multi-argument curried beta-redex dropping a non-scalar argument (`R6-2` regression):
@[noinline] def n24 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i hi best =>
    ((a.size - i).fold (fun d hd (p : Int64 × Int64) =>
      let x := (a[i + d]'(by omega)).toInt64
      (p.1 + ((fun (_ : Nat) (y : Int64) => y) (k.fold (fun _ _ z => z + 1) 0) x),
       if p.1 + x > p.2 then p.1 + x else p.2)) (0, best)).2) k.toInt64

-- Named user helper dropped inside a Shape-1 outer argument (`R6-3` regression: refused before `isDefEq` can unfold `segDrop`):
def segDrop (_ : Nat) : Int64 := 0
@[noinline] def n25 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i _ best =>
    bestFromI32 a i (segDrop (k.fold (fun _ _ z => z + 1) 0)) best) 0

-- Named user helper dropped inside a Shape-2 nested initial state (`R6-3` regression: refused before `isDefEq` can unfold `segDrop`):
@[noinline] def n26 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i hi best =>
    ((a.size - i).fold (fun d hd (p : Int64 × Int64) =>
      let x := (a[i + d]'(by omega)).toInt64
      (p.1 + x, if p.1 + x > p.2 then p.1 + x else p.2))
      (segDrop (k.fold (fun _ _ z => z + 1) 0), best)).2) 0

-- Named user helper in Shape-2 nested running-sum operand (`R7-2` regression: refused before `isDefEq` can unfold `keepSum`):
@[noinline] def keepSum (s : Int64) (_ : Nat) : Int64 := s
@[noinline] def n27 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i hi best =>
    ((a.size - i).fold (fun d hd (p : Int64 × Int64) =>
      let x := (a[i + d]'(by omega)).toInt64
      (keepSum p.1 (k.fold (fun _ _ z => z + 1) d) + x,
       if p.1 + x > p.2 then p.1 + x else p.2)) (0, best)).2) k.toInt64

-- Named user helper ONLY in Shape-2 nested picker comparison (`R7-2` regression: refused before picker abstraction!):
@[noinline] def n28 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i hi best =>
    ((a.size - i).fold (fun d hd (p : Int64 × Int64) =>
      let x := (a[i + d]'(by omega)).toInt64
      (p.1 + x,
       if keepSum (p.1 + x) (k.fold (fun _ _ z => z + 1) d) > p.2 then p.1 + x else p.2)) (0, best)).2) k.toInt64

-- Named user helper ONLY in Shape-1 recursive-worker picker comparison (`R7-2` regression: refused without `kabstract` unfolding!):
def pickDropWorker (a : Array Int32) (k : Nat) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let x := a[j].toInt64
    pickDropWorker a k (j + 1) (s + x) (if keepSum (s + x) (k.fold (fun _ _ z => z + 1) j) > best then s + x else best)
  else best
@[noinline] def n29 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i _ best => pickDropWorker a k i 0 best) 0

-- Named user helper wrapping `x` ONLY in picker comparison (`p2`/`p3` Opus regressions):
@[noinline] def n30 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i hi best =>
    ((a.size - i).fold (fun d hd (p : Int64 × Int64) =>
      let x := (a[i + d]'(by omega)).toInt64
      (p.1 + x,
       if p.1 + keepSum x (k.fold (fun _ _ z => z + 1) d) > p.2 then p.1 + x else p.2)) (0, best)).2) k.toInt64

def pickElemDropWorker (a : Array Int32) (k : Nat) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let x := a[j].toInt64
    pickElemDropWorker a k (j + 1) (s + x) (if s + keepSum x (k.fold (fun _ _ z => z + 1) j) > best then s + x else best)
  else best
@[noinline] def n31 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i _ best => pickElemDropWorker a k i 0 best) 0

-- Custom runtime `Decidable` helper hiding variable-cost `k.fold` in `dite` guard (`R8-1` regression):
@[noinline] def chooseSegD {p : Prop} (d : Decidable p) (_ : Nat) : Decidable p := d
def guardDecWorker (a : Array Int32) (k j : Nat) (s b : Int64) : Int64 :=
  @dite Int64 (j < a.size)
    (chooseSegD inferInstance (k.fold (fun _ _ z => z + 1) j))
    (fun h =>
      let x := a[j].toInt64
      guardDecWorker a k (j + 1) (s + x) (if s + x > b then s + x else b))
    (fun _ => b)
termination_by a.size - j
decreasing_by omega
@[noinline] def n32 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i _ best => guardDecWorker a k i 0 best) k.toInt64

-- Trailing non-atomic extra argument AFTER the `0` running-sum parameter (`R8-2` regression):
def trailingExtraWorker (a : Array Int32) (j : Nat) (s b : Int64) (dummy : Nat) : Int64 :=
  if h : j < a.size then
    let x := a[j].toInt64
    trailingExtraWorker a (j + 1) (s + x) (if s + x > b then s + x else b) dummy
  else b
@[noinline] def n33 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i _ best => trailingExtraWorker a i 0 best (k.fold (fun _ _ z => z + 1) k)) k.toInt64

-- Pair-projection `Decidable` guard with `k` also used in element (`s3`/`s4` Opus regressions):
@[noinline] def mkSegPair {α β : Type} (x : α) (w : β) : α × β := (x, w)
def guardPairWorker (a : Array Int32) (k j : Nat) (s b : Int64) : Int64 :=
  @dite Int64 (j < a.size)
    (mkSegPair (Nat.decLt j a.size) (k.fold (fun _ _ z => z + 1) j)).1
    (fun h =>
      let x := (a[j] ^^^ k.toUInt32.toInt32).toInt64
      guardPairWorker a k (j + 1) (s + x) (if s + x > b then s + x else b))
    (fun _ => b)
termination_by a.size - j
decreasing_by omega
@[noinline] def n34 (a : Array Int32) (k : Nat) : Int64 :=
  a.size.fold (fun i _ best => guardPairWorker a k i 0 best) k.toInt64
"

/-- Evaluate all forms on empty arrays, all-negative arrays, mixed arrays, and `Int64`-overflowing arrays! -/
def runs : String := "
#eval show IO Unit from do
  let samples : List (Array Int32) := [
    #[],
    #[-9, -4, -12],
    #[3, -2, 5, -1, 4, -8, 6],
    #[-5, 10, -3, -4, 8, -1, 2, -20, 7]
  ]
  for a in samples do
    let a64 := a.map (·.toInt64)
    let ai := a.map (·.toInt)
    let ba := ByteArray.mk (a.map fun x => x.toUInt32.toUInt8)
    IO.println s!\"{y1 a} {y2 a 13} {y3 a64} {y4 ai (-100)} {y4 ai 0} {y5 ai} {y6 a} {y7 ba}\"
    IO.println s!\"{n1 a} {n2 a} {n3 a} {n5 a} {n6 a64} {n7 ai 3} {n8 a 3} {n9 a64 3} {n10 a 3} {n11 a 3}\"
    IO.println s!\"{n12 a64 #[1, 2] #[1, 2]} {n13 a64 3} {n14 a64 [5, 6] (by decide)} {n15 a64 3} {n16 a 2 3} {n17 a 2 3} {n18 a 3} {n19 a 3} {n20 a 3} {n21 a 3} {n22 a 3} {n23 a 3} {n24 a 3} {n25 a 3} {n26 a 3} {n27 a 3} {n28 a 3} {n29 a 3} {n30 a 3} {n31 a 3} {n32 a 3} {n33 a 3} {n34 a 3}\"
  -- Crucial modular-wraparound edge case on `Array Int64`: `2^62 + 2^62` wraps negative in `Int64`!
  let huge : Array Int64 := #[4611686018427387904, 4611686018427387904, -10, 100, 4611686018427387904]
  IO.println s!\"huge: {y3 huge} {n6 huge}\"
  IO.println s!\"loud: {n4 #[1, -2]}\"
"

def reasons : List (String × String) := [
  ("n1", "does not start at 0"),
  ("n2", "j + 1"),
  ("n3", "base branch"),
  ("n4", "dbgTrace"),
  ("n5", "n - i"),
  ("n6", "fixed-cost scalar"),
  ("n7", "fixed-cost scalar"),
  ("n8", "fixed-cost scalar"),
  ("n9", "fixed-cost scalar"),
  ("n10", "fixed-cost scalar"),
  ("n11", "fixed-cost scalar"),
  ("n12", "fixed-cost scalar"),
  ("n13", "fixed-cost scalar"),
  ("n14", "fixed-cost scalar"),
  ("n15", "fixed-cost scalar"),
  ("n16", "step closure precomputes"),
  ("n17", "step closure precomputes"),
  ("n18", "fixed-cost scalar"),
  ("n19", "fixed-cost scalar"),
  ("n20", "outer step binds a non-fixed expression"),
  ("n21", "initial state binds a non-fixed expression"),
  ("n22", "bound binds a non-fixed expression"),
  ("n23", "fixed-cost scalar"),
  ("n24", "fixed-cost scalar"),
  ("n25", "running sum does not start at 0"),
  ("n26", "initial state binds a non-fixed expression"),
  ("n27", "fixed-cost scalar"),
  ("n28", "fixed-cost scalar"),
  ("n29", "accumulator update is not `max`/`min`"),
  ("n30", "fixed-cost scalar"),
  ("n31", "accumulator update is not `max`/`min`"),
  ("n32", "guard is not `j < n`"),
  ("n33", "extra argument is not a value"),
  ("n34", "guard is not `j < n`")]

run_cmd Elab.Command.liftCoreM do
  let (entries, _, new) ← build (forms ++ lookalikes ++ runs)
  let (_, _, old) ← build (forms ++ lookalikes ++ runs) (rewrite := false)
  unless new == old && !new.isEmpty do throwError "with rewrites:\n{new}\nwithout:\n{old}"
  let text (e : Json) (field : String) := (e.getObjValAs? String field).toOption.getD ""
  for i in List.range 7 do
    let some e := entries.find? (text · "function" == s!"y{i + 1}") | throwError "y{i + 1} was not recognized"
    unless installed e && contains (toString e) "segment-scan" do throwError "{e}"
  for e in entries do
    if (text e "function").startsWith "n" && installed e then throwError "{e}"
  for (f, why) in reasons do
    unless entries.any fun e => text e "function" == f && contains (text e "reason") why do
      throwError "{f}: not refused because of '{why}' in {entries}"

/-- Two-sided regression witness (uninitialized `Int64` wraparound mutant): unguarded `kadaneMaxI64` disagrees with `slowMaxI64`
    when contiguous segment sums overflow `Int64`, whereas `fastGeneralMaxI64` matches `slowMaxI64` identically! -/
def wrapArr : Array Int64 := #[4611686018427387904, 4611686018427387904, -5, 20, 4611686018427387904]
#guard SegmentLaws.kadaneMaxI64 wrapArr.size (fun k hk => wrapArr[k]'hk) 0 !=
       SegmentLaws.slowMaxI64 wrapArr.size (fun k hk => wrapArr[k]'hk) 0
#guard SegmentLaws.fastGeneralMaxI64 wrapArr.size (fun k hk => wrapArr[k]'hk) 0 ==
       SegmentLaws.slowMaxI64 wrapArr.size (fun k hk => wrapArr[k]'hk) 0

end LeanNative.Tests.SegmentScan
