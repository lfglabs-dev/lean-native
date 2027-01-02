import LeanNative.Tests.SourceRewriteTests

/-! # `Driver.ParityButterfly`: which `O(n^2)` dyadic parity transforms become `O(n log n)` butterflies, and which must stay -/

namespace LeanNative.Tests.ParityButterfly
open Lean LeanNative.Driver SourceRewrite

/-- Equivalent `O(n^2)` dyadic parity / Walsh-Hadamard transforms across `UInt32`, `UInt64`, `Int64`, `Int`,
    `n.fold ... push`, `Array.ofFn`, `(Array.range n).map`, commuted `j &&& i`, and negated `!parity` guards. -/
def forms : String := "
def par (x : UInt64) : Bool :=
  let x := x ^^^ (x >>> 32)
  let x := x ^^^ (x >>> 16)
  let x := x ^^^ (x >>> 8)
  let x := x ^^^ (x >>> 4)
  let x := x ^^^ (x >>> 2)
  let x := x ^^^ (x >>> 1)
  x &&& 1 == 1

def parBne (x : UInt64) : Bool :=
  let x := x ^^^ (x >>> 32)
  let x := x ^^^ (x >>> 16)
  let x := x ^^^ (x >>> 8)
  let x := x ^^^ (x >>> 4)
  let x := x ^^^ (x >>> 2)
  let x := x ^^^ (x >>> 1)
  x &&& 1 != 0

@[noinline] def y1 (a : Array UInt32) : Array UInt32 :=
  a.size.fold (fun i _ out =>
    out.push (a.size.fold (fun j _ acc =>
      if par (i.toUInt64 &&& j.toUInt64) then acc - a[j] else acc + a[j]) 0))
    (Array.emptyWithCapacity a.size)

@[noinline] def y2 (a : Array UInt64) : Array UInt64 :=
  a.size.fold (fun i _ out =>
    out.push (a.size.fold (fun j _ acc =>
      if parBne (j.toUInt64 &&& i.toUInt64) then acc - a[j] else a[j] + acc) 0))
    (Array.emptyWithCapacity 0)

@[noinline] def y3 (a : Array Int64) (k : Int64) : Array Int64 :=
  Array.ofFn (n := a.size) fun idx =>
    a.size.fold (fun j _ acc =>
      let v := a[j] + k
      if !par (idx.1.toUInt64 &&& j.toUInt64) then acc + v else acc - v) 0

@[noinline] def y4 (a : Array Int32) : Array Int32 :=
  (Array.range a.size).map fun i =>
    a.size.fold (fun j _ acc =>
      if par (i.toUInt64 &&& j.toUInt64) == false then acc + a[j] else acc - a[j]) 0

@[noinline] def y5 (a : Array Int) : Array Int :=
  a.size.fold (fun i _ out =>
    out.push (a.size.fold (fun j _ acc =>
      if par (i.toUInt64 &&& j.toUInt64) then acc - a[j] else acc + a[j]) 0))
    (Array.emptyWithCapacity a.size)

@[noinline] def y6 (ba : ByteArray) : Array UInt32 :=
  ba.size.fold (fun i _ out =>
    out.push (ba.size.fold (fun j _ acc =>
      if par (i.toUInt64 &&& j.toUInt64) then acc - ba[j].toUInt32 else acc + ba[j].toUInt32) 0))
    (Array.emptyWithCapacity ba.size)
"

/-- Lookalikes that violate dyadic butterfly algebra or fixed-cost / purity contracts. -/
def lookalikes : String := "
-- Non-zero inner accumulator biases each output row:
@[noinline] def n1 (a : Array UInt32) : Array UInt32 :=
  a.size.fold (fun i _ out =>
    out.push (a.size.fold (fun j _ acc =>
      if par (i.toUInt64 &&& j.toUInt64) then acc - a[j] else acc + a[j]) 7))
    (Array.emptyWithCapacity a.size)

-- Both branches add instead of `+` / `-` character pairing:
@[noinline] def n2 (a : Array UInt32) : Array UInt32 :=
  a.size.fold (fun i _ out =>
    out.push (a.size.fold (fun j _ acc =>
      if par (i.toUInt64 &&& j.toUInt64) then acc + a[j] else acc + a[j]) 0))
    (Array.emptyWithCapacity a.size)

-- Element depends on outer row index `i` (not separable dyadic kernel):
@[noinline] def n3 (a : Array UInt32) : Array UInt32 :=
  a.size.fold (fun i _ out =>
    out.push (a.size.fold (fun j _ acc =>
      let v := a[j] + i.toUInt32
      if par (i.toUInt64 &&& j.toUInt64) then acc - v else acc + v) 0))
    (Array.emptyWithCapacity a.size)

-- Observable side effect inside element read:
@[noinline] def n4 (a : Array UInt32) : Array UInt32 :=
  a.size.fold (fun i _ out =>
    out.push (a.size.fold (fun j _ acc =>
      let v := dbgTrace \"wht\" fun _ => a[j]
      if par (i.toUInt64 &&& j.toUInt64) then acc - v else acc + v) 0))
    (Array.emptyWithCapacity a.size)

-- Variable-cost user helper inside element projection:
@[noinline] def heavy32 (k : Nat) (x : UInt32) : UInt32 := k.fold (fun _ _ s => s * 3 + x) x
@[noinline] def n5 (a : Array UInt32) (k : Nat) : Array UInt32 :=
  a.size.fold (fun i _ out =>
    out.push (a.size.fold (fun j _ acc =>
      let v := heavy32 k a[j]
      if par (i.toUInt64 &&& j.toUInt64) then acc - v else acc + v) 0))
    (Array.emptyWithCapacity a.size)
"

/-- Evaluate all forms across `0`, powers of two (`1, 2, 4, 8, 16`), and non-powers of two (`3, 5, 6`)! -/
def runs : String := "
#eval show IO Unit from do
  for len in [0, 1, 2, 3, 4, 5, 6, 8, 16] do
    let a32 : Array UInt32 := Array.ofFn (n := len) fun i => (i.1 * 17 + 5).toUInt32
    let a64 : Array UInt64 := a32.map (·.toUInt64)
    let ai64 : Array Int64 := a32.map (fun x => x.toUInt64.toInt64 - 20)
    let ai32 : Array Int32 := a32.map (fun x => x.toInt32 - 11)
    let aint : Array Int := ai64.map (·.toInt)
    let ba : ByteArray := ByteArray.mk (a32.map (·.toUInt8))
    IO.println s!\"{y1 a32} {y2 a64} {y3 ai64 3} {y4 ai32} {y5 aint} {y6 ba}\"
    IO.println s!\"{n1 a32} {n2 a32} {n3 a32} {n5 a32 2}\"
  IO.println s!\"{n4 #[3, 5]}\"
"

def reasons : List (String × String) := [
  ("n1", "initial value is not `0`"),
  ("n2", "if parity"),
  ("n3", "outer row index"),
  ("n4", "dbgTrace"),
  ("n5", "non-fixed")]

run_cmd Elab.Command.liftCoreM do
  let (entries, _, new) ← build (forms ++ lookalikes ++ runs)
  let (_, _, old) ← build (forms ++ lookalikes ++ runs) (rewrite := false)
  unless new == old && !new.isEmpty do throwError "with rewrites:\n{new}\nwithout:\n{old}"
  let text (e : Json) (field : String) := (e.getObjValAs? String field).toOption.getD ""
  for i in List.range 6 do
    let some e := entries.find? (text · "function" == s!"y{i + 1}") | throwError "y{i + 1} was not recognized"
    unless installed e && contains (toString e) "parity-butterfly" do throwError "{e}"
  for e in entries do
    if (text e "function").startsWith "n" && installed e then throwError "{e}"
  for (f, why) in reasons do
    unless entries.any fun e => text e "function" == f && contains (text e "reason") why do
      throwError "{f}: not refused because of '{why}' in {entries}"

/-- Two-sided regression witness (unguarded non-power-of-two butterfly mutant): running `log2 n` butterfly stages
    on `n = 3` leaves element `2` uncombined, disagreeing with `slowTransform` while `fastTransform` matches! -/
def unguardedStage1On3 (a : Array Int) : Array Int :=
  ButterflyLaws.butterflyStage (· + ·) (· - ·) 1 a

#guard unguardedStage1On3 #[10, 20, 30] !=
       ButterflyLaws.slowTransform (0 : Int) (· + ·) (· - ·) 3 (fun j hj => #[10, 20, 30][j]'hj)
#guard ButterflyLaws.fastTransform (0 : Int) (· + ·) (· - ·) 3 (fun j hj => #[10, 20, 30][j]'hj) ==
       ButterflyLaws.slowTransform (0 : Int) (· + ·) (· - ·) 3 (fun j hj => #[10, 20, 30][j]'hj)
#guard ButterflyLaws.fastTransform (0 : UInt32) (· + ·) (· - ·) 4 (fun j hj => #[1, 2, 3, 4][j]'hj) ==
       ButterflyLaws.slowTransform (0 : UInt32) (· + ·) (· - ·) 4 (fun j hj => #[1, 2, 3, 4][j]'hj)

-- Sequential pre-`isDefEq` short-circuit regression (Astra P2a): an astronomical `Nat.pow 2 1000000` inner bound
-- must be rejected immediately by `onlyFixedScalarOps` under a tight 15,000-heartbeat budget without entering `isDefEq`!
def powBoundProbe (a : Array UInt32) : Array UInt32 :=
  a.size.fold (fun i _ out =>
    out.push ((2 ^ 1000000).fold (fun j _ acc =>
      if ((i.toUInt64 &&& j.toUInt64) &&& 1) == 1 then acc - a[0]! else acc + a[0]!) 0))
    (Array.emptyWithCapacity a.size)

run_cmd Elab.Command.liftTermElabM do
  let some (.defnInfo info) := (← getEnv).find? ``powBoundProbe | throwError "missing powBoundProbe"
  withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 15000 }) do
    Meta.lambdaTelescope info.value fun _ body => do
      let rules : FoldFusion.Rules := {
        helper := fun _ => false
        quiet? := fun _ => pure none
        still? := fun _ => pure none
      }
      let res ← ParityButterfly.rewrite (.walk (← IO.mkRef #[])) rules body
      unless res.found.isEmpty do throwError "powBoundProbe should not match"

end LeanNative.Tests.ParityButterfly
