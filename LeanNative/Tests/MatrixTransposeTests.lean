import LeanNative.Tests.SourceRewriteTests

/-! # `Driver.MatrixTranspose`: which 3-loop row-major matrix multiplications transpose `B` to unit stride, and which stay -/

namespace LeanNative.Tests.MatrixTranspose
open Lean LeanNative.Driver SourceRewrite

def forms : String := "
@[noinline] def y1 (n : Nat) (a b : Array UInt32) : Array UInt32 :=
  n.fold (fun i _ out =>
    n.fold (fun j _ out =>
      out.push (n.fold (fun k _ acc => acc + a[i * n + k]! * b[k * n + j]!) 0)) out)
    (Array.emptyWithCapacity (n * n))

-- Rectangular `(m × p) * (p × n)` over `Int64` with commuted addition and index `k + i * p`:
@[noinline] def y2 (m p n : Nat) (a b : Array Int64) : Array Int64 :=
  m.fold (fun i _ out =>
    n.fold (fun j _ out =>
      out.push (p.fold (fun k _ acc => b[k * n + j]! * a[k + i * p]! + acc) 0)) out)
    (Array.emptyWithCapacity (m * n))

-- Arbitrary-precision `Int` matrix multiplication with `Array.mkEmpty` capacity `0` and commuted `j + k * n`:
@[noinline] def y3 (n : Nat) (a b : Array Int) : Array Int :=
  n.fold (fun i _ out =>
    n.fold (fun j _ out =>
      out.push (n.fold (fun k _ acc => acc + a[i * n + k]! * b[j + k * n]!) 0)) out)
    (Array.mkEmpty 0)
"

def lookalikes : String := "
-- Non-zero inner accumulator init (`1` instead of `0`):
@[noinline] def n1 (n : Nat) (a b : Array UInt32) : Array UInt32 :=
  n.fold (fun i _ out =>
    n.fold (fun j _ out =>
      out.push (n.fold (fun k _ acc => acc + a[i * n + k]! * b[k * n + j]!) 1)) out)
    (Array.emptyWithCapacity (n * n))

-- Already-transposed indexing `b[j * n + k]!` (not `k * n + j`):
@[noinline] def n2 (n : Nat) (a b : Array UInt32) : Array UInt32 :=
  n.fold (fun i _ out =>
    n.fold (fun j _ out =>
      out.push (n.fold (fun k _ acc => acc + a[i * n + k]! * b[j * n + k]!) 0)) out)
    (Array.emptyWithCapacity (n * n))

-- Observable `dbgTrace` inside inner dot product:
@[noinline] def n3 (n : Nat) (a b : Array UInt32) : Array UInt32 :=
  n.fold (fun i _ out =>
    n.fold (fun j _ out =>
      out.push (n.fold (fun k _ acc => acc + (dbgTrace \"mm\" fun _ => a[i * n + k]!) * b[k * n + j]!) 0)) out)
    (Array.emptyWithCapacity (n * n))

-- Unrelated `Array.get!Internal` (`c[0]!`) outside the matrix loop in the same function must still be refused by `Silent`:
@[noinline] def n4 (n : Nat) (a b c : Array UInt32) : Array UInt32 :=
  let _hdr := c[0]!
  n.fold (fun i _ out =>
    n.fold (fun j _ out =>
      out.push (n.fold (fun k _ acc => acc + a[i * n + k]! * b[k * n + j]!) 0)) out)
    (Array.emptyWithCapacity (n * n))

-- Custom local `Inhabited UInt32` instance passed to `getElem!` must be refused (never dropped by `scrubGetBang`):
@[noinline] def customInh : Inhabited UInt32 := ⟨77⟩
@[noinline] def n5 (n : Nat) (a b : Array UInt32) : Array UInt32 :=
  letI : Inhabited UInt32 := customInh
  n.fold (fun i _ out =>
    n.fold (fun j _ out =>
      out.push (n.fold (fun k _ acc => acc + a[i * n + k]! * b[k * n + j]!) 0)) out)
    (Array.emptyWithCapacity (n * n))

-- Closed inline custom `GetElem?` constructor containing `@panic` (only toolchain constants!) must be refused (Astra P0):
@[noinline] def n6 (m p n : Nat) (a b : Array UInt32) : Array UInt32 :=
  m.fold (fun i _ out =>
    n.fold (fun j _ out =>
      out.push (p.fold (fun k _ acc =>
        let lhs := @GetElem?.getElem! (Array UInt32) Nat UInt32 (fun xs ix => ix < xs.size)
          { toGetElem := inferInstance,
            getElem? := fun xs ix => xs[ix]?,
            getElem! := fun {_} xs ix => if ix == 999999 then @panic UInt32 ⟨0⟩ \"hidden\" else xs[ix]! }
          inferInstance a (i * p + k)
        acc + lhs * b[k * n + j]!) 0)) out)
    (Array.emptyWithCapacity (m * n))

-- Closed `letI : Inhabited UInt64 := ⟨panic! \"boom\"⟩` (only toolchain constants!) must be refused (Opus #1):
@[noinline] def n7 (n : Nat) (a b : Array UInt64) : Array UInt64 :=
  letI : Inhabited UInt64 := ⟨panic! \"boom\"⟩
  n.fold (fun i _ out =>
    n.fold (fun j _ out =>
      out.push (n.fold (fun k _ acc => acc + a[i * n + k]! * b[k * n + j]!) 0)) out)
    (Array.emptyWithCapacity (n * n))

-- Local `letI : HMul` instance must be refused cleanly by `mulArgs?` before kernel typechecking:
@[noinline] def n8 (n : Nat) (a b : Array UInt32) : Array UInt32 :=
  letI : HMul UInt32 UInt32 UInt32 := ⟨fun x y => x * y⟩
  n.fold (fun i _ out =>
    n.fold (fun j _ out =>
      out.push (n.fold (fun k _ acc => acc + a[i * n + k]! * b[k * n + j]!) 0)) out)
    (Array.emptyWithCapacity (n * n))
"

def runs : String := "
#eval show IO Unit from do
  let a4 : Array UInt32 := Array.ofFn (n := 16) fun i => (i.1 * 3 + 1).toUInt32
  let b4 : Array UInt32 := Array.ofFn (n := 16) fun i => (17 - i.1).toUInt32
  let a3 : Array UInt32 := #[1, 2, 3, 4, 5, 6, 7, 8, 9]
  let b3 : Array UInt32 := #[9, 8, 7, 6, 5, 4, 3, 2, 1]
  -- Test `0 × 0`, `1 × 1`, `3 × 3` (< 4 fallback), and `4 × 4` (>= 4 fast transposed path):
  IO.println s!\"y1: {y1 0 #[] #[]} {y1 1 #[7] #[9]} {y1 3 a3 b3} {y1 4 a4 b4}\"
  let ra4 : Array Int64 := Array.ofFn (n := 16) fun i => i.1.toUInt64.toInt64 - 7
  let rb45 : Array Int64 := Array.ofFn (n := 20) fun i => ((i.1 * 5) % 11).toUInt64.toInt64 - 5
  let rb1 : Array Int64 := Array.ofFn (n := 50) fun i => i.1.toUInt64.toInt64
  -- Exercise `4 × 4 × 5` fast path, `2 × 1 × 50` skinny outer-product fallback (Opus R2 #2), `m = 0` zero-row checks (Astra P1 / Opus #2), and undersized fallback:
  IO.println s!\"y2: {y2 4 4 5 ra4 rb45} {y2 2 1 50 #[3, -2] rb1} {y2 0 4 5 #[] rb45} {(y2 0 0 1000000 #[] #[]).size} {y2 0 4 4 #[1] #[1]}\"
  let ia4 : Array Int := Array.ofFn (n := 16) fun i => (i.1 : Int) * 7 - 20
  let ib4 : Array Int := Array.ofFn (n := 16) fun i => 30 - (i.1 : Int) * 3
  IO.println s!\"y3: {y3 4 ia4 ib4} {y3 2 #[15, -25, 20, 31] #[5, 40, -12, 25]}\"
  IO.println s!\"n1: {n1 4 a4 b4} n2: {n2 4 a4 b4}\"
  IO.println s!\"n3: {n3 1 #[2] #[3]} n4: {n4 1 #[2] #[3] #[4]} n5: {n5 1 #[2] #[3]}\"
  IO.println s!\"n6: {n6 4 4 4 a4 b4} n7: {(n7 0 #[2] #[3]).size} n8: {n8 4 a4 b4}\"
"

def reasons : List (String × String) := [
  ("n1", "initial value is not `0`"),
  ("n2", "row-major"),
  ("n3", "dbgTrace"),
  ("n4", "Array.get!Internal"),
  ("n5", "Array.get!Internal"),
  ("n6", "Array.get!Internal"),
  ("n7", "Array.get!Internal"),
  ("n8", "product")]

run_cmd Elab.Command.liftCoreM do
  let (entries, _, new) ← build (forms ++ lookalikes ++ runs)
  let (_, _, old) ← build (forms ++ lookalikes ++ runs) (rewrite := false)
  unless new == old && !new.isEmpty do throwError "with rewrites:\n{new}\nwithout:\n{old}"
  let text (e : Json) (field : String) := (e.getObjValAs? String field).toOption.getD ""
  for i in List.range 3 do
    let some e := entries.find? (text · "function" == s!"y{i + 1}") | throwError "y{i + 1} was not recognized"
    unless installed e && contains (toString e) "matrix-transpose" do throwError "{e}"
  for e in entries do
    if (text e "function").startsWith "n" && installed e then throwError "{e}"
  for (f, why) in reasons do
    unless entries.any fun e => text e "function" == f && contains (text e "reason") why do
      throwError "{f}: not refused because of '{why}' in {entries}"

/-- Two-sided regression witness (untransposed `BT` lookup mutant): indexing `B` directly as `B[j * K + k]!` without transposing
    disagrees with `slowMatMul` on non-symmetric matrices, whereas `fastMatMul` matches `slowMatMul` identically! -/
def matA2 : Array Int := #[1, 2, 3, 4]
def matB2 : Array Int := #[10, 20, 30, 40]
def buggyUntransposed2 : Array Int :=
  (2 : Nat).fold (fun i _ out =>
    (2 : Nat).fold (fun j _ out =>
      out.push ((2 : Nat).fold (fun k _ acc => acc + matA2[i * 2 + k]! * matB2[j * 2 + k]!) 0)) out) #[]

def matA4 : Array Int := #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
def matB4 : Array Int := #[10, 20, 30, 40, 15, 25, 35, 45, 12, 22, 32, 42, 18, 28, 38, 48]

#guard buggyUntransposed2 != MatrixTransposeLaws.slowMatMul (0 : Int) (· + ·) (· * ·) 2 2 2 matA2 matB2
#guard MatrixTransposeLaws.fastMatMul (0 : Int) (· + ·) (· * ·) 4 4 4 matA4 matB4 ==
       MatrixTransposeLaws.slowMatMul (0 : Int) (· + ·) (· * ·) 4 4 4 matA4 matB4
#guard MatrixTransposeLaws.fastMatMul (0 : Int) (· + ·) (· * ·) 2 2 2 matA2 matB2 ==
       MatrixTransposeLaws.slowMatMul (0 : Int) (· + ·) (· * ·) 2 2 2 matA2 matB2
#guard MatrixTransposeLaws.fastMatMul (0 : UInt32) (· + ·) (· * ·) 0 4 4 #[1] #[1] ==
       MatrixTransposeLaws.slowMatMul (0 : UInt32) (· + ·) (· * ·) 0 4 4 #[1] #[1]

end LeanNative.Tests.MatrixTranspose
