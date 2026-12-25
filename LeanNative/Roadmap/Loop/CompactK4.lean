import LeanNative.Roadmap.Loop.CompactPred

/-!
# `compactArmK name p` and `compactWordK name p`: the program of `CompactK.lean` for ARM64

The input, the buffer and the result are those of `compactK`. `compactArmK` takes blocks of 4 numbers and packs them
with `VExp.compress`, for which there is an SVE instruction. `compactWordK` takes one number after the other and needs
no vector at all. Both have the frame `frame p m`: `m` treats some of the numbers and leaves in 64-bit variable 1 where
it has stopped, a loop over `one p` treats the rest.

64-bit variables: 0 size in bytes, 1 end of the blocks, 2 position, 3 next free byte of the buffer, 5 end of the
numbers. 32-bit variable 0 a number, or the count of a block. Vectors with 4 lanes: `i32` 0 numbers, 1 kept numbers,
2 and 3 the low and high halves of the slots, 4 count, from 8 on constants; `i1` 0 mask.
-/

namespace LeanNative.Loop.Compact

open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.E3

abbrev M4 := VExp 4 .i1
abbrev V4 := VExp 4 .i32

/-! ## The test in 4 lanes -/

namespace Pred

/-- The constants in the vector form of a test. -/
def lits : Pred → List (BitVec 32)
  | .dvd d inv => [inv.toBitVec, quot d]
  | .eq c | .ne c | .lt c | .le c | .gt c | .ge c => [c.toBitVec]
  | .mask m c => [m.toBitVec, c.toBitVec]
  | .conj a b | .disj a b => a.lits ++ b.lits
  | .neg a => a.lits

def test4 (op : CmpOp) (a b : V4) : M4 := .sel op a b (.splat (.lit 1#1)) (.splat (.lit 0#1))

/-- The test in 4 lanes; `k` gives the vector with one constant in all lanes. -/
def vec4 (k : BitVec 32 → V4) (x : V4) : Pred → M4
  | .dvd d inv => test4 .ule (.bin .mul x (k inv.toBitVec)) (k (quot d))
  | .eq c => test4 .eq x (k c.toBitVec)
  | .ne c => test4 .ne x (k c.toBitVec)
  | .lt c => test4 .ult x (k c.toBitVec)
  | .le c => test4 .ule x (k c.toBitVec)
  | .gt c => test4 .ult (k c.toBitVec) x
  | .ge c => test4 .ule (k c.toBitVec) x
  | .mask m c => test4 .eq (.bin .and_ x (k m.toBitVec)) (k c.toBitVec)
  | .conj a b => .bin .and_ (a.vec4 k x) (b.vec4 k x)
  | .disj a b => .bin .or_ (a.vec4 k x) (b.vec4 k x)
  | .neg a => .bin .xor (a.vec4 k x) (.splat (.lit 1#1))

/-- The constants that stay in registers: 1 and those of the test, as far as there is room. -/
def pool (p : Pred) : List (BitVec 32) := (1#32 :: p.lits).eraseDups.take 6

end Pred

/-- Constant `v`: vector variable `8 + i` if it is number `i` of the pool. -/
def held (pool : List (BitVec 32)) (v : BitVec 32) : V4 :=
  if v ∈ pool then .var (8 + pool.idxOf v) else .splat (.lit v)

/-- Set the variables of the pool, from variable `8 + i` on. -/
def hold (i : Nat) : List (BitVec 32) → Stmt
  | [] => .skip
  | v :: vs => .seq (.vset 4 .i32 (8 + i) (.splat (.lit v))) (hold (i + 1) vs)

/-! ## A block -/

def w4 (i : Nat) : V4 := .var i
def m4 : M4 := .var 0

def pack4 (p : Pred) : List Stmt :=
  let k := held p.pool
  [.vload 4 .i32 0 (.inp 0) (q 2),
   .vset 4 .i1 0 (p.vec4 k (w4 0)),
   .vset 4 .i32 1 (.compress m4 (w4 0)),
   .vset 4 .i32 2 (.bin .or_ (.bin .add (w4 1) (w4 1)) (k 1#32)),
   .vset 4 .i32 3 (.bin .lshr (w4 1) (.splat (.lit 31#32))),
   .vstore 4 .i32 0 (q 3) (.shuffle [0, 4, 1, 5] (w4 2) (w4 3)),
   .vstore 4 .i32 0 (q 3 + c 16) (.shuffle [2, 6, 3, 7] (w4 2) (w4 3))]

/-- The number of kept lanes, in 32-bit variable 0: a 1 in each kept lane, packed, then the sum. -/
def count4 (p : Pred) : List Stmt :=
  [.vset 4 .i32 4 (.compress m4 (held p.pool 1#32)),
   .vset 4 .i32 4 (.bin .add (w4 4) (.shuffle [2, 3, 0, 1] (w4 4) (w4 4))),
   .vset 4 .i32 4 (.bin .add (w4 4) (.shuffle [1, 2, 3, 0] (w4 4) (w4 4))),
   .lane 4 .i32 0 (w4 4) 0]

/-- As `next` and `one` in `CompactK.lean`, with a shift. -/
def step (e : Exp .i64) : Stmt := .set .i64 3 (q 3 + .bin .shl e (c 3))

def four (p : Pred) : Stmt :=
  .seq (block (pack4 p)) (.seq (block (count4 p)) (step (.conv false .i64 (.var 0 : Exp .i32))))

def oneWord (p : Pred) : Stmt :=
  .seq (.load .i32 0 (.inp 0) (q 2))
    (.seq (.store .i64 0 (q 3) (.bin .add (.bin .shl (.conv false .i64 (.var 0 : Exp .i32)) (c 1)) (c 1)))
      (step (.conv false .i64 (p.scalar (.var 0)))))

/-! ## The programs -/

def frame (p : Pred) (m : Stmt) : Stmt :=
  .seq (.set .i64 5 (.bin .mul (.bin .udiv (q 0) (c 4)) (c 4)))
  (.seq (.store .i64 0 (c 8) (.bin .udiv (q 0) (c 4)))
  (.seq (.set .i64 3 (c 16))
  (.seq m
  (.seq (.for_ 2 (q 1) (q 5) (c 4) (oneWord p))
    (.store .i64 0 (c 0) (.bin .udiv (q 3 - c 16) (c 8)))))))

def blocks4 (p : Pred) : Stmt :=
  .seq (hold 0 p.pool)
  (.seq (.set .i64 1 (.bin .mul (.bin .udiv (q 0) (c 16)) (c 16)))
    (.for_ 2 (c 0) (q 1) (c 16) (four p)))

/-- The program with this frame, for a buffer of `16 + 8 * (size / 4)` bytes. -/
def frameK (name : String) (p : Pred) (m : Stmt) : K where
  name := name
  params := [.bytes]
  body := frame p m
  out := .into (c 16 + c 8 * .bin .udiv (q 0) (c 4))

def compactArmK (name : String) (p : Pred) : K := frameK name p (blocks4 p)
def compactWordK (name : String) (p : Pred) : K := frameK name p (.set .i64 1 (c 0))

example : (compactArmK "k" (.dvd 3 0xAAAAAAAB)).check = true := Eq.refl true
example : (compactWordK "k" (.dvd 3 0xAAAAAAAB)).check = true := Eq.refl true

end LeanNative.Loop.Compact
