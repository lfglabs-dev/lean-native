import LeanNative.Roadmap.Loop.CompactK4

/-!
# `packedArmK name p` and `packedWordK name p`: a filter whose result stays packed

As `compactArmK` and `compactWordK`, but the result has 4 bytes per number, as the input: a block needs one store and no
widening. The buffer is a `ByteArray` object without its header: size in bytes, capacity in bytes, then the numbers. It
has room for all numbers, so the store of a whole vector fits also where fewer than 4 numbers are kept.

The variables are those of `CompactK4.lean`.
-/

namespace LeanNative.Loop.Compact

open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.E3

/-- Go on by `e` numbers. -/
def stepP (e : Exp .i64) : Stmt := .set .i64 3 (q 3 + .bin .shl e (c 2))

def keep4 (p : Pred) : List Stmt :=
  [.vload 4 .i32 0 (.inp 0) (q 2),
   .vset 4 .i1 0 (p.vec4 (held p.pool) (w4 0)),
   .vset 4 .i32 1 (.compress m4 (w4 0)),
   .vstore 4 .i32 0 (q 3) (w4 1)]

def fourP (p : Pred) : Stmt :=
  .seq (block (keep4 p)) (.seq (block (count4 p)) (stepP (.conv false .i64 (.var 0 : Exp .i32))))

def oneP (p : Pred) : Stmt :=
  .seq (.load .i32 0 (.inp 0) (q 2))
    (.seq (.store .i32 0 (q 3) (.var 0)) (stepP (.conv false .i64 (p.scalar (.var 0)))))

def frameP (p : Pred) (m : Stmt) : Stmt :=
  .seq (.set .i64 5 (.bin .mul (.bin .udiv (q 0) (c 4)) (c 4)))
  (.seq (.store .i64 0 (c 8) (q 5))
  (.seq (.set .i64 3 (c 16))
  (.seq m
  (.seq (.for_ 2 (q 1) (q 5) (c 4) (oneP p))
    (.store .i64 0 (c 0) (q 3 - c 16))))))

def blocksP (p : Pred) : Stmt :=
  .seq (hold 0 p.pool)
  (.seq (.set .i64 1 (.bin .mul (.bin .udiv (q 0) (c 16)) (c 16)))
    (.for_ 2 (c 0) (q 1) (c 16) (fourP p)))

/-- The program with this frame, for a buffer of `16 + 4 * (size / 4)` bytes. -/
def framePK (name : String) (p : Pred) (m : Stmt) : K where
  name := name
  params := [.bytes]
  body := frameP p m
  out := .into (c 16 + .bin .mul (.bin .udiv (q 0) (c 4)) (c 4))

def packedArmK (name : String) (p : Pred) : K := framePK name p (blocksP p)
def packedWordK (name : String) (p : Pred) : K := framePK name p (.set .i64 1 (c 0))

example : (packedArmK "k" (.dvd 3 0xAAAAAAAB)).check = true := Eq.refl true
example : (packedWordK "k" (.dvd 3 0xAAAAAAAB)).check = true := Eq.refl true

end LeanNative.Loop.Compact
