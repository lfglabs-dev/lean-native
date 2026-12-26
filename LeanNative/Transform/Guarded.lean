import LeanNative.IR.LNIR0

/-!
# Guarded replacement (`LeanNative.Transform.Guarded`)

`guarded ts g fast slow` runs the straight-line test `ts`, then `fast` if it left 1 in the byte `g` and
`slow` otherwise. A test has no loop, no allocation, no counting and no jump: it binds variables. So it
runs each of its instructions once, whatever the outcome, and `cost` is what it adds to `slow`.
`Proofs/Passes/GuardedProofs.lean` proves the replacement for every test of this form.
-/

namespace LeanNative.Transform.Guarded
open LeanNative.IR LeanNative.IR.LNIR0

/-- One instruction of a test. `read` calls a shim that only looks at the heap. -/
inductive Instr where
  | lit (dst : VarId) (ty : LNIRType) (l : Lit)
  | op (dst : VarId) (ty : LNIRType) (o : PrimOp) (args : List VarId)
  | read (dst : VarId) (ty : LNIRType) (fn : String) (args : List VarId)
  deriving Repr, Inhabited

def Instr.dst : Instr → VarId
  | .lit d .. | .op d .. | .read d .. => d

def wrap : List Instr → Code → Code
  | [], k => k
  | .lit d ty l :: ts, k => .letLit d ty l (wrap ts k)
  | .op d ty o xs :: ts, k => .letOp d ty o xs (wrap ts k)
  | .read d ty f xs :: ts, k => .call d ty f xs (wrap ts k)

def guarded (ts : List Instr) (g : VarId) (fast slow : Code) : Code :=
  wrap ts (.cases g [.litAlt (.word .i8 1) fast] (some slow))

/-- Instructions of the test, a shim counted by `price`. -/
def cost (price : String → Nat) : List Instr → Nat
  | [] => 0
  | .lit .. :: ts => cost price ts
  | .op .. :: ts => 1 + cost price ts
  | .read _ _ f _ :: ts => price f + cost price ts

/-- `slow` reads nothing that the test writes. -/
def fresh (ts : List Instr) (slow : Code) : Bool := ts.all fun s => !slow.usesVar s.dst

/-- The replacement, or `slow` when the test costs more than `budget` or `slow` could see it. -/
def replace (price : String → Nat) (budget : Nat) (ts : List Instr) (g : VarId) (fast slow : Code) : Code :=
  if cost price ts ≤ budget && fresh ts slow then guarded ts g fast slow else slow

end LeanNative.Transform.Guarded
