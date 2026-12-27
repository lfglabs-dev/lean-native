import Rules.Exp
import Rules.Lanes
import Rules.Size
import Rules.Total
import Entry.Rule

/-!
# One loop for every filter with a body, and one for every map, on the slots of Lean arrays

For every condition `c` and every body `g` in the language of `Term.lean`, programs that write the slots with `g x` for the elements `x` of
the input for which `c` holds, in order. Input and buffer have 8 bytes for an element, `2 * x + 1`, and the buffer holds what is behind the
header of the new array: size, capacity, slots. The filter has one version for one slot at a time and one for SVE; the map has one version
with vectors for every CPU. The proofs are in `EmitProof.lean`, one for each loop and for all terms.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop Loops

/-- The slot for the word `r`: `2 * r + 1`. -/
def slotExp (r : Exp .i64) : Exp .i64 := r + r + c64 1

/-- The new slot. 64-bit variable 4 holds the old one, and 32-bit variable 0 its number. -/
def newSlot (g : Term 32 .word) : Exp .i64 :=
  if g = .x then v64 4 else slotExp (.conv false .i64 (g.exp (w := .i32) (.var 0)))

/-- 64-bit variables: 0 size of the input in bytes, 1 end of the blocks, 2 position, 3 next free byte of the buffer, 4 the slot or the number
of slots to go on, 5 end of the slots. -/
def slotNum : Stmt := .set .i32 0 (.conv false .i32 (lshr (v64 4) 1))

/-- Write the new slot, and go on if the condition holds. -/
def oneEmit (c : Term 32 .cond) (g : Term 32 .word) : Stmt := block [
  .load .i64 4 (.inp 0) (v64 2),
  slotNum,
  .store .i64 0 (v64 3) (newSlot g),
  set 3 (v64 3 + .bin .shl (.conv false .i64 (c.exp (w := .i32) (.var 0))) (c64 3))]

def oneMap (g : Term 32 .word) : Stmt := block [
  .load .i64 4 (.inp 0) (v64 2),
  slotNum,
  .store .i64 0 (v64 2 + c64 16) (newSlot g)]

/-! ## Two slots at a time

Vector variable 0 has the slots, 2 their numbers, 1 a one for each kept slot, from `first` on are the constants; `i1` variable 0 has the
mask. A lane has 64 bits, so the terms are those of 64 bits. -/

/-- The lowering for ARM64 has no shift to the left for vectors, but it has products. -/
def Term.noShl {n : Nat} : {k : Kind} → Term n k → Term n k
  | _, .bin .shl a (.lit d) => .bin .mul a.noShl (.lit (2 ^ (d % 2 ^ n % n)))
  | _, .bin op a b => .bin op a.noShl b.noShl
  | _, .ite c a b => .ite c.noShl a.noShl b.noShl
  | _, .cmp op a b => .cmp op a.noShl b.noShl
  | _, .and a b => .and a.noShl b.noShl
  | _, .or a b => .or a.noShl b.noShl
  | _, .not a => .not a.noShl
  | _, t => t

/-- `a` without its upper 32 bits. -/
def Term.masked : Term 64 .word → Term 64 .word
  | .bin .and a (.lit 4294967295) => .bin .and a (.lit 4294967295)
  | a => .bin .and a (.lit 4294967295)

/-- The constant of a product goes to the right. -/
def Term.times (a b : Term 64 .word) : Term 64 .word := if a.lit?.isSome then .bin .mul b a else .bin .mul a b

/-- A lane has the lower half of a product, and only that. So where the upper bits do not matter, `exact` is false, a product gets a mask. -/
def Term.lowMul : (exact : Bool) → {k : Kind} → Term 64 k → Term 64 k
  | false, _, .bin .mul a b => (Term.times (a.lowMul false) (b.lowMul false)).masked
  | _, _, .bin .and a (.lit 4294967295) => (a.lowMul false).masked
  | e, _, .bin .add a b => .bin .add (a.lowMul e) (b.lowMul e)
  | e, _, .bin .sub a b => .bin .sub (a.lowMul e) (b.lowMul e)
  | e, _, .bin .and a b => .bin .and (a.lowMul e) (b.lowMul e)
  | e, _, .bin .or a b => .bin .or (a.lowMul e) (b.lowMul e)
  | e, _, .bin .xor a b => .bin .xor (a.lowMul e) (b.lowMul e)
  | _, _, .bin op a b => .bin op (a.lowMul true) (b.lowMul true)
  | e, _, .ite c a b => .ite (c.lowMul true) (a.lowMul e) (b.lowMul e)
  | _, _, .cmp op a b => .cmp op (a.lowMul true) (b.lowMul true)
  | _, _, .and a b => .and (a.lowMul true) (b.lowMul true)
  | _, _, .or a b => .or (a.lowMul true) (b.lowMul true)
  | _, _, .not a => .not (a.lowMul true)
  | _, _, t => t

/-- The passes for a term in a lane of 64 bits. -/
def lanePasses {k : Kind} : List (Term 64 k → Term 64 k) := [Term.simp, Term.noShl, Term.lowMul true]

/-- The term on a number of 32 bits in a lane of 64. -/
def Term.lane {k : Kind} (t : Term 32 k) : Term 64 k := Term.passes lanePasses (t.widen 64 true)

def nums : Pair := .var 2

def newSlots (cs : List Nat) (g : Term 32 .word) : Option Pair :=
  if g = .x then some (.var 0)
  else (g.lane.vexp 2 cs (w := .i64) nums).map fun r => .bin .add (.bin .add r r) (constant 2 .i64 cs 1)

def loadTwo : List Stmt := [
  .vload 2 .i64 0 (.inp 0) (v64 2),
  .vset 2 .i64 2 (.bin .lshr (.var 0) (.splat (.lit 1#64)))]

/-- Two slots: the mask `m`, the new slots `r`, and the constant 1 in `one`. -/
def twoEmit (m : VExp 2 .i1) (r one : Pair) : Stmt := block (loadTwo ++ [
  .vset 2 .i1 0 m,
  .vstore 2 .i64 0 (v64 3) (.compress (.var 0) r),
  .vset 2 .i64 1 (.compress (.var 0) one),
  .vset 2 .i64 1 (.bin .add (.var 1) (.shuffle [1, 0] (.var 1 : Pair) (.var 1))),
  .lane 2 .i64 4 (.var 1) 0,
  set 3 (v64 3 + .bin .shl (v64 4) (c64 3))])

def twoMap (r : Pair) : Stmt := block (loadTwo ++ [.vstore 2 .i64 0 (v64 2 + c64 16) r])

/-! ## The kernels -/

def slotsEnd : Exp .i64 := .bin .udiv (v64 0) (c64 8)

/-- The capacity, the loops, the size. -/
def slotLoops (blocks : Stmt) (one : Stmt) (size : Exp .i64) : Stmt := block [
  set 5 (slotsEnd * c64 8),
  .store .i64 0 (c64 8) slotsEnd,
  set 3 (c64 16),
  blocks,
  .for_ 2 (v64 1) (v64 5) (c64 8) one,
  .store .i64 0 (c64 0) size]

def noBlocks : Stmt := set 1 (c64 0)

def pairs (cs : List Nat) (two : Stmt) : Stmt := block [
  hoist 2 .i64 first cs,
  set 1 (.bin .udiv (v64 0) (c64 16) * c64 16),
  .for_ 2 (c64 0) (v64 1) (c64 16) two]

def slotsK (name : String) (body : Stmt) : K where
  name := name
  params := [.bytes]
  body := body
  out := .into (c64 16 + c64 8 * slotsEnd)

def emitLoops (c : Term 32 .cond) (g : Term 32 .word) (blocks : Stmt) : Stmt :=
  slotLoops blocks (oneEmit c g) (.bin .udiv (v64 3 - c64 16) (c64 8))

def mapLoops (g : Term 32 .word) (blocks : Stmt) : Stmt := slotLoops blocks (oneMap g) slotsEnd

/-- The blocks of a filter, where the constants `cs` have registers. None: a term has no vector form. -/
def emitPairs (c : Term 32 .cond) (g : Term 32 .word) (cs : List Nat) : Option Stmt := do
  return pairs cs (twoEmit (← c.lane.vexp 2 cs (w := .i64) nums) (← newSlots cs g) (constant 2 .i64 cs 1))

def mapPairs (g : Term 32 .word) (cs : List Nat) : Option Stmt := do return pairs cs (twoMap (← newSlots cs g))

/-- The size of the input is below 2^60, so that no address or size wraps around. -/
def boxedGuard : Guard := [⟨0, .ult, 0x1000000000000000⟩]

/-- The plan for `emit c g`: a filter has a version for SVE, and a map uses vectors on every CPU. `cs` are the constants in registers;
`none` is the plan without vectors, for terms that have no vector form. -/
def emitPlan (name : String) (c : Term 32 .cond) (g : Term 32 .word) (cs : Option (List Nat)) : Option Plan :=
  let (c, g) := (c.simp, g.simp)
  let plan (base : K) (sve : Option K) : Plan := { name, guard := boxedGuard, base, sve }
  if c = .bool true then
    match cs with
    | some cs => (mapPairs g cs).map fun blocks => plan (slotsK name (mapLoops g blocks)) none
    | none => some (plan (slotsK name (mapLoops g noBlocks)) none)
  else
    match cs with
    | some cs => (emitPairs c g cs).map fun blocks =>
      plan (slotsK name (emitLoops c g noBlocks)) (some (slotsK name (emitLoops c g blocks)))
    | none => some (plan (slotsK name (emitLoops c g noBlocks)) none)

end Entry
