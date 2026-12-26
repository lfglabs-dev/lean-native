import Rules.Lanes
import Plans.Steps
import Plans.Words
import Entry.Rule

/-!
# One loop for every filter with a body, and one for every map, on the slots of Lean arrays

For every condition `c` and every body `g` in the language of `Term.lean`, programs that write the slots with `g x` for the elements `x` of
the input for which `c` holds, in order. Input and buffer have 8 bytes for an element, `2 * x + 1`, and the buffer holds what is behind the
header of the new array: size, capacity, slots. A round of a loop treats several slots, and the slots that are left go one at a time. A filter
has a version for every CPU, one word after the other, and one with the vectors of SVE; a map has one version, with vectors if its body has a
vector form. The proofs are in `EmitProof.lean`, one for each loop, for all terms and all cuts.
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

/-! ## Blocks of two slots

A round treats `2 ^ e` blocks, one after the other, with one test of the loop. Vector variable 0 has the slots of a block, 1 an 8 for each kept
slot, from `first` on are the constants; `i1` variable 0 has the mask. The terms are for the slots as they are, not for their numbers. -/

/-- How the condition and the body are cut. The `steps` are done one after the other, and `keep` and `value` may use the last result several
times. `apart`: a first step, whose result goes to vector variable 2, so that `value` still has the slot. Nobody has to trust a cut. -/
structure Cut where
  e : Nat
  apart : Option (Term 64 .word)
  steps : List (Term 64 .word)
  keep : Term 64 .cond
  value : Term 64 .word
  cs : List Nat
  deriving Repr, DecidableEq

def Cut.all (k : Cut) : List (Term 64 .word) := k.apart.toList ++ k.steps

/-- Which slots a block keeps, and what it writes for one. -/
def Cut.keeps (k : Cut) (x : BitVec 64) : Bool := k.keep.den (chain k.all x)
def Cut.word (k : Cut) (x : BitVec 64) : BitVec 64 := if k.apart.isSome then k.value.den x else k.value.den (chain k.steps x)

/-- The parts are the condition and the body again, on the slots. -/
def Cut.fitsKeep (k : Cut) (c : Term 32 .cond) : Bool := k.keep.after (joinedSteps k.all) = c.lane.onSlot
def Cut.fitsWord (k : Cut) (g : Term 32 .word) : Bool :=
  k.e ≤ 3 && (if k.apart.isSome then k.value else k.value.after (joinedSteps k.steps)) = g.lane.toSlot

/-- Where the last step is. -/
def Cut.last (k : Cut) : Nat := if k.apart.isSome then 2 else 0

def Cut.prepare (k : Cut) : Option Stmt :=
  match k.apart with
  | some p => (p.vexp 2 k.cs (w := .i64) (.var 0)).bind fun r => (stepOn k.cs 2 k.steps).map fun t => .seq (.vset 2 .i64 2 r) t
  | none => stepOn k.cs 0 k.steps

def behind (n : Nat) : Exp .i64 := if n = 0 then v64 2 else v64 2 + c64 n

/-- Block `j` of a round of a filter: the mask `m`, the new slots `r`, and the constant 8 in `eight`. -/
def keptBlock (a : Stmt) (m : Mask) (r eight : Pair) (j : Nat) : Stmt := block [
  .vload 2 .i64 0 (.inp 0) (behind (16 * j)),
  a,
  .vset 2 .i1 0 m,
  .vstore 2 .i64 0 (v64 3) (.compress (.var 0) r),
  .vset 2 .i64 1 (.compress (.var 0) eight),
  .lane 2 .i64 4 (.bin .add (.var 1) (.shuffle [1, 0] (.var 1 : Pair) (.var 1))) 0,
  set 3 (v64 3 + v64 4)]

def mapBlock (a : Stmt) (r : Pair) (j : Nat) : Stmt := block [
  .vload 2 .i64 0 (.inp 0) (behind (16 * j)),
  a,
  .vstore 2 .i64 0 (behind (16 * j + 16)) r]

def inRow (f : Nat → Stmt) : Nat → Stmt
  | 0 => .skip
  | n + 1 => .seq (inRow f n) (f n)

/-! ## Pairs of slots, one word after the other

For every CPU, and for every term. -/

/-- How many blocks a round has, `2 ^ e` and at most 8, and the constants in registers. Every value is right. -/
structure Words where
  e : Nat
  cs : List Nat
  deriving Repr, DecidableEq

/-- Slot `i` of a round of a filter: write the new slot, and go on by 8 bytes if the condition holds. -/
def keptWord (c : Term 32 .cond) (g : Term 32 .word) (cs : List Nat) (i : Nat) : Stmt := block [
  .load .i64 4 (.inp 0) (behind (8 * i)),
  .store .i64 0 (v64 3) ((slotWord g).held cs (v64 4)),
  set 3 (.sel (w := .i64) ((slotCond c).held cs (v64 4)) (v64 3 + c64 8) (v64 3))]

def mapWord (g : Term 32 .word) (cs : List Nat) (i : Nat) : Stmt := block [
  .load .i64 4 (.inp 0) (behind (8 * i)),
  .store .i64 0 (behind (8 * (i + 2))) ((slotWord g).held cs (v64 4))]

def pair (f : Nat → Stmt) (j : Nat) : Stmt := .seq (f (2 * j)) (f (2 * j + 1))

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

/-- The constants, and rounds of `n` blocks, as many as there are. -/
def rounds (constants : Stmt) (n : Nat) (f : Nat → Stmt) : Stmt := block [
  constants,
  set 1 (.bin .udiv (v64 0) (c64 (16 * n)) * c64 (16 * n)),
  .for_ 2 (c64 0) (v64 1) (c64 (16 * n)) (inRow f n)]

def wordRounds (f : List Nat → Nat → Stmt) : Option Words → Stmt
  | none => noBlocks
  | some w => rounds (holdAll 0 w.cs) (2 ^ min w.e 3) (pair (f w.cs))

def slotsK (name : String) (body : Stmt) : K where
  name := name
  params := [.bytes]
  body := body
  out := .into (c64 16 + c64 8 * slotsEnd)

def emitLoops (c : Term 32 .cond) (g : Term 32 .word) (blocks : Stmt) : Stmt :=
  slotLoops blocks (oneEmit c g) (.bin .udiv (v64 3 - c64 16) (c64 8))

def mapLoops (g : Term 32 .word) (blocks : Stmt) : Stmt := slotLoops blocks (oneMap g) slotsEnd

/-- The rounds of a filter. None: the cut does not fit, or a term has no vector form. -/
def emitRounds (c : Term 32 .cond) (g : Term 32 .word) (k : Cut) : Option Stmt :=
  if k.fitsKeep c && k.fitsWord g then do
    let a ← k.prepare
    let m ← k.keep.vexp 2 k.cs (w := .i64) (.var k.last)
    let r ← k.value.vexp 2 k.cs (w := .i64) (.var 0)
    return rounds (hoist 2 .i64 first k.cs) (2 ^ k.e) (keptBlock a m r (constant 2 .i64 k.cs 8))
  else none

def mapRounds (g : Term 32 .word) (k : Cut) : Option Stmt :=
  if k.fitsWord g then do
    let a ← k.prepare
    let r ← k.value.vexp 2 k.cs (w := .i64) (.var 0)
    return rounds (hoist 2 .i64 first k.cs) (2 ^ k.e) (mapBlock a r)
  else none

/-- The size of the input is below 2^60, so that no address or size wraps around. -/
def boxedGuard : Guard := [⟨0, .ult, 0x1000000000000000⟩]

/-- The plan for `emit c g`: a filter has a version for SVE, and a map uses vectors on every CPU. Without a cut there are no vectors, for terms
that have no vector form. The other versions go by `w`. -/
def emitPlan (name : String) (c : Term 32 .cond) (g : Term 32 .word) (k : Option Cut) (w : Option Words) : Option Plan :=
  let plan (base : Stmt) (sve : Option Stmt) : Plan := { name, guard := boxedGuard, base := slotsK name base, sve := sve.map (slotsK name) }
  if c.simp = .bool true then
    match k with
    | some k => (mapRounds g.simp k).map fun blocks => plan (mapLoops g.simp blocks) none
    | none => some (plan (mapLoops g.simp (wordRounds (mapWord g) w)) none)
  else
    let base := emitLoops c.simp g.simp (wordRounds (keptWord c g) w)
    match k with
    | some k => (emitRounds c.simp g.simp k).map fun blocks => plan base (some (emitLoops c.simp g.simp blocks))
    | none => some (plan base none)

end Entry
