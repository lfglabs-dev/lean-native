import Plans.Late

/-!
# One loop for every filter with a body

`emitK c g`: for every condition `c` and every body `g` on the 64 bits of a slot, two kernels that write `g` of the slots for which `c` holds, in
order, as the slots of a new array; then its size and its capacity. The loop is the one of `Rounds.lean`, that of the folds too.

The number of the slots kept is that of the lanes of the mask, and the machine code makes the comparison and the count one operation.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower.Programs

/-- A slot is odd. -/
def odd (g : Term 64 .word) : Term 64 .word := .bin .or g (.lit 1)

/-- 64-bit variables, with those of `Rounds.lean`: 4 a slot, 13 next free byte of the buffer, from 20 on the terms of the shape. -/
def emitSlot (c : Term 64 .cond) (g : Term 64 .word) (ws : List (Term 64 .word)) : Stmt :=
  let r := lets .i64 4 20 [] ws
  .seq (.load .i64 4 (.inp 0) (.bin .shl (v64 1) (c64 3))) (.seq r.1 (.seq
    (.store .i64 0 (v64 13) ((odd g).expIn r.2 (v64 4)))
    (set 13 (v64 13 + .sel (c.expIn r.2 (v64 4)) (c64 8) (c64 0)))))

def emitK (name : String) (c : Term 64 .cond) (g : Term 64 .word) (ws : List (Term 64 .word)) : K where
  name := name
  params := [.bytes]
  body := block [ends 0, set 13 (c64 16), slotsLoop (c64 0) (emitSlot c g ws), finish]
  out := .into (bytesOfSlots + c64 16)

/-- Whether the condition is more than one comparison. Then the step computes its mask once and keeps it; a comparison is one operation with
the count, and another one with the compression. -/
def composed : Term 64 .cond → Bool
  | .bool _ | .cmp .. => false
  | .not c => composed c
  | .and .. | .or .. => true

/-- The mask `m` in variable 0, if `keep`. -/
def keepMask (keep : Bool) (m : VExp 8 .i1) : Stmt := if keep then .vset 8 .i1 0 m else .skip
def theMask (keep : Bool) (m : VExp 8 .i1) : VExp 8 .i1 := if keep then .var 0 else m

/-- Eight slots. Vectors: 0 slots, from 16 on the constants and then the terms of the shape. -/
def filterStep (keep : Bool) (terms : Stmt) (m : VExp 8 .i1) (r : VExp 8 .i64) (j : Nat) : Stmt := block [
  .vload 8 .i64 0 (.inp 0) (spot j), terms, keepMask keep m,
  .vstore 8 .i64 0 (v64 13) (.compress (theMask keep m) r),
  .count 8 4 (theMask keep m),
  set 13 (v64 13 + .bin .shl (v64 4) (c64 3))]

/-- The same if all slots are kept. -/
def mapStep (terms : Stmt) (r : VExp 8 .i64) (j : Nat) : Stmt := block [
  .vload 8 .i64 0 (.inp 0) (spot j), terms,
  .vstore 8 .i64 0 (v64 13) r,
  set 13 (v64 13 + c64 64)]

/-- The step, for block `j` of a round. None: a term has no vector form. -/
def emitStep (c : Term 64 .cond) (g : Term 64 .word) (h : Shape) : Option (Nat → Stmt) := do
  let t ← vlets 8 .i64 0 (16 + h.consts.length) (hoisted 64 16 h.consts) h.lanes
  let r ← (odd g).vexpIn 8 (w := .i64) t.2 (.var 0)
  if c = .bool true then return mapStep t.1 r
  else
    let m ← c.vexpIn 8 (w := .i64) t.2 (.var 0)
    return filterStep (composed c) t.1 m r

def emitFast (name : String) (c : Term 64 .cond) (g : Term 64 .word) (h : Shape) : Option K :=
  if 2 ^ h.e ≤ 8 then (emitStep c g h).map fun step => {
    name := name ++ "_avx512"
    params := [.bytes]
    body := block [ends h.e, set 13 (c64 16), hoist 8 .i64 16 h.consts, blocksLoop h.e step,
      slotsLoop (v64 10) (emitSlot c g h.words), finish]
    out := .into (bytesOfSlots + c64 16) }
  else none

end Entry
