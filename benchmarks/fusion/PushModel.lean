import Lean

/- Conditional stock-array storage model. Naturals, successful calls, no
machine overflow. Not a heap semantics or a proof about linked runtime code. -/
open Lean
namespace PushModel

structure Step where
  changed : Bool
  capacity : Nat
  deriving ToJson

def push (size cap : Nat) (exclusive : Bool) : Step :=
  let grow := if exclusive then decide (cap ≤ size) else decide (cap ≤ 2 * size)
  ⟨!exclusive || grow, if grow then 2 * cap + 2 else cap⟩

private theorem expands (cap : Nat) : cap < 2 * cap + 2 := by
  rw [Nat.two_mul, Nat.add_assoc]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

theorem fits (size cap : Nat) (exclusive : Bool) (h : size ≤ cap) :
    size + 1 ≤ (push size cap exclusive).capacity := by
  cases exclusive <;> simp [push] <;> split
  · exact Nat.lt_of_le_of_lt h (expands _)
  · rename_i hsmall
    exact Nat.lt_of_le_of_lt (by rw [Nat.two_mul]; exact Nat.le_add_right _ _)
      (Nat.lt_of_not_ge hsmall)
  · exact Nat.lt_of_le_of_lt h (expands _)
  · exact Nat.lt_of_not_ge (by assumption)

theorem reuse (size cap : Nat) (exclusive : Bool) :
    (push size cap exclusive).changed = false ↔ exclusive = true ∧ size < cap := by
  cases exclusive <;> simp [push]

theorem sharedGrowth (size cap : Nat) :
    cap < (push size cap false).capacity ↔ cap ≤ 2 * size := by
  simp [push]
  split <;> simp_all [expands]

structure Totals where
  capacity : Nat := 0
  changed : Nat := 0
  grew : Nat := 0
  full : Nat := 0
  nonexclusive : Nat := 0
  deriving ToJson

-- A persistent empty destination, then exclusive results. Input sharing is
-- not a statement about destination ownership. Zero pushes have no last cap.
def filterTotals (count : Nat) : Totals := Id.run do
  let mut t : Totals := {}
  for i in [:count] do
    let step := push i t.capacity (i != 0)
    t := { capacity := step.capacity
           changed := t.changed + step.changed.toNat
           grew := t.grew + (decide (step.capacity > t.capacity)).toNat
           full := t.full + (i == t.capacity).toNat
           nonexclusive := t.nonexclusive + (i == 0).toNat }
  return t

structure Input where
  probes : Array (Nat × Nat × Bool)
  counts : Array Nat
  deriving FromJson

end PushModel

open PushModel

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let data ← IO.ofExcept (Json.parse line >>= fromJson? (α := Input))
  let probes ← data.probes.mapM fun (n, cap, exclusive) => do
    if n > cap then throw (IO.userError "size exceeds capacity")
    return push n cap exclusive
  IO.println (Json.mkObj [("probes", toJson probes),
    ("totals", toJson (data.counts.map filterTotals))]).compress
