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
  priorSlots : Nat := 0
  deriving ToJson

-- Only pre-existing occupied slots; a shared growth is one event, not two.
def prior (size : Nat) (step : Step) : Nat := if step.changed then size else 0

-- A persistent empty destination, then exclusive results. Input sharing is
-- not a statement about destination ownership. Zero pushes have no last cap.
def advance (t : Totals) (i : Nat) : Totals :=
  let exclusive := i != 0
  let step := push i t.capacity exclusive
  { capacity := step.capacity
    changed := t.changed + step.changed.toNat
    grew := t.grew + (decide (step.capacity > t.capacity)).toNat
    full := t.full + (i == t.capacity).toNat
    nonexclusive := t.nonexclusive + (!exclusive).toNat
    priorSlots := t.priorSlots + prior i step }

def filterTotals : Nat → Totals
  | 0 => {}
  | n+1 => advance (filterTotals n) n

theorem accounting (n : Nat) :
    let t := filterTotals n
    n ≤ t.capacity ∧ t.capacity = t.priorSlots + 2 * t.grew := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, rfl⟩
  | succ n ih =>
    obtain ⟨bound, eqn⟩ := ih
    rw [filterTotals]
    refine ⟨fits _ _ _ bound, ?_⟩
    rcases Nat.eq_or_lt_of_le bound with h | h
    · have step : push n (filterTotals n).capacity (n != 0) = ⟨true, 2 * n + 2⟩ := by
        rw [← h]
        cases n with
        | zero => rfl
        | succ k =>
          have nz : (k.succ != 0) = true := by rfl
          rw [nz]
          simp [push]
      simp only [advance, step, prior]
      have hn := h.trans eqn
      simp [← h, expands, Nat.mul_add]
      rw [Nat.two_mul n, Nat.add_comm (filterTotals n).priorSlots n, ← Nat.add_assoc,
          Nat.add_assoc n (filterTotals n).priorSlots, ← hn]
    · have step : push n (filterTotals n).capacity (n != 0) = ⟨false, (filterTotals n).capacity⟩ := by
        have nz : n ≠ 0 := by
          intro z
          subst n
          exact Nat.lt_irrefl 0 h
        simp [push, nz, Nat.not_le.mpr h]
      simp [advance, step, prior]
      exact eqn

def accumulate (t : Totals) (i : Nat) : Nat → Totals
  | 0 => t
  | left+1 => accumulate (advance t i) (i+1) left

theorem accumulate_eq (left i : Nat) :
    accumulate (filterTotals i) i left = filterTotals (i + left) := by
  induction left generalizing i with
  | zero => rfl
  | succ left ih =>
    rw [accumulate, ← filterTotals, ih, Nat.add_right_comm i 1 left, Nat.add_assoc]

def summary (n : Nat) := accumulate {} 0 n

theorem summary_eq (n : Nat) : summary n = filterTotals n := by
  simpa [filterTotals, summary] using accumulate_eq n 0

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
    ("totals", toJson (data.counts.map summary))]).compress
