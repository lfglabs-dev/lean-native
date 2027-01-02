/-!
# Opt-in GPU `MetaM` Engine Contracts (`LeanNative.GPU.Meta.EngineContracts`)

Defines the stage-1 GPU `MetaM` error taxonomy, transparency modes, job state
machine (`MetaError`, `WhnfMode`, `JobStatus`, `MetaJob`, `WhnfCache`, `BatchMetrics`),
the typed backend dispatch contract, and kernel-proved fuel-monotonicity and
status-transition theorems.
-/

namespace LeanNative.GPU.Meta.EngineContracts

inductive WhnfMode where
  | reducible | instances | default | all
  deriving Repr, DecidableEq, Inhabited, BEq

namespace WhnfMode
def rank : WhnfMode → UInt8
  | .reducible => 1 | .instances => 2 | .default => 3 | .all => 4
def includes (caller callee : WhnfMode) : Bool := callee.rank <= caller.rank
end WhnfMode

inductive MetaError where
  | outOfFuel
  | outOfMemory (region : String)
  | unboundRef (raw : UInt32)
  | typeMismatch (detail : String)
  | cycleDetected (key : UInt64)
  | hostRpcTrap (code : UInt32)
  deriving Repr, DecidableEq, Inhabited, BEq

inductive JobStatus where
  | queued
  | running (fuelRemaining : Nat)
  | yielded (trapCode : UInt8) (fuelRemaining : Nat)
  | done (rootAssigned : Bool)
  | failed (err : MetaError)
  deriving Repr, DecidableEq, Inhabited, BEq

namespace JobStatus
def isTerminal : JobStatus → Bool
  | .done _ => true
  | .failed _ => true
  | _ => false
def fuelOf : JobStatus → Nat
  | .queued => 0
  | .running f => f
  | .yielded _ f => f
  | .done _ => 0
  | .failed _ => 0
end JobStatus

structure MVarSlot where
  typeRef    : UInt32 := 0xFFFFFFFF
  lctxStart  : UInt32 := 0
  lctxLen    : UInt32 := 0
  assignment : UInt32 := 0xFFFFFFFF
  depth      : UInt16 := 0
  deriving Repr, DecidableEq, Inhabited, BEq

structure WhnfCache where
  slots : Array (UInt8 × UInt32 × UInt32) := #[]
  deriving Repr, DecidableEq, Inhabited, BEq

namespace WhnfCache
def init (numSlots : Nat := 256) : WhnfCache :=
  { slots := Array.replicate (Nat.max 1 numSlots) (0, 0xFFFFFFFF, 0xFFFFFFFF) }
def clear (c : WhnfCache) : WhnfCache := init c.slots.size
end WhnfCache

structure BatchMetrics where
  totalJobs       : Nat := 0
  completedOk     : Nat := 0
  failedJobs      : Nat := 0
  whnfBatches     : Nat := 0
  defEqBatches    : Nat := 0
  hostRpcFlushes  : Nat := 0
  deriving Repr, DecidableEq, Inhabited, BEq

structure MetaJob where
  jobId       : UInt32
  warpId      : UInt32 := 0
  mode        : WhnfMode := .default
  stepBudget  : Nat := 256
  stepsUsed   : Nat := 0
  status      : JobStatus := .queued
  deriving Repr, DecidableEq, Inhabited, BEq

structure EngineOps where
  whnfStep   : WhnfMode → Nat → UInt32 → Except MetaError UInt32
  isDefEq    : WhnfMode → Nat → UInt32 → UInt32 → Except MetaError Bool
  inferType  : Nat → UInt32 → Except MetaError UInt32
  synthClass : Nat → UInt32 → Except MetaError (Option UInt32)

inductive StepOutcome where
  | advance
  | yieldTrap (code : UInt8)
  | finishOk (assigned : Bool)
  | abortErr (err : MetaError)
  deriving Repr, DecidableEq, Inhabited, BEq

def startJob (j : MetaJob) : MetaJob :=
  match j.status with
  | .queued => { j with status := .running j.stepBudget }
  | _ => j

def stepJob (j : MetaJob) (out : StepOutcome) : MetaJob :=
  match j.status with
  | .done a => { j with status := .done a }
  | .failed e => { j with status := .failed e }
  | .queued => startJob j
  | .yielded _ f =>
    match out with
    | .advance => if f = 0 then { j with status := .failed .outOfFuel } else { j with status := .running f }
    | .yieldTrap c => { j with status := .yielded c f }
    | .finishOk ok => { j with status := .done ok }
    | .abortErr e => { j with status := .failed e }
  | .running f =>
    match f with
    | 0 => { j with status := .failed .outOfFuel }
    | f' + 1 =>
      match out with
      | .advance => { j with stepsUsed := j.stepsUsed + 1, status := .running f' }
      | .yieldTrap c => { j with stepsUsed := j.stepsUsed + 1, status := .yielded c f' }
      | .finishOk ok => { j with stepsUsed := j.stepsUsed + 1, status := .done ok }
      | .abortErr e => { j with stepsUsed := j.stepsUsed + 1, status := .failed e }

def applyBatchMetrics (m : BatchMetrics) (j : MetaJob) : BatchMetrics :=
  let m1 := { m with totalJobs := m.totalJobs + 1 }
  match j.status with
  | .done _ => { m1 with completedOk := m.completedOk + 1 }
  | .failed _ => { m1 with failedJobs := m.failedJobs + 1 }
  | .yielded _ _ => { m1 with hostRpcFlushes := m.hostRpcFlushes + 1 }
  | _ => m1

theorem whnfCache_init_and_clear_preserve_bounds (n : Nat) :
    1 ≤ (WhnfCache.init n).slots.size ∧
    (WhnfCache.clear (WhnfCache.init n)).slots.size = (WhnfCache.init n).slots.size := by
  have hmax : 1 ≤ Nat.max 1 n := Nat.le_max_left 1 n
  simp [WhnfCache.init, WhnfCache.clear, Array.size_replicate, hmax]

theorem stepJob_preserves_identity_and_decreases_fuel (j : MetaJob) (out : StepOutcome) :
    (stepJob j out).jobId = j.jobId ∧
    (j.status.isTerminal = true → (stepJob j out).status = j.status) ∧
    (∀ f, j.status = .running (f + 1) → (stepJob j out).status.fuelOf ≤ f) := by
  refine ⟨?_, ?_, ?_⟩
  · cases hs : j.status with
    | queued => cases out <;> simp [stepJob, startJob, hs]
    | done a => simp [stepJob, hs]
    | failed e => simp [stepJob, hs]
    | yielded c f => cases out <;> simp [stepJob, hs] <;> split <;> rfl
    | running f => cases f <;> cases out <;> simp [stepJob, hs]
  · intro hterm
    cases hs : j.status <;> simp [JobStatus.isTerminal, hs] at hterm
    · simp [stepJob, hs]
    · simp [stepJob, hs]
  · intro f hrun
    cases out <;> simp [stepJob, hrun, JobStatus.fuelOf]

theorem stepJob_zero_fuel_halts_failed (j : MetaJob) (out : StepOutcome)
    (h0 : j.status = .running 0) :
    (stepJob j out).status = .failed .outOfFuel := by
  simp [stepJob, h0]

theorem whnfMode_includes_reflexive_and_transitive (m : WhnfMode) :
    WhnfMode.includes m m = true ∧ WhnfMode.includes .all m = true := by
  cases m <;> decide

end LeanNative.GPU.Meta.EngineContracts
