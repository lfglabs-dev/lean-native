import LeanNative.Dataflow.ScheduleCost
import LeanNative.Dataflow.Recurrence
import LeanNative.Transform.CertifiedGate

namespace LeanNative.Dataflow

inductive Schedule where
  | seq
  | kWay (lanes : Nat)
  | simd (lanes : Nat)
  | parChunked (workers : Nat)
  | treeReduce (workers : Nat)
  | gpuGrid (blockSize : Nat)
  | parTasks (left right : Schedule)
  deriving DecidableEq, Repr

structure AlgebraicFacts where
  lookup : (op : ReduceOp) → Option {e // MonoidLaw op.eval e} := ReduceOp.evidence
  lookupComm : (op : ReduceOp) → Option {e // CommMonoidLaw op.eval e} := ReduceOp.commEvidence

def maxWorkers := 16

/-- Untrusted hardware ILP/SIMD accumulator-count proposer: splits serial dependency chains into
    `K ∈ [2, 8]` independent strided accumulators when trip count `n ≥ 4 * K`. -/
def proposeKWayLanes (h : HardwareProfile) (n : Nat) : Nat :=
  let k := min 8 (max 2 h.simdLanes)
  if 4 * k ≤ n && 0 < h.elemCostNs then k else 1

private def planSize : DataflowPlan → Nat
  | .rangeMap n _ | .rangeReduce n .. | .fusedMapReduce n .. | .zipMapReduce n ..
  | .prefixScan n .. | .seqLoopFallback n .. => n.toNat
  | .taskPair a b => planSize a + planSize b

private def vectorSchedule (h : HardwareProfile) (n : Nat) : Schedule :=
  let work := n * h.elemCostNs
  if n > 256 && n % 64 == 0 && h.gpuCores > 1 &&
      gpuCostNs h n < work then .gpuGrid 64
  else if 1 < h.simdLanes && h.simdLanes ≤ n && work > 0 then .simd h.simdLanes
  else .seq

def proposeSchedule (p : DataflowPlan) (h : HardwareProfile) : Schedule :=
  let w := min h.cpuCores maxWorkers
  match p with
  | .rangeMap n _ => vectorSchedule h n.toNat
  | .rangeReduce n .. | .fusedMapReduce n _ .index _ =>
    if forkTree h n.toNat w then .treeReduce w
    else if w == 1 && n.toNat > 4096 && h.elemCostNs > 0 then .treeReduce 1
    else .seq
  | .prefixScan n .. =>
    if forkScan h n.toNat w then .parChunked w else .seq
  | .fusedMapReduce n .. =>
    if forkChunks h n.toNat w then .parChunked w
    else if 1 < h.simdLanes then
      let k := proposeKWayLanes h n.toNat
      if 1 < k then .kWay k else .seq
    else .seq
  | .taskPair a b =>
    let q := min (planSize a) (planSize b)
    if q > 4096 && (forkPolicy h 2 q q).allows h q && h.spawnOverheadNs < q * h.elemCostNs then
      .parTasks (proposeSchedule a {h with cpuCores := w / 2})
        (proposeSchedule b {h with cpuCores := w - w / 2})
    else .seq
  | _ => .seq

def checkScheduleLegal (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule) : Bool :=
  match p, s with
  | _, .seq => true
  | .rangeMap n _, .simd k => 1 < k && k ≤ n.toNat
  | .rangeMap n _, .gpuGrid k => 1 ≤ k && k ≤ 1024 && n > 0 && n.toNat % k == 0
  | .rangeReduce n _ op, .kWay k
  | .fusedMapReduce n _ _ op, .kWay k =>
    1 ≤ k && k ≤ min maxWorkers n.toNat && (k == 1 || (facts.lookupComm op).isSome)
  | .rangeReduce n _ op, .treeReduce w
  | .fusedMapReduce n _ _ op, .parChunked w
  | .fusedMapReduce n _ _ op, .treeReduce w
  | .prefixScan n _ op, .parChunked w => 1 ≤ w && w ≤ min maxWorkers n.toNat && (facts.lookup op).isSome
  | .taskPair l r, .parTasks a b => checkScheduleLegal l facts a && checkScheduleLegal r facts b
  | _, _ => false

def gate (p : DataflowPlan) (facts : AlgebraicFacts) : Transform.CertifiedGate Schedule Unit :=
  ⟨0, fun _ => 0, fun _ _ => checkScheduleLegal p facts⟩

def checked (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule) :=
  (gate p facts).withFallback .seq () s

def synthesize (p : DataflowPlan) (h : HardwareProfile) := checked p {} (proposeSchedule p h)

/-! ## Certified `K`-Way Superscalar Accumulator Splitting (`kWayGate`) -/

structure CommAlgebraicFacts where
  lookupComm : (op : ReduceOp) → Option {e // CommMonoidLaw op.eval e} := ReduceOp.commEvidence

def checkKWayLegal (n : Nat) (op : ReduceOp) (facts : CommAlgebraicFacts) (K : Nat) : Bool :=
  1 ≤ K && K ≤ maxWorkers && (K == 1 || (K ≤ n && (facts.lookupComm op).isSome))

def kWayGate (n : Nat) (op : ReduceOp) (facts : CommAlgebraicFacts) :
    Transform.CertifiedGate Nat Unit :=
  ⟨0, fun _ => 0, fun _ _ => checkKWayLegal n op facts⟩

def checkedKWay (n : Nat) (op : ReduceOp) (facts : CommAlgebraicFacts) (candK : Nat) : Nat :=
  (kWayGate n op facts).withFallback 1 () candK

def execKWay (op : ReduceOp) (facts : CommAlgebraicFacts) (K n : Nat) (init : UInt64)
    (f : Nat → UInt64) : UInt64 :=
  if K ≤ 1 then ((List.range n).map f).foldl op.eval init
  else
    match facts.lookupComm op with
    | some ⟨e, _⟩ => kWayLanes op.eval e K n init f
    | none => ((List.range n).map f).foldl op.eval init

/-- Direct `K`-way executor without re-checking `lookupComm`: requires `checkedKWay` to guard
non-commutative operators (`K > 1` on `.u64Sub` diverges from sequential fold without `checkedKWay`). -/
def execKWayRaw (op : ReduceOp) (e : UInt64) (K n : Nat) (init : UInt64)
    (f : Nat → UInt64) : UInt64 :=
  if K ≤ 1 then ((List.range n).map f).foldl op.eval init
  else kWayLanes op.eval e K n init f

end LeanNative.Dataflow
