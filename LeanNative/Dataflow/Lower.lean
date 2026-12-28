import LeanNative.Dataflow.Partition
import LeanNative.Dataflow.Progressive
import LeanNative.Dataflow.Schedule
import LeanNative.Dataflow.Extract
import LeanNative.IR.LNIR0
import LeanNative.Backend.SimdChoose
import LeanNative.Backend.SimdLower

namespace LeanNative.Dataflow

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Dataflow.Extract

/-- Specialize an immutable CPU job, including the exact partition. The driver
does not reimplement division or make a second scheduling decision. -/
def lower (p : DataflowPlan) (h : HardwareProfile) : Option String := do
  let .fusedMapReduce n z f op := p | none
  let sub ← match op with
    | .u64Add => some 0
    | .u64Sub => some 1
    | _ => none
  let offset ← match f with
    | .square => some 0
    | .squarePlus c => some c
    | _ => none
  let w ← match synthesize p h with
    | .seq | .kWay _ => some 1
    | .parChunked w => some w
    | _ => none
  let ranges := (chunkBounds n.toNat w).map fun (lo, hi) =>
    "{" ++ s!"{lo}ULL,{hi}ULL" ++ "}"
  return "{" ++ s!"{n}ULL,{z}ULL,{offset}ULL,{sub},{w}," ++ "{" ++ String.intercalate "," ranges ++ "}}"

/-- One ordered `[lo, hi)` worker range. The runtime consumes this descriptor
and does not re-split the domain. -/
structure ChunkDesc where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq, Inhabited

open LeanNative.Backend.LLVMAst

/-- Four-word inner loop. The packed two-bit indices select the input lanes.
The last zero to three indices are handled by the scalar epilogue. -/
structure VectorLoop where
  n : UInt64
  init : UInt64
  lanes : Nat
  route : Nat
  instrs : List LLVMInstr
  deriving Repr, Inhabited

inductive Lowered where
  | sequential (body : Code)
  | multicore (body : Code) (init : UInt64) (chunks : List ChunkDesc)
  | simd (body : Code) (loop : VectorLoop)
  deriving Repr, Inhabited

def litWord (dst : VarId) (w : UInt64) (k : Code) : Code :=
  .letLit dst (.scalar .i64) (.word .i64 w.toBitVec) k

def loopParams : List Param :=
  [⟨0, "i", .scalar .i64, false⟩, ⟨1, "acc", .scalar .i64, false⟩]

/-- Test before multiplying. The join has no free variables. Its bound and
increment are local literals, and the entry bindings have separate IDs. -/
def squareLoop (hi : UInt64) : Code :=
  litWord 2 hi <|
    .guard (.wordUlt .i64 0 2)
      (.letOp 3 (.scalar .i64) (.mul .i64) [0, 0] <|
       .letOp 4 (.scalar .i64) (.add .i64) [1, 3] <|
       litWord 5 1 <|
       .letOp 6 (.scalar .i64) (.add .i64) [0, 5] (.jmp 0 [6, 4]))
      (.ret 1)

def squareBody (lo hi init : UInt64) : Code :=
  .jp 0 loopParams (squareLoop hi) (litWord 7 lo (litWord 8 init (.jmp 0 [7, 8])))

/-- Single-loop 2-accumulator interleaved superscalar `LNIR0` loop body (`jp 0 [i, a0, a1]`)
advancing `i += 2` up to `hi2 := (bound >>> 1) <<< 1`, reducing `a0 + a1` into the `< 2`-trip
remainder `jp 1 [j, acc]` up to `bound`. All local `VarId`s start at `base := bound + 1`. -/
def kWaySquareBodyParam2 (bound : VarId) (init : UInt64) : Code :=
  let base := bound + 1
  let sh1 := base
  let q2 := base + 1
  let hi2 := base + 2
  let j := base + 3
  let remAcc := base + 4
  let remSq := base + 5
  let remNxt := base + 6
  let remOne := base + 7
  let remJ' := base + 8
  let i := base + 10
  let a0 := base + 11
  let a1 := base + 12
  let c1 := base + 13
  let c2 := base + 14
  let i1 := base + 15
  let i2 := base + 16
  let sq0 := base + 17
  let sq1 := base + 18
  let a0' := base + 19
  let a1' := base + 20
  let tot := base + 21
  let z0 := base + 22
  let zInit := base + 23
  litWord sh1 1 <|
  .letOp q2 (.scalar .i64) (.lshr .i64) [bound, sh1] <|
  .letOp hi2 (.scalar .i64) (.shl .i64) [q2, sh1] <|
  .jp 1 [⟨j, "j", .scalar .i64, false⟩, ⟨remAcc, "acc", .scalar .i64, false⟩]
    (.guard (.wordUlt .i64 j bound)
      (.letOp remSq (.scalar .i64) (.mul .i64) [j, j] <|
       .letOp remNxt (.scalar .i64) (.add .i64) [remAcc, remSq] <|
       litWord remOne 1 <|
       .letOp remJ' (.scalar .i64) (.add .i64) [j, remOne] (.jmp 1 [remJ', remNxt]))
      (.ret remAcc))
    (.jp 0 [⟨i, "i", .scalar .i64, false⟩,
            ⟨a0, "a0", .scalar .i64, false⟩,
            ⟨a1, "a1", .scalar .i64, false⟩]
      (.guard (.wordUlt .i64 i hi2)
        (litWord c1 1 <|
         litWord c2 2 <|
         .letOp i1 (.scalar .i64) (.add .i64) [i, c1] <|
         .letOp i2 (.scalar .i64) (.add .i64) [i, c2] <|
         .letOp sq0 (.scalar .i64) (.mul .i64) [i, i] <|
         .letOp sq1 (.scalar .i64) (.mul .i64) [i1, i1] <|
         .letOp a0' (.scalar .i64) (.add .i64) [a0, sq0] <|
         .letOp a1' (.scalar .i64) (.add .i64) [a1, sq1] <|
         .jmp 0 [i2, a0', a1'])
        (.letOp tot (.scalar .i64) (.add .i64) [a0, a1] (.jmp 1 [i, tot])))
      (litWord z0 0 (litWord zInit init (.jmp 0 [z0, zInit, z0]))))

/-- Single-loop 4-accumulator interleaved superscalar `LNIR0` loop body (`jp 0 [i, a0, a1, a2, a3]`)
updating four independent hardware accumulators concurrently every iteration (`i += 4` up to
`hi4 := (bound >>> 2) <<< 2`), tree-reducing `(a0 + a1) + (a2 + a3)` on exit into the `< 4`-trip
remainder `jp 1 [j, acc]` up to `bound`. All local `VarId`s start at `base := bound + 1`. -/
def kWaySquareBodyParam4 (bound : VarId) (init : UInt64) : Code :=
  let base := bound + 1
  let sh2 := base
  let q4 := base + 1
  let hi4 := base + 2
  let j := base + 3
  let remAcc := base + 4
  let remSq := base + 5
  let remNxt := base + 6
  let remOne := base + 7
  let remJ' := base + 8
  let i := base + 10
  let a0 := base + 11
  let a1 := base + 12
  let a2 := base + 13
  let a3 := base + 14
  let c1 := base + 15
  let c2 := base + 16
  let c3 := base + 17
  let c4 := base + 18
  let i1 := base + 19
  let i2 := base + 20
  let i3 := base + 21
  let i4 := base + 22
  let sq0 := base + 23
  let sq1 := base + 24
  let sq2 := base + 25
  let sq3 := base + 26
  let a0' := base + 27
  let a1' := base + 28
  let a2' := base + 29
  let a3' := base + 30
  let s01 := base + 31
  let s23 := base + 32
  let tot := base + 33
  let z0 := base + 34
  let zInit := base + 35
  litWord sh2 2 <|
  .letOp q4 (.scalar .i64) (.lshr .i64) [bound, sh2] <|
  .letOp hi4 (.scalar .i64) (.shl .i64) [q4, sh2] <|
  .jp 1 [⟨j, "j", .scalar .i64, false⟩, ⟨remAcc, "acc", .scalar .i64, false⟩]
    (.guard (.wordUlt .i64 j bound)
      (.letOp remSq (.scalar .i64) (.mul .i64) [j, j] <|
       .letOp remNxt (.scalar .i64) (.add .i64) [remAcc, remSq] <|
       litWord remOne 1 <|
       .letOp remJ' (.scalar .i64) (.add .i64) [j, remOne] (.jmp 1 [remJ', remNxt]))
      (.ret remAcc))
    (.jp 0 [⟨i, "i", .scalar .i64, false⟩,
            ⟨a0, "a0", .scalar .i64, false⟩,
            ⟨a1, "a1", .scalar .i64, false⟩,
            ⟨a2, "a2", .scalar .i64, false⟩,
            ⟨a3, "a3", .scalar .i64, false⟩]
      (.guard (.wordUlt .i64 i hi4)
        (litWord c1 1 <|
         litWord c2 2 <|
         litWord c3 3 <|
         litWord c4 4 <|
         .letOp i1 (.scalar .i64) (.add .i64) [i, c1] <|
         .letOp i2 (.scalar .i64) (.add .i64) [i, c2] <|
         .letOp i3 (.scalar .i64) (.add .i64) [i, c3] <|
         .letOp i4 (.scalar .i64) (.add .i64) [i, c4] <|
         .letOp sq0 (.scalar .i64) (.mul .i64) [i, i] <|
         .letOp sq1 (.scalar .i64) (.mul .i64) [i1, i1] <|
         .letOp sq2 (.scalar .i64) (.mul .i64) [i2, i2] <|
         .letOp sq3 (.scalar .i64) (.mul .i64) [i3, i3] <|
         .letOp a0' (.scalar .i64) (.add .i64) [a0, sq0] <|
         .letOp a1' (.scalar .i64) (.add .i64) [a1, sq1] <|
         .letOp a2' (.scalar .i64) (.add .i64) [a2, sq2] <|
         .letOp a3' (.scalar .i64) (.add .i64) [a3, sq3] <|
         .jmp 0 [i4, a0', a1', a2', a3'])
        (.letOp s01 (.scalar .i64) (.add .i64) [a0, a1] <|
         .letOp s23 (.scalar .i64) (.add .i64) [a2, a3] <|
         .letOp tot (.scalar .i64) (.add .i64) [s01, s23] (.jmp 1 [i, tot])))
      (litWord z0 0 (litWord zInit init (.jmp 0 [z0, zInit, z0, z0, z0]))))

/-- Single-loop interleaved multi-accumulator `LNIR0` loop body for `.fusedMapReduce hi init .square .u64Add`
under `Schedule.kWay K`: emits 4-way interleaved accumulators (`[i, a0, a1, a2, a3]`) for `4 ≤ K`,
2-way interleaved accumulators (`[i, a0, a1]`) for `2 ≤ K < 4`, and `squareBody 0 hi init` for `K ≤ 1`. -/
def kWaySquareBody (K : Nat) (hi init : UInt64) : Code :=
  if 4 ≤ K then
    litWord 0 hi (kWaySquareBodyParam4 0 init)
  else if 2 ≤ K then
    litWord 0 hi (kWaySquareBodyParam2 0 init)
  else
    squareBody 0 hi init

/-- Closed constant-trip non-commutative affine scalar loop `for i = 0; i < hi; i += 1: v := a * v + b`. -/
def affineLoopStep (hi a b : UInt64) : Code :=
  litWord 2 hi <|
    .guard (.wordUlt .i64 0 2)
      (litWord 3 a <|
       .letOp 4 (.scalar .i64) (.mul .i64) [3, 1] <|
       litWord 5 b <|
       .letOp 6 (.scalar .i64) (.add .i64) [4, 5] <|
       litWord 7 1 <|
       .letOp 8 (.scalar .i64) (.add .i64) [0, 7] (.jmp 0 [8, 6]))
      (.ret 1)

def affineLoopBody (hi a b init : UInt64) : Code :=
  .jp 0 [⟨0, "i", .scalar .i64, false⟩, ⟨1, "v", .scalar .i64, false⟩]
    (affineLoopStep hi a b)
    (litWord 9 0 (litWord 10 init (.jmp 0 [9, 10])))

/-- Straight-line $O(1)$ collapsed body for `affineLoopBody hi a b init`, precomputing the $n$-fold
composition `(a, b)^hi` in $O(\log \text{hi})$ steps via `monoidBinPow AffineU64.comp ⟨1, 0⟩ ⟨a, b⟩ hi.toNat`. -/
def affineCollapsedBody (hi a b init : UInt64) : Code :=
  let stepPow := monoidBinPow AffineU64.comp ⟨1, 0⟩ ⟨a, b⟩ hi.toNat
  litWord 0 init <|
  litWord 1 stepPow.a <|
  .letOp 2 (.scalar .i64) (.mul .i64) [1, 0] <|
  litWord 3 stepPow.b <|
  .letOp 4 (.scalar .i64) (.add .i64) [2, 3] (.ret 4)

/-- Sequential square/add loop whose upper bound is the declaration's own runtime
parameter `bound`, not a closed literal. Locals start at `base := bound + 1`
(`i`, `acc`, `sq`, `nxt`, `one`, `i'`, `lo`, `z`) so they do not shadow `bound`
(ingested parameters start at 0). `icmp ult` is `GuardCond.wordUlt` of the index
against `bound`. `LNIR0.Code` is unchanged. -/
def squareBodyParam (bound : VarId) (init : UInt64) : Code :=
  let base := bound + 1
  let i : VarId := base
  let acc : VarId := base + 1
  let sq : VarId := base + 2
  let nxt : VarId := base + 3
  let one : VarId := base + 4
  let i' : VarId := base + 5
  let lo : VarId := base + 6
  let z : VarId := base + 7
  .jp 0 [⟨i, "i", .scalar .i64, false⟩, ⟨acc, "acc", .scalar .i64, false⟩]
    (.guard (.wordUlt .i64 i bound)
      (.letOp sq (.scalar .i64) (.mul .i64) [i, i] <|
       .letOp nxt (.scalar .i64) (.add .i64) [acc, sq] <|
       litWord one 1 <|
       .letOp i' (.scalar .i64) (.add .i64) [i, one] (.jmp 0 [i', nxt]))
      (.ret acc))
    (litWord lo 0 (litWord z init (.jmp 0 [lo, z])))

def ChunkDesc.body (d : ChunkDesc) : Code :=
  squareBody (UInt64.ofNat d.lo) (UInt64.ofNat d.hi) 0

def lowerSeqBody (n init : UInt64) : ScalarFn1 → ReduceOp → Option Code
  | .square, .u64Add => some (squareBody 0 n init)
  | _, _ => none

def descriptors (n w : Nat) : List ChunkDesc :=
  (chunkBounds n w).map fun b => ⟨b.1, b.2⟩

def chunkDescs (p : DataflowPlan) (facts : AlgebraicFacts) (s : Schedule) : List ChunkDesc :=
  match p, checked p facts s with
  | .fusedMapReduce n _ _ _, .parChunked w => descriptors n.toNat w
  | _, _ => []

def validChunk (d : ChunkDesc) : Bool := d.lo ≤ d.hi && d.hi < UInt64.size

/-- Only the square/add kernel has both an instruction proof and a partition
proof. A rejected request always returns the original caller's code. -/
def lowerChecked (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) : Lowered :=
  let fallback := Lowered.sequential (reify df (some p))
  if checkScheduleLegal p facts s = false then fallback
  else match p with
    | .fusedMapReduce n z f op =>
      match lowerSeqBody n z f op with
      | none => fallback
      | some body =>
        match s with
        | .seq => .sequential body
        | .kWay k => .sequential (kWaySquareBody k n z)
        | .parChunked w =>
          let ds := descriptors n.toNat w
          if w ≤ h.cpuCores && ds.all validChunk then .multicore body z ds else fallback
        | _ => fallback
    | _ => fallback

def loweredSeq? : Lowered → Option Code
  | .sequential c => some c
  | _ => none

def loweredBody : Lowered → Code
  | .sequential c | .multicore c .. | .simd c .. => c

/-- The only IR-01 production lowering: sequential `squareBodyParam` for a
zeta-normalized `UInt64` square/add range fold. The plan's domain is the
recognizer probe, not the emitted trip count: the loop compares the index
with `bound` (`icmp ult`), the declaration's own parameter. Parallel chunking
is not emitted. Anything other than `fusedMapReduce _ _ .square .u64Add` at
`.seq` returns `none`. -/
def lowerCheckedSeq? (df : Code) (p : DataflowPlan) (bound : VarId)
    (facts : AlgebraicFacts := {}) : Option Code :=
  match p with
  | .fusedMapReduce _ init .square .u64Add =>
    if checkScheduleLegal p facts .seq = false then none
    else
      let body := squareBodyParam bound init
      if body == df then none else some body
  | _ => none

def emitsVector : Lowered → Bool
  | .simd _ v => !v.instrs.isEmpty
  | _ => false

end LeanNative.Dataflow
