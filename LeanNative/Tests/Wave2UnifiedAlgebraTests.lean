import Lean.Elab.Command
import LeanNative.Proofs.AxiomCone
import LeanNative.Dataflow.Lower
import LeanNative.Transform.Pipeline
import LeanNative.Backend.LLVMLower
import LeanNative.Proofs.Dataflow.LowerProofs
import LeanNative.Proofs.Dataflow.UnifiedAlgebraSoundness
import LeanNative.Proofs.Passes.KWayLoopReassocProofs

/-!
# Wave 2: Unified Monoid / Semiring Algebra, Superscalar `K`-Way Splitting & `Loop.K` Strip-Mining
(`LeanNative.Tests.Wave2UnifiedAlgebraTests`)

Executable, differential, and transitive `AxiomCone` verification for Wave 2:
1. Superscalar `K`-way interleaved accumulator splitting (`kWayLanes`, `proposeKWayLanes`,
   `checkedKWay`, `execKWay`, `execKWayRaw`, `Schedule.kWay` in `synthesize` and `lowerChecked`)
   across `K ∈ {2, 4, 8}` and odd/non-multiple trip counts (`n ∈ {0, 1, 17, 137}`), plus fail-closed
   fallback (`K = 1`) on `candK = 0`, non-associative `.u64Sub`, and `.custom`.
2. `O(log n)` `monoidBinPow` and closed-form affine loop collapsing (`affineLoop_eq_binPow`) on
   non-commutative `AffineU64` (`v ↦ a * v + b`).
3. `Loop.K` Consumer #2: `K.stripMine` + `lowerStripMined` (`K ∈ {2, 4, 8}`) and `K`-way strided
   `Loop.loop` register reductions across `.i16`, `.i32`, `.i64` (`add`, `xor`, `or_`, `and_`).
4. Certified `O(L³ log n)` matrix-power recurrences over `GF2` (period-7 LFSR `x³ + x² + 1` at
   `n = 70`), `TropMin` (shortest-path recurrence at `n = 50`), and `TropMax` (critical-path
   recurrence at `n = 50`), plus forged-matrix rejection.
5. Transitive `AxiomCone.auditCone` verification across all Wave 2 theorems and `FALSE_GOAL` mutants.
-/

namespace LeanNative.Tests.Wave2UnifiedAlgebraTests

open LeanNative.Dataflow
open LeanNative.Backend.TargetIR

-- 1. Superscalar `K`-way strided accumulator splitting (`K ∈ {2, 4, 8}`, `n ∈ {0, 1, 17, 137}`, `candK = 0`, `.custom`).
private def testTerm (i : Nat) : UInt64 :=
  UInt64.ofNat (i * i * 17 + 5 * i + 3)

private def customNonComm : ReduceOp := .custom ⟨fun acc x => acc * 3 + x⟩

#guard checkedKWay 137 .u64Add {} 0 == 1
#guard checkedKWay 137 .u64Add {} 4 == 4
#guard checkedKWay 137 .u64Xor {} 8 == 8
#guard checkedKWay 137 .u64Sub {} 4 == 1
#guard checkedKWay 137 customNonComm {} 4 == 1
#guard checkedKWay 3 .u64Add {} 8 == 1

-- `proposeKWayLanes`, `synthesize` -> `Schedule.kWay`, `execute`, and `Dataflow.Lower.lowerChecked`:
private def zen5SingleThreadSimd4 : HardwareProfile := { cpuCores := 1, simdLanes := 4 }
private def zen5SingleThreadSimd8 : HardwareProfile := { cpuCores := 1, simdLanes := 8 }

#guard proposeKWayLanes zen5SingleThreadSimd4 137 == 4
#guard proposeKWayLanes zen5SingleThreadSimd8 137 == 8
#guard proposeKWayLanes zen5SingleThreadSimd4 10 == 1
#guard synthesize (.fusedMapReduce 137 5 .square .u64Add) zen5SingleThreadSimd4 == .kWay 4
#guard synthesize (.fusedMapReduce 137 5 .square .u64Xor) zen5SingleThreadSimd8 == .kWay 8
#guard synthesize (.fusedMapReduce 137 5 .square .u64Sub) zen5SingleThreadSimd4 == .seq
#guard synthesize (.fusedMapReduce 137 5 .square customNonComm) zen5SingleThreadSimd4 == .seq
#guard match execute (.fusedMapReduce 137 5 .square .u64Add) {} (.kWay 4),
             evalPlan (.fusedMapReduce 137 5 .square .u64Add) with
  | .scalar a, .scalar b => a == b
  | _, _ => false
#guard match lowerChecked (.ret 0) (.fusedMapReduce 17 5 .square .u64Add) {} zen5SingleThreadSimd4 (.kWay 4) with
  | .sequential (.ret 0) => false
  | .sequential _ => true
  | _ => false

-- Structural single-loop interleaved multi-accumulator check: `kWaySquareBody 4 17 5` emits
-- ONE 5-parameter superscalar loop `jp 0 [i, a0, a1, a2, a3]` + ONE 2-parameter remainder `jp 1 [j, acc]`.
private def countJPs : Nat → LeanNative.IR.LNIR0.Code → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, .jp jid ps body rest => (jid, ps.length) :: (countJPs fuel body ++ countJPs fuel rest)
  | fuel + 1, .letLit _ _ _ k | fuel + 1, .letOp _ _ _ _ k | fuel + 1, .alloc _ _ _ _ k
  | fuel + 1, .reuse _ _ _ _ _ k | fuel + 1, .rcInc _ _ k | fuel + 1, .rcDec _ _ k
  | fuel + 1, .call _ _ _ _ k => countJPs fuel k
  | fuel + 1, .guard _ f r => countJPs fuel f ++ countJPs fuel r
  | fuel + 1, .cases _ alts d =>
    (alts.flatMap fun
      | .ctorAlt _ _ _ b | .litAlt _ b => countJPs fuel b) ++
    (match d with | some b => countJPs fuel b | none => [])
  | _, .ret _ | _, .jmp _ _ | _, .unreachable => []

#guard countJPs 128 (kWaySquareBody 4 17 5) == [(1, 2), (0, 5)]
#guard countJPs 128 (kWaySquareBody 2 17 5) == [(1, 2), (0, 3)]

-- End-to-end live `BuildExe` `Transform.optimizeModule` (`KWayLoopReassoc`) + `LLVMLower.lowerDeclChecked`:
private def sampleParamSquareMod : LeanNative.IR.LNIR0.Module :=
  { moduleName := "kway_param_demo"
  , decls := [{ name := "sumSqParam"
              , params := [⟨0, "n", .scalar .i64, false⟩]
              , retTy := .scalar .i64
              , body := squareBodyParam 0 0 }] }

private def sampleClosedSquareMod (hi : UInt64) : LeanNative.IR.LNIR0.Module :=
  { moduleName := "kway_closed_demo"
  , decls := [{ name := "sumSqClosed"
              , params := []
              , retTy := .scalar .i64
              , body := squareBody 0 hi 5 }] }

private def sampleAffineLoopMod (hi : UInt64) : LeanNative.IR.LNIR0.Module :=
  { moduleName := "affine_binpow_demo"
  , decls := [{ name := "lcgLoop"
              , params := []
              , retTy := .scalar .i64
              , body := affineLoopBody hi 6364136223846793005 1442695040888963407 12345 }] }

-- Positive firing + verified LLVM lowering on `squareBodyParam`, `squareBody 0 17 5`, and `affineLoopBody 257`:
#guard
  let (mOpt, recs) := LeanNative.Transform.optimizeModule sampleParamSquareMod
  recs.any (fun r => r.passName == "kway-loop-reassoc" && r.changed) &&
  match mOpt.findDecl? "sumSqParam" with
  | some d =>
    countJPs 128 d.body == [(1, 2), (0, 5)] &&
    (LeanNative.Backend.LLVMLower.lowerDeclChecked d .x86_64).isSome
  | none => false

#guard
  let (mOpt, recs) := LeanNative.Transform.optimizeModule (sampleClosedSquareMod 17)
  recs.any (fun r => r.passName == "kway-loop-reassoc" && r.changed) &&
  match mOpt.findDecl? "sumSqClosed" with
  | some d =>
    countJPs 128 d.body == [(1, 2), (0, 5)] &&
    (LeanNative.Backend.LLVMLower.lowerDeclChecked d .x86_64).isSome
  | none => false

#guard
  let (mOpt, recs) := LeanNative.Transform.optimizeModule (sampleAffineLoopMod 257)
  recs.any (fun r => r.passName == "kway-loop-reassoc" && r.changed) &&
  match mOpt.findDecl? "lcgLoop" with
  | some d =>
    countJPs 128 d.body == [] &&
    (LeanNative.Backend.LLVMLower.lowerDeclChecked d .x86_64).isSome
  | none => false

-- Negative profitability guards: `< 4` trips for `squareBody` and `< 2` trips for `affineLoopBody` do NOT fire.
#guard
  let (_, recs) := LeanNative.Transform.optimizeModule (sampleClosedSquareMod 3)
  recs.all (fun r => r.passName != "kway-loop-reassoc" || !r.changed)

#guard
  let (_, recs) := LeanNative.Transform.optimizeModule (sampleAffineLoopMod 1)
  recs.all (fun r => r.passName != "kway-loop-reassoc" || !r.changed)

#guard execKWay .u64Add {} (checkedKWay 0 .u64Add {} 4) 0 99 testTerm ==
  ((List.range 0).map testTerm).foldl ReduceOp.u64Add.eval 99
#guard execKWay .u64Add {} (checkedKWay 1 .u64Add {} 4) 1 99 testTerm ==
  ((List.range 1).map testTerm).foldl ReduceOp.u64Add.eval 99
#guard execKWay .u64Add {} (checkedKWay 137 .u64Add {} 2) 137 42 testTerm ==
  ((List.range 137).map testTerm).foldl ReduceOp.u64Add.eval 42
#guard execKWay .u64Add {} (checkedKWay 137 .u64Add {} 4) 137 42 testTerm ==
  ((List.range 137).map testTerm).foldl ReduceOp.u64Add.eval 42
#guard execKWay .u64Xor {} (checkedKWay 137 .u64Xor {} 8) 137 0xdeadbeef testTerm ==
  ((List.range 137).map testTerm).foldl ReduceOp.u64Xor.eval 0xdeadbeef
#guard execKWay .u64Mul {} (checkedKWay 17 .u64Mul {} 4) 17 7 testTerm ==
  ((List.range 17).map testTerm).foldl ReduceOp.u64Mul.eval 7

-- 2. Non-commutative `AffineU64` `O(log n)` loop collapsing (`v ↦ 6364136223846793005 * v + 1442695040888963407`).
private def lcgStep : AffineU64 := ⟨6364136223846793005, 1442695040888963407⟩

#guard Nat.repeat (evalAffine lcgStep) 257 12345 ==
  evalAffine (monoidBinPow AffineU64.comp ⟨1, 0⟩ lcgStep 257) 12345

-- 3. `Loop.K` Consumer #2: `K.stripMine` + `lowerStripMined` (`K ∈ {2, 4, 8}`) and `K`-way strided
--    `Loop.loop` register accumulation across `.i16`, `.i32`, `.i64` and `add`, `xor`, `or_`, `and_`.
private def checkLoopKWay (w : IntWidth) (op : LeanNative.Loop.BinOp) (idVal seed : BitVec w.bits)
    (K N : Nat) : Bool :=
  let term (i : Nat) : BitVec w.bits := BitVec.ofNat w.bits (i * 313 + 19)
  let s0 : LeanNative.Loop.St := ({} : LeanNative.Loop.St).setVar (.int w, 0) seed
  let seqRes := (LeanNative.Loop.loop (loopAccStep w 0 op term) 1 N 0 s0).vars.get (.int w, 0)
  let laneFinal (r : Nat) : BitVec w.bits :=
    (LeanNative.Loop.loop (loopAccStep w 0 op term) K (laneTrips N K r) r
      (s0.setVar (.int w, 0) idVal)).vars.get (.int w, 0)
  let kWayRes := op.eval seed (((List.range K).map laneFinal).foldl op.eval idVal)
  kWayRes == seqRes

#guard checkLoopKWay .i16 .add 0#16 77#16 2 95
#guard checkLoopKWay .i16 .xor 0#16 0xBEEF#16 4 95
#guard checkLoopKWay .i32 .add 0#32 77#32 2 95
#guard checkLoopKWay .i32 .add 0#32 77#32 4 95
#guard checkLoopKWay .i32 .or_ 0#32 0x1020#32 8 95
#guard checkLoopKWay .i64 .add 0#64 999#64 4 95
#guard checkLoopKWay .i64 .xor 0#64 0xCAFEBABE#64 8 95
#guard checkLoopKWay .i64 .and_ (BitVec.allOnes 64) 0xFFFFFFFFFFFF7FFF#64 4 17

private def sampleStripMineKernel : LeanNative.Loop.K :=
  { name := "sum_strip_demo"
  , params := [.word .i64]
  , body :=
      .for_ 1 (.lit 0#64) (.lit 37#64) (.lit 1#64)
        (.set .i64 0 (.bin .add (.var 0) (.bin .mul (.var 1) (.var 1))))
  , out := .word .i64 (.var 0) }

#guard [2, 4, 8].all fun K =>
  let sm := sampleStripMineKernel.stripMine K
  let fnOrig := LeanNative.Loop.lower sampleStripMineKernel
  let fnSm := LeanNative.Loop.lowerStripMined K sampleStripMineKernel
  sm.denote [.word .i64 10#64] == sampleStripMineKernel.denote [.word .i64 10#64] &&
  sm.inBounds [.word .i64 10#64] == true &&
  fnSm.blocks.length > fnOrig.blocks.length

-- Nested loop bounded-expansion & zero-remainder regression guards:
private def countForLoops : LeanNative.Loop.Stmt → Nat
  | .for_ _ _ _ _ body => 1 + countForLoops body
  | .seq a b | .ite _ a b => countForLoops a + countForLoops b
  | .alloc _ _ body | .while_ _ _ body => countForLoops body
  | _ => 0

private def mkNestedFor (depth : Nat) (hi : BitVec 64) : LeanNative.Loop.Stmt :=
  (List.range depth).foldl
    (fun inner k => .for_ (k + 1) (.lit 0#64) (.lit hi) (.lit 1#64) inner)
    (.set .i64 0 (.bin .add (.var 0) (.lit 1#64)))

-- (a) Divisible 8-deep loop (`0..4`, `factor = 4`): omits empty remainders (`2 * 8 = 16` loops, linear `O(d)`, vs `765` unguarded).
private def nestedDiv8Kernel : LeanNative.Loop.K :=
  { name := "nested_div8", params := [.word .i64], body := mkNestedFor 8 4#64, out := .word .i64 (.var 0) }

#guard countForLoops (nestedDiv8Kernel.stripMine 4).body == 16
#guard (LeanNative.Loop.lowerStripMined 4 nestedDiv8Kernel).blocks.length <= 70
#guard (nestedDiv8Kernel.stripMine 4).denote [.word .i64 0#64] ==
  nestedDiv8Kernel.denote [.word .i64 0#64]

-- (b) Non-divisible 6-deep loop (`0..5`, `factor = 4`): innermost-only remainder (`5 + 3 = 8` loops, linear `O(d)`).
private def nestedNonDiv8Kernel : LeanNative.Loop.K :=
  { name := "nested_nondiv8", params := [.word .i64], body := mkNestedFor 6 5#64, out := .word .i64 (.var 0) }

#guard countForLoops (nestedNonDiv8Kernel.stripMine 4).body == 8
#guard (LeanNative.Loop.lowerStripMined 4 nestedNonDiv8Kernel).blocks.length <= 40
#guard (nestedNonDiv8Kernel.stripMine 4).denote [.word .i64 0#64] ==
  nestedNonDiv8Kernel.denote [.word .i64 0#64]

-- 4. `GF(2)` LFSR, `TropMin` shortest-path, and `TropMax` critical-path certified `O(L³ log n)` recurrences.
-- Order-3 LFSR `x³ + x² + 1` has primitive period `2³ - 1 = 7`: `a(70) == a(0) == true`.
#guard (checkedRec lfsrRec (some (solveRec lfsrRec))).isSome
#guard execRec lfsrRec (checkedRec lfsrRec (some (solveRec lfsrRec))) 70 == ⟨true⟩
#guard execRec lfsrRec (checkedRec lfsrRec (some (solveRec lfsrRec))) 70 == lfsrRec.seqTerm 70

-- Forged `GF(2)` matrix is rejected by `checkedRec` and falls back cleanly.
private def forgedLfsr : RecProposal GF2 := ⟨3, [[⟨false⟩, ⟨false⟩, ⟨true⟩], [⟨true⟩, ⟨false⟩, ⟨false⟩], [⟨false⟩, ⟨true⟩, ⟨false⟩]], [⟨true⟩, ⟨false⟩, ⟨false⟩]⟩
#guard (checkedRec lfsrRec (some forgedLfsr)).isNone

-- Tropical `min-plus` shortest-path (`d(n+2) = min(1 + d(n+1), 3 + d(n))`, `d(0)=0, d(1)=2` -> `d(50) = 51`).
#guard (checkedRec tropMinPathRec (some (solveRec tropMinPathRec))).isSome
#guard execRec tropMinPathRec (checkedRec tropMinPathRec (some (solveRec tropMinPathRec))) 50 == ⟨some 51⟩
#guard execRec tropMinPathRec (checkedRec tropMinPathRec (some (solveRec tropMinPathRec))) 50 ==
  tropMinPathRec.seqTerm 50

-- Tropical `max-plus` critical-path (`c(n+2) = max(2 + c(n+1), 5 + c(n))`, `c(0)=0, c(1)=3` -> `c(50) = 125`).
#guard (checkedRec tropMaxCritRec (some (solveRec tropMaxCritRec))).isSome
#guard execRec tropMaxCritRec (checkedRec tropMaxCritRec (some (solveRec tropMaxCritRec))) 50 == ⟨some 125⟩
#guard execRec tropMaxCritRec (checkedRec tropMaxCritRec (some (solveRec tropMaxCritRec))) 50 ==
  tropMaxCritRec.seqTerm 50

-- 5. Transitive `AxiomCone.auditCone` check on all Wave 2 theorems & `FALSE_GOAL` refutations.
def auditedWave2Roots : List Lean.Name :=
  [ ``addCommLaw
  , ``mulCommLaw
  , ``xorCommLaw
  , ``bandCommLaw
  , ``borCommLaw
  , ``CommUserMonoid.commLaw
  , ``stridedLane_eq_laneFold
  , ``kWayLanes_sound
  , ``kWaySquareBodyParam2_omni
  , ``kWaySquareBodyParam4_omni
  , ``kWaySquareBodyParam4Sound
  , ``kWaySquareBodySound
  , ``affineCollapsedBody_omni
  , ``affineCollapsedBodySound
  , ``lowerChecked_kWay_preserves
  , ``checkedKWay_sound
  , ``checkedKWay_raw_sound
  , ``checkedKWay_accepts
  , ``monoidPowSeq_add
  , ``monoidBinPow_eq_powSeq
  , ``evalAffine_id
  , ``evalAffine_comp
  , ``affineLoop_eq_binPow
  , ``loop_add
  , ``loop_stripMine
  , ``loopBinOp_add_commLaw
  , ``loopBinOp_xor_commLaw
  , ``loopBinOp_or_commLaw
  , ``loopBinOp_and_commLaw
  , ``loopAcc_strided_get
  , ``loop_kWayBitVec_sound
  , ``stmt_stripMine_equiv
  , ``k_stripMine_denote_eq
  , ``k_stripMine_check
  , ``lowerStripMined_exec
  , ``LeanNative.Proofs.Passes.KWayLoopReassocProofs.squareBodyParam_refine
  , ``LeanNative.Proofs.Passes.KWayLoopReassocProofs.squareBodyClosed_refine
  , ``LeanNative.Proofs.Passes.KWayLoopReassocProofs.affineLoopClosed_refine
  , ``LeanNative.Proofs.Passes.KWayLoopReassocProofs.kwayLoopReassoc_passSound
  , ``lfsrRec_checked_sound
  , ``tropMinPathRec_checked_sound
  , ``tropMaxCritRec_checked_sound
  , ``false_goal_wrapping_u8_minPlus_not_distrib
  , ``false_goal_maxPlus_zero_identity_refuted
  , ``false_goal_nonComm_kWayLanes_refuted
  , ``false_goal_unchecked_kWayRaw_refuted ]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let vs := LeanNative.Proofs.auditCone env auditedWave2Roots
  unless vs.isEmpty do
    throwError "[Wave2UnifiedAlgebraTests] transitive axiom/flag cone violation: {vs}"

end LeanNative.Tests.Wave2UnifiedAlgebraTests
