import Lean.Elab.Command
import LeanNative.Proofs.AxiomCone
import LeanNative.Driver.BuildExe
import LeanNative.Transform.WordAlg
import LeanNative.Transform.WordPeephole
import LeanNative.Transform.CongruenceDag
import LeanNative.Transform.Pipeline
import LeanNative.Transform.Decision.Pipeline
import LeanNative.Transform.Eligible.Pipeline
import LeanNative.Dataflow.SegmentScan
import LeanNative.Dataflow.DomainPrune
import LeanNative.Dataflow.F2Affine
import LeanNative.Dataflow.TreeCatamorphism
import LeanNative.Proofs.Passes.WordAlgRules
import LeanNative.Proofs.Passes.WordPeepholeRules2
import LeanNative.Proofs.Passes.CongruenceDagProofs
import LeanNative.Proofs.Dataflow.SegmentScanSoundness
import LeanNative.Proofs.Dataflow.DomainPruneSoundness
import LeanNative.Proofs.Dataflow.F2AffineSoundness
import LeanNative.Proofs.Dataflow.TreeCatamorphismSoundness

/-!
# Wave 11: Single Algebra Island (`WordAlg`), Homomorphism Lifting, Domain Pruning, `𝔽₂^64` Operators & Catamorphisms
(`LeanNative.Tests.Wave11AlgebraTests`)
-/

namespace LeanNative.Tests.Wave11AlgebraTests

open Lean
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Dataflow
open LeanNative.Driver.BuildExe

-- 1. Live `WordPeephole` multi-width Frobenius xorshift involution cancellation (`i8`, `i16`, `i32`, `i64`):
--    `y := x ⊕ (x ≪ k); z := y ⊕ (y ≪ k)` rewrites the final `.bxor` binding (`dst = 5`) to `.copy [0]`
--    (leaving the 3 preceding single-use shift/XOR bindings dead for downstream LLVM DCE)
--    whenever `2 * k ≥ s.bits`, and is strictly REFUSED when `2 * k < s.bits` (`k = 3` on `i8`, `k = 31` on `i64`).
private def mkXorshiftTwiceDecl (name : String) (s : ScalarTy) (isRight : Bool) (k : Nat) : Decl :=
  let ty := LNIRType.scalar s
  let shOp := if isRight then PrimOp.lshr s else PrimOp.shl s
  { name
    params := [{ id := 0, ty }]
    retTy := ty
    body :=
      .letLit 1 ty (.word s (BitVec.ofNat 64 k)) <|
      .letOp 2 ty shOp [0, 1] <|
      .letOp 3 ty (.bxor s) [0, 2] <|
      .letOp 4 ty shOp [3, 1] <|
      .letOp 5 ty (.bxor s) [3, 4] <|
      .ret 5 }

#guard
  let casesOk : List (ScalarTy × Bool × Nat) :=
    [(.i8, false, 4), (.i8, true, 5), (.i16, false, 8), (.i32, true, 17),
     (.i64, false, 32), (.i64, true, 45), (.usize, false, 33)]
  casesOk.all fun (s, isR, k) =>
    let d := mkXorshiftTwiceDecl "frobOk" s isR k
    let (mOpt, stages) := Decision.optimizeWith true { moduleName := "W11Frob", decls := [d] }
    let body' := mOpt.decls.head!.body
    let wpSites := (stages.find? (·.pass == "word-peephole")).map (·.sites) |>.getD []
    Eligible.hit (fun | .letOp 5 _ .copy [0] _ => true | _ => false) body' &&
    !Eligible.hit (fun | .letOp 5 _ (.bxor _) _ _ => true | _ => false) body' &&
    wpSites.any (fun r => r.decl == "frobOk" && r.site == 5 && r.why?.isNone)

#guard
  let casesRefused : List (ScalarTy × Bool × Nat) :=
    [(.i8, false, 3), (.i16, true, 7), (.i32, false, 15), (.i64, false, 31)]
  casesRefused.all fun (s, isR, k) =>
    let d := mkXorshiftTwiceDecl "frobRefused" s isR k
    let mOpt := optimizeModuleCore { moduleName := "W11FrobNo", decls := [d] }
    let body' := mOpt.decls.head!.body
    Eligible.hit (fun | .letOp 5 _ (.bxor _) _ _ => true | _ => false) body' &&
    !Eligible.hit (fun | .letOp 5 _ .copy _ _ => true | _ => false) body'

-- 2. `CongruenceDag` unified on `WordAlg.WOp`: `DagStep.xor_zero` accepted at `.eqExact`.
#guard
  let dag := LeanNative.Proofs.Passes.CongruenceDagProofs.xorZeroDag
  CongruenceDag.checkDagTrace dag [] [.xor_zero 2] .eqExact 2 0 == true

-- 3. `SegmentScan`: `O(n²) -> O(n)` Kadane signed maximum subarray (`TropMaxInt`), balanced tree
--    `SegmentSchedule.parallelSummary 4`, `canonicalFold` tree reduction, and `pairPrefixScan` bilinear prefix lifting.
#guard
  let xs : List Int := [-2, 1, -3, 4, -1, 2, 1, -5, 4]
  let allNeg : List Int := [-8, -3, -5]
  let tropXs := xs.map fun v => TropMaxInt.mk (some v)
  kadaneLinear xs == some 6 &&
  kadaneParallelSummary xs == some 6 &&
  (execSegmentRaw (checkedSegmentSchedule (.parallelSummary 4)) tropXs).val == some 6 &&
  (canonicalFold SegSummary.combine SegSummary.empty 4 4 (tropXs.map SegSummary.singleton)).total.val == some 6 &&
  kadaneLinear allNeg == some (-3) &&
  kadaneLinear [] == none &&
  pairPrefixScan (S := Nat) (fun x => x) (fun y => y + 1) [2, 3, 5] ==
    upperPairsSpec (S := Nat) (fun x => x) (fun y => y + 1) [2, 3, 5]

-- 4. `DomainPrune`: `O(n) -> O(log n)` costed threshold bisection, monotone filter-map-reduce, and
--    `O(n) -> O(√n)` involutive divisor-pair folding across squares, primes, and composites.
#guard
  let p : Nat → Bool := fun i => decide (731 ≤ i)
  let (idx, probes) := bisectFirstTrueCosted 0 1024 p
  idx == 731 &&
  probes <= Nat.log2 1024 + 1 &&
  monotoneCountTrue 0 1024 p == 1024 - 731 &&
  monotoneFilterMapReduce 0 128 (fun i => decide (90 ≤ i)) (fun i => UInt64.ofNat (i * 3 + 1)) .u64Add 5 ==
    linearFilterMapReduce 0 128 (fun i => decide (90 ≤ i)) (fun i => UInt64.ofNat (i * 3 + 1)) .u64Add 5 &&
  [0, 1, 6, 9, 28, 36, 97, 100].all fun n =>
    sigma1Sqrt n == sigma1Linear n && sigma0Sqrt n == sigma0Linear n

-- 5. `F2Affine`: `BitMat64` / `F2Aff64` `O(log k)` powering, `clmulFold` 4-block `F2StreamPlan`
--    modulo `X^64 ⊕ 0x1B`, and `F2LinearStep.chainIsIdentity` involution / rotation cycle checks.
#guard
  let R : F2Word := 0x1B#64
  let stepPoly : F2Word := 0x02#64 -- multiplication by X mod (X^64 + 0x1B)
  let A := BitMat64.ofLinear (clmulFold R stepPoly)
  let stream : F2Stream := { state := A, input := BitMat64.id, bias := 0xA5#64 }
  -- In F_2[X]/(X^64 + R), A^k is multiplication by X^k (exact via clmulFold for k <= 4)
  let plan4 : F2StreamPlan :=
    { width := 4
      jump := .polynomial R (1#64 <<< 4)
      lanes :=
        [ .polynomial R (1#64 <<< 3)
        , .polynomial R (1#64 <<< 2)
        , .polynomial R (1#64 <<< 1)
        , .polynomial R 1#64 ] }
  let inputs : List F2Word :=
    [0x123456789ABCDEF0#64, 0xFEDCBA9876543210#64, 0x0F1E2D3C4B5A6978#64,
     0x8796A5B4C3D2E1F0#64, 0xCAFEBABEDEADBEEF#64]
  checkF2StreamPlan stream plan4 == true &&
  execF2StreamRaw stream (checkedF2StreamPlan stream plan4) 0x13579BDF2468ACE0#64 inputs ==
    stream.run 0x13579BDF2468ACE0#64 inputs &&
  stream.jumpConst 19 0xCAFEBABEDEADBEEF#64 0x13579BDF2468ACE0#64 ==
    stream.run 0x13579BDF2468ACE0#64 (List.replicate 19 0xCAFEBABEDEADBEEF#64) &&
  F2LinearStep.chainIsIdentity [.xorshiftLeft 37, .xorshiftLeft 37] == true &&
  F2LinearStep.chainIsIdentity [.xorshiftRight 41, .xorshiftRight 41] == true &&
  F2LinearStep.chainIsIdentity [.rotl 16, .rotl 16, .rotl 16, .rotl 16] == true &&
  F2LinearStep.chainIsIdentity [.xorshiftLeft 16, .xorshiftLeft 16] == false &&
  F2AffineStep.chainIsIdentity
    [.xorConst 0x9E3779B97F4A7C15#64, .linear (.xorshiftLeft 37),
     .linear (.xorshiftLeft 37), .xorConst 0x9E3779B97F4A7C15#64] == true

-- 6. `TreeCatamorphism` & `StreamPair`: single-pass AVL balance & weighted depth zygomorphisms,
--    multi-consumer `StreamPair` 4-way product `K`-way superscalar execution, and mismatched-identity rejection.
#guard
  let tBal : TreeCata.AlgTree Nat Unit :=
    .node () (.node () (.leaf 3) (.leaf 5)) (.node () (.leaf 7) (.leaf 11))
  let tSkew : TreeCata.AlgTree Nat Unit :=
    .node () (.node () (.node () (.leaf 1) (.leaf 2)) (.leaf 3)) (.leaf 4)
  let sp : StreamPair := .pairMapReduce 37 10 0 .square .index .u64Add .u64Xor
  let spBadId : StreamPair := .pairMapReduce 2 0 0 .index .index .u64Add .u64Add
  let spFilt : StreamPair :=
    .pairFilterMapReduce 16 0 0 (fun x => x % 2 == 0) (fun x => x % 3 == 0) .square .index .u64Add .u64Xor
  TreeCata.heightAndBalanced tBal == (2, true) &&
  TreeCata.heightAndBalanced tSkew == (3, false) &&
  TreeCata.weightAndDepthCost tBal == (TreeCata.treeWeight tBal, TreeCata.weightedDepthSpec tBal) &&
  execPairRaw sp (checkedPairSchedule sp ReduceOp.commEvidence (.fusedKWay 4 0 0)) ==
    evalStreamPair sp &&
  execPairRaw spBadId (.fusedKWay 2 1 1) == (4, 4) &&
  execPairRaw spBadId (checkedPairSchedule spBadId ReduceOp.commEvidence (.fusedKWay 2 1 1)) ==
    (1, 1) &&
  execPairRaw spFilt (checkedPairSchedule spFilt ReduceOp.commEvidence (.fusedKWay 4 0 0)) ==
    evalStreamPair spFilt

-- 7. End-to-end native `buildExecutable (.hybrid)` probe verifying live `WordPeephole` Frobenius
--    xorshift cancellation on ingested Lean `UInt64` and `UInt32` code + exact binary execution.
private def wave11ExecSrc : String :=
"@[noinline] def frob64Left (x : UInt64) : UInt64 :=
  let y := x ^^^ (x <<< 37)
  y ^^^ (y <<< 37)

@[noinline] def frob32Right (x : UInt32) : UInt32 :=
  let y := x ^^^ (x >>> 19)
  y ^^^ (y >>> 19)

def main : IO Unit := do
  let a := frob64Left (0xCAFEBABEDEADBEEF : UInt64)
  let b := frob32Right (0x89ABCDEF : UInt32)
  IO.println s!\"{a},{b}\"
"

private def lastBxorDst? : Code → Option VarId
  | .letOp dst _ (.bxor _) _ k => (lastBxorDst? k).orElse (fun _ => some dst)
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k | .jp _ _ _ k => lastBxorDst? k
  | _ => none

open Lean Elab Command in
run_cmd liftTermElabM do
  let dir ← IO.FS.createTempDir
  try
    let file := dir / "Wave11ExecProbe.lean"
    let bin := dir / "wave11_exec_probe"
    IO.FS.writeFile file wave11ExecSrc
    withElaboratedFile file.toString `Wave11ExecProbe do
      let accepted ← acceptedCopies
      let (mRaw, _, _) ← IngestValidate.ingestValidatedModule (loops := accepted)
      let (mOpt, stages) := Decision.optimizeWith true mRaw
      let wpSites := (stages.find? (·.pass == "word-peephole")).map (·.sites) |>.getD []
      for sym in ["l_frob64Left", "l_frob32Right"] do
        let some dRaw := mRaw.findDecl? sym
          | throwError s!"missing raw {sym}"
        let some finalDst := lastBxorDst? dRaw.body
          | throwError s!"expected raw {sym} to end with .bxor, got {repr dRaw.body}"
        let some d := mOpt.findDecl? sym
          | throwError s!"missing {sym} in {mOpt.decls.map (·.name)}"
        unless Eligible.hit (fun | .letOp dst _ .copy [0] _ => dst == finalDst | _ => false) d.body && !Decl.exactEq dRaw d do
          throwError s!"expected {sym} final .bxor dst {finalDst} to fold to copy [0], got {repr d.body}"
        unless wpSites.any (fun r => r.decl == sym && r.site == finalDst && r.why?.isNone) do
          throwError s!"expected Applied word-peephole Decision at site {finalDst} on {sym}"
    let (nativeMod, _, _) ← buildExecutable file.toString bin.toString .hybrid (ltoMode := "off")
    for sym in ["l_frob64Left", "l_frob32Right"] do
      unless (nativeMod.findDecl? sym).isSome do
        throwError s!"expected {sym} to compile natively, got {nativeMod.decls.map (·.name)}"
    let out ← IO.Process.output { cmd := bin.toString }
    unless out.exitCode == 0 do
      throwError s!"wave11_exec_probe exited with {out.exitCode}: {out.stderr}"
    let want := s!"{(0xCAFEBABEDEADBEEF : UInt64)},{(0x89ABCDEF : UInt32)}\n"
    unless out.stdout == want do
      throwError s!"unexpected wave11_exec_probe stdout: got {repr out.stdout}, want {repr want}"
  finally
    IO.FS.removeDirAll dir

-- 8. Pure-kernel transitive axiom cone check on Wave 11 root theorems (`0 sorry`, `0 bv_decide`, `0 native_decide`).
private def wave11AuditedRoots : List Name :=
  [ ``LeanNative.Proofs.Passes.WordAlgRules.wop_rightUnit_clamp_sound
  , ``LeanNative.Proofs.Passes.WordAlgRules.wop_selfLaw_copy_sound
  , ``LeanNative.Proofs.Passes.WordAlgRules.wop_selfLaw_zero_sound
  , ``LeanNative.Proofs.Passes.WordAlgRules.frobenius_xorshiftLeft_clamp_inv
  , ``LeanNative.Proofs.Passes.WordAlgRules.frobenius_xorshiftRight_clamp_inv
  , ``LeanNative.Proofs.Passes.WordAlgRules.false_goal_frobenius_subHalfWidth_i8_refuted
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.matchXorshiftCancel_sound
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.xor_zero_exact
  , ``LeanNative.Dataflow.SegSummary.monoidLaw
  , ``LeanNative.Dataflow.segmentScan_eq_allSegmentsSpec
  , ``LeanNative.Dataflow.pairPrefixScan_eq_upperPairsSpec
  , ``LeanNative.Dataflow.segSummary_canonicalFold_eq_allSegmentsSpec
  , ``LeanNative.Dataflow.kadaneLinear_sound
  , ``LeanNative.Dataflow.checkedSegmentSchedule_raw_sound
  , ``LeanNative.Dataflow.bisectFirstTrue_eq_linearFirstTrue
  , ``LeanNative.Dataflow.monotoneCountTrue_eq_linearCountTrue
  , ``LeanNative.Dataflow.bisectFirstTrueCosted_probes_le
  , ``LeanNative.Dataflow.monotoneFilterMapReduce_sound
  , ``LeanNative.Dataflow.divisorFoldSqrt_eq_divisorFoldLinear
  , ``LeanNative.Dataflow.checkedDivisorSchedule_raw_sound
  , ``LeanNative.Dataflow.BitMat64.iter_eq_binPow
  , ``LeanNative.Dataflow.F2Aff64.iter_eq_binPow
  , ``LeanNative.Dataflow.clmulFold_linear
  , ``LeanNative.Dataflow.F2Stream.run_closed
  , ``LeanNative.Dataflow.F2Stream.jumpConst_sound
  , ``LeanNative.Dataflow.checkedF2StreamPlan_raw_sound
  , ``LeanNative.Dataflow.F2LinearStep.chainIsIdentity_sound
  , ``LeanNative.Dataflow.F2LinearStep.ofMaskedLNIR64Xorshift_eval
  , ``LeanNative.Dataflow.F2LinearStep.wordAlg_i64_frobenius_bridge
  , ``LeanNative.Dataflow.F2AffineStep.chainIsIdentity_sound
  , ``LeanNative.Dataflow.fusePair_sound
  , ``LeanNative.Dataflow.checkedPairSchedule_raw_sound
  , ``LeanNative.Dataflow.false_goal_pairKWay_mismatchedIdentity_refuted
  , ``LeanNative.Dataflow.TreeCata.cata_mapTree
  , ``LeanNative.Dataflow.TreeCata.cata_banana_split
  , ``LeanNative.Dataflow.TreeCata.cata_zygo
  , ``LeanNative.Dataflow.TreeCata.para_eq_zygo
  , ``LeanNative.Dataflow.TreeCata.checkedTreeBalanceSchedule_raw_sound ]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let vs := LeanNative.Proofs.auditCone env wave11AuditedRoots
  unless vs.isEmpty do
    throwError m!"[Wave11AlgebraTests] transitive cone violation: {LeanNative.Proofs.renderConeViolations vs}"

end LeanNative.Tests.Wave11AlgebraTests
