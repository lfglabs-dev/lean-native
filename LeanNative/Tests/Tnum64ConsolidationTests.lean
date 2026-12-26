import Lean.Elab.Command
import LeanNative.Proofs.AxiomCone
import LeanNative.Proofs.Passes.Tnum64Proofs
import LeanNative.Proofs.Passes.CongruenceDagProofs
import LeanNative.Proofs.Passes.WordPeepholePass
import LeanNative.Transform.DagLand
import LeanNative.Driver.Optimize

/-!
# Multi-Subsystem `Tnum64` Consolidation & Mutant Suite (`LeanNative.Tests.Tnum64ConsolidationTests`)

Verifies the unified multi-width `LeanNative.Analysis.Tnum64` KnownBits / DemandedBits foundation
across three existing compiler subsystems (`AiPcc`, `WordPeephole`, and `CongruenceDag`/`DagLand`),
certificate `simp` regression coverage (`(x + y) - y = x`), and transitive axiom-cone hygiene:
1. `AiPcc` bitwise/shift delegation through `Tnum64` (`ofTnum_mem_iff`, `tnumOr` known-1 mask clear).
2. `WordPeephole` multi-width KnownBits constant collapse, redundant-mask elimination, non-constant
   disjoint `band` zeroing, `bor` subsumption, non-constant shift-zero elimination, 1-hop `notMask`
   complement tracking, `demanded_or_drop_right` / `demanded_xor_drop_right` pruning, and `minVal`
   known-nonzero `select` folding.
3. `CongruenceDag` / `DagLand` linear `O(|V|)` `dagTnumTable` guard discharge across widths (including
   24-round diamond `x ^= x << 13` cone, `.i8` full-mask `x & 0xff`, and `.i64` `(x & -1) & -1`).
4. Positive + negative boundary witnesses and `AxiomCone.auditCone` check.
-/

namespace LeanNative.Tests.Tnum64ConsolidationTests

open LeanNative.Analysis
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.TargetIR
open LeanNative.Transform
open LeanNative.Transform.CongruenceDag
open LeanNative.Transform.DagLand
open LeanNative.Proofs.Passes.Tnum64Proofs

-- 1. AiPcc Tnum64 delegation & precision fix: known-1 bit clears unknown mask bit.
#guard (tnumOr ⟨1, 0⟩ ⟨0, 1⟩).mask.testBit 0 == false
#guard ((Tnum64.ofConst 1#64).or ⟨0#64, 1#64⟩) == ⟨1#64, 0#64⟩
#guard (tnumAnd ⟨0xff, 0xf0⟩ ⟨0x0f, 0x00⟩) == ⟨0x0f, 0x00⟩
#guard (tnumShr ⟨0xff00, 0x00ff⟩ 8) == ⟨0xff, 0x00⟩

-- 2. WordPeephole multi-width KnownBits, DemandedBits, notMask & minVal rewrites.
private def mkDecl (s : ScalarTy) (body : Code) : Decl :=
  { name := "f"
    params := [{ id := 0, ty := .scalar s }, { id := 1, ty := .scalar s }]
    retTy := .scalar s
    body := body }

-- (a) Multi-hop constant collapse: `v_5 = (x &&& 3) >>> 2` has `Tnum64 = ⟨0, 0⟩`, so `y + v_5 ⟶ copy y`.
private def collapseZeroUseDecl : Decl :=
  mkDecl .i64
    (.letLit 2 (.scalar .i64) (.word .i64 3#64)
      (.letOp 3 (.scalar .i64) (.band .i64) [0, 2]
        (.letLit 4 (.scalar .i64) (.word .i64 2#64)
          (.letOp 5 (.scalar .i64) (.lshr .i64) [3, 4]
            (.letOp 6 (.scalar .i64) (.add .i64) [1, 5] (.ret 6))))))

private def hasCopyFrom (v : VarId) : Code → Bool
  | .letLit _ _ _ k => hasCopyFrom v k
  | .letOp _ _ .copy [src] k => src == v || hasCopyFrom v k
  | .letOp _ _ _ _ k => hasCopyFrom v k
  | _ => false

private def hasZeroLitAt (dst : VarId) : Code → Bool
  | .letLit d _ (.word _ 0#64) k => d == dst || hasZeroLitAt dst k
  | .letLit _ _ _ k | .letOp _ _ _ _ k => hasZeroLitAt dst k
  | _ => false

private def hasBandArgs (lhs rhs : VarId) : Code → Bool
  | .letOp _ _ (.band _) [a, b] k => (a == lhs && b == rhs) || hasBandArgs lhs rhs k
  | .letLit _ _ _ k | .letOp _ _ _ _ k => hasBandArgs lhs rhs k
  | _ => false

#guard hasCopyFrom 1 (WordPeephole.runDecl collapseZeroUseDecl).body

-- (b) Redundant mask after right shift on `.i8` (`(x >>> 5) &&& 7 ⟶ copy (x >>> 5)`)
--     and negative boundary (`(x >>> 4) &&& 7` has `maxVal = 15`, must NOT become `copy`).
private def i8RedundantMask (sh : BitVec 64) : Decl :=
  mkDecl .i8
    (.letLit 2 (.scalar .i8) (.word .i8 sh)
      (.letOp 3 (.scalar .i8) (.lshr .i8) [0, 2]
        (.letLit 4 (.scalar .i8) (.word .i8 7#64)
          (.letOp 5 (.scalar .i8) (.band .i8) [3, 4] (.ret 5)))))

#guard hasCopyFrom 3 (WordPeephole.runDecl (i8RedundantMask 5#64)).body
#guard !hasCopyFrom 3 (WordPeephole.runDecl (i8RedundantMask 4#64)).body

-- (c) Non-constant disjoint `band`: `(x &&& 0xf0) &&& (y >>> 60) ⟶ 0` on `.i64`.
private def nonConstDisjointBand : Decl :=
  mkDecl .i64
    (.letLit 2 (.scalar .i64) (.word .i64 0xf0#64)
      (.letOp 3 (.scalar .i64) (.band .i64) [0, 2]
        (.letLit 4 (.scalar .i64) (.word .i64 60#64)
          (.letOp 5 (.scalar .i64) (.lshr .i64) [1, 4]
            (.letOp 6 (.scalar .i64) (.band .i64) [3, 5] (.ret 6))))))

#guard hasZeroLitAt 6 (WordPeephole.runDecl nonConstDisjointBand).body

-- (d) Known-ones `bor` subsumption: `(x ||| 0x10) ||| (y &&& 0x10) ⟶ copy (x ||| 0x10)`.
private def borSubsumedDecl : Decl :=
  mkDecl .i64
    (.letLit 2 (.scalar .i64) (.word .i64 0x10#64)
      (.letOp 3 (.scalar .i64) (.bor .i64) [0, 2]
        (.letOp 4 (.scalar .i64) (.band .i64) [1, 2]
          (.letOp 5 (.scalar .i64) (.bor .i64) [3, 4] (.ret 5)))))

#guard hasCopyFrom 3 (WordPeephole.runDecl borSubsumedDecl).body

-- (e) Non-constant shift-zero elimination: `x <<< (y <<< 6) ⟶ copy x` on `.i64`.
private def nonConstShiftZeroDecl : Decl :=
  mkDecl .i64
    (.letLit 2 (.scalar .i64) (.word .i64 6#64)
      (.letOp 3 (.scalar .i64) (.shl .i64) [1, 2]
        (.letOp 4 (.scalar .i64) (.shl .i64) [0, 3] (.ret 4))))

#guard hasCopyFrom 0 (WordPeephole.runDecl nonConstShiftZeroDecl).body

-- (f) 1-hop `Tnum64.notMask` through `.not`: `(~~~(x ||| 3)) &&& 3 ⟶ 0`.
private def notMaskDisjointDecl : Decl :=
  mkDecl .i64
    (.letLit 2 (.scalar .i64) (.word .i64 3#64)
      (.letOp 3 (.scalar .i64) (.bor .i64) [0, 2]
        (.letOp 4 (.scalar .i64) (.not .i64) [3]
          (.letOp 5 (.scalar .i64) (.band .i64) [4, 2] (.ret 5)))))

#guard hasZeroLitAt 5 (WordPeephole.runDecl notMaskDisjointDecl).body

-- (g) DemandedBits pruning under `&&& 0xff`: `(x ||| (y <<< 8)) &&& 0xff ⟶ x &&& 0xff`
--     and `(x ^^^ (y <<< 8)) &&& 0xff ⟶ x &&& 0xff`.
private def demandedOrDecl : Decl :=
  mkDecl .i64
    (.letLit 2 (.scalar .i64) (.word .i64 8#64)
      (.letOp 3 (.scalar .i64) (.shl .i64) [1, 2]
        (.letOp 4 (.scalar .i64) (.bor .i64) [0, 3]
          (.letLit 5 (.scalar .i64) (.word .i64 0xff#64)
            (.letOp 6 (.scalar .i64) (.band .i64) [4, 5] (.ret 6))))))

private def demandedXorDecl : Decl :=
  mkDecl .i64
    (.letLit 2 (.scalar .i64) (.word .i64 8#64)
      (.letOp 3 (.scalar .i64) (.shl .i64) [1, 2]
        (.letOp 4 (.scalar .i64) (.bxor .i64) [0, 3]
          (.letLit 5 (.scalar .i64) (.word .i64 0xff#64)
            (.letOp 6 (.scalar .i64) (.band .i64) [4, 5] (.ret 6))))))

#guard hasBandArgs 0 5 (WordPeephole.runDecl demandedOrDecl).body
#guard hasBandArgs 0 5 (WordPeephole.runDecl demandedXorDecl).body

-- (h) Known-nonzero `Tnum64.minVal > 0` `.select` folding: `select (x ||| 1) y x ⟶ copy y`.
private def minValSelectDecl : Decl :=
  mkDecl .i64
    (.letLit 2 (.scalar .i64) (.word .i64 1#64)
      (.letOp 3 (.scalar .i64) (.bor .i64) [0, 2]
        (.letOp 4 (.scalar .i64) (.select .i64) [3, 1, 0] (.ret 4))))

#guard hasCopyFrom 1 (WordPeephole.runDecl minValSelectDecl).body

-- 3. CongruenceDag / DagLand linear `O(|V|)` `dagTnumTable` & full-mask preservation.
-- At `.i16`, `y >>> 12` has `maxVal = 15 < 16` (`shiftLt` discharged), whereas `y >>> 11` has `31` (rejected).
private def i16ShiftDag (k : BitVec 64) : Dag :=
  ⟨.i16, #[⟨.var 0, 0, 0⟩, ⟨.const k, 0, 0⟩, ⟨.lshr, 0, 1⟩]⟩

#guard dischargeCtx (i16ShiftDag 12#64) (.shiftLt 2) == true
#guard dischargeCtx (i16ShiftDag 11#64) (.shiftLt 2) == false

-- Full-width `.band` preservation: `x & 0xff` at `.i8` discharges `bitsLt 2 256`,
-- and `(x & -1) & -1` at `.i64` lands through `DagLand.landWith`.
private def i8FullMaskDag : Dag :=
  ⟨.i8, #[⟨.var 0, 0, 0⟩, ⟨.const 0xff#64, 0, 0⟩, ⟨.band, 0, 1⟩]⟩

#guard bitsUpper i8FullMaskDag 2 == some 255
#guard dischargeCtx i8FullMaskDag (.bitsLt 2 256) == true

private def i64DoubleAllOnesCode : Code :=
  .letLit 1 (.scalar .i64) (.word .i64 (~~~0#64))
    (.letOp 2 (.scalar .i64) (.band .i64) [0, 1]
      (.letOp 3 (.scalar .i64) (.band .i64) [2, 1] (.ret 3)))

#guard (landWith produce true i64DoubleAllOnesCode).landed
#guard (landWith produce true i64DoubleAllOnesCode).certified

-- `((a & 7) | (b & 8)) & 15 ⟶ (a & 7) | (b & 8)` certified and landed through `DagLand.landWith`.
private def dagOrBandLowmask : Code :=
  .letLit 2 (.scalar .i64) (.word .i64 7#64)
    (.letOp 3 (.scalar .i64) (.band .i64) [0, 2]
      (.letLit 4 (.scalar .i64) (.word .i64 8#64)
        (.letOp 5 (.scalar .i64) (.band .i64) [1, 4]
          (.letOp 6 (.scalar .i64) (.bor .i64) [3, 5]
            (.letLit 7 (.scalar .i64) (.word .i64 15#64)
              (.letOp 8 (.scalar .i64) (.band .i64) [6, 7] (.ret 8)))))))

#guard (landWith produce true dagOrBandLowmask).landed
#guard (landWith produce true dagOrBandLowmask).certified

-- 24-round `x ^= x << 13` diamond cone followed by `((x & 7) & 15)`: linear `O(|V|)` DP (would take 2^24 steps without memoization).
private def mkDiamondXorCode : Nat → VarId → VarId → Code
  | 0, cur, _ =>
    let v7 := cur + 1
    let m7 := cur + 2
    let v15 := cur + 3
    let out := cur + 4
    .letLit v7 (.scalar .i64) (.word .i64 7#64)
      (.letOp m7 (.scalar .i64) (.band .i64) [cur, v7]
        (.letLit v15 (.scalar .i64) (.word .i64 15#64)
          (.letOp out (.scalar .i64) (.band .i64) [m7, v15] (.ret out))))
  | r + 1, cur, c13 =>
    let sh := cur + 1
    let nx := cur + 2
    .letOp sh (.scalar .i64) (.shl .i64) [cur, c13]
      (.letOp nx (.scalar .i64) (.bxor .i64) [cur, sh]
        (mkDiamondXorCode r nx c13))

private def diamond24Code : Code :=
  .letLit 1 (.scalar .i64) (.word .i64 13#64) (mkDiamondXorCode 24 0 1)

#guard (landWith produce true diamond24Code).landed
#guard (landWith produce true diamond24Code).certified

-- 4. Certificate `simp` regression witness: `(x + y) - y = x` and `(x - y) + y = x` close under `Optimize.certBitVecSimpLemmas`.
private theorem cert_add_sub_cancel_witness (x y : BitVec 64) :
    (x + y) - y = x ∧ (x - y) + y = x := by
  constructor
  · simp only [BitVec.add_zero, BitVec.add_assoc, BitVec.sub_eq_add_neg, BitVec.add_right_neg]
  · simp only [BitVec.add_zero, BitVec.add_assoc, BitVec.sub_eq_add_neg, BitVec.add_left_neg]

#guard (LeanNative.Driver.Optimize.containsSection
  LeanNative.Driver.Optimize.certBitVecSimpLemmas "BitVec.add_right_neg")

-- 5. Two-sided negative mutant checks & transitive axiom-cone audit.
example : ¬ (Tnum64.topMask 0xff#64).mem 0x100#64 := topMask_unclamped_refuted

def auditedTnum64Roots : List Lean.Name :=
  [ ``mem_wf
  , ``ofTnum_wf
  , ``ofTnum_mem_iff
  , ``mem_toTnum
  , ``toTnum_mem_of_ofNat
  , ``ofConst_mem
  , ``topMask_mem
  , ``clamp_mem
  , ``and_mem
  , ``or_mem
  , ``xor_mem
  , ``notMask_mem
  , ``shlConst_mem
  , ``lshrConst_mem
  , ``isConst_sound
  , ``toNat_le_maxVal
  , ``minVal_le_toNat
  , ``and_eq_zero_of_disjoint
  , ``and_eq_left_of_covers
  , ``or_eq_left_of_subsumed
  , ``or_eq_wmask_of_saturates
  , ``demanded_or_drop_right
  , ``demanded_xor_drop_right
  , ``naiveOr_not_wf_and_empty
  , ``topMask_unclamped_refuted
  , ``LeanNative.Proofs.Passes.tnumAnd_sound
  , ``LeanNative.Proofs.Passes.tnumOr_sound
  , ``LeanNative.Proofs.Passes.tnumXor_sound
  , ``LeanNative.Proofs.Passes.tnumShl_sound
  , ``LeanNative.Proofs.Passes.tnumShr_sound
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.dagTnum_mem
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.bitsUpper_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.lookupTnum_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.rewriteOp_sound
  , ``LeanNative.Proofs.Passes.WordPeepholePass.wordPeephole_passSound ]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let vs := LeanNative.Proofs.auditCone env auditedTnum64Roots
  unless vs.isEmpty do
    throwError "[Tnum64ConsolidationTests] transitive axiom/flag cone violation: {vs}"

end LeanNative.Tests.Tnum64ConsolidationTests
