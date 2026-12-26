import Lean.Elab.Command
import LeanNative.Proofs.AxiomCone
import LeanNative.Proofs.Passes.Tnum64Proofs
import LeanNative.Proofs.Passes.CongruenceDagProofs
import LeanNative.Proofs.Passes.WordPeepholePass
import LeanNative.Transform.DagLand

/-!
# Multi-Subsystem `Tnum64` Consolidation & Mutant Suite (`LeanNative.Tests.Tnum64ConsolidationTests`)

Verifies the unified multi-width `LeanNative.Analysis.Tnum64` KnownBits / DemandedBits foundation
across three existing compiler subsystems (`AiPcc`, `WordPeephole`, and `CongruenceDag`/`DagLand`)
plus transitive axiom-cone hygiene:
1. `AiPcc` precision fix (`tnumOr` clears known-1 bits from the unknown mask) + `Tnum64 → Tnum` bridge.
2. `WordPeephole` multi-width (`.i8`, `.i64`) KnownBits constant collapse, redundant-mask elimination,
   non-constant disjoint `band` zeroing, `bor` subsumption, and non-constant shift-zero elimination.
3. `CongruenceDag` / `DagLand` deep `dagTnum` `dischargeCtx` (`lshr`, `bor` of `band`s, multi-width `.i16`).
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

-- 1. AiPcc.tnumOr precision fix: known-1 bit clears unknown mask bit.
#guard (tnumOr ⟨1, 0⟩ ⟨0, 1⟩).mask.testBit 0 == false
#guard ((Tnum64.ofConst 1#64).or ⟨0#64, 1#64⟩) == ⟨1#64, 0#64⟩

-- 2. WordPeephole multi-width KnownBits & non-constant rewrites.
private def mkDecl (s : ScalarTy) (body : Code) : Decl :=
  { name := "f"
    params := [{ id := 0, ty := .scalar s }, { id := 1, ty := .scalar s }]
    retTy := .scalar s
    body := body }

-- (a) Multi-hop constant collapse: `(x &&& 3) >>> 2 ⟶ 0` on `.i64`.
private def collapseZeroDecl : Decl :=
  mkDecl .i64
    (.letLit 2 (.scalar .i64) (.word .i64 3#64)
      (.letOp 3 (.scalar .i64) (.band .i64) [0, 2]
        (.letLit 4 (.scalar .i64) (.word .i64 2#64)
          (.letOp 5 (.scalar .i64) (.lshr .i64) [3, 4] (.ret 5)))))

-- Wait: `lshr` step sees `ta` with `maxVal = 3`, then binds `.tnum` with `⟨0, 0⟩`, so a subsequent use folds to 0!
private def collapseZeroUseDecl : Decl :=
  mkDecl .i64
    (.letLit 2 (.scalar .i64) (.word .i64 3#64)
      (.letOp 3 (.scalar .i64) (.band .i64) [0, 2]
        (.letLit 4 (.scalar .i64) (.word .i64 2#64)
          (.letOp 5 (.scalar .i64) (.lshr .i64) [3, 4]
            (.letOp 6 (.scalar .i64) (.add .i64) [1, 5] (.ret 6))))))

private def hasCopyFrom (v : VarId) : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ (.band _) _ k | .letOp _ _ (.bor _) _ k
  | .letOp _ _ (.lshr _) _ k | .letOp _ _ (.shl _) _ k => hasCopyFrom v k
  | .letOp _ _ .copy [src] _ => src == v
  | _ => false

private def hasZeroLitAt (dst : VarId) : Code → Bool
  | .letLit d _ (.word _ 0#64) k => d == dst || hasZeroLitAt dst k
  | .letLit _ _ _ k | .letOp _ _ _ _ k => hasZeroLitAt dst k
  | _ => false

-- `v_5 = (x &&& 3) >>> 2` has `Tnum64 = ⟨0, 0⟩`, so `y + v_5 ⟶ copy y`!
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

-- 3. CongruenceDag / DagLand deep `dagTnum` guard discharge across widths.
-- At `.i16`, `y >>> 12` has `maxVal = 15 < 16` (`shiftLt` discharged), whereas `y >>> 11` has `31` (rejected).
private def i16ShiftDag (k : BitVec 64) : Dag :=
  ⟨.i16, #[⟨.var 0, 0, 0⟩, ⟨.const k, 0, 0⟩, ⟨.lshr, 0, 1⟩]⟩

#guard dischargeCtx (i16ShiftDag 12#64) (.shiftLt 2) == true
#guard dischargeCtx (i16ShiftDag 11#64) (.shiftLt 2) == false

-- `((a & 7) | (b & 8)) & 15 ⟶ (a & 7) | (b & 8)` certified and landed through `DagLand.landWith`!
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

-- 4. Two-sided negative mutant checks & transitive axiom-cone audit.
example : ¬ (Tnum64.topMask 0xff#64).mem 0x100#64 := topMask_unclamped_refuted

def auditedTnum64Roots : List Lean.Name :=
  [ ``mem_wf
  , ``mem_toTnum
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
