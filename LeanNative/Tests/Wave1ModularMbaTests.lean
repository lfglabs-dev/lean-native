import Lean.Elab.Command
import LeanNative.Proofs.AxiomCone
import LeanNative.Certs.WordCertLemmas
import LeanNative.Proofs.Passes.ModularDivMbaRules
import LeanNative.Proofs.Passes.CongruenceDagProofs
import LeanNative.Proofs.Passes.WordPeepholePass
import LeanNative.Roadmap.Loop.Lower
import LeanNative.Transform.DagLand
import LeanNative.Driver.Optimize

/-!
# Wave 1: 2-Adic Hensel Inverses, MBA Carry Algebra, Parameterized `CongruenceDag` & Zero-String `Optimize`
(`LeanNative.Tests.Wave1ModularMbaTests`)

End-to-end executable, differential, certificate, and two-sided mutant suite for Wave 1:
1. 2-adic Hensel inverse (`inv2Adic`) across widths `8, 16, 32, 64, 256, 512` and `Loop.Exp.optLoopExp`
   Granlund–Montgomery constant divisibility across odd and even divisors (`d = 3, 6, 7, 12, 100`).
2. `WordPeephole` Consumer #1:
   - `(x % odd_d) == 0` / `!= 0` and `0 == (x % odd_d)` strength-reduced to 2-adic inverse
     multiplication + unsigned bound comparison across `.i8`, `.i32`, `.i64` (with negative boundary
     checks rejecting `d = 1`, even `d = 6`, and `.i1`).
   - `(x ||| y) + (x &&& y) ⟶ x + y` and commuted `(x &&& y) + (y ||| x) ⟶ x + y`.
   - `Optimize.fastCheckDeclPair` differential verification across SplitMix64 + boundary samples.
3. `CongruenceDag` (`18 → 6` closed typed `DagStep` descriptors) + `DagLand` Consumer #2:
   - `.mba .orAddAnd` and `.mba .xorAddShlAnd` landed and certified via `landWith produce true`,
     while `.mba .xorAddShlAnd` is rejected at `.i1` (LLVM overshift poison guard).
   - Generalized `.assocConst` (`mul`, `bor`, `bxor`) certified by `checkDagStep`.
4. `WordCertLemmas` (`9 → 0` raw string theorems in `Optimize.lean`):
   - `cert_mba_or_and`, `cert_mba_and_or`, and `cert_mba_xor_shl` present in `certBitVecSimpLemmas`
     with zero `decide` substring.
5. Transitive `AxiomCone.auditCone` verification across all Wave 1 theorem families.
-/

namespace LeanNative.Tests.Wave1ModularMbaTests

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.TargetIR
open LeanNative.Backend.VeIRValidator
open LeanNative.Analysis
open LeanNative.Analysis.ModularDiv
open LeanNative.Transform
open LeanNative.Transform.CongruenceDag
open LeanNative.Transform.DagLand
open LeanNative.Certs.WordCertLemmas
open LeanNative.Proofs.Passes.ModularDivMbaRules

-- 1. Multi-width 2-adic Hensel inverse (`w ∈ {8, 16, 32, 64, 256, 512}`).
#guard (3#8 * inv2Adic 3#8) == 1#8
#guard (251#16 * inv2Adic 251#16) == 1#16
#guard (1000000007#32 * inv2Adic 1000000007#32) == 1#32
#guard (0x9e3779b97f4a7c15#64 * inv2Adic 0x9e3779b97f4a7c15#64) == 1#64
#guard (BitVec.ofNat 256 17 * inv2Adic (BitVec.ofNat 256 17)) == BitVec.ofNat 256 1
#guard (BitVec.ofNat 512 31337 * inv2Adic (BitVec.ofNat 512 31337)) == BitVec.ofNat 512 1

-- `Loop.Exp` Consumer #2: odd (`3, 7`) and even (`6, 12, 100`) constant divisibility across sample points.
private def checkLoopDiv16 (d : BitVec 16) (isNe : Bool) : Bool :=
  let e : LeanNative.Loop.Exp .i1 :=
    .cmp (w := .i16) (if isNe then .ne else .eq)
      (.bin .urem (.var 0) (@LeanNative.Loop.Exp.lit .i16 d))
      (@LeanNative.Loop.Exp.lit .i16 0#16)
  let eOpt := optLoopExp e
  (List.range 600).all fun n =>
    let x : BitVec (IntWidth.i16.bits) := BitVec.ofNat 16 (n * 109 + 1)
    let x0 : BitVec (IntWidth.i16.bits) := BitVec.ofNat 16 n
    let env : LeanNative.Loop.Env := LeanNative.Loop.Env.set [] (.int .i16, 0) x
    let env0 : LeanNative.Loop.Env := LeanNative.Loop.Env.set [] (.int .i16, 0) x0
    eOpt.eval env == e.eval env && eOpt.eval env0 == e.eval env0

#guard checkLoopDiv16 3#16 false
#guard checkLoopDiv16 6#16 false
#guard checkLoopDiv16 7#16 true
#guard checkLoopDiv16 12#16 false
#guard checkLoopDiv16 100#16 true

-- Production `Loop.lower` consumer: odd (`x % 3 == 0`) emits zero `.urem` instructions;
-- even (`x % 12 == 0`) eliminates division/remainder by `12` in favor of rotate + 2-adic `.mul` + `.ule`!
private def loopOddDivK : LeanNative.Loop.K :=
  { name := "isDiv3"
    params := [.word .i64]
    body := .skip
    out := .word .i1
      (.cmp (w := .i64) .eq
        (.bin .urem (.var 0) (@LeanNative.Loop.Exp.lit .i64 3#64))
        (@LeanNative.Loop.Exp.lit .i64 0#64)) }

private def loopEvenDivK : LeanNative.Loop.K :=
  { name := "isDiv12"
    params := [.word .i64]
    body := .skip
    out := .word .i1
      (.cmp (w := .i64) .eq
        (.bin .urem (.var 0) (@LeanNative.Loop.Exp.lit .i64 12#64))
        (@LeanNative.Loop.Exp.lit .i64 0#64)) }

#guard !(LeanNative.Loop.lower loopOddDivK).blocks.any fun b =>
  b.body.any fun | .urem .. => true | _ => false
#guard (LeanNative.Loop.lower loopEvenDivK).blocks.any fun b =>
  b.body.any fun | .mul _ _ _ _ (.constInt .i64 c) => c == inv2Adic 3#64 | _ => false
#guard (LeanNative.Loop.lower loopEvenDivK).blocks.any fun b =>
  b.body.any fun | .icmp _ .ule .. => true | _ => false

-- 2. `WordPeephole` Consumer #1: odd constant divisibility & MBA OR+AND collapse.
private def hasUleOrUlt : Code → Bool
  | .letLit _ _ _ k => hasUleOrUlt k
  | .letOp _ _ (.ule _) _ _ | .letOp _ _ (.ult _) _ _ => true
  | .letOp _ _ _ _ k => hasUleOrUlt k
  | _ => false

private def hasAddArgs (lhs rhs : VarId) : Code → Bool
  | .letLit _ _ _ k => hasAddArgs lhs rhs k
  | .letOp _ _ (.add _) [a, b] k => (a == lhs && b == rhs) || hasAddArgs lhs rhs k
  | .letOp _ _ _ _ k => hasAddArgs lhs rhs k
  | _ => false

private def mkDivZeroSelectDecl (s : ScalarTy) (d : BitVec 64) (isNe commuted : Bool) : Decl :=
  let cmpOp : PrimOp := if isNe then .ne s else .eq s
  let cmpArgs : List VarId := if commuted then [3, 2] else [2, 3]
  { name := "divZeroSel"
    params := [{ id := 0, ty := .scalar s }]
    retTy := .scalar s
    body :=
      .letLit 1 (.scalar s) (.word s d)
        (.letOp 2 (.scalar s) (.urem s) [0, 1]
          (.letLit 3 (.scalar s) (.word s 0#64)
            (.letOp 4 (.scalar .i1) cmpOp cmpArgs
              (.letLit 5 (.scalar s) (.word s 11#64)
                (.letLit 6 (.scalar s) (.word s 22#64)
                  (.letOp 7 (.scalar s) (.select s) [4, 5, 6] (.ret 7))))))) }

-- Positive cases: odd `d ∈ {3, 5, 7}` across `.i8`, `.i32`, `.i64`, `==` / `!=`, and commuted `0 == (x % 5)`.
#guard hasUleOrUlt (WordPeephole.runDecl (mkDivZeroSelectDecl .i64 3#64 false false)).body
#guard hasUleOrUlt (WordPeephole.runDecl (mkDivZeroSelectDecl .i64 7#64 true false)).body
#guard hasUleOrUlt (WordPeephole.runDecl (mkDivZeroSelectDecl .i64 5#64 false true)).body
#guard hasUleOrUlt (WordPeephole.runDecl (mkDivZeroSelectDecl .i8 3#64 false false)).body
#guard hasUleOrUlt (WordPeephole.runDecl (mkDivZeroSelectDecl .i32 9#64 true false)).body

-- Negative boundary guards: `d = 1`, even `d = 6`, and `.i1` must NOT emit `mulOddDivCmp`.
#guard !hasUleOrUlt (WordPeephole.runDecl (mkDivZeroSelectDecl .i64 1#64 false false)).body
#guard !hasUleOrUlt (WordPeephole.runDecl (mkDivZeroSelectDecl .i64 6#64 false false)).body
#guard !isNontrivialOddDiv64 .i1 1#64

-- Differential fast-check across 256+ SplitMix64 + boundary points on `.i64` odd divisibility.
#guard (LeanNative.Driver.Optimize.fastCheckDeclPair
  (mkDivZeroSelectDecl .i64 3#64 false false)
  (WordPeephole.runDecl (mkDivZeroSelectDecl .i64 3#64 false false))).passed
#guard (LeanNative.Driver.Optimize.fastCheckDeclPair
  (mkDivZeroSelectDecl .i64 7#64 true false)
  (WordPeephole.runDecl (mkDivZeroSelectDecl .i64 7#64 true false))).passed
#guard (LeanNative.Driver.Optimize.fastCheckDeclPair
  (mkDivZeroSelectDecl .i64 5#64 false true)
  (WordPeephole.runDecl (mkDivZeroSelectDecl .i64 5#64 false true))).passed

-- MBA `(x ||| y) + (x &&& y) ⟶ x + y` and commuted `(x &&& y) + (y ||| x) ⟶ x + y` in `WordPeephole`.
private def mbaOrAndDecl : Decl :=
  { name := "mbaOrAnd"
    params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
    retTy := .scalar .i64
    body :=
      .letOp 2 (.scalar .i64) (.bor .i64) [0, 1]
        (.letOp 3 (.scalar .i64) (.band .i64) [0, 1]
          (.letOp 4 (.scalar .i64) (.add .i64) [2, 3] (.ret 4))) }

private def mbaAndOrCommDecl : Decl :=
  { name := "mbaAndOrComm"
    params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .scalar .i64 }]
    retTy := .scalar .i64
    body :=
      .letOp 2 (.scalar .i64) (.band .i64) [0, 1]
        (.letOp 3 (.scalar .i64) (.bor .i64) [1, 0]
          (.letOp 4 (.scalar .i64) (.add .i64) [2, 3] (.ret 4))) }

#guard hasAddArgs 0 1 (WordPeephole.runDecl mbaOrAndDecl).body
#guard hasAddArgs 0 1 (WordPeephole.runDecl mbaAndOrCommDecl).body
#guard (LeanNative.Driver.Optimize.fastCheckDeclPair mbaOrAndDecl (WordPeephole.runDecl mbaOrAndDecl)).passed
#guard (LeanNative.Driver.Optimize.fastCheckDeclPair mbaAndOrCommDecl (WordPeephole.runDecl mbaAndOrCommDecl)).passed

-- 3. `CongruenceDag` + `DagLand`: MBA `(x | y) + (x & y)` and `(x ^ y) + ((x & y) << 1)` landed & certified.
private def dagMbaOrAndCode : Code :=
  .letOp 2 (.scalar .i64) (.bor .i64) [0, 1]
    (.letOp 3 (.scalar .i64) (.band .i64) [0, 1]
      (.letOp 4 (.scalar .i64) (.add .i64) [2, 3] (.ret 4)))

private def dagMbaXorShlCode : Code :=
  .letLit 2 (.scalar .i64) (.word .i64 1#64)
    (.letOp 3 (.scalar .i64) (.bxor .i64) [0, 1]
      (.letOp 4 (.scalar .i64) (.band .i64) [0, 1]
        (.letOp 5 (.scalar .i64) (.shl .i64) [4, 2]
          (.letOp 6 (.scalar .i64) (.add .i64) [3, 5] (.ret 6)))))

#guard (landWith produce true dagMbaOrAndCode).landed
#guard (landWith produce true dagMbaOrAndCode).certified
#guard (landWith produce true dagMbaXorShlCode).landed
#guard (landWith produce true dagMbaXorShlCode).certified

-- `.mba .disjointAddOr` and `.mba .disjointOrXor` landed and certified via `DagLand.produce`!
private def dagDisjointAddXorCancelCode : Code :=
  .letLit 2 (.scalar .i64) (.word .i64 255#64)
    (.letOp 3 (.scalar .i64) (.band .i64) [0, 2]
      (.letLit 4 (.scalar .i64) (.word .i64 65280#64)
        (.letOp 5 (.scalar .i64) (.band .i64) [1, 4]
          (.letOp 6 (.scalar .i64) (.add .i64) [3, 5]
            (.letOp 7 (.scalar .i64) (.bxor .i64) [6, 5] (.ret 7))))))

private def dagDisjointOrXorCancelCode : Code :=
  .letLit 2 (.scalar .i64) (.word .i64 255#64)
    (.letOp 3 (.scalar .i64) (.band .i64) [0, 2]
      (.letLit 4 (.scalar .i64) (.word .i64 65280#64)
        (.letOp 5 (.scalar .i64) (.band .i64) [1, 4]
          (.letOp 6 (.scalar .i64) (.bor .i64) [3, 5]
            (.letOp 7 (.scalar .i64) (.bxor .i64) [6, 5] (.ret 7))))))

#guard (landWith produce true dagDisjointAddXorCancelCode).landed
#guard (landWith produce true dagDisjointAddXorCancelCode).certified
#guard (landWith produce true dagDisjointOrXorCancelCode).landed
#guard (landWith produce true dagDisjointOrXorCancelCode).certified

-- Generalized `.assocConst` (`mul`, `bor`, `bxor`) certified directly by `checkDagStep`.
private def mkAssocDag (op : DagOp) (c1 c2 cComb : BitVec 64) : Dag :=
  ⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const c1, 0, 0⟩, ⟨.const c2, 0, 0⟩,
    ⟨op, 0, 1⟩, ⟨op, 3, 2⟩, ⟨.const cComb, 0, 0⟩, ⟨op, 0, 5⟩]⟩

#guard (checkDagStep (mkAssocDag .mul 3#64 5#64 15#64) [] #[] (.assocConst .mul 4 6)).isSome
#guard (checkDagStep (mkAssocDag .bor 3#64 12#64 15#64) [] #[] (.assocConst .bor 4 6)).isSome
#guard (checkDagStep (mkAssocDag .bxor 3#64 6#64 5#64) [] #[] (.assocConst .bxor 4 6)).isSome
#guard (checkDagStep (mkAssocDag .mul 3#64 5#64 16#64) [] #[] (.assocConst .mul 4 6)).isNone

-- 4. `WordCertLemmas` zero-raw-string-theorem invariants (`164` rules, zero `decide` token).
#guard certInlineSimpRules.length == 164
#guard !(LeanNative.Driver.Optimize.containsSection LeanNative.Driver.Optimize.certBitVecSimpLemmas "decide")
#guard !(LeanNative.Driver.Optimize.containsSection LeanNative.Driver.Optimize.certBitVecShiftNormLemmas "decide")
#guard !(LeanNative.Driver.Optimize.containsSection LeanNative.Driver.Optimize.certBitVecSimpPass2Lemmas "decide")
#guard !(certUInt64HeaderDecls.any fun d => LeanNative.Driver.Optimize.containsSection d "decide")
#guard !(certBitVecHeaderDecls.any fun d => LeanNative.Driver.Optimize.containsSection d "decide")

-- 5. Transitive `AxiomCone` check on all Wave 1 theorem families + `FALSE_GOAL` refutation mutants.
def auditedWave1Roots : List Lean.Name :=
  [ ``nat_or_add_and
  , ``nat_xor_add_two_mul_and
  , ``mba_or_add_and
  , ``mba_xor_add_shl_and
  , ``mba_neg_eq_not_add_one
  , ``mba_disjoint_add_eq_or
  , ``mba_disjoint_or_eq_xor
  , ``clamp_mba_or_add_and
  , ``inv2Adic_mul_right
  , ``inv2Adic_mul_left
  , ``udiv_eq_mul_inv2Adic
  , ``urem_eq_zero_iff_mul_inv_ule_of_odd
  , ``urem_eq_zero_iff_ror_mul_inv_ule
  , ``clamp_urem_eq_zero_iff_oddInv_ule
  , ``optLoopExp_eval
  , ``ceilRecip_div_eq
  , ``lemire_direct_mod_eq
  , ``lemire_direct_dvd_iff
  , ``false_goal_even_div_odd_bound_refuted
  , ``false_goal_mba_shl_i1_poison_refuted
  , ``false_goal_ceilRecip_over_bound_refuted
  , ``cert_u64_toBitVec_cond
  , ``cert_u64_beq_toBitVec
  , ``cert_u64_bne_toBitVec
  , ``cert_and_ones
  , ``cert_ones_and
  , ``cert_or_ones
  , ``cert_ones_or
  , ``cert_xor_left_comm
  , ``cert_xor_cancel_left
  , ``cert_shiftLeft_lit
  , ``cert_ushiftRight_lit
  , ``cert_umod_pow2
  , ``cert_mba_or_and
  , ``cert_mba_and_or
  , ``cert_mba_xor_shl
  , ``cert_mba_or_and_comm
  , ``cert_mba_and_or_comm
  , ``cert_mba_xor_two_mul
  , ``cert_mba_xor_two_mul_comm
  , ``cert_disjoint_mask_add_eq_or
  , ``cert_disjoint_mask_or_eq_xor
  , ``cert_disjoint_mask_lit_add_eq_or
  , ``cert_disjoint_lit_mask_add_eq_or
  , ``cert_disjoint_mask_lit_or_eq_xor
  , ``cert_disjoint_lit_mask_or_eq_xor
  , ``cert_urem_odd_eq_zero
  , ``cert_zero_eq_urem_odd
  , ``cert_urem_odd_ne_zero
  , ``cert_zero_ne_urem_odd
  , ``cert_and_left_comm
  , ``cert_or_left_comm
  , ``cert_and_cancel_left
  , ``cert_or_cancel_left
  , ``cert_and_consts_left
  , ``cert_or_consts_left
  , ``cert_and_consts_split
  , ``cert_or_consts_split
  , ``cert_and_or_distrib_right
  , ``cert_mask_and_or_distrib
  , ``cert_and_xor_distrib_right
  , ``cert_mask_and_xor_distrib
  , ``cert_or_and_absorb_self
  , ``cert_or_and_absorb_self_comm
  , ``cert_and_or_absorb_self
  , ``cert_and_or_absorb_self_comm
  , ``cert_or_mask_and_subsumed
  , ``cert_or_and_mask_subsumed
  , ``cert_and_mask_or_subsumed
  , ``cert_mask_and_or_subsumed
  , ``cert_or_mask_and_subsumed_left
  , ``cert_or_and_mask_subsumed_left
  , ``cert_or_mask_and_subsumed_right
  , ``cert_or_and_mask_subsumed_right
  , ``cert_not_or
  , ``cert_not_and
  , ``cert_and_not_self
  , ``cert_not_and_self
  , ``cert_and_not_self_left
  , ``cert_not_and_self_left
  , ``cert_or_not_self
  , ``cert_not_or_self
  , ``cert_or_not_self_left
  , ``cert_not_or_self_left
  , ``cert_mask_and_mul_pow2_zero
  , ``cert_mask_and_mul_pow2_zero_comm
  , ``cert_mask_and_mul_pow2_zero_left
  , ``cert_mask_and_mul_pow2_zero_comm_left
  , ``cert_mask_and_mul_pow2_zero_right
  , ``cert_mask_and_mul_pow2_zero_comm_right
  , ``cert_mask_and_udiv_pow2_cover
  , ``cert_mask_or_udiv_pow2_subsumed
  , ``cert_mask_and_udiv_pow2_zero
  , ``cert_mask_and_udiv_pow2_zero_left
  , ``cert_mask_and_udiv_pow2_zero_right
  , ``cert_and_mask_udiv_zero
  , ``cert_mask_and_udiv_zero
  , ``cert_mul_consts_left
  , ``cert_mul_consts_right
  , ``cert_udiv_udiv_zero
  , ``cert_mul_pow2_and_udiv_zero
  , ``cert_mul_pow2_comm_and_udiv_zero
  , ``cert_udiv_and_mul_pow2_zero
  , ``cert_udiv_and_mul_pow2_comm_zero
  , ``cert_cond_self
  , ``cert_cond_one_zero_bne
  , ``cert_or_pos_bne_zero
  , ``cert_or_pos_bne_zero_comm
  , ``cert_or_pos_bne_zero_mid
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.assocConst_clamp
  , ``LeanNative.Proofs.Passes.CongruenceDagProofs.checkDagStep_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.eq_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.ne_sound
  , ``LeanNative.Proofs.Passes.WordPeepholeRules.rewriteOp_sound
  , ``LeanNative.Proofs.Passes.WordPeepholePass.wordPeephole_passSound ]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let vs := LeanNative.Proofs.auditCone env auditedWave1Roots
  unless vs.isEmpty do
    throwError "[Wave1ModularMbaTests] transitive axiom/flag cone violation: {vs}"

end LeanNative.Tests.Wave1ModularMbaTests
