import Lean
import LeanNative
import LeanNative.Transform.Pipeline
import LeanNative.Driver.Optimize

/-!
# Kernel-Checked Stage-1/2 Certificate Regression Suite (`LeanNative.Tests.OptimizeKernelCertTests`)

`lean-native optimize` must emit Stage-1 `@[csimp]` and Stage-2 `_lnir_veir_cert` proofs that a
trust-restricted `turbo-lean` materializes: no `bv_decide` / `native_decide` / `ofReduceBool`, and
every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

1. A corpus with one cone per `WordPeephole` / `DagLand` rewrite (on parameters and on compound
   operands, with constant folds, CSE, call inlining, and 1- and 3-parameter cones) goes through the
   real `proposeDagModule` + `optimizeModuleCore` + `fastCheckDeclPair` path; every cone is a
   certificate candidate and `emitSplitArtifacts` certifies all of them.
2. Both files are checked again in-process after standalone Lean accepts them: zero errors, one
   theorem per cone, and every theorem's axioms are among the three standard ones.
3. Endpoint mutations: adding `1` to the result of every `_opt` (resp. `_ref`) endpoint makes every
   cone's proof fail, so the proofs are not vacuous.
-/

namespace LeanNative.Tests.OptimizeKernelCert

open Lean Elab
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Backend.FastCheck
open LeanNative.Driver.Optimize

abbrev i64 : LNIRType := .scalar .i64

def lit (dst v : Nat) (k : Code) : Code := .letLit dst i64 (.word .i64 (BitVec.ofNat 64 v)) k
def op (dst : Nat) (o : PrimOp) (args : List Nat) (k : Code) : Code := .letOp dst i64 o args k

def cone (name : String) (body : Code) (arity : Nat := 2) : Decl :=
  { name, params := (List.range arity).map fun i => { id := i, ty := i64 }, retTy := i64, body }

def maxWord : Nat := 2 ^ 64 - 1

/-- At four call levels the inliner leaves a call under the outer rewrite.
Certificate endpoints expand it, exposing another literal to reassociation. -/
private def forward (name callee : String) : Decl :=
  cone name (.call 1 i64 callee [0] (.ret 1)) 1

private def cancelAfterCall (name callee : String) (c : Nat) : Decl :=
  cone name (.call 1 i64 callee [0] (lit 2 c (op 3 (.add .i64) [1, 2]
    (op 4 (.sub .i64) [3, 2] (.ret 4))))) 1

/-- One cone per rewrite; `t` cones apply the rewrite to a compound operand. -/
def corpus : List Decl := [
  -- The trailing +0 makes the base itself a changed, eligible cone.
  cone "astra_base" (lit 1 5 (op 2 (.add .i64) [0, 1] (lit 3 0 (op 4 (.add .i64) [2, 3] (.ret 4))))) 1,
  forward "astra_two" "astra_base",
  forward "astra_three" "astra_two",
  forward "astra_four" "astra_three",
  cancelAfterCall "astra" "astra_four" 7,
  cancelAfterCall "astra_wrap" "astra_four" maxWord,
  cancelAfterCall "astra_zero" "astra_four" (2 ^ 64 - 5),
  -- Reassociation after expansion also occurs inside a reduced remainder
  -- and a shift count. Both endpoint renderers mask shifts by 63.
  cone "astra_mask" (.call 1 i64 "astra_four" [0] (lit 2 7 (op 3 (.add .i64) [1, 2]
    (op 4 (.sub .i64) [3, 2] (lit 5 256 (op 6 (.urem .i64) [4, 5]
    (lit 7 63 (op 8 (.band .i64) [6, 7] (op 9 (.shl .i64) [0, 8] (.ret 9)))))))))) 1,
  cone "xor_overlap" (op 2 (.bxor .i64) [0, 1] (op 3 (.bxor .i64) [0, 2]
    (op 4 (.bxor .i64) [3, 2] (.ret 4)))),
  cone "add_zero"     (lit 2 0 (op 3 (.add .i64) [0, 2] (.ret 3))),
  cone "zero_add"     (lit 2 0 (op 3 (.add .i64) [2, 0] (.ret 3))),
  cone "add_assoc_c"  (lit 2 5 (op 3 (.add .i64) [0, 2] (lit 4 7 (op 5 (.add .i64) [3, 4] (.ret 5))))),
  cone "add_assoc_z"  (lit 2 3 (op 3 (.add .i64) [0, 2] (lit 4 (2 ^ 64 - 3) (op 5 (.add .i64) [3, 4] (.ret 5))))),
  cone "add_sub_c"    (lit 2 9 (op 3 (.add .i64) [0, 2] (op 4 (.sub .i64) [3, 2] (.ret 4)))),
  cone "add_sub_c_t"  (op 2 (.add .i64) [0, 1] (lit 3 9 (op 4 (.add .i64) [2, 3] (op 5 (.sub .i64) [4, 3] (.ret 5))))),
  cone "and_chain"    (lit 2 0xFF0 (op 3 (.band .i64) [0, 2] (lit 4 0x3C (op 5 (.band .i64) [3, 4] (.ret 5))))),
  cone "and_lowmask"  (lit 2 3 (op 3 (.band .i64) [0, 2] (lit 4 15 (op 5 (.band .i64) [3, 4] (.ret 5))))),
  cone "sub_zero"     (lit 2 0 (op 3 (.sub .i64) [0, 2] (.ret 3))),
  cone "sub_self"     (op 2 (.sub .i64) [0, 0] (op 3 (.add .i64) [2, 1] (.ret 3))),
  cone "sub_self_t"   (op 2 (.mul .i64) [0, 1] (op 3 (.sub .i64) [2, 2] (op 4 (.bor .i64) [3, 1] (.ret 4)))),
  cone "mul_one"      (lit 2 1 (op 3 (.mul .i64) [0, 2] (.ret 3))),
  cone "one_mul"      (lit 2 1 (op 3 (.mul .i64) [2, 0] (.ret 3))),
  cone "mul_zero"     (lit 2 0 (op 3 (.mul .i64) [0, 2] (op 4 (.add .i64) [3, 1] (.ret 4)))),
  cone "zero_mul"     (lit 2 0 (op 3 (.mul .i64) [2, 0] (op 4 (.add .i64) [3, 1] (.ret 4)))),
  cone "udiv_one"     (lit 2 1 (op 3 (.udiv .i64) [0, 2] (.ret 3))),
  cone "urem_one"     (lit 2 1 (op 3 (.urem .i64) [0, 2] (op 4 (.add .i64) [3, 1] (.ret 4)))),
  cone "mul_pow2"     (lit 2 8 (op 3 (.mul .i64) [0, 2] (.ret 3))),
  cone "pow2_mul"     (lit 2 16 (op 3 (.mul .i64) [2, 0] (.ret 3))),
  cone "mul_pow2_63"  (lit 2 (2 ^ 63) (op 3 (.mul .i64) [0, 2] (.ret 3))),
  cone "mul_pow2_t"   (op 2 (.add .i64) [0, 1] (lit 3 4 (op 4 (.mul .i64) [2, 3] (.ret 4)))),
  cone "udiv_pow2"    (lit 2 8 (op 3 (.udiv .i64) [0, 2] (.ret 3))),
  cone "udiv_pow2_t"  (op 2 (.bxor .i64) [0, 1] (lit 3 (2 ^ 40) (op 4 (.udiv .i64) [2, 3] (.ret 4)))),
  cone "urem_pow2"    (lit 2 8 (op 3 (.urem .i64) [0, 2] (.ret 3))),
  cone "urem_pow2_63" (lit 2 (2 ^ 63) (op 3 (.urem .i64) [0, 2] (.ret 3))),
  cone "urem_pow2_t"  (op 2 (.mul .i64) [0, 1] (lit 3 1024 (op 4 (.urem .i64) [2, 3] (.ret 4)))),
  cone "and_zero"     (lit 2 0 (op 3 (.band .i64) [0, 2] (op 4 (.add .i64) [3, 1] (.ret 4)))),
  cone "zero_and"     (lit 2 0 (op 3 (.band .i64) [2, 0] (op 4 (.add .i64) [3, 1] (.ret 4)))),
  cone "and_mask"     (lit 2 maxWord (op 3 (.band .i64) [0, 2] (.ret 3))),
  cone "mask_and"     (lit 2 maxWord (op 3 (.band .i64) [2, 0] (.ret 3))),
  cone "and_self"     (op 2 (.band .i64) [0, 0] (op 3 (.add .i64) [2, 1] (.ret 3))),
  cone "or_zero"      (lit 2 0 (op 3 (.bor .i64) [0, 2] (.ret 3))),
  cone "zero_or"      (lit 2 0 (op 3 (.bor .i64) [2, 0] (.ret 3))),
  cone "or_mask"      (lit 2 maxWord (op 3 (.bor .i64) [0, 2] (op 4 (.add .i64) [3, 1] (.ret 4)))),
  cone "mask_or"      (lit 2 maxWord (op 3 (.bor .i64) [2, 0] (op 4 (.add .i64) [3, 1] (.ret 4)))),
  cone "or_self"      (op 2 (.bor .i64) [0, 0] (op 3 (.add .i64) [2, 1] (.ret 3))),
  cone "xor_zero"     (lit 2 0 (op 3 (.bxor .i64) [0, 2] (.ret 3))),
  cone "zero_xor"     (lit 2 0 (op 3 (.bxor .i64) [2, 0] (.ret 3))),
  cone "xor_self"     (op 2 (.bxor .i64) [0, 0] (op 3 (.add .i64) [2, 1] (.ret 3))),
  cone "xor_cancel_r" (op 2 (.bxor .i64) [0, 1] (op 3 (.bxor .i64) [2, 1] (.ret 3))),
  cone "xor_cancel_l" (op 2 (.bxor .i64) [0, 1] (op 3 (.bxor .i64) [2, 0] (.ret 3))),
  cone "xor_cancel_t" (op 2 (.mul .i64) [0, 1] (op 3 (.bxor .i64) [2, 1] (op 4 (.bxor .i64) [3, 1] (.ret 4)))),
  cone "shl_zero"     (lit 2 0 (op 3 (.shl .i64) [0, 2] (.ret 3))),
  cone "shl_64"       (lit 2 64 (op 3 (.shl .i64) [0, 2] (.ret 3))),
  cone "lshr_zero"    (lit 2 0 (op 3 (.lshr .i64) [0, 2] (.ret 3))),
  cone "lshr_128"     (lit 2 128 (op 3 (.lshr .i64) [0, 2] (.ret 3))),
  cone "not_not"      (op 2 (.not .i64) [0] (op 3 (.not .i64) [2] (.ret 3))),
  cone "neg_neg"      (op 2 (.neg .i64) [0] (op 3 (.neg .i64) [2] (.ret 3))),
  cone "fold_add"     (lit 2 5 (lit 3 7 (op 4 (.add .i64) [2, 3] (op 5 (.add .i64) [4, 0] (.ret 5))))),
  cone "fold_sub"     (lit 2 5 (lit 3 7 (op 4 (.sub .i64) [2, 3] (op 5 (.add .i64) [4, 0] (.ret 5))))),
  cone "fold_mul"     (lit 2 5 (lit 3 7 (op 4 (.mul .i64) [2, 3] (op 5 (.add .i64) [4, 0] (.ret 5))))),
  cone "fold_udiv"    (lit 2 50 (lit 3 7 (op 4 (.udiv .i64) [2, 3] (op 5 (.add .i64) [4, 0] (.ret 5))))),
  cone "fold_udiv0"   (lit 2 50 (lit 3 0 (op 4 (.udiv .i64) [2, 3] (op 5 (.add .i64) [4, 0] (.ret 5))))),
  cone "fold_urem"    (lit 2 50 (lit 3 7 (op 4 (.urem .i64) [2, 3] (op 5 (.add .i64) [4, 0] (.ret 5))))),
  cone "fold_urem0"   (lit 2 50 (lit 3 0 (op 4 (.urem .i64) [2, 3] (op 5 (.add .i64) [4, 0] (.ret 5))))),
  cone "fold_bits"    (lit 2 0xF0 (lit 3 0x3C (op 4 (.band .i64) [2, 3] (op 5 (.bor .i64) [4, 2]
                        (op 6 (.bxor .i64) [5, 3] (op 7 (.add .i64) [6, 0] (.ret 7))))))),
  cone "fold_shift"   (lit 2 0xF0 (lit 3 68 (op 4 (.shl .i64) [2, 3] (op 5 (.lshr .i64) [4, 3]
                        (op 6 (.add .i64) [5, 0] (.ret 6)))))),
  cone "fold_notneg"  (lit 2 0xF0 (op 3 (.not .i64) [2] (op 4 (.neg .i64) [3] (op 5 (.add .i64) [4, 0] (.ret 5))))),
  cone "shift_mask"   (lit 2 63 (op 3 (.band .i64) [1, 2] (op 4 (.shl .i64) [0, 3] (.ret 4)))),
  cone "lshift_mask"  (lit 2 63 (op 3 (.band .i64) [1, 2] (op 4 (.lshr .i64) [0, 3] (.ret 4)))),
  cone "cse"          (op 2 (.mul .i64) [0, 1] (op 3 (.mul .i64) [0, 1] (op 4 (.bxor .i64) [2, 3]
                        (op 5 (.add .i64) [4, 1] (.ret 5))))),
  cone "hot_step"     (lit 2 8 (op 3 (.mul .i64) [0, 2] (lit 4 0 (op 5 (.add .i64) [3, 4]
                        (op 6 (.bxor .i64) [5, 1] (op 7 (.bxor .i64) [6, 1] (.ret 7))))))),
  cone "callee"       (lit 2 8 (op 3 (.mul .i64) [0, 2] (op 4 (.bxor .i64) [3, 1] (op 5 (.bxor .i64) [4, 1] (.ret 5))))),
  cone "caller"       (.call 2 i64 "callee" [0, 1] (lit 3 4 (op 4 (.mul .i64) [2, 3] (op 5 (.sub .i64) [0, 0]
                        (op 6 (.add .i64) [4, 5] (.ret 6)))))),
  cone "unary_mix"    (lit 1 32 (op 2 (.mul .i64) [0, 1] (lit 3 0 (op 4 (.bor .i64) [2, 3] (.ret 4))))) 1,
  cone "three_param"  (op 3 (.bxor .i64) [0, 1] (op 4 (.bxor .i64) [3, 1] (lit 5 2 (op 6 (.mul .i64) [2, 5]
                        (op 7 (.add .i64) [4, 6] (.ret 7)))))) 3,
  -- Keep x ^^^ (y ^^^ z) live on both sides of the proof. Only the trailing + 0 folds.
  cone "xor_right_nested" (op 3 (.bxor .i64) [1, 2] (op 4 (.bxor .i64) [0, 3]
                            (lit 5 0 (op 6 (.add .i64) [4, 5] (.ret 6))))) 3,
  cone "mixed_chain"  (lit 2 4 (op 3 (.mul .i64) [0, 2] (lit 4 16 (op 5 (.udiv .i64) [3, 4] (lit 6 8
                        (op 7 (.urem .i64) [5, 6] (lit 8 0 (op 9 (.bor .i64) [7, 8]
                        (op 10 (.add .i64) [9, 1] (.ret 10)))))))))),
  cone "nested_xor"   (op 2 (.add .i64) [0, 1] (op 3 (.bxor .i64) [2, 0] (op 4 (.bxor .i64) [3, 0]
                        (lit 5 0 (op 6 (.sub .i64) [4, 5] (.ret 6)))))),
  cone "mba_and_or_comm" (op 2 (.band .i64) [0, 1] (op 3 (.bor .i64) [1, 0]
                           (op 4 (.add .i64) [2, 3] (.ret 4)))),
  cone "mba_xor_shl"     (lit 2 1 (op 3 (.bxor .i64) [0, 1] (op 4 (.band .i64) [0, 1]
                           (op 5 (.shl .i64) [4, 2] (op 6 (.add .i64) [3, 5] (.ret 6)))))),
  cone "mba_xor_shl_rev" (lit 2 1 (op 3 (.bxor .i64) [1, 0] (op 4 (.band .i64) [1, 0]
                           (op 5 (.shl .i64) [4, 2] (op 6 (.add .i64) [3, 5] (.ret 6)))))),
  cone "demanded_or_mask" (lit 2 256 (op 3 (.band .i64) [1, 2] (op 4 (.bor .i64) [0, 3]
                            (lit 5 255 (op 6 (.band .i64) [4, 5] (.ret 6)))))),
  cone "disjoint_add_xor_cancel"
    (lit 2 255 (op 3 (.band .i64) [0, 2] (lit 4 65280 (op 5 (.band .i64) [1, 4]
      (op 6 (.add .i64) [3, 5] (op 7 (.bxor .i64) [6, 5] (.ret 7))))))),
  -- Wave 1 Round-2 replay completeness corpus (Tnum64, DemandedBits, De Morgan, 2-adic odd div, MBA, disjoint-lit reuse):
  cone "or_or_lit"        (lit 2 255 (op 3 (.bor .i64) [0, 2] (lit 4 15 (op 5 (.bor .i64) [3, 4] (.ret 5))))),
  cone "or_subsumed_and"  (lit 2 0x10 (op 3 (.bor .i64) [0, 2] (op 4 (.band .i64) [1, 2]
                            (op 5 (.bor .i64) [3, 4] (.ret 5))))),
  cone "and_or_subsumed"  (lit 2 15 (op 3 (.band .i64) [0, 2] (lit 4 255 (op 5 (.bor .i64) [3, 4]
                            (op 6 (.add .i64) [5, 1] (.ret 6)))))),
  cone "shr_cover"        (lit 2 60 (op 3 (.lshr .i64) [0, 2] (lit 4 15 (op 5 (.band .i64) [3, 4] (.ret 5))))),
  cone "shr_cover_t"      (op 2 (.add .i64) [0, 1] (lit 3 60 (op 4 (.lshr .i64) [2, 3]
                            (lit 5 31 (op 6 (.band .i64) [4, 5] (.ret 6)))))),
  cone "shr_disjoint"     (lit 2 0xF0 (op 3 (.band .i64) [0, 2] (lit 4 60 (op 5 (.lshr .i64) [1, 4]
                            (op 6 (.band .i64) [3, 5] (op 7 (.add .i64) [6, 0] (.ret 7))))))),
  cone "shl_shr_disjoint" (lit 2 60 (op 3 (.shl .i64) [0, 2] (lit 4 8 (op 5 (.lshr .i64) [1, 4]
                            (op 6 (.band .i64) [3, 5] (op 7 (.add .i64) [6, 0] (.ret 7))))))),
  cone "or_lit_and_cover" (lit 2 255 (op 3 (.bor .i64) [0, 2] (lit 4 15 (op 5 (.band .i64) [3, 4]
                            (op 6 (.add .i64) [5, 1] (.ret 6)))))),
  cone "demanded_or_shl"  (lit 2 8 (op 3 (.shl .i64) [1, 2] (op 4 (.bor .i64) [0, 3]
                            (lit 5 255 (op 6 (.band .i64) [4, 5] (.ret 6)))))),
  cone "demanded_or_shl_t" (op 2 (.add .i64) [0, 1] (lit 3 8 (op 4 (.shl .i64) [2, 3]
                             (op 5 (.bor .i64) [0, 4] (lit 6 255 (op 7 (.band .i64) [5, 6] (.ret 7))))))),
  cone "demanded_xor_shl" (lit 2 8 (op 3 (.shl .i64) [1, 2] (op 4 (.bxor .i64) [0, 3]
                            (lit 5 255 (op 6 (.band .i64) [4, 5] (.ret 6)))))),
  cone "demanded_xor_mask" (lit 2 256 (op 3 (.band .i64) [1, 2] (op 4 (.bxor .i64) [0, 3]
                             (lit 5 255 (op 6 (.band .i64) [4, 5] (.ret 6)))))),
  cone "shift_amt_shl6"   (lit 2 6 (op 3 (.shl .i64) [1, 2] (op 4 (.shl .i64) [0, 3] (.ret 4)))),
  cone "lshr_amt_shl6"    (lit 2 6 (op 3 (.shl .i64) [1, 2] (op 4 (.lshr .i64) [0, 3] (.ret 4)))),
  cone "collapse_and_shr" (lit 2 3 (op 3 (.band .i64) [0, 2] (lit 4 2 (op 5 (.lshr .i64) [3, 4]
                            (op 6 (.add .i64) [1, 5] (.ret 6)))))),
  cone "not_or_disjoint"  (lit 2 3 (op 3 (.bor .i64) [0, 2] (op 4 (.not .i64) [3]
                            (op 5 (.band .i64) [4, 2] (op 6 (.add .i64) [5, 1] (.ret 6)))))),
  cone "not_and_saturate" (lit 2 3 (op 3 (.band .i64) [0, 2] (op 4 (.not .i64) [3]
                            (op 5 (.bor .i64) [4, 2] (op 6 (.add .i64) [5, 1] (.ret 6)))))),
  cone "select_minval_or" (lit 2 1 (op 3 (.bor .i64) [0, 2] (op 4 (.select .i64) [3, 1, 0] (.ret 4)))),
  cone "select_maxval_z"  (lit 2 3 (op 3 (.band .i64) [0, 2] (lit 4 2 (op 5 (.lshr .i64) [3, 4]
                            (op 6 (.select .i64) [5, 0, 1] (.ret 6)))))),
  cone "mba_compound_xor" (op 3 (.bxor .i64) [0, 1] (op 4 (.bor .i64) [3, 2]
                            (op 5 (.band .i64) [3, 2] (op 6 (.add .i64) [4, 5] (.ret 6))))) 3,
  cone "mba_compound_or"  (op 3 (.bor .i64) [0, 1] (op 4 (.bor .i64) [3, 2]
                            (op 5 (.band .i64) [3, 2] (op 6 (.add .i64) [4, 5] (.ret 6))))) 3,
  cone "odd_div3_eq_sel"  (lit 3 3 (op 4 (.urem .i64) [0, 3] (lit 5 0
                            (.letOp 6 (.scalar .i1) (.eq .i64) [4, 5]
                              (op 7 (.select .i64) [6, 1, 2] (.ret 7)))))) 3,
  cone "odd_div5_eq_rev"  (lit 3 5 (op 4 (.urem .i64) [0, 3] (lit 5 0
                            (.letOp 6 (.scalar .i1) (.eq .i64) [5, 4]
                              (op 7 (.select .i64) [6, 1, 2] (.ret 7)))))) 3,
  cone "odd_div7_ne_sel"  (lit 3 7 (op 4 (.urem .i64) [0, 3] (lit 5 0
                            (.letOp 6 (.scalar .i1) (.ne .i64) [4, 5]
                              (op 7 (.select .i64) [6, 1, 2] (.ret 7)))))) 3,
  cone "odd_div9_ne_t"    (op 3 (.add .i64) [0, 1] (lit 4 9 (op 5 (.urem .i64) [3, 4] (lit 6 0
                            (op 7 (.ne .i64) [6, 5] (op 8 (.select .i64) [7, 1, 2] (.ret 8))))))) 3,
  cone "astra_disjoint_lit_reuse"
    (lit 2 255 (op 3 (.band .i64) [0, 2] (lit 4 256 (op 5 (.bor .i64) [3, 4]
      (op 6 (.add .i64) [3, 4] (op 7 (.bxor .i64) [6, 5] (op 8 (.add .i64) [7, 1] (.ret 8)))))))),
  -- Wave 1 Round-3 multi-hop Tnum64, compound-&&& MBA, .i1 copy/zext/ult/ule, and mask-over-shift replay corpus:
  cone "opus_shr_mask_cover"
    (lit 2 0xF0 (op 3 (.band .i64) [0, 2] (lit 4 4 (op 5 (.lshr .i64) [3, 4]
      (lit 6 15 (op 7 (.band .i64) [5, 6] (.ret 7))))))),
  cone "opus_shr_mask_disjoint"
    (lit 2 0xF0 (op 3 (.band .i64) [0, 2] (lit 4 2 (op 5 (.lshr .i64) [3, 4]
      (lit 6 3 (op 7 (.band .i64) [5, 6] (op 8 (.add .i64) [7, 1] (.ret 8)))))))),
  cone "opus_shl_mask_cover"
    (lit 2 0xFF (op 3 (.band .i64) [0, 2] (lit 4 8 (op 5 (.shl .i64) [3, 4]
      (lit 6 0xFF00 (op 7 (.band .i64) [5, 6] (.ret 7))))))),
  cone "opus_shl_highmask_cover"
    (lit 2 8 (op 3 (.shl .i64) [0, 2] (lit 4 (2 ^ 64 - 256)
      (op 5 (.band .i64) [3, 4] (.ret 5))))),
  cone "opus_shl_or_subsumed"
    (lit 2 0xFF (op 3 (.band .i64) [0, 2] (lit 4 8 (op 5 (.shl .i64) [3, 4]
      (lit 6 0xFF00 (op 7 (.bor .i64) [5, 6] (op 8 (.add .i64) [7, 1] (.ret 8)))))))),
  cone "opus_or_shr_and_saturate"
    (lit 2 0xF0 (op 3 (.bor .i64) [0, 2] (lit 4 4 (op 5 (.lshr .i64) [3, 4]
      (lit 6 15 (op 7 (.band .i64) [5, 6] (op 8 (.add .i64) [7, 1] (.ret 8)))))))),
  cone "opus_mba_compound_and3"
    (op 3 (.band .i64) [0, 1] (op 4 (.bor .i64) [3, 2]
      (op 5 (.band .i64) [3, 2] (op 6 (.add .i64) [4, 5] (.ret 6))))) 3,
  cone "opus_mba_compound_and_lit"
    (lit 2 255 (op 3 (.band .i64) [0, 2] (op 4 (.bor .i64) [3, 1]
      (op 5 (.band .i64) [3, 1] (op 6 (.add .i64) [4, 5] (.ret 6)))))),
  cone "opus_select_or_shl_pos"
    (lit 2 1 (op 3 (.bor .i64) [0, 2] (lit 4 3 (op 5 (.shl .i64) [3, 4]
      (op 6 (.select .i64) [5, 1, 0] (.ret 6)))))),
  cone "opus_select_not_and_pos"
    (lit 2 3 (op 3 (.band .i64) [0, 2] (op 4 (.not .i64) [3] (lit 5 4
      (op 6 (.band .i64) [4, 5] (op 7 (.select .i64) [6, 1, 0] (.ret 7))))))),
  cone "neon_zext_ult_i1"
    (.letOp 2 (.scalar .i1) (.ult .i64) [0, 1]
      (op 3 (.zext .i1 .i64) [2] (lit 4 0 (op 5 (.add .i64) [3, 4] (.ret 5))))),
  cone "neon_copy_ule_i1"
    (.letOp 2 (.scalar .i1) (.ule .i64) [0, 1]
      (.letOp 3 (.scalar .i1) .copy [2]
        (op 4 (.zext .i1 .i64) [3] (lit 5 0 (op 6 (.bor .i64) [4, 5] (.ret 6)))))),
  cone "mask_over_shift_overlap_safe"
    (lit 2 8 (op 3 (.shl .i64) [0, 2] (lit 4 0xFF01 (op 5 (.band .i64) [3, 4]
      (lit 6 1 (op 7 (.add .i64) [5, 6] (lit 8 0 (op 9 (.add .i64) [7, 8] (.ret 9))))))))),
  -- Wave 1 Round-4 Boolean DNF, compound-^^^ MBA, mixed-shift mask, and select-conjunction corpus:
  cone "opus_mba_compound_xor_shl1"
    (op 3 (.bxor .i64) [0, 1] (lit 4 1 (op 5 (.bxor .i64) [3, 2]
      (op 6 (.band .i64) [3, 2] (op 7 (.shl .i64) [6, 4]
        (op 8 (.add .i64) [5, 7] (.ret 8))))))) 3,
  cone "opus_shr_and_or_cover"
    (lit 2 60 (op 3 (.lshr .i64) [1, 2] (lit 4 15 (op 5 (.bor .i64) [0, 4]
      (op 6 (.band .i64) [3, 5] (.ret 6)))))),
  cone "opus_shr_or_or_subsumed"
    (lit 2 60 (op 3 (.lshr .i64) [1, 2] (lit 4 15 (op 5 (.bor .i64) [0, 4]
      (op 6 (.bor .i64) [3, 5] (.ret 6)))))),
  cone "opus_select_or_or_pos"
    (lit 3 1 (op 4 (.bor .i64) [0, 3] (op 5 (.bor .i64) [4, 1]
      (op 6 (.select .i64) [5, 1, 2] (.ret 6))))) 3,
  cone "astra_opus_select_and_or_pos"
    (lit 2 1 (op 3 (.bor .i64) [0, 2] (op 4 (.bor .i64) [1, 2]
      (op 5 (.band .i64) [3, 4] (op 6 (.select .i64) [5, 0, 1] (.ret 6)))))),
  cone "opus_select_and_or_pos3"
    (lit 3 1 (op 4 (.bor .i64) [0, 3] (op 5 (.bor .i64) [1, 3]
      (op 6 (.band .i64) [4, 5] (op 7 (.select .i64) [6, 1, 2] (.ret 7)))))) 3,
  cone "opus_r7_160_shr_shl_or"
    (lit 2 240 (op 3 (.bor .i64) [0, 2] (lit 4 4 (op 5 (.lshr .i64) [3, 4]
      (op 6 (.shl .i64) [1, 4] (lit 7 60 (op 8 (.lshr .i64) [6, 7]
        (op 9 (.bor .i64) [5, 8] (lit 10 0 (op 11 (.add .i64) [9, 10] (.ret 11))))))))))),
  cone "opus_shl_shr_disjoint_mask"
    (lit 2 8 (op 3 (.shl .i64) [0, 2] (lit 4 4 (op 5 (.lshr .i64) [3, 4]
      (lit 6 15 (op 7 (.band .i64) [5, 6] (op 8 (.add .i64) [7, 1] (.ret 8)))))))),
  cone "opus_shr_shl_disjoint_mask"
    (lit 2 8 (op 3 (.lshr .i64) [0, 2] (lit 4 4 (op 5 (.shl .i64) [3, 4]
      (lit 6 0xF00000000000000F (op 7 (.band .i64) [5, 6] (op 8 (.add .i64) [7, 1] (.ret 8)))))))),
  cone "opus_not_shr_saturate"
    (lit 2 4 (op 3 (.lshr .i64) [0, 2] (op 4 (.not .i64) [3]
      (lit 5 (2 ^ 60 - 1) (op 6 (.bor .i64) [4, 5] (op 7 (.add .i64) [6, 1] (.ret 7))))))),
  cone "opus_r7_83_double_lshr_ge64"
    (op 2 (.not .i64) [0] (lit 3 32 (op 4 (.lshr .i64) [2, 3]
      (op 5 (.lshr .i64) [4, 3] (op 6 (.add .i64) [5, 1] (.ret 6)))))),
  cone "opus_seed2222_lit_hensel_ule"
    (lit 3 240 (op 4 (.band .i64) [2, 3] (lit 5 255 (op 6 (.bor .i64) [4, 5]
      (lit 7 3 (op 8 (.urem .i64) [6, 7] (lit 9 0
        (.letOp 10 (.scalar .i1) (.eq .i64) [8, 9]
          (op 11 (.band .i64) [0, 2] (op 12 (.select .i64) [10, 5, 11] (.ret 12))))))))))) 3
]

def corpusModule : LNIR0.Module := { moduleName := "KernelCertFixture", decls := corpus }

/-- The real `runOptimizeWith` proposal + pass + FastCheck path, without the benchmark. -/
def checkedTriples : List (Decl × Decl × FastCheckResult String) :=
  let optMod := optimizeModuleCore (proposeDagModule DagLand.produce [] corpusModule)
  corpus.filterMap fun dRef =>
    (optMod.findDecl? dRef.name).map fun dOpt =>
      (dRef, dOpt, fastCheckDeclPair dRef dOpt corpus optMod.decls)

def optDecls : List Decl :=
  (optimizeModuleCore (proposeDagModule DagLand.produce [] corpusModule)).decls

-- Shift-disjoint and overlapping-outer-mask-over-shift cones must NOT bypass `DagLand` `explicitMasksDisjoint` guards.
private def shiftDisjointReuseDecl : Decl :=
  cone "shift_disjoint_reuse_guard"
    (lit 2 60 (op 3 (.lshr .i64) [0, 2] (lit 4 0xF0 (op 5 (.band .i64) [1, 4]
      (op 6 (.bor .i64) [3, 5] (op 7 (.add .i64) [3, 5] (op 8 (.bxor .i64) [7, 6] (.ret 8))))))))

private def maskOverShiftAddDecl : Decl :=
  cone "mask_over_shift_add_guard"
    (lit 2 8 (op 3 (.shl .i64) [0, 2] (lit 4 0xFF01 (op 5 (.band .i64) [3, 4]
      (lit 6 1 (op 7 (.add .i64) [5, 6] (.ret 7)))))))

private def maskOverShiftOrDecl : Decl :=
  cone "mask_over_shift_or_guard"
    (lit 2 8 (op 3 (.shl .i64) [0, 2] (lit 4 0xFF01 (op 5 (.band .i64) [3, 4]
      (lit 6 1 (op 7 (.bor .i64) [5, 6] (.ret 7)))))))

private def maskOverShiftReuseDecl : Decl :=
  cone "mask_over_shift_reuse_guard"
    (lit 2 8 (op 3 (.shl .i64) [0, 2] (lit 4 0xFF01 (op 5 (.band .i64) [3, 4]
      (lit 6 1 (op 7 (.bor .i64) [5, 6] (op 8 (.add .i64) [5, 6] (op 9 (.bxor .i64) [8, 7] (.ret 9)))))))))

private def maskOverShiftTwoMasksDecl : Decl :=
  cone "mask_over_shift_two_masks_guard"
    (lit 2 8 (op 3 (.shl .i64) [0, 2] (lit 4 0xFFF0 (op 5 (.band .i64) [3, 4]
      (lit 6 0xF0 (op 7 (.band .i64) [1, 6] (op 8 (.add .i64) [5, 7] (.ret 8))))))))

#guard !(DagLand.landWith DagLand.produce true shiftDisjointReuseDecl.body).landed
#guard !(DagLand.landWith DagLand.produce true maskOverShiftAddDecl.body).landed
#guard !(DagLand.landWith DagLand.produce true maskOverShiftOrDecl.body).landed
#guard !(DagLand.landWith DagLand.produce true maskOverShiftReuseDecl.body).landed
#guard !(DagLand.landWith DagLand.produce true maskOverShiftTwoMasksDecl.body).landed

#guard LeanNative.Certs.WordCertLemmas.certInlineSimpRules.length == 164
#guard corpus.length == 134
#guard checkedTriples.length == corpus.length
#guard checkedTriples.all fun (dRef, dOpt, fc) => coneCertEligible dRef dOpt fc

-- Preserve three distinct operands so simp must consider the permutation ordering guard.
#guard optDecls.any fun d =>
  d.name == "xor_right_nested" &&
    match d.body with
    | .letOp inner _ (.bxor .i64) [1, 2] (.letOp outer _ (.bxor .i64) [0, rhs] (.ret result)) =>
      rhs == inner && result == outer
    | _ => false

-- Guard against accidentally testing a fully inlined or uncancelled caller.
#guard optDecls.any fun d =>
  d.name == "astra" && d.body.callees == ["astra_base"] &&
    (renderBitVecCertBody? d.body optDecls).any (fun lines => lines.all (!containsSection · " - "))

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

structure Elaborated where
  errors : List String
  env : Environment

/-- Start each elaboration from the frontend's immutable imports, excluding all
local declarations and any previously checked certificates. -/
def elabGenerated (src : String) : CoreM Elaborated := do
  let some env := (← getEnv).importEnv? | throwError "missing frontend imports"
  let inputCtx := Parser.mkInputContext src "<generated>"
  let s ← IO.processCommands inputCtx {} (Command.mkState env {} {})
  let errs ← (s.commandState.messages.toList.filter (·.severity == .error)).mapM (·.toString)
  return { errors := errs, env := s.commandState.env }

/-- Theorems of `env` whose last name component ends with `suffix` (private names included). -/
def theoremsEndingWith (env : Environment) (suffix : String) : List Name :=
  env.constants.map₂.foldl (init := []) fun acc n c =>
    match n, c with
    | .str _ s, .thmInfo _ => if s.endsWith suffix then n :: acc else acc
    | _, _ => acc

def axiomsOf (env : Environment) (n : Name) : IO (Array Name) := do
  let ctx : Core.Context := { fileName := "<generated>", fileMap := default }
  let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO ctx { env }
  return axs

/-- Rewrite the result line of every endpoint `def` (a line satisfying `isEndpoint`) to
`(<result> + <one>)`: each endpoint body ends at the first blank line after its `def`. -/
def bumpEndpointResults (text : String) (isEndpoint : String → Bool) (one : String) : String := Id.run do
  let mut out : Array String := #[]
  let mut inside := false
  for line in text.splitOn "\n" do
    if inside && line.isEmpty then
      out := out.pop.push s!"  ({(out.back!.drop 2).toString} + {one})"
      inside := false
    if isEndpoint line then inside := true
    out := out.push line
  return String.intercalate "\n" out.toList

def forbiddenTokens : List String :=
  ["bv_decide", "native_decide", "ofReduceBool", "BVDecide", "decide", "axiom", "implemented_by", "extern"]

def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw <| IO.userError s!"[OptimizeKernelCert] FAIL {label}"

/-- Clean elaboration: zero errors, one theorem per cone, each on standard axioms only. -/
def checkClean (label : String) (src : String) (suffix : String) : CoreM Unit := do
  let e ← elabGenerated src
  check s!"{label}: elaboration errors {e.errors.take 3}" e.errors.isEmpty
  -- Check that no proof or definition needs any of the test harness imports.
  -- Kernel replay needs constants only, so no extensions have to be initialized.
  let base ← importModules #[{ module := `Init }] {}
  let decls := e.env.constants.foldStage2 (fun cs n ci => cs.insert n ci) (∅ : Std.HashMap Name ConstantInfo)
  let thms := theoremsEndingWith e.env suffix
  check s!"{label}: {thms.length} theorems for {corpus.length} cones" (thms.length == corpus.length)
  for d in corpus do
    check s!"{label}: missing {d.name}{suffix} in replay" <|
      thms.any fun n => n.getString! == cleanNameOf d ++ suffix && decls.contains n
  let _ ← base.toKernelEnv.replay decls
  for n in thms do
    let axs ← axiomsOf e.env n
    check s!"{label}: {n} depends on {axs}" (axs.all standardAxioms.contains)

/-- Mutated elaboration: every cone's theorem fails, so it is not on standard axioms only. -/
def checkMutantKilled (label : String) (src : String) (suffix : String) : CoreM Unit := do
  let e ← elabGenerated src
  check s!"{label}: {e.errors.length} errors for {corpus.length} cones" (e.errors.length == corpus.length)
  let thms := theoremsEndingWith e.env suffix
  check s!"{label}: {thms.length} theorems for {corpus.length} cones" (thms.length == corpus.length)
  for n in thms do
    let axs ← axiomsOf e.env n
    let some r ← withEnv e.env (findDeclarationRangesCore? n) | throwError "missing range for {n}"
    check s!"{label}: expected unsolved goals for {n}" <|
      e.errors.any fun err => [r.range.pos.line:r.range.endPos.line + 1].toList.any fun line =>
        err.startsWith s!"<generated>:{line}:" &&
          ((err.splitOn "\n").headD "").endsWith ": error: unsolved goals"
    check s!"{label}: mutant {n} still proved" (!axs.all standardAxioms.contains)

/-- FastCheck accepts both pairs. Addition commutation is absent from the proof script,
and signed division cannot render even alongside a good cone. -/
private def checkRejection (root : System.FilePath) : IO Unit := do
  let add := cone "swap" (op 2 (.add .i64) [0, 1] (.ret 2))
  let swap := cone "swap" (op 2 (.add .i64) [1, 0] (.ret 2))
  let div := cone "signed" (lit 2 1 (op 3 (.sdiv .i64) [0, 2] (.ret 3)))
  for (a, b, good, reason) in [(add, swap, [], "unsolved goals"),
      (div, cone "signed" (.ret 0), checkedTriples.take 1, "cannot render eligible cone `signed`")] do
    let fc := fastCheckDeclPair a b
    check a.name (coneCertEligible a b fc)
    let paths := optimizeArtifactPaths root a.name
    IO.FS.createDirAll (root / "certs" / "Certs")
    for path in paths do IO.FS.writeFile path "-- stale"
    let err ← try
      let _ ← emitSplitArtifacts root a.name (a :: corpus) (b :: optDecls) (good ++ [(a, b, fc)])
      pure ""
    catch e => pure e.toString
    check s!"{a.name}: expected {reason}, got {err}" (err.contains reason)
    for path in paths do check s!"stale {path}" !(← path.pathExists)

/-- Per-cone replay fallback in `runOptimizeWith`:
    1. Independent unrenderable (`.sdiv` + MBA DAG) cone alongside `add_zero`: `.sdiv` drops cleanly
       (`certified = false, dag_landed = false`) while `add_zero` certifies.
    2. `cleanNameOf` collision (`l_A.B` vs `l_A_B`, both with MBA DAG rewrites): `l_A_B` drops and rolls
       back its DAG landing without causing a duplicate-declaration batch crash, while `l_A.B` and
       `l_good_add0` certify.
    3. Multi-step caller/callee rollback cascade: `l_bad_callee` fails Stage-2 replay while `l_caller`
       (which calls `l_bad_callee(2^60, v1)` and has its own MBA DAG rewrite) passes Stage-2 replay
       before `l_bad_callee` is rolled back; rolling back `l_bad_callee` causes `l_caller`'s inlined
       body to drift from `dOpt`, and the fixed-point loop rolls back `l_caller`'s own DAG landing too
       (`certified = false, dag_landed = false`) while `l_good_mba` certifies (`certified = true, dag_landed = true`). -/
private def checkPerConeReplayFallback (root : System.FilePath) : IO Unit := do
  let fakeWinBench : LNIR0.Module → List (String × String) → String → Nat → IO BenchOutcome :=
    fun _ _ _ runs => do
      let aa := (List.range runs).map fun _ => (1000, 1000)
      let ab := (List.range runs).map fun r =>
        { round := r, refNs := 1000, optNs := 500, workUnitsRef := 7, workUnitsOpt := 7,
          digestRef := 42, digestOpt := 42, errorCount := 0 : BenchSample }
      return (aa, 0, ab)
  let mbaCone (nm : String) : Decl :=
    cone nm (op 2 (.bor .i64) [0, 1] (op 3 (.band .i64) [0, 1] (op 4 (.add .i64) [2, 3] (.ret 4))))

  -- 1. Independent unrenderable `.sdiv` + trailing MBA sub-cone alongside `l_good_add0`.
  let goodDecl := cone "l_good_add0" (lit 2 0 (op 3 (.add .i64) [0, 2] (.ret 3)))
  let badDecl := cone "l_unrenderable_sdiv"
    (lit 2 1 (op 3 (.sdiv .i64) [0, 2]
      (op 4 (.bor .i64) [0, 1] (op 5 (.band .i64) [0, 1] (op 6 (.add .i64) [4, 5] (.ret 6))))))
  let mixedMod : LNIR0.Module := { moduleName := "MixedFallback", decls := [badDecl, goodDecl] }
  let outMixed := root / "mixed_fallback"
  let recp ← runOptimizeWith (outMixed / "MixedFallback.lean").toString outMixed 11
    (pure (mixedMod, [], "")) fakeWinBench
  check "mixed fallback gatePassed" recp.gatePassed
  check "mixed fallback certifiedConeCount == 1" (recp.certifiedConeCount == 1 && recp.certsEmitted)
  check "mixed fallback good certified"
    (recp.cones.any fun c => c.declName == "l_good_add0" && c.certified && c.certCandidate)
  check "mixed fallback bad dropped & dag rolled back"
    (recp.cones.any fun c =>
      c.declName == "l_unrenderable_sdiv" && c.certCandidate && c.dagProposed && !c.certified && !c.dagLanded)
  check "mixed fallback Stage-1 exists" (← (outMixed / "MixedFallbackOptimized.lean").pathExists)
  check "mixed fallback Stage-2 exists" (← (outMixed / "certs" / "Certs" / "MixedFallbackCert.lean").pathExists)

  -- 2. `cleanNameOf` collision (`l_A.B` vs `l_A_B`) + caller cascade under default `DagLand.produce`.
  let collFirst := mbaCone "l_A.B"
  let collSecond := mbaCone "l_A_B"
  let collCaller := cone "l_caller_coll"
    (.call 2 i64 "l_A_B" [0, 1]
      (op 3 (.bor .i64) [0, 1] (op 4 (.band .i64) [0, 1] (op 5 (.add .i64) [3, 4]
        (op 6 (.add .i64) [2, 5] (.ret 6))))))
  let collMod : LNIR0.Module :=
    { moduleName := "CollisionFallback", decls := [collFirst, goodDecl, collSecond, collCaller] }
  let outColl := root / "collision_fallback"
  let recpColl ← runOptimizeWith (outColl / "CollisionFallback.lean").toString outColl 11
    (pure (collMod, [], "")) fakeWinBench
  check "collision fallback gatePassed" recpColl.gatePassed
  check "collision fallback certifiedConeCount == 2"
    (recpColl.certifiedConeCount == 2 && recpColl.certsEmitted)
  check "collision fallback l_A.B certified & landed"
    (recpColl.cones.any fun c => c.declName == "l_A.B" && c.certified && c.dagLanded)
  check "collision fallback l_good_add0 certified"
    (recpColl.cones.any fun c => c.declName == "l_good_add0" && c.certified)
  check "collision fallback l_A_B dropped & dag rolled back"
    (recpColl.cones.any fun c =>
      c.declName == "l_A_B" && c.certCandidate && c.dagProposed && !c.certified && !c.dagLanded)
  check "collision fallback l_caller_coll dropped & dag rolled back"
    (recpColl.cones.any fun c =>
      c.declName == "l_caller_coll" && c.certCandidate && c.dagProposed && !c.certified && !c.dagLanded)
  check "collision fallback sweep invariant"
    (recpColl.cones.all fun c => !(c.certCandidate && !c.certified && c.dagLanded))

  -- 3. True Stage-2 replay-failure caller/callee cascade (`l_bad_callee` fails Stage-2 with unsolved
  --    goals, `l_caller_replay` passes Stage-2 before rollback, then drifts after `l_bad_callee` rolls
  --    back and must have its own MBA DAG landing rolled back on the second fixed-point step).
  let shiftDisjointTestProducer : DagEmbed.Embedded → DagLand.Candidate := fun e =>
    match e.dag.nodes[e.root]? with
    | some ⟨.add, pIdx, oIdx⟩ =>
      match e.dag.nodes[pIdx]?, e.dag.nodes[oIdx]? with
      | some ⟨.add, l1, r1⟩, some ⟨.bor, l2, r2⟩ =>
        if l1 == l2 && r1 == r2 &&
            (CongruenceDag.dagTnum e.dag l1).andDisjoint (CongruenceDag.dagTnum e.dag r1) &&
            (DagLand.produce e).tgt == e.root then
          let newRoot := e.dag.nodes.size
          { extra := #[⟨.add, oIdx, oIdx⟩]
            steps := [.mba .disjointAddOr pIdx oIdx, .refl oIdx, .cong .eqExact e.root newRoot 0 1]
            tgt := newRoot }
        else DagLand.produce e
      | _, _ => DagLand.produce e
    | _ => DagLand.produce e
  let badCallee := cone "l_bad_callee"
    (lit 2 60 (op 3 (.lshr .i64) [0, 2] (lit 4 0xF0 (op 5 (.band .i64) [1, 4]
      (op 6 (.add .i64) [3, 5] (op 7 (.bor .i64) [3, 5] (op 8 (.add .i64) [6, 7] (.ret 8))))))))
  let replayCaller := cone "l_caller_replay"
    (lit 2 (2 ^ 60) (.call 3 i64 "l_bad_callee" [2, 1]
      (op 4 (.bor .i64) [0, 1] (op 5 (.band .i64) [0, 1] (op 6 (.add .i64) [4, 5]
        (op 7 (.add .i64) [3, 6] (.ret 7)))))))
  let goodMba := mbaCone "l_good_mba"
  let cascadeMod : LNIR0.Module :=
    { moduleName := "CascadeFallback", decls := [badCallee, replayCaller, goodMba] }
  let outCasc := root / "cascade_fallback"
  let recpCasc ← runOptimizeWith (outCasc / "CascadeFallback.lean").toString outCasc 11
    (pure (cascadeMod, [], "")) fakeWinBench shiftDisjointTestProducer
  check "cascade fallback gatePassed" recpCasc.gatePassed
  check "cascade fallback certifiedConeCount == 1"
    (recpCasc.certifiedConeCount == 1 && recpCasc.certsEmitted)
  check "cascade fallback l_bad_callee dropped & dag rolled back"
    (recpCasc.cones.any fun c =>
      c.declName == "l_bad_callee" && c.certCandidate && c.dagProposed && !c.certified && !c.dagLanded)
  check "cascade fallback l_caller_replay dropped & dag rolled back"
    (recpCasc.cones.any fun c =>
      c.declName == "l_caller_replay" && c.certCandidate && c.dagProposed && !c.certified && !c.dagLanded)
  check "cascade fallback l_good_mba certified & landed"
    (recpCasc.cones.any fun c =>
      c.declName == "l_good_mba" && c.certified && c.dagLanded)
  check "cascade fallback sweep invariant"
    (recpCasc.cones.all fun c => !(c.certCandidate && !c.certified && c.dagLanded))

/-- Deterministic SplitMix64 multi-seed 5-hop fuzz generator over `{add, sub, mul, udiv, urem,
    band, bor, bxor, shl, lshr, not, neg, eq, ne, select}`: every eligible optimized cone must
    replay cleanly through both Stage-1 and Stage-2 `emitSplitArtifacts` (`0` unsolved goals). -/
private def genRandomFuzzCones (count : Nat) (seed0 : UInt64 := 0x7F4A7C159E3779B9)
    (tag : String := "r5") : List Decl := Id.run do
  let constPool : Array Nat :=
    #[0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 31, 32, 60, 63, 64, 0xF0, 0xFF, 256, 0xFF0, 0xFF00,
      2 ^ 60, 2 ^ 64 - 256, 2 ^ 64 - 16, 2 ^ 64 - 1]
  let shiftPool : Array Nat := #[0, 1, 2, 3, 4, 8, 16, 32, 56, 60, 63]
  let mut seed : UInt64 := seed0
  let mut out : Array Decl := #[]
  for idx in [0:count] do
    let mut avail : Array Nat := #[0, 1, 2]
    let mut nextDst : Nat := 3
    let mut steps : Array (Code → Code) := #[]
    for _step in [0:5] do
      let (r1, s1) := splitMix64 seed; seed := s1
      let (r2, s2) := splitMix64 seed; seed := s2
      let (r3, s3) := splitMix64 seed; seed := s3
      let a := avail[(r1.toNat) % avail.size]!
      let b := avail[(r2.toNat) % avail.size]!
      let kind := r3.toNat % 16
      if kind == 0 then
        let c := constPool[(r1.toNat / 17) % constPool.size]!
        let cVar := nextDst; let d := nextDst + 1; nextDst := nextDst + 2
        steps := steps.push (fun k => lit cVar c (op d (.band .i64) [a, cVar] k))
        avail := avail.push d
      else if kind == 1 then
        let c := constPool[(r1.toNat / 17) % constPool.size]!
        let cVar := nextDst; let d := nextDst + 1; nextDst := nextDst + 2
        steps := steps.push (fun k => lit cVar c (op d (.bor .i64) [a, cVar] k))
        avail := avail.push d
      else if kind == 2 then
        let sh := shiftPool[(r1.toNat / 19) % shiftPool.size]!
        let sVar := nextDst; let d := nextDst + 1; nextDst := nextDst + 2
        steps := steps.push (fun k => lit sVar sh (op d (.shl .i64) [a, sVar] k))
        avail := avail.push d
      else if kind == 3 then
        let sh := shiftPool[(r1.toNat / 19) % shiftPool.size]!
        let sVar := nextDst; let d := nextDst + 1; nextDst := nextDst + 2
        steps := steps.push (fun k => lit sVar sh (op d (.lshr .i64) [a, sVar] k))
        avail := avail.push d
      else if kind == 4 then
        let d := nextDst; nextDst := nextDst + 1
        steps := steps.push (fun k => op d (.band .i64) [a, b] k)
        avail := avail.push d
      else if kind == 5 then
        let d := nextDst; nextDst := nextDst + 1
        steps := steps.push (fun k => op d (.bor .i64) [a, b] k)
        avail := avail.push d
      else if kind == 6 then
        let d := nextDst; nextDst := nextDst + 1
        steps := steps.push (fun k => op d (.bxor .i64) [a, b] k)
        avail := avail.push d
      else if kind == 7 then
        let d := nextDst; nextDst := nextDst + 1
        steps := steps.push (fun k => op d (.not .i64) [a] k)
        avail := avail.push d
      else if kind == 8 then
        let d := nextDst; nextDst := nextDst + 1
        steps := steps.push (fun k => op d (.add .i64) [a, b] k)
        avail := avail.push d
      else if kind == 9 then
        let d := nextDst; nextDst := nextDst + 1
        steps := steps.push (fun k => op d (.sub .i64) [a, b] k)
        avail := avail.push d
      else if kind == 10 then
        let sh := shiftPool[(r1.toNat / 23) % shiftPool.size]!
        let p2 := if sh < 63 then 2 ^ sh else 1
        let cVar := nextDst; let d := nextDst + 1; nextDst := nextDst + 2
        steps := steps.push (fun k => lit cVar p2 (op d (.mul .i64) [a, cVar] k))
        avail := avail.push d
      else if kind == 11 then
        let sh := shiftPool[(r1.toNat / 23) % shiftPool.size]!
        let p2 := if sh < 63 then 2 ^ sh else 1
        let cVar := nextDst; let d := nextDst + 1; nextDst := nextDst + 2
        steps := steps.push (fun k => lit cVar p2 (op d (.udiv .i64) [a, cVar] k))
        avail := avail.push d
      else if kind == 12 then
        let oddPool : Array Nat := #[3, 5, 7, 9, 11, 13, 15, 8, 16, 256]
        let dv := oddPool[(r1.toNat / 29) % oddPool.size]!
        let dVar := nextDst; let rVar := nextDst + 1; let zVar := nextDst + 2
        let cmpVar := nextDst + 3; let selVar := nextDst + 4; nextDst := nextDst + 5
        steps := steps.push (fun k =>
          lit dVar dv (op rVar (.urem .i64) [a, dVar]
            (lit zVar 0 (.letOp cmpVar (.scalar .i1) (.eq .i64) [rVar, zVar]
              (op selVar (.select .i64) [cmpVar, a, b] k)))))
        avail := avail.push selVar
      else if kind == 13 then
        let c := avail[(r3.toNat / 31) % avail.size]!
        let d := nextDst; nextDst := nextDst + 1
        steps := steps.push (fun k => op d (.select .i64) [c, a, b] k)
        avail := avail.push d
      else if kind == 14 then
        -- MBA `(a ||| b) + (a &&& b)` or `(a ^^^ b) + ((a &&& b) <<< 1)`
        let o1 := nextDst; let o2 := nextDst + 1; let sVar := nextDst + 2
        let shVar := nextDst + 3; let d := nextDst + 4; nextDst := nextDst + 5
        if r1.toNat % 2 == 0 then
          steps := steps.push (fun k =>
            op o1 (.bor .i64) [a, b] (op o2 (.band .i64) [a, b] (op d (.add .i64) [o1, o2] k)))
        else
          steps := steps.push (fun k =>
            op o1 (.bxor .i64) [a, b] (op o2 (.band .i64) [a, b]
              (lit sVar 1 (op shVar (.shl .i64) [o2, sVar] (op d (.add .i64) [o1, shVar] k)))))
        avail := avail.push d
      else
        let zVar := nextDst; let d := nextDst + 1; nextDst := nextDst + 2
        steps := steps.push (fun k => lit zVar 0 (op d (.add .i64) [a, zVar] k))
        avail := avail.push d
    let retVar := avail.back!
    let body := steps.foldr (fun f k => f k) (.ret retVar)
    out := out.push (cone s!"fuzz_{tag}_{idx}" body 3)
  return out.toList

private def checkRandomConesFuzz (root : System.FilePath) : IO Unit := do
  let fuzzDecls :=
    genRandomFuzzCones 300 0x7F4A7C159E3779B9 "s0" ++
    genRandomFuzzCones 300 2222 "s2222"
  let fuzzMod : LNIR0.Module := { moduleName := "FuzzCertFixture", decls := fuzzDecls }
  let fuzzOptMod := optimizeModuleCore (proposeDagModule DagLand.produce [] fuzzMod)
  let fuzzTriples := fuzzDecls.filterMap fun dRef =>
    (fuzzOptMod.findDecl? dRef.name).bind fun dOpt =>
      let fc := fastCheckDeclPair dRef dOpt fuzzDecls fuzzOptMod.decls
      if coneCertEligible dRef dOpt fc then some (dRef, dOpt, fc) else none
  check s!"fuzz generated >= 300 eligible cones (got {fuzzTriples.length})" (fuzzTriples.length ≥ 300)
  let (_, _, names) ← emitSplitArtifacts (root / "fuzz") "FuzzCertFixture"
    fuzzDecls fuzzOptMod.decls fuzzTriples
  check s!"all {fuzzTriples.length} random fuzz cones certified ({names.length})"
    (names.length == fuzzTriples.length)

def kernelCertE2E : CoreM Unit := do
  let root ← IO.FS.createTempDir
  try
    let (stage1, stage2, names) ← emitSplitArtifacts root "KernelCertFixture" corpus optDecls checkedTriples
    check s!"all cones certified ({names.length}/{corpus.length})" (names == corpus.map (·.name))
    let s1 ← IO.FS.readFile stage1
    let s2 ← IO.FS.readFile stage2
    for tok in forbiddenTokens do
      check s!"Stage-1 contains `{tok}`" (!containsSection s1 tok)
      check s!"Stage-2 contains `{tok}`" (!containsSection s2 tok)
    checkRejection (root / "reject")
    checkPerConeReplayFallback root
    checkRandomConesFuzz root
    checkClean "Stage-1" s1 "_csimp"
    checkClean "Stage-2" s2 "_lnir_veir_cert"
    let isDef (pre suffix : String) (line : String) := line.startsWith pre && containsSection line suffix
    checkMutantKilled "Stage-1 opt" (bumpEndpointResults s1 (isDef "def " "_opt (") "1") "_csimp"
    checkMutantKilled "Stage-1 ref" (bumpEndpointResults s1 (isDef "def " "_ref (") "1") "_csimp"
    checkMutantKilled "Stage-2 opt" (bumpEndpointResults s2 (isDef "private def " "_lnir_opt (") "1#64")
      "_lnir_veir_cert"
    checkMutantKilled "Stage-2 ref" (bumpEndpointResults s2 (isDef "private def " "_lnir_ref (") "1#64")
      "_lnir_veir_cert"
  finally
    IO.FS.removeDirAll root

#eval kernelCertE2E

end LeanNative.Tests.OptimizeKernelCert
