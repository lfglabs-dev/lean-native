import LeanNative.Transform.SimdLoopSpecialize
import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Proofs.Passes.WordPeepholeFacts
import LeanNative.Proofs.Passes.Wave3SimdSwarRules
import LeanNative.Proofs.Passes.Wave12SimdOmni
import LeanNative.Proofs.Par.ParCheck
import LeanNative.Proofs.Dataflow.LowerProofs

/-!
# Soundness of `SimdLoopSpecialize` (`LeanNative.Proofs.Passes.SimdLoopSpecializeProofs`)

Proves `PassSound` over `OmniEval` (`simdLoopSpecialize_passSound`) and full plan-to-`df`
`Runs df sum ∧ Runs body' sum ∧ v.eval* = some sum` equivalence for all three Wave-3 certified
loop lowerers (`lowerSwarZeroSimd`, `lowerNibbleClassifySimd`, `lowerTriAddSimd`) invoked live by
`LeanNative.Transform.SimdLoopSpecialize` in `Pipeline.defaultPasses` (`BuildExe`).
-/

namespace LeanNative.Proofs.Passes.SimdLoopSpecializeProofs

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Dataflow
open LeanNative.Certs.F2Simd
open LeanNative.Backend.SimdChoose
open LeanNative.Backend.SimdLower
open LeanNative.Transform.SimdLoopSpecialize
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)
open LeanNative.Proofs.Passes.WordPeepholeRules (lb_self lb_ne)
open LeanNative.Proofs.Passes.F2Simd (checkBoundedUnary_sound getLane_lt)
open LeanNative.Semantics.Wave2Specs (v4i64 portableShapes)
open LeanNative.Proofs.Passes.Wave3SimdSwarRules

/-! ## 1. Reusable Closed `UInt64` Loop Inversion & Forward `OmniEval` Combinator -/

private theorem ite_ne {α : Type _} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by
  split
  · rename_i hc; exact absurd hc h
  · rfl

private theorem ite_eq {α : Type _} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by
  split
  · rfl
  · rename_i hnc; exact absurd h hnc

private theorem lk_skip {env : VarEnv} {x y : VarId} {v w : Val}
    (h : env.lookup? y = some w) (hne : (y : Nat) ≠ (x : Nat)) :
    (env.bind x v).lookup? y = some w := by
  rw [lb_ne hne]; exact h

private theorem mapM_pair {f : VarId → Option Val} {x y : VarId} {vx vy : Val}
    (hx : f x = some vx) (hy : f y = some vy) :
    [x, y].mapM f = some [vx, vy] := by
  simp [hx, hy]

private theorem mapM_triple {f : VarId → Option Val} {x y z : VarId} {vx vy vz : Val}
    (hx : f x = some vx) (hy : f y = some vy) (hz : f z = some vz) :
    [x, y, z].mapM f = some [vx, vy, vz] := by
  simp [hx, hy, hz]

private theorem mapM_pair_inv {f : VarId → Option Val} {x y : VarId} {vs : List Val}
    {vx vy : Val} (h : [x, y].mapM f = some vs) (hx : f x = some vx) (hy : f y = some vy) :
    vs = [vx, vy] := by
  rw [mapM_pair hx hy] at h; exact (Option.some.inj h).symm

private theorem mapM_triple_inv {f : VarId → Option Val} {x y z : VarId} {vs : List Val}
    {vx vy vz : Val} (h : [x, y, z].mapM f = some vs)
    (hx : f x = some vx) (hy : f y = some vy) (hz : f z = some vz) :
    vs = [vx, vy, vz] := by
  rw [mapM_triple hx hy hz] at h; exact (Option.some.inj h).symm

def mkClosedLoop (hi : UInt64) (stepCode : Code) : Code :=
  litWord 2 hi (.guard (.wordUlt .i64 0 2) stepCode (.ret 1))

def mkClosedLoopBody (hi init : UInt64) (stepCode : Code) : Code :=
  .jp 0 loopParams (mkClosedLoop hi stepCode) (litWord 7 0 (litWord 8 init (.jmp 0 [7, 8])))

private theorem clamp64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := BitVec.and_allOnes

private theorem evalLit64 (x : UInt64) : evalLit (.word .i64 x.toBitVec) = word x := by
  simp [evalLit, word]

private theorem omni_litWord {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {Q : Val → Heap → Prop} (dst : VarId) (w : UInt64) (k : Code)
    (hk : OmniEval prog (env.bind dst (word w)) jps h k Q) :
    OmniEval prog env jps h (litWord dst w k) Q := by
  refine .letLit ?_; rwa [evalLit64]

private theorem wf_word64 (h : Heap) (x : UInt64) : valWellFormed h (word x) = true := by
  simp [valWellFormed, word]

private theorem evalGuard_ult64 {env : VarEnv} {h : Heap} {i : Nat} {hi : UInt64}
    (hsmall : i < UInt64.size)
    (h0 : env.lookup? 0 = some (word (UInt64.ofNat i)))
    (h2 : env.lookup? 2 = some (word hi)) :
    evalGuard (.wordUlt .i64 0 2) env h = some (decide (i < hi.toNat)) := by
  simp only [evalGuard, h0, h2, word, clamp64]
  change some (decide (i % UInt64.size < hi.toNat)) = _
  rw [Nat.mod_eq_of_lt hsmall]

theorem closedLoop_inv {prog : ProgEnv} {hi init : UInt64} {stepCode : Code}
    (stepFn : UInt64 → Nat → UInt64)
    (hStepInv : ∀ {env jps h Q} (i : Nat) (z : UInt64),
      i < hi.toNat →
      env.lookup? 0 = some (word (UInt64.ofNat i)) →
      env.lookup? 1 = some (word z) →
      OmniEval prog env jps h stepCode Q →
      ∃ eEnd iv av,
        [iv, av].mapM eEnd.lookup? =
          some [word (UInt64.ofNat (i + 1)), word (stepFn z i)] ∧
        OmniEval prog eEnd jps h (.jmp 0 [iv, av]) Q) :
    ∀ {env jps h Q},
      OmniEval prog env jps h (mkClosedLoopBody hi init stepCode) Q →
      Q (word ((List.range hi.toNat).foldl stepFn init)) h := by
  intro env jps h Q hE
  cases hE with
  | jp hk =>
    cases hk with
    | letLit hk1 =>
      cases hk1 with
      | letLit hj0 =>
        rw [evalLit64, evalLit64] at hj0
        cases hj0 with
        | jmp hargs hfind hbind hbody =>
          rcases mapM_pair_inv hargs (by simp [lookup_bind]; rfl) lb_self with rfl
          simp only [List.find?_cons, JPEntry.id, beq_self_eq_true,
            Option.some.injEq, JPEntry.mk.injEq] at hfind
          rcases hfind with ⟨_, rfl, rfl, rfl, rfl⟩
          simp only [loopParams, bindParamList, Option.some.injEq] at hbind
          subst hbind
          suffices ∀ (len i : Nat) (z : UInt64) (curEnv : VarEnv),
              i + len = hi.toNat →
              curEnv.lookup? 0 = some (word (UInt64.ofNat i)) →
              curEnv.lookup? 1 = some (word z) →
              OmniEval prog curEnv
                (JPEntry.mk 0 loopParams env jps (mkClosedLoop hi stepCode) ::
                  jps.filter (fun e => e.id != 0))
                h (mkClosedLoop hi stepCode) Q →
              Q (word ((List.range' i len).foldl stepFn z)) h by
            have h0 := this hi.toNat 0 init ((env.bind 0 (word 0)).bind 1 (word init))
              (Nat.zero_add _)
              (by rw [lb_ne (by decide), lb_self]; rfl)
              lb_self hbody
            rwa [← List.range_eq_range'] at h0
          intro len
          induction len with
          | zero =>
            intro i z curEnv hbound h0 h1 hL
            have hsmall : i < UInt64.size := by have := hi.toNat_lt_size; omega
            cases hL with
            | letLit hg =>
              rw [evalLit64] at hg
              have hguard := evalGuard_ult64 (env := curEnv.bind 2 (word hi)) (hi := hi) (h := h) hsmall
                (by rw [lb_ne (by decide)]; exact h0) lb_self
              rw [show decide (i < hi.toNat) = false by simp; omega] at hguard
              cases hg with
              | guardTrue hgT _ => rw [hguard] at hgT; cases hgT
              | guardFalse _ hret =>
                cases hret with
                | ret hretLk _ hQ =>
                  rw [lb_ne (by decide), h1] at hretLk
                  cases hretLk; exact hQ
          | succ rem ih =>
            intro i z curEnv hbound h0 h1 hL
            have hsmall : i < UInt64.size := by have := hi.toNat_lt_size; omega
            cases hL with
            | letLit hg =>
              rw [evalLit64] at hg
              have hguard := evalGuard_ult64 (env := curEnv.bind 2 (word hi)) (hi := hi) (h := h) hsmall
                (by rw [lb_ne (by decide)]; exact h0) lb_self
              rw [show decide (i < hi.toNat) = true by simp; omega] at hguard
              cases hg with
              | guardFalse hgF _ => rw [hguard] at hgF; cases hgF
              | guardTrue _ hstep =>
                obtain ⟨eEnd, iv, av, hmapEnd, hjmpEnd⟩ :=
                  hStepInv i z (by omega)
                    (by rw [lb_ne (by decide)]; exact h0)
                    (by rw [lb_ne (by decide)]; exact h1) hstep
                cases hjmpEnd with
                | jmp hargs' hfind' hbind' hnext =>
                  rw [hmapEnd] at hargs'; cases hargs'
                  simp only [List.find?_cons, JPEntry.id, beq_self_eq_true,
                    Option.some.injEq, JPEntry.mk.injEq] at hfind'
                  rcases hfind' with ⟨_, rfl, rfl, rfl, rfl⟩
                  simp only [loopParams, bindParamList, Option.some.injEq] at hbind'
                  subst hbind'
                  rw [List.range'_succ, List.foldl_cons]
                  exact ih (i + 1) (stepFn z i) _ (by omega)
                    (by rw [lb_ne (by decide), lb_self]) lb_self hnext

theorem closedLoop_fwd {prog : ProgEnv} {hi init : UInt64} {stepCode : Code}
    (stepFn : UInt64 → Nat → UInt64)
    (hStepFwd : ∀ {env jps h Q} (i : Nat) (z : UInt64),
      i < hi.toNat →
      env.lookup? 0 = some (word (UInt64.ofNat i)) →
      env.lookup? 1 = some (word z) →
      (∀ eEnd iv av,
        [iv, av].mapM eEnd.lookup? =
          some [word (UInt64.ofNat (i + 1)), word (stepFn z i)] →
        OmniEval prog eEnd jps h (.jmp 0 [iv, av]) Q) →
      OmniEval prog env jps h stepCode Q) :
    ∀ {env jps h Q},
      Q (word ((List.range hi.toNat).foldl stepFn init)) h →
      OmniEval prog env jps h (mkClosedLoopBody hi init stepCode) Q := by
  intro env jps h Q hQ
  let jpEntry := JPEntry.mk 0 loopParams env jps (mkClosedLoop hi stepCode)
  let jpsLoop := jpEntry :: jps.filter (fun e => e.id != 0)
  have hLoop : ∀ (len i : Nat) (z : UInt64) (curEnv : VarEnv),
      i + len = hi.toNat →
      curEnv.lookup? 0 = some (word (UInt64.ofNat i)) →
      curEnv.lookup? 1 = some (word z) →
      Q (word ((List.range' i len).foldl stepFn z)) h →
      OmniEval prog curEnv jpsLoop h (mkClosedLoop hi stepCode) Q := by
    intro len
    induction len with
    | zero =>
      intro i z curEnv hbound h0 h1 hQz
      have hsmall : i < UInt64.size := by have := hi.toNat_lt_size; omega
      refine omni_litWord 2 hi _ ?_
      have hguard := evalGuard_ult64 (env := curEnv.bind 2 (word hi)) (hi := hi) (h := h) hsmall
        (by rw [lb_ne (by decide)]; exact h0) lb_self
      rw [show decide (i < hi.toNat) = false by simp; omega] at hguard
      exact .guardFalse hguard (.ret (by rw [lb_ne (by decide)]; exact h1) (wf_word64 h z) hQz)
    | succ rem ih =>
      intro i z curEnv hbound h0 h1 hQz
      have hsmall : i < UInt64.size := by have := hi.toNat_lt_size; omega
      refine omni_litWord 2 hi _ ?_
      have hguard := evalGuard_ult64 (env := curEnv.bind 2 (word hi)) (hi := hi) (h := h) hsmall
        (by rw [lb_ne (by decide)]; exact h0) lb_self
      rw [show decide (i < hi.toNat) = true by simp; omega] at hguard
      refine .guardTrue hguard (hStepFwd i z (by omega)
        (by rw [lb_ne (by decide)]; exact h0)
        (by rw [lb_ne (by decide)]; exact h1) ?_)
      intro eEnd iv av hmap
      rw [List.range'_succ, List.foldl_cons] at hQz
      exact .jmp hmap rfl rfl (ih (i + 1) (stepFn z i)
        ((env.bind 0 (word (UInt64.ofNat (i + 1)))).bind 1 (word (stepFn z i)))
        (by omega) (by rw [lb_ne (by decide), lb_self]) lb_self hQz)
  refine .jp (omni_litWord 7 0 _ (omni_litWord 8 init _ ?_))
  have hargs0 : ([7, 8] : List VarId).mapM ((env.bind 7 (word 0)).bind 8 (word init)).lookup? =
      some [word 0, word init] :=
    mapM_pair (by simp [lookup_bind]) (by simp [lookup_bind])
  refine .jmp hargs0 rfl rfl ?_
  rw [List.range_eq_range'] at hQ
  exact hLoop hi.toNat 0 init ((env.bind 0 (word 0)).bind 1 (word init))
    (Nat.zero_add _) (by rw [lb_ne (by decide), lb_self]; rfl) lb_self hQ

/-! ## 2. Borrow-Free SWAR Zero-Byte Loop Equivalence & `evalSwarZero` Soundness -/

def swarStep (z : UInt64) (i : Nat) : UInt64 :=
  z + UInt64.ofBitVec (swarZeroByteMask64 (UInt64.ofNat i).toBitVec)

private def unrolledByteZeroGo (iBv : BitVec 64) : Nat → Nat → BitVec 64 → BitVec 64
  | 0, _, acc => acc
  | rem + 1, b, acc =>
    let hit :=
      if ((iBv >>> (8 * b)) &&& 0xFF#64) == 0#64 then
        BitVec.ofNat 64 (1 <<< (8 * b + 7))
      else 0#64
    unrolledByteZeroGo iBv rem (b + 1) (acc ||| hit)

private theorem unrolledByteZeroGo_bit (iBv : BitVec 64) :
    ∀ (rem b : Nat) (acc : BitVec 64) (k r : Nat),
      b + rem = 8 → k < 8 → r < 8 →
      (unrolledByteZeroGo iBv rem b acc).getLsbD (8 * k + r) =
        (acc.getLsbD (8 * k + r) ||
          (decide (b ≤ k) && decide (r = 7) && decide (extractByte64 iBv k = 0#8)))
  | 0, b, acc, k, r, hb, hk, _ => by
    have : ¬ (b ≤ k) := by omega
    simp [unrolledByteZeroGo, this]
  | rem + 1, b, acc, k, r, hb, hk, hr => by
    unfold unrolledByteZeroGo
    rw [unrolledByteZeroGo_bit iBv rem (b + 1) _ k r (by omega) hk hr, BitVec.getLsbD_or]
    have hpowBit : (BitVec.ofNat 64 (1 <<< (8 * b + 7))).getLsbD (8 * k + r) =
        (decide (b = k) && decide (r = 7)) := by
      have hshLt : 8 * b + 7 < 64 := by omega
      have hkrLt : 8 * k + r < 64 := by omega
      rw [BitVec.getLsbD_ofNat]
      simp only [hkrLt, decide_true, Bool.true_and, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases hbk : b = k
      · subst hbk
        by_cases hr7 : r = 7 <;> simp [hr7] <;> omega
      · have hne : 8 * b + 7 ≠ 8 * k + r := by omega
        simp [hbk, hne]
    have heqByte : (((iBv >>> (8 * b)) &&& 0xFF#64) == 0#64) = decide (extractByte64 iBv b = 0#8) := by
      have hbLt : (iBv >>> (8 * b)).toNat % 256 < 2 ^ 64 :=
        Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      have hLHS : (((iBv >>> (8 * b)) &&& 0xFF#64) == 0#64) =
          decide ((iBv >>> (8 * b)).toNat % 256 = 0) := by
        cases h : ((iBv >>> (8 * b)) &&& 0xFF#64 == 0#64)
        · simp only [beq_eq_false_iff_ne, ne_eq] at h
          symm; rw [decide_eq_false_iff_not]
          intro h0
          apply h
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod, h0]; rfl
        · simp only [beq_iff_eq] at h
          have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod] at ht
          symm; rw [decide_eq_true_eq]
          simpa using ht
      have hRHS : decide (extractByte64 iBv b = 0#8) =
          decide ((iBv >>> (8 * b)).toNat % 256 = 0) := by
        unfold extractByte64
        cases h : decide (BitVec.ofNat 8 (iBv >>> (8 * b)).toNat = 0#8)
        · simp only [decide_eq_false_iff_not] at h
          symm; rw [decide_eq_false_iff_not]
          intro h0; apply h; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat]; exact h0
        · simp only [decide_eq_true_eq] at h
          have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat] at ht
          symm; rw [decide_eq_true_eq]
          simpa using ht
      exact hLHS.trans hRHS.symm
    rw [heqByte]
    by_cases hbk : b = k
    · subst hbk
      have hnotSucc : decide (b + 1 ≤ b) = false := by simp
      have hleSelf : decide (b ≤ b) = true := by simp
      rw [hnotSucc, hleSelf]
      cases hex : decide (extractByte64 iBv b = 0#8) <;>
        cases hr7 : decide (r = 7) <;>
        cases acc.getLsbD (8 * b + r) <;>
        simp [hpowBit, hr7]
    · have hnotEq : decide (b = k) = false := by simp [hbk]
      have hleEquiv : decide (b + 1 ≤ k) = decide (b ≤ k) := by
        by_cases hle : b ≤ k
        · have : b + 1 ≤ k := by omega
          simp [hle, this]
        · have : ¬ (b + 1 ≤ k) := by omega
          simp [hle, this]
      rw [hleEquiv]
      cases decide (extractByte64 iBv b = 0#8) <;>
        simp [hpowBit, hnotEq]

private theorem unrolledByteZero_eq_swar (iBv : BitVec 64) :
    unrolledByteZeroGo iBv 8 0 0#64 = swarZeroByteMask64 iBv := by
  apply BitVec.eq_of_getLsbD_eq; intro m hm
  let k := m / 8
  let r := m % 8
  have hk : k < 8 := by omega
  have hr : r < 8 := Nat.mod_lt m (by decide)
  have hmEq : 8 * k + r = m := Nat.div_add_mod m 8
  rw [← hmEq, unrolledByteZeroGo_bit iBv 8 0 0#64 k r rfl hk hr,
    swarZeroByteMask64_bit_exact iBv hk hr]
  simp

private theorem emitUnrolledByteZeroGo_inv {prog : ProgEnv} {h : Heap} {Q : Val → Heap → Prop}
    {iU z : UInt64} :
    ∀ (rem b : Nat) (accVar : VarId) (accBv : BitVec 64) (env : VarEnv) (jps : JPEnv)
      (k : VarId → Code),
      b + rem = 8 →
      (accVar = 11 ∨ (80 ≤ accVar ∧ accVar < 80 + b)) →
      env.lookup? 0 = some (word iU) →
      env.lookup? 1 = some (word z) →
      env.lookup? 10 = some (word 0xFF) →
      env.lookup? 11 = some (word 0) →
      env.lookup? accVar = some (.word .i64 accBv) →
      OmniEval prog env jps h (emitUnrolledByteZeroGo 10 11 rem b accVar k) Q →
      ∃ env' maskVar,
        maskVar < 88 ∧
        env'.lookup? 0 = some (word iU) ∧
        env'.lookup? 1 = some (word z) ∧
        env'.lookup? maskVar = some (.word .i64 (unrolledByteZeroGo iU.toBitVec rem b accBv)) ∧
        OmniEval prog env' jps h (k maskVar) Q
  | 0, b, accVar, accBv, env, jps, k, hb, haccBound, h0, h1, _, _, hacc, hE => by
    have : accVar < 88 := by dsimp [VarId] at *; rcases haccBound with rfl | h2 <;> omega
    exact ⟨env, accVar, this, h0, h1, hacc, hE⟩
  | rem + 1, b, accVar, accBv, env, jps, k, hb, haccBound, h0, h1, h10, h11, hacc, hE => by
    have hb8 : b < 8 := by omega
    have haccNe : ∀ (v : Nat), 20 ≤ v → v < 80 → (accVar : Nat) ≠ v := by
      intro v hv1 hv2; dsimp [VarId] at haccBound ⊢; rcases haccBound with rfl | _ <;> omega
    dsimp only [emitUnrolledByteZeroGo] at hE
    cases hE with
    | letLit hE1 =>
      rw [evalLit64] at hE1
      cases hE1 with
      | letOp hA1 hO1 hE2 =>
        rcases mapM_pair_inv hA1
          (by simp only [lookup_bind]; dsimp [VarId]; rw [ite_ne (by omega)]; exact h0)
          lb_self with rfl
        have hshAmt : ((UInt64.ofNat (8 * b)).toBitVec &&& ScalarTy.i64.shiftMask64).toNat = 8 * b := by
          have hlt64 : 8 * b < 64 := by omega
          change ((BitVec.ofNat 64 (8 * b)) &&& 63#64).toNat = 8 * b
          rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt64 (by decide)),
            show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt64]
        simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self,
          ↓reduceIte, Option.some.injEq] at hO1
        rw [BitVec.ushiftRight_eq', hshAmt] at hO1
        subst hO1
        cases hE2 with
        | letOp hA2 hO2 hE3 =>
          rcases mapM_pair_inv hA2 lb_self
            (by repeat (rw [lb_ne])
                exact h10
                all_goals (dsimp [VarId]; omega)) with rfl
          simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self,
            ↓reduceIte, Option.some.injEq] at hO2
          subst hO2
          cases hE3 with
          | letOp hA3 hO3 hE4 =>
            rcases mapM_pair_inv hA3 lb_self
              (by repeat (rw [lb_ne])
                  exact h11
                  all_goals (dsimp [VarId]; omega)) with rfl
            simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self,
              ↓reduceIte, Option.some.injEq] at hO3
            subst hO3
            cases hE4 with
            | letLit hE5 =>
              rw [evalLit64] at hE5
              cases hE5 with
              | letOp hA5 hO5 hE6 =>
                rcases mapM_triple_inv hA5
                  (by rw [lb_ne (by dsimp [VarId]; omega), lb_self])
                  lb_self
                  (by repeat (rw [lb_ne])
                      exact h11
                      all_goals (dsimp [VarId]; omega)) with rfl
                simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self,
                  ↓reduceIte, Option.some.injEq] at hO5
                subst hO5
                cases hE6 with
                | letOp hA6 hO6 hE7 =>
                  rcases mapM_pair_inv hA6
                    (by repeat (rw [lb_ne])
                        exact hacc
                        all_goals (exact haccNe _ (by omega) (by omega)))
                    lb_self with rfl
                  simp only [evalPrimOp, clamp64, beq_self_eq_true, Bool.and_self,
                    ↓reduceIte, Option.some.injEq] at hO6
                  subst hO6
                  have hcondEq : (ScalarTy.i1.clamp (if ((iU.toBitVec >>> (8 * b)) &&& (0xFF : UInt64).toBitVec) ==
                      (0 : UInt64).toBitVec then 1#64 else 0#64) != 0#64) =
                      (((iU.toBitVec >>> (8 * b)) &&& 0xFF#64) == 0#64) := by
                    change (ScalarTy.i1.clamp (if ((iU.toBitVec >>> (8 * b)) &&& 0xFF#64) == 0#64
                        then 1#64 else 0#64) != 0#64) = _
                    cases ((iU.toBitVec >>> (8 * b)) &&& 0xFF#64) == 0#64 <;> decide
                  have hpowBv : (UInt64.ofNat (1 <<< (8 * b + 7))).toBitVec =
                      BitVec.ofNat 64 (1 <<< (8 * b + 7)) := rfl
                  have h0Bv : (0 : UInt64).toBitVec = 0#64 := rfl
                  rw [hcondEq, hpowBv, h0Bv] at hE7
                  refine emitUnrolledByteZeroGo_inv rem (b + 1) (80 + b) _ _ jps k
                    (by omega) (.inr ⟨by dsimp [VarId]; omega, by dsimp [VarId]; omega⟩)
                    ?_ ?_ ?_ ?_ lb_self hE7
                  · (repeat (apply lk_skip)); exact h0; all_goals (dsimp [VarId]; omega)
                  · (repeat (apply lk_skip)); exact h1; all_goals (dsimp [VarId]; omega)
                  · (repeat (apply lk_skip)); exact h10; all_goals (dsimp [VarId]; omega)
                  · (repeat (apply lk_skip)); exact h11; all_goals (dsimp [VarId]; omega)

theorem swarZero_omniEval_refine {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {Q : Val → Heap → Prop} (hi init : UInt64)
    (hE : OmniEval prog env jps h (swarZeroRefBody hi init) Q) :
    Q (word ((List.range hi.toNat).foldl swarStep init)) h ∧
    OmniEval prog env jps h (swarZeroOptBody hi init) Q := by
  have hQ : Q (word ((List.range hi.toNat).foldl swarStep init)) h := by
    refine closedLoop_inv (hi := hi) (init := init) swarStep (fun i z hiLt h0 h1 hstep => ?_) hE
    cases hstep with
    | letLit h1 =>
      rw [evalLit64] at h1
      cases h1 with
      | letLit h2 =>
        rw [evalLit64] at h2
        obtain ⟨env', maskVar, hmvLt, h0', h1', hmask', htail⟩ :=
          emitUnrolledByteZeroGo_inv 8 0 11 0#64 _ _ _ rfl (.inl rfl)
            (by rw [lb_ne (by decide), lb_ne (by decide)]; exact h0)
            (by rw [lb_ne (by decide), lb_ne (by decide)]; exact h1)
            (by rw [lb_ne (by decide)]; exact lb_self) lb_self lb_self h2
        rw [unrolledByteZero_eq_swar] at hmask'
        cases htail with
        | letOp hA1 hO1 ht1 =>
          rcases mapM_pair_inv hA1 h1' hmask' with rfl
          simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self,
            ↓reduceIte, Option.some.injEq] at hO1
          subst hO1
          cases ht1 with
          | letLit ht2 =>
            rw [evalLit64] at ht2
            cases ht2 with
            | letOp hA2 hO2 hJmp =>
              rcases mapM_pair_inv hA2 (by simp [lookup_bind, h0']; try rfl) lb_self with rfl
              simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self,
                ↓reduceIte, Option.some.injEq] at hO2
              subst hO2
              refine ⟨_, 92, 90, ?_, hJmp⟩
              have hiSucc : Val.word .i64 ((UInt64.ofNat i).toBitVec + (1 : UInt64).toBitVec) =
                  word (UInt64.ofNat (i + 1)) := by
                change word (UInt64.ofNat i + 1) = _
                rw [UInt64.ofNat_add]; rfl
              have hstepVal : Val.word .i64 (z.toBitVec + swarZeroByteMask64 (UInt64.ofNat i).toBitVec) =
                  word (swarStep z i) := rfl
              exact mapM_pair (by rw [lb_self, hiSucc]) (by simp [lookup_bind, hstepVal])
  refine ⟨hQ, closedLoop_fwd (hi := hi) (init := init) swarStep
    (fun {envF jpsF hF QF} i z _ h0 h1 kJmp => ?_) hQ⟩
  refine omni_litWord 3 0x7F7F7F7F7F7F7F7F _ ?_
  have op4 : evalPrimOp (.band .i64) [word (UInt64.ofNat i), word 0x7F7F7F7F7F7F7F7F] hF =
      some (.word .i64 ((UInt64.ofNat i).toBitVec &&& swarMask7F)) := by
    simp [evalPrimOp, word, swarMask7F]
  have op5 : evalPrimOp (.add .i64) [.word .i64 ((UInt64.ofNat i).toBitVec &&& swarMask7F),
      word 0x7F7F7F7F7F7F7F7F] hF =
      some (.word .i64 (((UInt64.ofNat i).toBitVec &&& swarMask7F) + swarMask7F)) := by
    simp [evalPrimOp, word, swarMask7F]
  have op6 : evalPrimOp (.bor .i64)
      [.word .i64 (((UInt64.ofNat i).toBitVec &&& swarMask7F) + swarMask7F), word (UInt64.ofNat i)] hF =
      some (.word .i64 ((((UInt64.ofNat i).toBitVec &&& swarMask7F) + swarMask7F) |||
        (UInt64.ofNat i).toBitVec)) := by
    simp [evalPrimOp, word]
  have op9 : evalPrimOp (.bor .i64)
      [.word .i64 ((((UInt64.ofNat i).toBitVec &&& swarMask7F) + swarMask7F) |||
        (UInt64.ofNat i).toBitVec), word 0x7F7F7F7F7F7F7F7F] hF =
      some (.word .i64 (((((UInt64.ofNat i).toBitVec &&& swarMask7F) + swarMask7F) |||
        (UInt64.ofNat i).toBitVec) ||| swarMask7F)) := by
    simp [evalPrimOp, word, swarMask7F]
  have op10 : evalPrimOp (.not .i64)
      [.word .i64 (((((UInt64.ofNat i).toBitVec &&& swarMask7F) + swarMask7F) |||
        (UInt64.ofNat i).toBitVec) ||| swarMask7F)] hF =
      some (.word .i64 (swarZeroByteMask64 (UInt64.ofNat i).toBitVec)) := by
    simp [evalPrimOp, swarZeroByteMask64]
  have op11 : evalPrimOp (.add .i64)
      [word z, .word .i64 (swarZeroByteMask64 (UInt64.ofNat i).toBitVec)] hF =
      some (word (swarStep z i)) := by
    simp [evalPrimOp, word, swarStep]
  have op13 : evalPrimOp (.add .i64) [word (UInt64.ofNat i), word 1] hF =
      some (word (UInt64.ofNat (i + 1))) := by
    have hsucc : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := by rw [UInt64.ofNat_add]; rfl
    rw [← hsucc]; simp [evalPrimOp, word]
  refine .letOp (mapM_pair (by simp [lookup_bind, h0]; try rfl) lb_self) op4 ?_
  refine .letOp (mapM_pair lb_self (by simp [lookup_bind]; try rfl)) op5 ?_
  refine .letOp (mapM_pair lb_self (by simp [lookup_bind, h0]; try rfl)) op6 ?_
  refine .letOp (mapM_pair lb_self (by simp [lookup_bind]; try rfl)) op9 ?_
  refine .letOp (by simp [lb_self]; try rfl) op10 ?_
  refine .letOp (mapM_pair (by simp [lookup_bind, h1]; try rfl) lb_self) op11 ?_
  refine omni_litWord 12 1 _ ?_
  refine .letOp (mapM_pair (by simp [lookup_bind, h0]; try rfl) lb_self) op13 ?_
  exact kJmp _ 13 11 (mapM_pair lb_self (by simp [lookup_bind]; try rfl))

/-! ## 3. Universal AND-Nibble Byte-Classifier Loop Equivalence & `evalNibbleClassify` Soundness -/

def nibbleStep (allowedBytes : List UInt8) (z : UInt64) (i : Nat) : UInt64 :=
  z + (if allowedBytesPred allowedBytes (i &&& 0xFF) then 1 else 0)

private theorem selectHalf128_getLane (tbl : Nat) {nib : Nat} (hnib : nib < 16) :
    let loWord : BitVec 64 := (UInt64.ofNat (tbl &&& ((1 <<< 64) - 1))).toBitVec
    let hiWord : BitVec 64 := (UInt64.ofNat ((tbl >>> 64) &&& ((1 <<< 64) - 1))).toBitVec
    let sh := ((BitVec.ofNat 64 (nib &&& 7)) <<< 3).toNat
    let sel := if (nib &&& 8) != 0 then hiWord else loWord
    ((sel >>> sh) &&& 0xFF#64).toNat = getLane 8 tbl nib := by
  intro loWord hiWord sh sel
  have hsh : sh = (nib % 8) * 8 := by
    dsimp only [sh]
    have h8_64 : 8 < 2 ^ 64 := by decide
    have h7 : nib &&& 7 = nib % 8 := by
      rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have hlt8 : nib % 8 < 8 := Nat.mod_lt nib (by decide)
    rw [h7, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hlt8 h8_64), Nat.shiftLeft_eq]
    have : (nib % 8) * 8 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this]
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 8
  · rw [testBit_getLane 8 tbl nib r hr, BitVec.toNat_and, Nat.testBit_and,
      show (0xFF#64 : BitVec 64).toNat.testBit r = true by
        rw [show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide, Nat.testBit_two_pow_sub_one]
        simp [hr],
      Bool.and_true, BitVec.toNat_ushiftRight, Nat.testBit_shiftRight, hsh]
    by_cases h8 : nib < 8
    · have h8and : (nib &&& 8) = 0 := by
        rcases nib with _ | _ | _ | _ | _ | _ | _ | _ | n <;> first | decide | omega
      have hsel : sel = loWord := by simp [sel, h8and]
      have hmod : nib % 8 = nib := Nat.mod_eq_of_lt h8
      have hbitLt : nib * 8 + r < 64 := by omega
      rw [hsel, hmod]
      dsimp only [loWord]
      change (BitVec.ofNat 64 (tbl &&& ((1 <<< 64) - 1))).toNat.testBit (nib * 8 + r) = _
      rw [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow,
        show decide (nib * 8 + r < 64) = true by simp [hbitLt], Bool.true_and,
        Nat.testBit_and, show ((1 <<< 64) - 1).testBit (nib * 8 + r) = true by
          rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]; simp [hbitLt],
        Bool.and_true]
    · have h8and : (nib &&& 8) ≠ 0 := by
        rcases nib with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
          first | decide | omega
      have hsel : sel = hiWord := by simp [sel, h8and]
      have hmod : nib % 8 = nib - 8 := by omega
      have hbitLt : (nib - 8) * 8 + r < 64 := by omega
      rw [hsel, hmod]
      dsimp only [hiWord]
      change (BitVec.ofNat 64 ((tbl >>> 64) &&& ((1 <<< 64) - 1))).toNat.testBit ((nib - 8) * 8 + r) = _
      rw [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow,
        show decide ((nib - 8) * 8 + r < 64) = true by simp [hbitLt], Bool.true_and,
        Nat.testBit_and, show ((1 <<< 64) - 1).testBit ((nib - 8) * 8 + r) = true by
          rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]; simp [hbitLt],
        Bool.and_true, Nat.testBit_shiftRight, show 64 + ((nib - 8) * 8 + r) = nib * 8 + r by omega]
  · have hL : ((sel >>> sh) &&& 0xFF#64).toNat < 2 ^ 8 := by
      rw [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have hR : getLane 8 tbl nib < 2 ^ 8 := getLane_lt 8 tbl nib
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hL (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hR (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem emitAllowedBytesOrGo_inv {prog : ProgEnv} {h : Heap} {Q : Val → Heap → Prop}
    {iU z : UInt64} {bNat : Nat} (hbLt : bNat < 256) :
    ∀ (bs : List UInt8) (idx : Nat) (accVar : VarId) (accBool : Bool)
      (env : VarEnv) (jps : JPEnv) (k : VarId → Code),
      (accVar = 12 ∨ (20 ≤ accVar ∧ accVar < 20 + 3 * idx)) →
      env.lookup? 0 = some (word iU) →
      env.lookup? 1 = some (word z) →
      env.lookup? 11 = some (word (UInt64.ofNat bNat)) →
      env.lookup? 13 = some (word 1) →
      env.lookup? accVar = some (word (if accBool then 1 else 0)) →
      OmniEval prog env jps h (emitAllowedBytesOrGo 11 13 bs idx accVar k) Q →
      ∃ env' hitVar,
        hitVar < 20 + 3 * (idx + bs.length) ∧
        env'.lookup? 0 = some (word iU) ∧
        env'.lookup? 1 = some (word z) ∧
        env'.lookup? 13 = some (word 1) ∧
        env'.lookup? hitVar =
          some (word (if (accBool || bs.any (fun c => bNat == c.toNat)) then 1 else 0)) ∧
        OmniEval prog env' jps h (k hitVar) Q
  | [], idx, accVar, accBool, env, jps, k, haccBound, h0, h1, _, h13, hacc, hE => by
    have hlt : accVar < 20 + 3 * (idx + 0) := by dsimp [VarId] at *; rcases haccBound with rfl | _ <;> omega
    simpa [List.any_nil] using ⟨env, accVar, hlt, h0, h1, h13, hacc, hE⟩
  | c :: rest, idx, accVar, accBool, env, jps, k, haccBound, h0, h1, h11, h13, hacc, hE => by
    have haccNe0 : (accVar : Nat) ≠ 20 + 3 * idx := by dsimp [VarId] at *; rcases haccBound with rfl | _ <;> omega
    have haccNe1 : (accVar : Nat) ≠ 20 + 3 * idx + 1 := by dsimp [VarId] at *; rcases haccBound with rfl | _ <;> omega
    dsimp only [emitAllowedBytesOrGo] at hE
    cases hE with
    | letLit hE1 =>
      rw [evalLit64] at hE1
      cases hE1 with
      | letOp hA1 hO1 hE2 =>
        rcases mapM_pair_inv hA1
          (by simp only [lookup_bind]; dsimp [VarId]; rw [ite_ne (by omega)]; exact h11)
          lb_self with rfl
        simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self,
          ↓reduceIte, Option.some.injEq] at hO1
        subst hO1
        cases hE2 with
        | letOp hA2 hO2 hE3 =>
          rcases mapM_triple_inv hA2 lb_self
            (by repeat (rw [lb_ne])
                exact h13
                all_goals (dsimp [VarId]; omega))
            (by rw [lb_ne haccNe1, lb_ne haccNe0]; exact hacc)
            with rfl
          simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self,
            ↓reduceIte, Option.some.injEq] at hO2
          subst hO2
          have hbvEq : ((UInt64.ofNat bNat).toBitVec == (UInt64.ofNat c.toNat).toBitVec) =
              (bNat == c.toNat) := by
            have hcLt : c.toNat < 256 := c.toBitVec.isLt
            cases h : (bNat == c.toNat)
            · simp only [beq_eq_false_iff_ne, ne_eq] at h ⊢
              intro heq; apply h
              have ht := congrArg BitVec.toNat heq
              change (BitVec.ofNat 64 bNat).toNat = (BitVec.ofNat 64 c.toNat).toNat at ht
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (Nat.lt_trans hbLt (by decide)),
                Nat.mod_eq_of_lt (Nat.lt_trans hcLt (by decide))] at ht
              exact ht
            · simp only [beq_iff_eq] at h ⊢
              subst h; rfl
          have hselVal : Val.word .i64
              (if ScalarTy.i1.clamp (if (UInt64.ofNat bNat).toBitVec ==
                  (UInt64.ofNat c.toNat).toBitVec then 1#64 else 0#64) != 0#64
                then (1 : UInt64).toBitVec
                else (if accBool then (1 : UInt64) else 0).toBitVec) =
              word (if (accBool || (bNat == c.toNat)) then 1 else 0) := by
            rw [hbvEq]
            cases accBool <;> cases (bNat == c.toNat) <;> rfl
          rw [hselVal] at hE3
          obtain ⟨env', hitVar, hlt, h0', h1', h13', hhit', htail⟩ :
              ∃ env' hitVar,
                hitVar < 20 + 3 * (idx + 1 + rest.length) ∧
                env'.lookup? 0 = some (word iU) ∧
                env'.lookup? 1 = some (word z) ∧
                env'.lookup? 13 = some (word 1) ∧
                env'.lookup? hitVar =
                  some (word (if ((accBool || (bNat == c.toNat)) ||
                    rest.any (fun c => bNat == c.toNat)) then 1 else 0)) ∧
                OmniEval prog env' jps h (k hitVar) Q := by
            refine emitAllowedBytesOrGo_inv hbLt rest (idx + 1) (20 + 3 * idx + 2)
              (accBool || (bNat == c.toNat)) _ jps k
              (.inr ⟨by dsimp [VarId]; omega, by dsimp [VarId]; omega⟩)
              ?_ ?_ ?_ ?_ lb_self hE3
            · (repeat (apply lk_skip)); exact h0; all_goals (dsimp [VarId]; omega)
            · (repeat (apply lk_skip)); exact h1; all_goals (dsimp [VarId]; omega)
            · (repeat (apply lk_skip)); exact h11; all_goals (dsimp [VarId]; omega)
            · (repeat (apply lk_skip)); exact h13; all_goals (dsimp [VarId]; omega)
          refine ⟨env', hitVar, by dsimp [VarId, List.length] at hlt ⊢; omega,
            h0', h1', h13', ?_, htail⟩
          simpa [List.any_cons, Bool.or_assoc] using hhit'

theorem nibbleClassify_omniEval_refine {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {Q : Val → Heap → Prop} (hi init : UInt64) (allowedBytes : List UInt8) (loTbl hiTbl : Nat)
    (hcert : f2NibblePredCert loTbl hiTbl (allowedBytesPred allowedBytes) = true)
    (hE : OmniEval prog env jps h (nibbleClassifyRefBody hi init allowedBytes) Q) :
    Q (word ((List.range hi.toNat).foldl (nibbleStep allowedBytes) init)) h ∧
    OmniEval prog env jps h (nibbleClassifyOptBody hi init loTbl hiTbl) Q := by
  have hQ : Q (word ((List.range hi.toNat).foldl (nibbleStep allowedBytes) init)) h := by
    refine closedLoop_inv (hi := hi) (init := init) (nibbleStep allowedBytes)
      (fun i z hiLt h0 h1 hstep => ?_) hE
    have hsmall : i < UInt64.size := by have := hi.toNat_lt_size; omega
    have hiNat : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt hsmall
    cases hstep with
    | letLit h1' =>
      rw [evalLit64] at h1'
      cases h1' with
      | letOp hA1 hO1 h2' =>
        rcases mapM_pair_inv hA1 (by simp [lookup_bind, h0]; try rfl) lb_self with rfl
        simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self,
          ↓reduceIte, Option.some.injEq] at hO1
        subst hO1
        have hbEq : Val.word .i64 ((UInt64.ofNat i).toBitVec &&& (0xFF : UInt64).toBitVec) =
            word (UInt64.ofNat (i &&& 0xFF)) := by
          unfold word; congr 1
          apply BitVec.eq_of_toNat_eq
          have hlt256 : (i &&& 0xFF) < 256 := by
            rw [show (0xFF : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
            exact Nat.mod_lt _ (by decide)
          rw [BitVec.toNat_and]
          change (BitVec.ofNat 64 i).toNat &&& 0xFF = (BitVec.ofNat 64 (i &&& 0xFF)).toNat
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show i < 2 ^ 64 from hsmall),
            Nat.mod_eq_of_lt (Nat.lt_trans hlt256 (by decide))]
        rw [hbEq] at h2'
        cases h2' with
        | letLit h3' =>
          rw [evalLit64] at h3'
          cases h3' with
          | letLit h4' =>
            rw [evalLit64] at h4'
            have hbLt : (i &&& 0xFF) < 256 := by
              rw [show (0xFF : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
              exact Nat.mod_lt _ (by decide)
            obtain ⟨env', hitVar, hhitLt, h0', h1'', h13', hhit', htail⟩ :=
              emitAllowedBytesOrGo_inv (iU := UInt64.ofNat i) (z := z) hbLt allowedBytes 0 12 false _ _ _
                (.inl rfl)
                (by simp [lookup_bind, h0])
                (by simp [lookup_bind, h1])
                (by simp [lookup_bind])
                lb_self
                (by simp [lookup_bind]) h4'
            simp only [Nat.zero_add, Bool.false_or] at hhitLt hhit'
            have hpredEq : allowedBytes.any (fun c => (i &&& 0xFF) == c.toNat) =
                allowedBytesPred allowedBytes (i &&& 0xFF) := by
              unfold allowedBytesPred
              rw [Nat.and_assoc, Nat.and_self]
            rw [hpredEq] at hhit'
            cases htail with
            | letOp hAt1 hOt1 ht2 =>
              rcases mapM_pair_inv hAt1 h1'' hhit' with rfl
              simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self,
                ↓reduceIte, Option.some.injEq] at hOt1
              subst hOt1
              cases ht2 with
              | letOp hAt2 hOt2 hJmp =>
                rcases mapM_pair_inv hAt2
                  (by simp only [lookup_bind]; dsimp [VarId]; rw [ite_ne (by omega)]; exact h0')
                  (by simp only [lookup_bind]; dsimp [VarId]; rw [ite_ne (by omega)]; exact h13') with rfl
                simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self,
                  ↓reduceIte, Option.some.injEq] at hOt2
                subst hOt2
                refine ⟨_, 20 + 3 * allowedBytes.length + 1, 20 + 3 * allowedBytes.length, ?_, hJmp⟩
                have hiSucc : Val.word .i64 ((UInt64.ofNat i).toBitVec + (1 : UInt64).toBitVec) =
                    word (UInt64.ofNat (i + 1)) := by
                  change word (UInt64.ofNat i + 1) = _
                  rw [UInt64.ofNat_add]; rfl
                have hstepVal : Val.word .i64 (z.toBitVec +
                    (if allowedBytesPred allowedBytes (i &&& 0xFF) then (1 : UInt64) else 0).toBitVec) =
                    word (nibbleStep allowedBytes z i) := rfl
                exact mapM_pair (by rw [lb_self, hiSucc])
                  (by rw [lb_ne (by dsimp [VarId]; omega), lb_self, hstepVal])
  refine ⟨hQ, closedLoop_fwd (hi := hi) (init := init) (nibbleStep allowedBytes)
    (fun {envF jpsF hF QF} i z hiLt h0 h1 kJmp => ?_) hQ⟩
  have hsmall : i < UInt64.size := by have := hi.toNat_lt_size; omega
  let iBv := (UInt64.ofNat i).toBitVec
  let loLo := UInt64.ofNat (loTbl &&& ((1 <<< 64) - 1))
  let loHi := UInt64.ofNat ((loTbl >>> 64) &&& ((1 <<< 64) - 1))
  let hiLo := UInt64.ofNat (hiTbl &&& ((1 <<< 64) - 1))
  let hiHi := UInt64.ofNat ((hiTbl >>> 64) &&& ((1 <<< 64) - 1))
  let loNib := i &&& 0x0F
  let hiNib := (i >>> 4) &&& 0x0F
  have hloNibLt : loNib < 16 := by
    dsimp only [loNib]; rw [show (0x0F : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hhiNibLt : hiNib < 16 := by
    dsimp only [hiNib]; rw [show (0x0F : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  refine omni_litWord 10 0x0F _ (omni_litWord 11 4 _ (omni_litWord 12 7 _
    (omni_litWord 13 8 _ (omni_litWord 14 3 _ (omni_litWord 15 0xFF _
    (omni_litWord 16 0 _ (omni_litWord 17 loLo _ (omni_litWord 18 loHi _
    (omni_litWord 19 hiLo _ (omni_litWord 20 hiHi _ ?_))))))))))
  generalize heL : (((((((((((envF.bind 10 (word 0x0F)).bind 11 (word 4)).bind 12 (word 7)).bind
    13 (word 8)).bind 14 (word 3)).bind 15 (word 0xFF)).bind 16 (word 0)).bind
    17 (word loLo)).bind 18 (word loHi)).bind 19 (word hiLo)).bind 20 (word hiHi)) = eL
  have heL_lk :
      eL.lookup? 0 = some (word (UInt64.ofNat i)) ∧
      eL.lookup? 1 = some (word z) ∧
      eL.lookup? 10 = some (word 0x0F) ∧
      eL.lookup? 11 = some (word 4) ∧
      eL.lookup? 12 = some (word 7) ∧
      eL.lookup? 13 = some (word 8) ∧
      eL.lookup? 14 = some (word 3) ∧
      eL.lookup? 15 = some (word 0xFF) ∧
      eL.lookup? 16 = some (word 0) ∧
      eL.lookup? 17 = some (word loLo) ∧
      eL.lookup? 18 = some (word loHi) ∧
      eL.lookup? 19 = some (word hiLo) ∧
      eL.lookup? 20 = some (word hiHi) := by
    rw [← heL]
    simp [lookup_bind, h0, h1]
  rcases heL_lk with ⟨he0, he1, he10, he11, he12, he13, he14, he15, he16, he17, he18, he19, he20⟩
  let v21 := iBv &&& 0x0F#64
  let v22 := v21 &&& 7#64
  let v23 := v22 <<< 3
  let v24 := v21 &&& 8#64
  let v25 := if v24 != 0#64 then loHi.toBitVec else loLo.toBitVec
  let v26 := v25 >>> (v23 &&& 63#64)
  let v27 := iBv >>> 4
  let v28 := v27 &&& 0x0F#64
  let v29 := v28 &&& 7#64
  let v30 := v29 <<< 3
  let v31 := v28 &&& 8#64
  let v32 := if v31 != 0#64 then hiHi.toBitVec else hiLo.toBitVec
  let v33 := v32 >>> (v30 &&& 63#64)
  let v34 := v26 &&& v33
  let v35 := v34 &&& 0xFF#64
  let v36 := if v35 != 0#64 then 1#64 else 0#64
  have hop21 : evalPrimOp (.band .i64) [word (UInt64.ofNat i), word 0x0F] hF = some (.word .i64 v21) := by
    simp [evalPrimOp, word, v21, iBv]
  have hop22 : evalPrimOp (.band .i64) [.word .i64 v21, word 7] hF = some (.word .i64 v22) := by
    simp [evalPrimOp, word, v22]
  have hop23 : evalPrimOp (.shl .i64) [.word .i64 v22, word 3] hF = some (.word .i64 v23) := by
    simp [evalPrimOp, word, v23]; rfl
  have hop24 : evalPrimOp (.band .i64) [.word .i64 v21, word 8] hF = some (.word .i64 v24) := by
    simp [evalPrimOp, word, v24]
  have hop25 : evalPrimOp (.select .i64) [.word .i64 v24, word loHi, word loLo] hF = some (.word .i64 v25) := by
    simp [evalPrimOp, word, v25]
  have hop26 : evalPrimOp (.lshr .i64) [.word .i64 v25, .word .i64 v23] hF = some (.word .i64 v26) := by
    simp [evalPrimOp, v26, ScalarTy.shiftMask64]
  have hop27 : evalPrimOp (.lshr .i64) [word (UInt64.ofNat i), word 4] hF = some (.word .i64 v27) := by
    simp [evalPrimOp, word, v27, iBv]; rfl
  have hop28 : evalPrimOp (.band .i64) [.word .i64 v27, word 0x0F] hF = some (.word .i64 v28) := by
    simp [evalPrimOp, word, v28]
  have hop29 : evalPrimOp (.band .i64) [.word .i64 v28, word 7] hF = some (.word .i64 v29) := by
    simp [evalPrimOp, word, v29]
  have hop30 : evalPrimOp (.shl .i64) [.word .i64 v29, word 3] hF = some (.word .i64 v30) := by
    simp [evalPrimOp, word, v30]; rfl
  have hop31 : evalPrimOp (.band .i64) [.word .i64 v28, word 8] hF = some (.word .i64 v31) := by
    simp [evalPrimOp, word, v31]
  have hop32 : evalPrimOp (.select .i64) [.word .i64 v31, word hiHi, word hiLo] hF = some (.word .i64 v32) := by
    simp [evalPrimOp, word, v32]
  have hop33 : evalPrimOp (.lshr .i64) [.word .i64 v32, .word .i64 v30] hF = some (.word .i64 v33) := by
    simp [evalPrimOp, v33, ScalarTy.shiftMask64]
  have hop34 : evalPrimOp (.band .i64) [.word .i64 v26, .word .i64 v33] hF = some (.word .i64 v34) := by
    simp [evalPrimOp, v34]
  have hop35 : evalPrimOp (.band .i64) [.word .i64 v34, word 0xFF] hF = some (.word .i64 v35) := by
    simp [evalPrimOp, word, v35]
  have hop36 : evalPrimOp (.select .i64) [.word .i64 v35, word 1, word 0] hF = some (.word .i64 v36) := by
    simp [evalPrimOp, word, v36]
  have hv35ToNat : v35.toNat = andNibbleByte loTbl hiTbl (i &&& 0xFF) := by
    have h16_64 : 16 < 2 ^ 64 := by decide
    have h8_64 : 8 < 2 ^ 64 := by decide
    have hv21 : v21 = BitVec.ofNat 64 loNib := by
      apply BitVec.eq_of_toNat_eq
      simp only [v21, iBv, BitVec.toNat_and, BitVec.toNat_ofNat,
        show 15 % 2 ^ 64 = 15 by decide,
        Nat.mod_eq_of_lt (Nat.lt_trans hloNibLt h16_64)]
      change (BitVec.ofNat 64 i).toNat &&& 15 = loNib
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 from hsmall)]
    have hv28 : v28 = BitVec.ofNat 64 hiNib := by
      apply BitVec.eq_of_toNat_eq
      simp only [v28, v27, iBv, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        show 15 % 2 ^ 64 = 15 by decide,
        Nat.mod_eq_of_lt (Nat.lt_trans hhiNibLt h16_64)]
      change (BitVec.ofNat 64 i).toNat >>> 4 &&& 15 = hiNib
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 from hsmall)]
    have hv23Mask : (v23 &&& 63#64).toNat = ((BitVec.ofNat 64 (loNib &&& 7)) <<< 3).toNat := by
      have hv22Eq : v22 = BitVec.ofNat 64 (loNib &&& 7) := by
        dsimp only [v22]; rw [hv21]; apply BitVec.eq_of_toNat_eq
        have hlt : (loNib &&& 7) < 8 := by
          rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ (by decide)
        simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hloNibLt h16_64),
          Nat.mod_eq_of_lt (Nat.lt_trans hlt h8_64)]
      dsimp only [v23]; rw [hv22Eq]
      have hshLt : ((BitVec.ofNat 64 (loNib &&& 7)) <<< 3).toNat < 64 := by
        have hlt8 : (loNib &&& 7) < 8 := by
          rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ (by decide)
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hlt8 h8_64), Nat.shiftLeft_eq]
        have : (loNib &&& 7) * 8 < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt this]; omega
      rw [BitVec.toNat_and, show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hshLt]
    have hv30Mask : (v30 &&& 63#64).toNat = ((BitVec.ofNat 64 (hiNib &&& 7)) <<< 3).toNat := by
      have hv29Eq : v29 = BitVec.ofNat 64 (hiNib &&& 7) := by
        dsimp only [v29]; rw [hv28]; apply BitVec.eq_of_toNat_eq
        have hlt : (hiNib &&& 7) < 8 := by
          rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ (by decide)
        simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hhiNibLt h16_64),
          Nat.mod_eq_of_lt (Nat.lt_trans hlt h8_64)]
      dsimp only [v30]; rw [hv29Eq]
      have hshLt : ((BitVec.ofNat 64 (hiNib &&& 7)) <<< 3).toNat < 64 := by
        have hlt8 : (hiNib &&& 7) < 8 := by
          rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ (by decide)
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hlt8 h8_64), Nat.shiftLeft_eq]
        have : (hiNib &&& 7) * 8 < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt this]; omega
      rw [BitVec.toNat_and, show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hshLt]
    have hv24Cond : (v24 != 0#64) = ((loNib &&& 8) != 0) := by
      dsimp only [v24]; rw [hv21]
      cases h : ((loNib &&& 8) != 0)
      · simp only [bne_eq_false_iff_eq] at h ⊢
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hloNibLt h16_64)]; exact h
      · simp only [bne_iff_ne, ne_eq] at h ⊢
        intro heq; apply h
        have ht := congrArg BitVec.toNat heq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hloNibLt h16_64)] at ht
        exact ht
    have hv31Cond : (v31 != 0#64) = ((hiNib &&& 8) != 0) := by
      dsimp only [v31]; rw [hv28]
      cases h : ((hiNib &&& 8) != 0)
      · simp only [bne_eq_false_iff_eq] at h ⊢
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hhiNibLt h16_64)]; exact h
      · simp only [bne_iff_ne, ne_eq] at h ⊢
        intro heq; apply h
        have ht := congrArg BitVec.toNat heq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hhiNibLt h16_64)] at ht
        exact ht
    have hloEntry := selectHalf128_getLane loTbl hloNibLt
    have hhiEntry := selectHalf128_getLane hiTbl hhiNibLt
    have hv26Eq : (v26 &&& 0xFF#64).toNat = getLane 8 loTbl loNib := by
      dsimp only [v26, v25]
      rw [BitVec.ushiftRight_eq', hv23Mask, hv24Cond]
      exact hloEntry
    have hv33Eq : (v33 &&& 0xFF#64).toNat = getLane 8 hiTbl hiNib := by
      dsimp only [v33, v32]
      rw [BitVec.ushiftRight_eq', hv30Mask, hv31Cond]
      exact hhiEntry
    have handDist : v35 = (v26 &&& 0xFF#64) &&& (v33 &&& 0xFF#64) := by
      dsimp only [v35, v34]; ext j _; simp; cases v26[j] <;> cases v33[j] <;> cases (0xFF#64 : BitVec 64)[j] <;> rfl
    rw [handDist, BitVec.toNat_and, hv26Eq, hv33Eq]
    unfold andNibbleByte
    have hloEq : (i &&& 0xFF) &&& 0x0F = loNib := by
      dsimp only [loNib]; rw [Nat.and_assoc]; rfl
    have hhiEq : ((i &&& 0xFF) >>> 4) &&& 0x0F = hiNib := by
      dsimp only [hiNib]
      apply Nat.eq_of_testBit_eq; intro j
      simp only [Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases hj : j < 4
      · have h0F : (0x0F : Nat).testBit j = true := by
          rcases j with _ | _ | _ | _ | j <;> first | decide | omega
        have hFF : (0xFF : Nat).testBit (4 + j) = true := by
          rcases j with _ | _ | _ | _ | j <;> first | decide | omega
        simp [h0F, hFF]
      · have h0F : (0x0F : Nat).testBit j = false := by
          rw [show (0x0F : Nat) = 2 ^ 4 - 1 by decide, Nat.testBit_two_pow_sub_one]; simp; omega
        simp [h0F]
    rw [hloEq, hhiEq]
  have hv36Eq : Val.word .i64 v36 =
      word (if allowedBytesPred allowedBytes (i &&& 0xFF) then 1 else 0) := by
    dsimp only [v36]
    have hv35Ne : (v35 != 0#64) = (andNibbleByte loTbl hiTbl (i &&& 0xFF) != 0) := by
      cases h : (andNibbleByte loTbl hiTbl (i &&& 0xFF) != 0)
      · simp only [bne_eq_false_iff_eq] at h ⊢
        apply BitVec.eq_of_toNat_eq; rw [hv35ToNat]; exact h
      · simp only [bne_iff_ne, ne_eq] at h ⊢
        intro heq; apply h; rw [← hv35ToNat, heq]; rfl
    rw [hv35Ne]
    have hbLt : (i &&& 0xFF) < 2 ^ 8 := by
      rw [show (0xFF : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have hbyte := checkBoundedUnary_sound hcert (i &&& 0xFF) hbLt
    cases hp : allowedBytesPred allowedBytes (i &&& 0xFF)
    · rw [hp] at hbyte
      cases ha : (andNibbleByte loTbl hiTbl (i &&& 0xFF) != 0)
      · rfl
      · rw [ha] at hbyte; simp at hbyte
    · rw [hp] at hbyte
      cases ha : (andNibbleByte loTbl hiTbl (i &&& 0xFF) != 0)
      · rw [ha] at hbyte; simp at hbyte
      · rfl
  have hop37 : evalPrimOp (.add .i64) [word z, .word .i64 v36] hF =
      some (word (nibbleStep allowedBytes z i)) := by
    rw [hv36Eq]; simp [evalPrimOp, word, nibbleStep]
  have hop39 : evalPrimOp (.add .i64) [word (UInt64.ofNat i), word 1] hF =
      some (word (UInt64.ofNat (i + 1))) := by
    have hsucc : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := by rw [UInt64.ofNat_add]; rfl
    rw [← hsucc]; simp [evalPrimOp, word]
  refine .letOp (mapM_pair he0 he10) hop21 ?_
  refine .letOp (mapM_pair lb_self (by simp [lookup_bind, he12]; try rfl)) hop22 ?_
  refine .letOp (mapM_pair lb_self (by simp [lookup_bind, he14]; try rfl)) hop23 ?_
  refine .letOp (mapM_pair (by simp [lookup_bind]; try rfl) (by simp [lookup_bind, he13]; try rfl)) hop24 ?_
  refine .letOp (mapM_triple lb_self (by simp [lookup_bind, he18]; try rfl)
    (by simp [lookup_bind, he17]; try rfl)) hop25 ?_
  refine .letOp (mapM_pair lb_self (by simp [lookup_bind]; try rfl)) hop26 ?_
  refine .letOp (mapM_pair (by simp [lookup_bind, he0]; try rfl) (by simp [lookup_bind, he11]; try rfl)) hop27 ?_
  generalize heM : (((((((eL.bind 21 (.word .i64 v21)).bind 22 (.word .i64 v22)).bind
    23 (.word .i64 v23)).bind 24 (.word .i64 v24)).bind 25 (.word .i64 v25)).bind
    26 (.word .i64 v26)).bind 27 (.word .i64 v27)) = eM
  have heM_lk :
      eM.lookup? 0 = some (word (UInt64.ofNat i)) ∧
      eM.lookup? 1 = some (word z) ∧
      eM.lookup? 10 = some (word 0x0F) ∧
      eM.lookup? 12 = some (word 7) ∧
      eM.lookup? 13 = some (word 8) ∧
      eM.lookup? 14 = some (word 3) ∧
      eM.lookup? 15 = some (word 0xFF) ∧
      eM.lookup? 16 = some (word 0) ∧
      eM.lookup? 19 = some (word hiLo) ∧
      eM.lookup? 20 = some (word hiHi) ∧
      eM.lookup? 26 = some (.word .i64 v26) ∧
      eM.lookup? 27 = some (.word .i64 v27) := by
    rw [← heM]
    simp [lookup_bind, he0, he1, he10, he12, he13, he14, he15, he16, he19, he20]
  rcases heM_lk with ⟨hm0, hm1, hm10, hm12, hm13, hm14, hm15, hm16, hm19, hm20, hm26, hm27⟩
  refine .letOp (mapM_pair hm27 hm10) hop28 ?_
  refine .letOp (mapM_pair lb_self (by simp [lookup_bind, hm12]; try rfl)) hop29 ?_
  refine .letOp (mapM_pair lb_self (by simp [lookup_bind, hm14]; try rfl)) hop30 ?_
  refine .letOp (mapM_pair (by simp [lookup_bind]; try rfl) (by simp [lookup_bind, hm13]; try rfl)) hop31 ?_
  refine .letOp (mapM_triple lb_self (by simp [lookup_bind, hm20]; try rfl)
    (by simp [lookup_bind, hm19]; try rfl)) hop32 ?_
  refine .letOp (mapM_pair lb_self (by simp [lookup_bind]; try rfl)) hop33 ?_
  refine omni_litWord 38 1 _ ?_
  generalize heT : (((((((eM.bind 28 (.word .i64 v28)).bind 29 (.word .i64 v29)).bind
    30 (.word .i64 v30)).bind 31 (.word .i64 v31)).bind 32 (.word .i64 v32)).bind
    33 (.word .i64 v33)).bind 38 (word 1)) = eT
  have heT_lk :
      eT.lookup? 0 = some (word (UInt64.ofNat i)) ∧
      eT.lookup? 1 = some (word z) ∧
      eT.lookup? 15 = some (word 0xFF) ∧
      eT.lookup? 16 = some (word 0) ∧
      eT.lookup? 26 = some (.word .i64 v26) ∧
      eT.lookup? 33 = some (.word .i64 v33) ∧
      eT.lookup? 38 = some (word 1) := by
    rw [← heT]
    simp [lookup_bind, hm0, hm1, hm15, hm16, hm26]
  rcases heT_lk with ⟨ht0, ht1, ht15, ht16, ht26, ht33, ht38⟩
  refine .letOp (mapM_pair ht26 ht33) hop34 ?_
  refine .letOp (mapM_pair lb_self (by simp [lookup_bind, ht15]; try rfl)) hop35 ?_
  refine .letOp (mapM_triple lb_self (by simp [lookup_bind, ht38]; try rfl)
    (by simp [lookup_bind, ht16]; try rfl)) hop36 ?_
  refine .letOp (mapM_pair (by simp [lookup_bind, ht1]; try rfl) lb_self) hop37 ?_
  refine .letOp (mapM_pair (by simp [lookup_bind, ht0]; try rfl) (by simp [lookup_bind, ht38]; try rfl)) hop39 ?_
  exact kJmp _ 39 37 (mapM_pair lb_self (by simp [lookup_bind]; try rfl))

/-! ## 4. `PassSound` for `SimdLoopSpecialize.runModule` (Live in `Pipeline.defaultPasses`) -/

private theorem matchSwarZeroRef_eq {df : Code} {hi init : UInt64}
    (h : matchSwarZeroRef? df = some (hi, init)) :
    df = swarZeroRefBody hi init := by
  rw [matchSwarZeroRef?.eq_def] at h
  cases hhdr : extractSwarZeroHeader? df with
  | none => rw [hhdr] at h; cases h
  | some p =>
    rcases p with ⟨hi', init'⟩
    rw [hhdr] at h; dsimp only at h
    split at h
    · rename_i heq; cases h; exact Code.exactEq_sound _ _ heq
    · cases h

private theorem matchNibbleClassifyRef_eq {df : Code} {hi init : UInt64} {bs : List UInt8}
    (h : matchNibbleClassifyRef? df = some (hi, init, bs)) :
    df = nibbleClassifyRefBody hi init bs := by
  rw [matchNibbleClassifyRef?.eq_def] at h
  cases hhdr : extractNibbleClassifyHeader? df with
  | none => rw [hhdr] at h; cases h
  | some t =>
    rcases t with ⟨hi', init', chain⟩
    rw [hhdr] at h; dsimp only at h
    split at h
    · rename_i hcond
      cases h
      exact Code.exactEq_sound _ _ (Bool.and_eq_true_iff.mp hcond).2
    · cases h

private theorem matchTriAddRef_eq {df : Code} {hi init : UInt64}
    (h : matchTriAddRef? df = some (hi, init)) :
    df = triAddRefBody hi init := by
  rw [matchTriAddRef?.eq_def] at h
  cases hhdr : extractSwarZeroHeader? df with
  | none => rw [hhdr] at h; cases h
  | some p =>
    rcases p with ⟨hi', init'⟩
    rw [hhdr] at h; dsimp only at h
    split at h
    · rename_i heq; cases h; exact Code.exactEq_sound _ _ heq
    · cases h

theorem runDecl_code_refine {progR progO : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {Q : Val → Heap → Prop} (d : Decl)
    (hfindD : progR.decls.find? (·.name == d.name) = some d)
    (hER : OmniEval progR env jps h d.body Q)
    (hEO : OmniEval progO env jps h d.body Q) :
    OmniEval progO env jps h (runDecl d).body Q := by
  have hNib : ∀ (u : Bool) {body' : Code} {v : VectorLoop},
      lowerNibbleClassifySimd d.body u = .simd body' v →
      OmniEval progO env jps h body' Q := by
    intro u body' v hn
    rw [lowerNibbleClassifySimd.eq_def] at hn
    cases hm : matchNibbleClassifyRef? d.body with
    | none => rw [hm] at hn; cases hn
    | some t =>
      rcases t with ⟨hi, init, bs⟩
      rw [hm] at hn; dsimp only at hn
      cases hs : synthNibbleTables? bs with
      | none => rw [hs] at hn; cases hn
      | some tbls =>
        rcases tbls with ⟨loTbl, hiTbl⟩
        cases u
        · by_cases hcert : f2NibblePredCert loTbl hiTbl (allowedBytesPred bs) = true
          · cases hp : preferNibbleLut bs.length (hi.toNat / 16) <;>
              simp [hs, hcert, hp] at hn
            rcases hn with ⟨rfl, _⟩
            rw [matchNibbleClassifyRef_eq hm] at hEO
            exact (nibbleClassify_omniEval_refine hi init bs loTbl hiTbl hcert hEO).2
          · simp [hs, hcert] at hn
        · by_cases hcert : f2NibblePredCert loTbl hiTbl (allowedBytesPred bs) = true
          · cases hp : preferNibbleLut bs.length (hi.toNat / 32) <;>
              simp [hs, hcert, hp] at hn
            rcases hn with ⟨rfl, _⟩
            rw [matchNibbleClassifyRef_eq hm] at hEO
            exact (nibbleClassify_omniEval_refine hi init bs loTbl hiTbl hcert hEO).2
          · simp [hs, hcert] at hn
  rw [runDecl.eq_def, specializeDeclFull.eq_def]
  generalize h1 : lowerSwarZeroSimd d.body defaultSimdProfile 4 = r1
  generalize h2 : lowerNibbleClassifySimd d.body true = r2
  generalize h3 : lowerNibbleClassifySimd d.body false = r3
  generalize h4 : lowerTriAddSimd d.body defaultSimdProfile 4 = r4
  split
  · cases r1 with
    | simd body' v =>
      rw [lowerSwarZeroSimd.eq_def] at h1
      cases hm : matchSwarZeroRef? d.body with
      | none => rw [hm] at h1; cases h1
      | some p =>
        rcases p with ⟨hi, init⟩
        rw [hm] at h1; dsimp only at h1
        split at h1
        · cases h1
          rw [matchSwarZeroRef_eq hm] at hEO
          exact (swarZero_omniEval_refine hi init hEO).2
        · cases h1
    | sequential _ | multicore _ _ _ =>
      cases r2 with
      | simd body' v =>
        dsimp only
        cases scalarNibbleProfitable d.body
        · exact hEO
        · exact hNib true h2
      | sequential _ | multicore _ _ _ =>
        cases r3 with
        | simd body' v =>
          dsimp only
          cases scalarNibbleProfitable d.body
          · exact hEO
          · exact hNib false h3
        | sequential _ | multicore _ _ _ =>
          cases r4 with
          | simd body' v =>
            rw [lowerTriAddSimd.eq_def] at h4
            cases hm : matchTriAddRef? d.body with
            | none => rw [hm] at h4; cases h4
            | some p =>
              rcases p with ⟨hi, init⟩
              rw [hm] at h4; dsimp only at h4
              split at h4
              · cases h4; rw [← matchTriAddRef_eq hm]; exact hEO
              · cases h4
          | sequential _ | multicore _ _ _ =>
            dsimp only
            split
            · exact Wave12SimdOmni.walkF2Code_refine hEO _ _
            · exact hEO
  · split
    · cases hmk : matchKernighanDecl? d with
      | some cert =>
        dsimp only
        exact Wave12SimdOmni.kernighanDecl_refine hfindD hmk hER
      | none =>
        cases hmc : matchCtzDecl? d with
        | some cert =>
          dsimp only
          exact Wave12SimdOmni.ctzDecl_refine hfindD hmc hER
        | none =>
          dsimp only
          split
          · exact Wave12SimdOmni.walkF2Code_refine hEO _ _
          · exact hEO
    · split
      · exact Wave12SimdOmni.walkF2Code_refine hEO _ _
      · exact hEO

/-! ## 5. Full-Loop Plan-to-`df` `Runs` & `VectorLoop.eval*` Soundness (`lower*Simd_sound`) -/

private theorem emitUnrolledByteZeroGo_fwd {prog : ProgEnv} {h : Heap} {Q : Val → Heap → Prop}
    {iU z : UInt64} (rem : Nat) :
    ∀ (b : Nat) (accVar : VarId) (accBv : BitVec 64) (env : VarEnv) (jps : JPEnv)
      (k : VarId → Code),
      b + rem = 8 →
      (accVar = 11 ∨ (80 ≤ accVar ∧ accVar < 80 + b)) →
      env.lookup? 0 = some (word iU) →
      env.lookup? 1 = some (word z) →
      env.lookup? 10 = some (word 0xFF) →
      env.lookup? 11 = some (word 0) →
      env.lookup? accVar = some (.word .i64 accBv) →
      (∀ env' maskVar,
        maskVar < 88 →
        env'.lookup? 0 = some (word iU) →
        env'.lookup? 1 = some (word z) →
        env'.lookup? maskVar = some (.word .i64 (unrolledByteZeroGo iU.toBitVec rem b accBv)) →
        OmniEval prog env' jps h (k maskVar) Q) →
      OmniEval prog env jps h (emitUnrolledByteZeroGo 10 11 rem b accVar k) Q := by
  induction rem with
  | zero =>
    intro b accVar accBv env jps k _ haccBound h0 h1 _ _ hacc hk
    have hlt : accVar < 88 := by dsimp [VarId] at *; rcases haccBound with rfl | _ <;> omega
    exact hk env accVar hlt h0 h1 hacc
  | succ rem ih =>
    intro b accVar accBv env jps k hb haccBound h0 h1 h10 h11 hacc hk
    have haccNe : ∀ (v : Nat), 20 ≤ v → v < 80 → (accVar : Nat) ≠ v := by
      intro v hv1 hv2; dsimp [VarId] at haccBound ⊢; rcases haccBound with rfl | _ <;> omega
    dsimp only [emitUnrolledByteZeroGo]
    refine omni_litWord (20 + 6 * b) (UInt64.ofNat (8 * b)) _ ?_
    have hshAmt : ((UInt64.ofNat (8 * b)).toBitVec &&& ScalarTy.i64.shiftMask64).toNat = 8 * b := by
      have hlt64 : 8 * b < 64 := by omega
      change ((BitVec.ofNat 64 (8 * b)) &&& 63#64).toNat = 8 * b
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt64 (by decide)),
        show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt64]
    let shBv := iU.toBitVec >>> (8 * b)
    let byBv := shBv &&& 0xFF#64
    let isZ := byBv == 0#64
    let hitBv : BitVec 64 := if isZ then BitVec.ofNat 64 (1 <<< (8 * b + 7)) else 0#64
    have hop1 : evalPrimOp (.lshr .i64) [word iU, word (UInt64.ofNat (8 * b))] h =
        some (.word .i64 shBv) := by
      simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self,
        ↓reduceIte, BitVec.ushiftRight_eq', hshAmt, shBv]
    have hop2 : evalPrimOp (.band .i64) [.word .i64 shBv, word 0xFF] h =
        some (.word .i64 byBv) := by
      have hff : (0xFF : UInt64).toBitVec = 0xFF#64 := by decide
      simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self, ↓reduceIte, hff, byBv]
    have hop3 : evalPrimOp (.eq .i64) [.word .i64 byBv, word 0] h =
        some (.word .i1 (if isZ then 1#64 else 0#64)) := by
      have h0bv : (0 : UInt64).toBitVec = 0#64 := by decide
      simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self, ↓reduceIte, h0bv, isZ]
    have hop5 : evalPrimOp (.select .i64)
        [.word .i1 (if isZ then 1#64 else 0#64),
         word (UInt64.ofNat (1 <<< (8 * b + 7))), word 0] h =
        some (.word .i64 hitBv) := by
      have hc : (ScalarTy.i1.clamp (if isZ then 1#64 else 0#64) != 0#64) = isZ := by
        generalize isZ = zB; cases zB <;> decide
      have h0bv : (0 : UInt64).toBitVec = 0#64 := by decide
      have hpow : (UInt64.ofNat (1 <<< (8 * b + 7))).toBitVec = BitVec.ofNat 64 (1 <<< (8 * b + 7)) := by
        apply BitVec.eq_of_toNat_eq
        change (UInt64.ofNat (1 <<< (8 * b + 7))).toNat = (BitVec.ofNat 64 (1 <<< (8 * b + 7))).toNat
        rw [UInt64.toNat_ofNat', BitVec.toNat_ofNat]
      simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        hc, h0bv, hpow, hitBv]
    have hop6 : evalPrimOp (.bor .i64) [.word .i64 accBv, .word .i64 hitBv] h =
        some (.word .i64 (accBv ||| hitBv)) := by
      simp only [evalPrimOp, clamp64, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    refine .letOp (mapM_pair
      (by simp only [lookup_bind]; dsimp [VarId]; rw [ite_ne (by omega)]; exact h0)
      lb_self) hop1 ?_
    refine .letOp (mapM_pair lb_self
      (by (repeat (apply lk_skip)); exact h10; all_goals (dsimp [VarId]; omega))) hop2 ?_
    refine .letOp (mapM_pair lb_self
      (by (repeat (apply lk_skip)); exact h11; all_goals (dsimp [VarId]; omega))) hop3 ?_
    refine omni_litWord (20 + 6 * b + 4) (UInt64.ofNat (1 <<< (8 * b + 7))) _ ?_
    refine .letOp (mapM_triple
      (by rw [lb_ne (by dsimp [VarId]; omega), lb_self])
      lb_self
      (by (repeat (apply lk_skip)); exact h11; all_goals (dsimp [VarId]; omega))) hop5 ?_
    refine .letOp (mapM_pair
      (by (repeat (apply lk_skip)); exact hacc; all_goals (exact haccNe _ (by omega) (by omega)))
      lb_self) hop6 ?_
    refine ih (b + 1) (80 + b) (accBv ||| hitBv) _ jps k
      (by omega) (.inr ⟨by dsimp [VarId]; omega, by dsimp [VarId]; omega⟩)
      ?_ ?_ ?_ ?_ lb_self ?_
    · (repeat (apply lk_skip)); exact h0; all_goals (dsimp [VarId]; omega)
    · (repeat (apply lk_skip)); exact h1; all_goals (dsimp [VarId]; omega)
    · (repeat (apply lk_skip)); exact h10; all_goals (dsimp [VarId]; omega)
    · (repeat (apply lk_skip)); exact h11; all_goals (dsimp [VarId]; omega)
    · intro env' maskVar hlt h0' h1' hmask'
      refine hk env' maskVar hlt h0' h1' ?_
      rw [unrolledByteZeroGo]
      exact hmask'

theorem swarZeroRef_runs (hi init : UInt64) :
    Runs (swarZeroRefBody hi init) ((List.range hi.toNat).foldl swarStep init) := by
  refine closedLoop_fwd (hi := hi) (init := init) swarStep
    (fun {envF jpsF hF QF} i z _ h0 h1 kJmp => ?_) ⟨rfl, rfl⟩
  refine omni_litWord 10 0xFF _ (omni_litWord 11 0 _ ?_)
  refine emitUnrolledByteZeroGo_fwd 8 0 11 0#64 _ jpsF _ rfl (.inl rfl)
    (by rw [lb_ne (by decide), lb_ne (by decide)]; exact h0)
    (by rw [lb_ne (by decide), lb_ne (by decide)]; exact h1)
    (by rw [lb_ne (by decide)]; exact lb_self) lb_self lb_self ?_
  intro env' maskVar hmvLt h0' h1' hmask'
  rw [unrolledByteZero_eq_swar] at hmask'
  have hop90 : evalPrimOp (.add .i64)
      [word z, .word .i64 (swarZeroByteMask64 (UInt64.ofNat i).toBitVec)] hF =
      some (word (swarStep z i)) := by
    simp [evalPrimOp, word, swarStep]
  have hop92 : evalPrimOp (.add .i64) [word (UInt64.ofNat i), word 1] hF =
      some (word (UInt64.ofNat (i + 1))) := by
    have hsucc : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := by rw [UInt64.ofNat_add]; rfl
    rw [← hsucc]; simp [evalPrimOp, word]
  refine .letOp (mapM_pair h1' hmask') hop90 ?_
  refine omni_litWord 91 1 _ ?_
  refine .letOp (mapM_pair
    (by rw [lb_ne (by decide), lb_ne (by decide)]; exact h0')
    lb_self) hop92 ?_
  exact kJmp _ 92 90 (mapM_pair lb_self
    (by rw [lb_ne (by decide), lb_ne (by decide)]; exact lb_self))

private theorem runBlock4_eq_foldl (f : UInt64 → UInt64)
    (block : List UInt64 → Option (List UInt64))
    (run : List UInt64 → UInt64 → Option UInt64)
    (hblk : ∀ a b c d, block [a, b, c, d] = some [f a, f b, f c, f d])
    (h0 : ∀ z, run [] z = some z)
    (h1 : ∀ a z, run [a] z = (do let ys ← block [a, 0, 0, 0]; pure ((ys.take 1).foldl (· + ·) z)))
    (h2 : ∀ a b z, run [a, b] z = (do let ys ← block [a, b, 0, 0]; pure ((ys.take 2).foldl (· + ·) z)))
    (h3 : ∀ a b c z, run [a, b, c] z = (do let ys ← block [a, b, c, 0]; pure ((ys.take 3).foldl (· + ·) z)))
    (h4 : ∀ a b c d rest z, run (a :: b :: c :: d :: rest) z =
      (do let ys ← block [a, b, c, d]; run rest (ys.foldl (· + ·) z))) :
    ∀ (xs : List UInt64) (seed : UInt64),
      run xs seed = some (xs.foldl (fun acc w => acc + f w) seed)
  | [], seed => h0 seed
  | [a], seed => by rw [h1, hblk]; rfl
  | [a, b], seed => by rw [h2, hblk]; rfl
  | [a, b, c], seed => by rw [h3, hblk]; rfl
  | a :: b :: c :: d :: rest, seed => by
    rw [h4, hblk]
    exact runBlock4_eq_foldl f block run hblk h0 h1 h2 h3 h4 rest
      ((((seed + f a) + f b) + f c) + f d)

private theorem runSwarZero_eq_foldl (hi init : UInt64) (xs : List UInt64) (seed : UInt64) :
    VectorLoop.runSwarZero
      ⟨hi, init, 4, identityRoute, swarZeroByteInstrs 4⟩ xs seed =
      some (xs.foldl
        (fun acc w => acc + UInt64.ofBitVec (swarZeroByteMask64 w.toBitVec)) seed) :=
  runBlock4_eq_foldl
    (fun w => UInt64.ofBitVec (swarZeroByteMask64 w.toBitVec))
    (VectorLoop.swarZeroBlock ⟨hi, init, 4, identityRoute, swarZeroByteInstrs 4⟩)
    (VectorLoop.runSwarZero ⟨hi, init, 4, identityRoute, swarZeroByteInstrs 4⟩)
    (fun a b c d => lowerSwarZeroSimd_block_eq hi init a b c d)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) xs seed

/-- **Full-Loop Plan-to-`df` Soundness for `lowerSwarZeroSimd`**:
Whenever `lowerSwarZeroSimd df h 4 = .simd body' v`, there exists a unique final accumulator `sum`
such that the source loop `df`, the specialized borrow-free SWAR loop `body'`, and the `<4 x i64>`
LLVM vector loop `v.evalSwarZero` (across all full blocks and padded tails) all evaluate to `sum`. -/
theorem lowerSwarZeroSimd_sound (df body' : Code) (h : HardwareProfile) (v : VectorLoop)
    (hlow : lowerSwarZeroSimd df h 4 = .simd body' v) :
    ∃ sum : UInt64,
      Runs df sum ∧ Runs body' sum ∧ v.evalSwarZero = some sum := by
  rw [lowerSwarZeroSimd.eq_def] at hlow
  cases hm : matchSwarZeroRef? df with
  | none => rw [hm] at hlow; cases hlow
  | some p =>
    rcases p with ⟨hi, init⟩
    rw [hm] at hlow; dsimp only at hlow
    split at hlow
    · injection hlow with hbody hv
      subst hbody hv
      have hdf := matchSwarZeroRef_eq hm
      subst hdf
      let sum := (List.range hi.toNat).foldl swarStep init
      have hRef : Runs (swarZeroRefBody hi init) sum := swarZeroRef_runs hi init
      have hOpt : Runs (swarZeroOptBody hi init) sum := (swarZero_omniEval_refine hi init hRef).2
      refine ⟨sum, hRef, hOpt, ?_⟩
      unfold VectorLoop.evalSwarZero
      dsimp only
      rw [runSwarZero_eq_foldl hi init, List.foldl_map]
      rfl
    · cases hlow

private theorem emitAllowedBytesOrGo_fwd {prog : ProgEnv} {h : Heap} {Q : Val → Heap → Prop}
    {iU z : UInt64} {bNat : Nat} (hbLt : bNat < 256) :
    ∀ (bs : List UInt8) (idx : Nat) (accVar : VarId) (accBool : Bool)
      (env : VarEnv) (jps : JPEnv) (k : VarId → Code),
      (accVar = 12 ∨ (20 ≤ accVar ∧ accVar < 20 + 3 * idx)) →
      env.lookup? 0 = some (word iU) →
      env.lookup? 1 = some (word z) →
      env.lookup? 11 = some (word (UInt64.ofNat bNat)) →
      env.lookup? 13 = some (word 1) →
      env.lookup? accVar = some (word (if accBool then 1 else 0)) →
      (∀ env' hitVar,
        hitVar < 20 + 3 * (idx + bs.length) →
        env'.lookup? 0 = some (word iU) →
        env'.lookup? 1 = some (word z) →
        env'.lookup? 13 = some (word 1) →
        env'.lookup? hitVar =
          some (word (if (accBool || bs.any (fun c => bNat == c.toNat)) then 1 else 0)) →
        OmniEval prog env' jps h (k hitVar) Q) →
      OmniEval prog env jps h (emitAllowedBytesOrGo 11 13 bs idx accVar k) Q
  | [], idx, accVar, accBool, env, jps, k, haccBound, h0, h1, _, h13, hacc, hk => by
    have hlt : accVar < 20 + 3 * (idx + 0) := by dsimp [VarId] at *; rcases haccBound with rfl | _ <;> omega
    exact hk env accVar hlt h0 h1 h13 (by simpa [List.any_nil] using hacc)
  | c :: rest, idx, accVar, accBool, env, jps, k, haccBound, h0, h1, h11, h13, hacc, hk => by
    have haccNe0 : (accVar : Nat) ≠ 20 + 3 * idx := by dsimp [VarId] at *; rcases haccBound with rfl | _ <;> omega
    have haccNe1 : (accVar : Nat) ≠ 20 + 3 * idx + 1 := by dsimp [VarId] at *; rcases haccBound with rfl | _ <;> omega
    dsimp only [emitAllowedBytesOrGo]
    refine omni_litWord (20 + 3 * idx) (UInt64.ofNat c.toNat) _ ?_
    have hbvEq : ((UInt64.ofNat bNat).toBitVec == (UInt64.ofNat c.toNat).toBitVec) =
        (bNat == c.toNat) := by
      have hcLt : c.toNat < 256 := c.toBitVec.isLt
      cases h : (bNat == c.toNat)
      · simp only [beq_eq_false_iff_ne, ne_eq] at h ⊢
        intro heq; apply h
        have ht := congrArg BitVec.toNat heq
        change (BitVec.ofNat 64 bNat).toNat = (BitVec.ofNat 64 c.toNat).toNat at ht
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hbLt (by decide)),
          Nat.mod_eq_of_lt (Nat.lt_trans hcLt (by decide))] at ht
        exact ht
      · simp only [beq_iff_eq] at h ⊢; subst h; rfl
    have hop1 : evalPrimOp (.eq .i64) [word (UInt64.ofNat bNat), word (UInt64.ofNat c.toNat)] h =
        some (.word .i1 (if bNat == c.toNat then 1#64 else 0#64)) := by
      simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self, ↓reduceIte, hbvEq]
    have hop2 : evalPrimOp (.select .i64)
        [.word .i1 (if bNat == c.toNat then 1#64 else 0#64), word 1,
         word (if accBool then 1 else 0)] h =
        some (word (if (accBool || (bNat == c.toNat)) then 1 else 0)) := by
      simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      cases accBool <;> cases (bNat == c.toNat) <;> rfl
    refine .letOp (mapM_pair
      (by simp only [lookup_bind]; dsimp [VarId]; rw [ite_ne (by omega)]; exact h11)
      lb_self) hop1 ?_
    refine .letOp (mapM_triple lb_self
      (by (repeat (apply lk_skip)); exact h13; all_goals (dsimp [VarId]; omega))
      (by rw [lb_ne haccNe1, lb_ne haccNe0]; exact hacc)) hop2 ?_
    refine emitAllowedBytesOrGo_fwd (iU := iU) (z := z) hbLt rest (idx + 1) (20 + 3 * idx + 2)
      (accBool || (bNat == c.toNat)) _ jps k
      (.inr ⟨by dsimp [VarId]; omega, by dsimp [VarId]; omega⟩)
      ?_ ?_ ?_ ?_ lb_self ?_
    · (repeat (apply lk_skip)); exact h0; all_goals (dsimp [VarId]; omega)
    · (repeat (apply lk_skip)); exact h1; all_goals (dsimp [VarId]; omega)
    · (repeat (apply lk_skip)); exact h11; all_goals (dsimp [VarId]; omega)
    · (repeat (apply lk_skip)); exact h13; all_goals (dsimp [VarId]; omega)
    · intro env' hitVar hlt h0' h1' h13' hhit'
      refine hk env' hitVar (by dsimp [VarId, List.length] at hlt ⊢; omega) h0' h1' h13' ?_
      simpa [List.any_cons, Bool.or_assoc] using hhit'

theorem nibbleClassifyRef_runs (hi init : UInt64) (allowedBytes : List UInt8) :
    Runs (nibbleClassifyRefBody hi init allowedBytes)
      ((List.range hi.toNat).foldl (nibbleStep allowedBytes) init) := by
  refine closedLoop_fwd (hi := hi) (init := init) (nibbleStep allowedBytes)
    (fun {envF jpsF hF QF} i z hiLt h0 h1 kJmp => ?_) ⟨rfl, rfl⟩
  have hsmall : i < UInt64.size := by have := hi.toNat_lt_size; omega
  have hbLt : (i &&& 0xFF) < 256 := by
    rw [show (0xFF : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hop11 : evalPrimOp (.band .i64) [word (UInt64.ofNat i), word 0xFF] hF =
      some (word (UInt64.ofNat (i &&& 0xFF))) := by
    simp only [evalPrimOp, word, clamp64, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Option.some.injEq, Val.word.injEq, true_and]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (BitVec.ofNat 64 i).toNat &&& 0xFF = (BitVec.ofNat 64 (i &&& 0xFF)).toNat
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show i < 2 ^ 64 from hsmall),
      Nat.mod_eq_of_lt (Nat.lt_trans hbLt (by decide))]
  refine omni_litWord 10 0xFF _ ?_
  refine .letOp (mapM_pair (by simp [lookup_bind, h0]; try rfl) lb_self) hop11 ?_
  refine omni_litWord 12 0 _ (omni_litWord 13 1 _ ?_)
  refine emitAllowedBytesOrGo_fwd (iU := UInt64.ofNat i) (z := z) hbLt allowedBytes 0 12 false _ jpsF _
    (.inl rfl)
    (by simp [lookup_bind, h0])
    (by simp [lookup_bind, h1])
    (by simp [lookup_bind])
    lb_self
    (by simp [lookup_bind]) ?_
  intro env' hitVar hhitLt h0' h1' h13' hhit'
  simp only [Nat.zero_add, Bool.false_or] at hhitLt hhit'
  have hpredEq : allowedBytes.any (fun c => (i &&& 0xFF) == c.toNat) =
      allowedBytesPred allowedBytes (i &&& 0xFF) := by
    unfold allowedBytesPred; rw [Nat.and_assoc, Nat.and_self]
  rw [hpredEq] at hhit'
  have hopt1 : evalPrimOp (.add .i64)
      [word z, word (if allowedBytesPred allowedBytes (i &&& 0xFF) then 1 else 0)] hF =
      some (word (nibbleStep allowedBytes z i)) := by
    simp [evalPrimOp, word, nibbleStep]
  have hopt2 : evalPrimOp (.add .i64) [word (UInt64.ofNat i), word 1] hF =
      some (word (UInt64.ofNat (i + 1))) := by
    have hsucc : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := by rw [UInt64.ofNat_add]; rfl
    rw [← hsucc]; simp [evalPrimOp, word]
  refine .letOp (mapM_pair h1' hhit') hopt1 ?_
  refine .letOp (mapM_pair
    (by simp only [lookup_bind]; dsimp [VarId]; rw [ite_ne (by omega)]; exact h0')
    (by simp only [lookup_bind]; dsimp [VarId]; rw [ite_ne (by omega)]; exact h13')) hopt2 ?_
  exact kJmp _ (20 + 3 * allowedBytes.length + 1) (20 + 3 * allowedBytes.length)
    (mapM_pair lb_self (by rw [lb_ne (by dsimp [VarId]; omega)]; exact lb_self))

private theorem nibbleBlock_certified_eq (hi init : UInt64) (allowedBytes : List UInt8)
    (numBytes loTbl hiTbl : Nat) (hnbPos : 0 < numBytes) (hnb64 : numBytes < 2 ^ 64)
    (hcert : f2NibblePredCert loTbl hiTbl (allowedBytesPred allowedBytes) = true)
    (xs : List (BitVec 64)) (hlen : xs.length = numBytes) :
    VectorLoop.nibbleBlock
      ⟨hi, init, numBytes, identityRoute, nibbleClassifyInstrs numBytes loTbl hiTbl⟩ xs =
      some (xs.map fun b =>
        if allowedBytesPred allowedBytes (b.toNat &&& 0xFF) then 1 else 0) := by
  have hrun := simdLower_runNibbleClassify_sound numBytes loTbl hiTbl hnbPos hnb64 xs hlen
  unfold VectorLoop.nibbleBlock
  dsimp only
  have hdo : (do
      let st ← runSeq (unaryInitial .i8 xs) (nibbleClassifyInstrs numBytes loTbl hiTbl)
      return (← readVec .i8 st).map UInt64.ofBitVec) =
      Option.map (List.map UInt64.ofBitVec) (runNibbleClassify numBytes loTbl hiTbl xs) := by
    unfold runNibbleClassify
    cases runSeq (unaryInitial .i8 xs) (nibbleClassifyInstrs numBytes loTbl hiTbl) with
    | none => rfl
    | some st =>
      change (do let l ← readVec .i8 st; pure (l.map UInt64.ofBitVec)) =
        Option.map (List.map UInt64.ofBitVec) (readVec .i8 st)
      cases readVec .i8 st <;> rfl
  rw [hdo, hrun]
  simp only [Option.map_some, Option.some.injEq, List.map_map]
  apply List.map_congr_left; intro x _
  have hbLt : (x.toNat &&& 0xFF) < 2 ^ 8 := by
    rw [show (0xFF : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hbyte := checkBoundedUnary_sound hcert (x.toNat &&& 0xFF) hbLt
  cases hpred : allowedBytesPred allowedBytes (x.toNat &&& 0xFF)
  · rw [hpred] at hbyte
    cases hand : (andNibbleByte loTbl hiTbl (x.toNat &&& 0xFF) != 0)
    · dsimp only [Function.comp]; rw [hand]; rfl
    · rw [hand] at hbyte; simp at hbyte
  · rw [hpred] at hbyte
    cases hand : (andNibbleByte loTbl hiTbl (x.toNat &&& 0xFF) != 0)
    · rw [hand] at hbyte; simp at hbyte
    · dsimp only [Function.comp]; rw [hand]; rfl

private theorem runNibbleGo_eq_foldl (hi init : UInt64) (allowedBytes : List UInt8)
    (numBytes loTbl hiTbl : Nat) (hnbPos : 0 < numBytes) (hnb64 : numBytes < 2 ^ 64)
    (hcert : f2NibblePredCert loTbl hiTbl (allowedBytesPred allowedBytes) = true) :
    ∀ (fuel : Nat) (xs : List (BitVec 64)) (seed : UInt64),
      xs.length < fuel →
      VectorLoop.runNibbleGo
        ⟨hi, init, numBytes, identityRoute, nibbleClassifyInstrs numBytes loTbl hiTbl⟩
        fuel xs seed =
        some (xs.foldl (fun acc b =>
          acc + (if allowedBytesPred allowedBytes (b.toNat &&& 0xFF) then 1 else 0)) seed) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ fuel' ih =>
    intro xs seed hlt
    cases xs with
    | nil => rfl
    | cons x₀ rest =>
      let g : BitVec 64 → UInt64 := fun b =>
        if allowedBytesPred allowedBytes (b.toNat &&& 0xFF) then 1 else 0
      let xs' := x₀ :: rest
      change VectorLoop.runNibbleGo _ (fuel' + 1) xs' seed =
        some (xs'.foldl (fun acc b => acc + g b) seed)
      unfold VectorLoop.runNibbleGo
      have hne0 : (numBytes == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hnbPos)
      dsimp only
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : numBytes ≤ xs'.length
      · simp only [hle, ↓reduceIte]
        have hlenTake : (xs'.take numBytes).length = numBytes := by simp [hle]
        rw [nibbleBlock_certified_eq hi init allowedBytes numBytes loTbl hiTbl hnbPos hnb64 hcert
          (xs'.take numBytes) hlenTake]
        change VectorLoop.runNibbleGo _ fuel' (xs'.drop numBytes)
          (((xs'.take numBytes).map g).foldl (· + ·) seed) = _
        have hdropLt : (xs'.drop numBytes).length < fuel' := by
          simp only [List.length_drop, xs', List.length_cons] at hlt ⊢; omega
        rw [ih (xs'.drop numBytes) _ hdropLt, List.foldl_map]
        change some ((xs'.drop numBytes).foldl (fun acc b => acc + g b)
          ((xs'.take numBytes).foldl (fun acc b => acc + g b) seed)) = _
        rw [← List.foldl_append, List.take_append_drop]
      · simp only [hle, ↓reduceIte]
        let padded := xs' ++ List.replicate (numBytes - xs'.length) 0#64
        have hlenPad : padded.length = numBytes := by
          simp only [padded, List.length_append, List.length_replicate]; omega
        rw [nibbleBlock_certified_eq hi init allowedBytes numBytes loTbl hiTbl hnbPos hnb64 hcert
          padded hlenPad]
        change some (((padded.map g).take xs'.length).foldl (· + ·) seed) = _
        have htake : (padded.map g).take xs'.length = xs'.map g := by
          rw [← List.map_take]
          dsimp only [padded]
          rw [List.take_left]
        rw [htake, List.foldl_map]

/-- **Full-Loop Plan-to-`df` Soundness for `lowerNibbleClassifySimd`**:
Whenever `lowerNibbleClassifySimd df use256 = .simd body' v`, there exists a unique final count `sum`
such that the source byte-scan loop `df`, the 2-table AND-nibble `LNIR0` loop `body'`, and the
`<N x i8>` LLVM vector loop `v.evalNibbleClassify` (with embedded `<16 x i8>` tables across all
full blocks and padded tails) all evaluate to `sum`. -/
theorem lowerNibbleClassifySimd_sound (df body' : Code) (use256 : Bool) (v : VectorLoop)
    (hlow : lowerNibbleClassifySimd df use256 = .simd body' v) :
    ∃ sum : UInt64,
      Runs df sum ∧ Runs body' sum ∧ v.evalNibbleClassify = some sum := by
  rw [lowerNibbleClassifySimd.eq_def] at hlow
  cases hm : matchNibbleClassifyRef? df with
  | none => rw [hm] at hlow; cases hlow
  | some t =>
    rcases t with ⟨hi, init, bs⟩
    rw [hm] at hlow; dsimp only at hlow
    cases hs : synthNibbleTables? bs with
    | none => rw [hs] at hlow; cases hlow
    | some tbls =>
      rcases tbls with ⟨loTbl, hiTbl⟩
      rw [hs] at hlow; dsimp only at hlow
      let numBytes := if use256 then 32 else 16
      have hnbPos : 0 < numBytes := by cases use256 <;> decide
      have hnb64 : numBytes < 2 ^ 64 := by cases use256 <;> decide
      by_cases hcert : f2NibblePredCert loTbl hiTbl (allowedBytesPred bs) = true
      · cases hp : preferNibbleLut bs.length (hi.toNat / numBytes)
        · change (if decide (0 < numBytes) && preferNibbleLut bs.length (hi.toNat / numBytes) &&
              f2NibblePredCert loTbl hiTbl (allowedBytesPred bs)
            then Lowered.simd _ _ else Lowered.sequential _) = _ at hlow
          rw [hp] at hlow; simp at hlow
        · change (if decide (0 < numBytes) && preferNibbleLut bs.length (hi.toNat / numBytes) &&
              f2NibblePredCert loTbl hiTbl (allowedBytesPred bs)
            then Lowered.simd _ _ else Lowered.sequential _) = _ at hlow
          rw [decide_eq_true hnbPos, hp, hcert] at hlow
          injection hlow with hbody hv
          subst hbody hv
          have hdf := matchNibbleClassifyRef_eq hm
          subst hdf
          let sum := (List.range hi.toNat).foldl (nibbleStep bs) init
          have hRef : Runs (nibbleClassifyRefBody hi init bs) sum := nibbleClassifyRef_runs hi init bs
          have hOpt : Runs (nibbleClassifyOptBody hi init loTbl hiTbl) sum :=
            (nibbleClassify_omniEval_refine hi init bs loTbl hiTbl hcert hRef).2
          refine ⟨sum, hRef, hOpt, ?_⟩
          unfold VectorLoop.evalNibbleClassify
          dsimp only
          have hbytesLt : ((List.range hi.toNat).map fun i => BitVec.ofNat 64 (i &&& 0xFF)).length <
              hi.toNat + 1 := by simp
          rw [runNibbleGo_eq_foldl hi init bs numBytes loTbl hiTbl hnbPos hnb64 hcert
            (hi.toNat + 1) _ init hbytesLt, List.foldl_map]
          have hfnEq : (fun (acc : UInt64) (i : Nat) =>
              acc + (if allowedBytesPred bs ((BitVec.ofNat 64 (i &&& 0xFF)).toNat &&& 0xFF) then 1 else 0)) =
              nibbleStep bs := by
            funext acc i
            have hbLt : (i &&& 0xFF) < 2 ^ 64 := by
              rw [show (0xFF : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
              exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
            have hbEq : ((BitVec.ofNat 64 (i &&& 0xFF)).toNat &&& 0xFF) = (i &&& 0xFF) := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbLt, Nat.and_assoc, Nat.and_self]
            rw [hbEq]; rfl
          rw [hfnEq]
      · change (if decide (0 < numBytes) && preferNibbleLut bs.length (hi.toNat / numBytes) &&
            f2NibblePredCert loTbl hiTbl (allowedBytesPred bs)
          then Lowered.simd _ _ else Lowered.sequential _) = _ at hlow
        simp [hcert] at hlow

def triAddStep (z : UInt64) (i : Nat) : UInt64 :=
  let w := UInt64.ofNat i
  z + (w + (w ^^^ 1) + (w &&& 3))

theorem triAddRef_runs (hi init : UInt64) :
    Runs (triAddRefBody hi init) ((List.range hi.toNat).foldl triAddStep init) := by
  refine closedLoop_fwd (hi := hi) (init := init) triAddStep
    (fun {envF jpsF hF QF} i z _ h0 h1 kJmp => ?_) ⟨rfl, rfl⟩
  let w := UInt64.ofNat i
  refine omni_litWord 3 1 _ (omni_litWord 4 3 _ ?_)
  have hop5 : evalPrimOp (.bxor .i64) [word w, word 1] hF = some (word (w ^^^ 1)) := by
    simp [evalPrimOp, word]
  have hop6 : evalPrimOp (.band .i64) [word w, word 3] hF = some (word (w &&& 3)) := by
    simp [evalPrimOp, word]
  have hop9 : evalPrimOp (.add .i64) [word w, word (w ^^^ 1)] hF = some (word (w + (w ^^^ 1))) := by
    simp [evalPrimOp, word]
  have hop10 : evalPrimOp (.add .i64) [word (w + (w ^^^ 1)), word (w &&& 3)] hF =
      some (word (w + (w ^^^ 1) + (w &&& 3))) := by
    simp [evalPrimOp, word]
  have hop11 : evalPrimOp (.add .i64) [word z, word (w + (w ^^^ 1) + (w &&& 3))] hF =
      some (word (triAddStep z i)) := by
    simp [evalPrimOp, word, triAddStep, w]
  have hop12 : evalPrimOp (.add .i64) [word w, word 1] hF =
      some (word (UInt64.ofNat (i + 1))) := by
    have hsucc : w + 1 = UInt64.ofNat (i + 1) := by dsimp [w]; rw [UInt64.ofNat_add]; rfl
    rw [← hsucc]; simp [evalPrimOp, word]
  refine .letOp (mapM_pair (by simp [lookup_bind, h0]; try rfl) (by simp [lookup_bind]; try rfl)) hop5 ?_
  refine .letOp (mapM_pair (by simp [lookup_bind, h0]; try rfl) (by simp [lookup_bind]; try rfl)) hop6 ?_
  refine .letOp (mapM_pair (by simp [lookup_bind, h0]; try rfl) (by simp [lookup_bind]; try rfl)) hop9 ?_
  refine .letOp (mapM_pair lb_self (by simp [lookup_bind]; try rfl)) hop10 ?_
  refine .letOp (mapM_pair (by simp [lookup_bind, h1]; try rfl) lb_self) hop11 ?_
  refine .letOp (mapM_pair (by simp [lookup_bind, h0]; try rfl) (by simp [lookup_bind]; try rfl)) hop12 ?_
  exact kJmp _ 12 11 (mapM_pair lb_self (by simp [lookup_bind]; try rfl))

private theorem triAddBlock_certified_eq (hi init : UInt64) (a b c d : UInt64) :
    VectorLoop.triAddBlock
      ⟨hi, init, 4, identityRoute, lowerTriAddInstrs (hi.toNat / 4) .i64 4⟩ [a, b, c, d] =
      some ([a, b, c, d].map fun w => w + (w ^^^ 1) + (w &&& 3)) := by
  have hroute : f2LaneCert identityRoute = true := by decide
  have lane : ∀ i < 4, getLane 2 identityRoute i = i :=
    checkBoundedUnary_sound (bound := 2 ^ 2) hroute
  let xs := [a.toBitVec, b.toBitVec, c.toBitVec, d.toBitVec]
  have hargs : (List.range 4).map (fun i =>
      ([a, b, c, d][getLane 2 identityRoute i]?.getD 0).toBitVec) = xs := by
    rw [show List.range 4 = [0, 1, 2, 3] by decide]
    simp only [List.map_cons, lane 0 (by decide), lane 1 (by decide), lane 2 (by decide),
      lane 3 (by decide)]
    rfl
  have hshape : v4i64 ∈ portableShapes := by simp [portableShapes]
  have hrun := simdLower_runLowerTriAdd_sound (s := v4i64) (hi.toNat / 4) hshape
    xs (xs.map (· ^^^ 1#64)) (xs.map (· &&& 3#64))
  dsimp only [v4i64] at hrun
  unfold VectorLoop.triAddBlock
  dsimp only
  rw [hargs]
  have hdo : (do
      let st ← runSeq (triInitial .i64 xs (xs.map (· ^^^ 1#64)) (xs.map (· &&& 3#64)))
        (lowerTriAddInstrs (hi.toNat / 4) .i64 4)
      return (← readVec .i64 st).map UInt64.ofBitVec) =
      Option.map (List.map UInt64.ofBitVec)
        (runLowerTriAdd (hi.toNat / 4) .i64 4 xs (xs.map (· ^^^ 1#64)) (xs.map (· &&& 3#64))) := by
    unfold runLowerTriAdd
    dsimp only [elemWidth, Option.bind_eq_bind, Option.bind]
    cases runSeq (triInitial .i64 xs (xs.map (· ^^^ 1#64)) (xs.map (· &&& 3#64)))
      (lowerTriAddInstrs (hi.toNat / 4) .i64 4) with
    | none => rfl
    | some st =>
      simp only [pure, Option.map]
      cases readVec .i64 st <;> rfl
  rw [hdo, hrun]
  simp only [Option.map_some, xs, clamp64]
  rfl

private theorem runTriAdd_eq_foldl (hi init : UInt64) (xs : List UInt64) (seed : UInt64) :
    VectorLoop.runTriAdd
      ⟨hi, init, 4, identityRoute, lowerTriAddInstrs (hi.toNat / 4) .i64 4⟩ xs seed =
      some (xs.foldl (fun acc w => acc + (w + (w ^^^ 1) + (w &&& 3))) seed) :=
  runBlock4_eq_foldl
    (fun w => w + (w ^^^ 1) + (w &&& 3))
    (VectorLoop.triAddBlock ⟨hi, init, 4, identityRoute, lowerTriAddInstrs (hi.toNat / 4) .i64 4⟩)
    (VectorLoop.runTriAdd ⟨hi, init, 4, identityRoute, lowerTriAddInstrs (hi.toNat / 4) .i64 4⟩)
    (fun a b c d => triAddBlock_certified_eq hi init a b c d)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) xs seed

/-- **Full-Loop Plan-to-`df` Soundness for `lowerTriAddSimd`**:
Whenever `lowerTriAddSimd df h 4 = .simd body' v`, there exists a unique final accumulator `sum`
such that `df`, `body'`, and the cost-gated `<4 x i64>` Harley–Seal CSA / `twoAdd` vector loop
`v.evalTriAdd` (across all full blocks and padded tails) all evaluate to `sum`. -/
theorem lowerTriAddSimd_sound (df body' : Code) (h : HardwareProfile) (v : VectorLoop)
    (hlow : lowerTriAddSimd df h 4 = .simd body' v) :
    ∃ sum : UInt64,
      Runs df sum ∧ Runs body' sum ∧ v.evalTriAdd = some sum := by
  rw [lowerTriAddSimd.eq_def] at hlow
  cases hm : matchTriAddRef? df with
  | none => rw [hm] at hlow; cases hlow
  | some p =>
    rcases p with ⟨hi, init⟩
    rw [hm] at hlow; dsimp only at hlow
    split at hlow
    · injection hlow with hbody hv
      subst hbody hv
      have hdf := matchTriAddRef_eq hm
      subst hdf
      let sum := (List.range hi.toNat).foldl triAddStep init
      have hRef : Runs (triAddRefBody hi init) sum := triAddRef_runs hi init
      refine ⟨sum, hRef, hRef, ?_⟩
      unfold VectorLoop.evalTriAdd
      dsimp only
      rw [runTriAdd_eq_foldl hi init, List.foldl_map]
      rfl
    · cases hlow

private theorem runDecl_name_and_params (x : Decl) :
    (runDecl x).name = x.name ∧ (runDecl x).params = x.params := by
  rw [runDecl.eq_def, specializeDeclFull.eq_def]
  generalize lowerSwarZeroSimd x.body defaultSimdProfile 4 = r1
  generalize lowerNibbleClassifySimd x.body true = r2
  generalize lowerNibbleClassifySimd x.body false = r3
  generalize lowerTriAddSimd x.body defaultSimdProfile 4 = r4
  generalize scalarNibbleProfitable x.body = sp
  generalize matchKernighanDecl? x = mk1
  generalize matchCtzDecl? x = mc1
  generalize hasTwoParamCyclicJp x.body = hjp
  split
  · cases r1 <;> cases r2 <;> cases r3 <;> cases r4 <;> cases sp <;> cases hjp <;> exact ⟨rfl, rfl⟩
  · split
    · cases mk1 <;> cases mc1 <;> cases hjp <;> exact ⟨rfl, rfl⟩
    · cases hjp <;> exact ⟨rfl, rfl⟩

private theorem runDecl_name (x : Decl) : (runDecl x).name = x.name :=
  (runDecl_name_and_params x).1

private theorem find_runDecl {decls : List Decl} {fn : String} {d : Decl}
    (h : decls.find? (·.name == fn) = some d) :
    (decls.map runDecl).find? (·.name == fn) = some (runDecl d) := by
  rw [List.find?_map]
  have : ((·.name == fn) ∘ runDecl) = (·.name == fn) := by
    funext x; dsimp [Function.comp]; rw [runDecl_name x]
  rw [this, h]; rfl

private theorem find_runDecl_none {decls : List Decl} {fn : String}
    (h : decls.find? (·.name == fn) = none) :
    (decls.map runDecl).find? (·.name == fn) = none := by
  rw [List.find?_map]
  have : ((·.name == fn) ∘ runDecl) = (·.name == fn) := by
    funext x; dsimp [Function.comp]; rw [runDecl_name x]
  rw [this, h]; rfl

private theorem runDecl_params (d : Decl) : (runDecl d).params = d.params :=
  (runDecl_name_and_params d).2

private theorem prog_swap_omniEval {progR progO : ProgEnv}
    (hDecls : progO.decls = progR.decls.map runDecl)
    (hExt : progO.extCall = progR.extCall)
    {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hE : OmniEval progR env jps h c Q) :
    OmniEval progO env jps h c Q := by
  induction hE with
  | ret hx hwf hQ => exact .ret hx hwf hQ
  | letLit _ ih => exact .letLit ih
  | letOp ha ho _ ih => exact .letOp ha ho ih
  | alloc ho hs ha _ ih => exact .alloc ho hs ha ih
  | reuse hsl ho hs hr _ ih => exact .reuse hsl ho hs hr ih
  | rcInc hs hi _ ih => exact .rcInc hs hi ih
  | rcDec hs hd _ ih => exact .rcDec hs hd ih
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hargs hfind hbind hCalleeR _ ihb ihk =>
    have hfnEq : d.name = fn := beq_iff_eq.mp (List.find?_some (p := fun x : Decl => x.name == fn) hfind)
    have hfindD : progR.decls.find? (·.name == d.name) = some d := by rw [hfnEq]; exact hfind
    exact .callInternal hargs (by rw [hDecls]; exact find_runDecl hfind)
      (by rw [runDecl_params]; exact hbind) (runDecl_code_refine d hfindD hCalleeR ihb) ihk
  | callExtern hargs hnone hext _ ihk =>
    exact .callExtern hargs (by rw [hDecls]; exact find_runDecl_none hnone)
      (by rw [hExt]; exact hext) ihk
  | cases hs hm _ ih => exact .cases hs hm ih
  | jp _ ih => exact .jp ih
  | jmp ha hf hb _ ih => exact .jmp ha hf hb ih
  | guardTrue hg _ ih => exact .guardTrue hg ih
  | guardFalse hg _ ih => exact .guardFalse hg ih

/-- **`SimdLoopSpecialize` Whole-Module `PassSound` Certificate** (zero oracle/admission restrictions!). -/
theorem simdLoopSpecialize_passSound (ext : ExtOracle) (Adm : DeclAdmitted := fun _ _ _ _ _ => True) :
    PassSound ext Adm (fun _ => True)
      LeanNative.Transform.SimdLoopSpecialize.runModule := by
  intro m _
  refine ⟨trivial, fun fn d hd => ⟨runDecl d, find_runDecl hd, runDecl_params d, ?_⟩⟩
  rintro roots env h Q - - hE
  have hfnEq : d.name = fn := beq_iff_eq.mp (List.find?_some (p := fun x : Decl => x.name == fn) hd)
  have hfindD : (progOf ext m).decls.find? (·.name == d.name) = some d := by
    dsimp [progOf]; rw [hfnEq]; exact hd
  exact runDecl_code_refine d hfindD hE
    (prog_swap_omniEval (progR := progOf ext m) (progO := progOf ext (runModule m)) rfl rfl hE)

end LeanNative.Proofs.Passes.SimdLoopSpecializeProofs
