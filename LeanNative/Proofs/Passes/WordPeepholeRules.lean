import LeanNative.Transform.WordPeephole
import LeanNative.Proofs.Passes.WordAlgRules
import LeanNative.Proofs.Passes.WordClamp
import LeanNative.Proofs.Passes.ValNorm
import LeanNative.Proofs.Passes.Tnum64Proofs
import LeanNative.Proofs.Passes.ModularDivMbaRules

/-!
# WordPeephole rule soundness, part 1

Meaning of the pass's word facts (`FactHolds`, `FactsSound`), soundness of the fact lookups,
the step predicate `StepSound`, and per-rule value soundness for `add`, `sub`, `mul`, `udiv`
and `urem`: under sound facts and a normalized environment, the rewritten step computes exactly
the value of the original primitive.
-/

namespace LeanNative.Proofs.Passes.WordPeepholeRules

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.WordPeephole
open LeanNative.Proofs.Passes.WordClamp
open LeanNative.Proofs.Passes.ValNorm

/-! ## Facts tracked by the pass, and their meaning -/

/-- Pure 64-bit `BitVec` parallel bit-pair delta-swap (`Certs.F2Simd.deltaSwap` on 64-bit words). -/
def bvDeltaSwap (k : Nat) (mc vx : BitVec 64) : BitVec 64 :=
  let t := ((vx >>> k) ^^^ vx) &&& mc
  vx ^^^ t ^^^ (t <<< k)

/-- Runtime meaning of a `WordFact` recorded for variable `x`. -/
def FactHolds (env : VarEnv) (x : VarId) : WordFact → Prop
  | .constWord s bv => env.lookup? x = some (.word s bv)
  | .xorPair s a b => ∃ va vb, env.lookup? a = some (.word s va) ∧
      env.lookup? b = some (.word s vb) ∧ env.lookup? x = some (.word s (s.clamp (va ^^^ vb)))
  | .orPair s a b t => ∃ va vb, env.lookup? a = some (.word s va) ∧
      env.lookup? b = some (.word s vb) ∧ env.lookup? x = some (.word s (s.clamp (va ||| vb))) ∧
      t.mem (s.clamp (va ||| vb))
  | .andPair s a b t => ∃ va vb, env.lookup? a = some (.word s va) ∧
      env.lookup? b = some (.word s vb) ∧ env.lookup? x = some (.word s (s.clamp (va &&& vb))) ∧
      t.mem (s.clamp (va &&& vb))
  | .bitNot s a => ∃ va, env.lookup? a = some (.word s va) ∧
      env.lookup? x = some (.word s (s.clamp (~~~va)))
  | .arithNeg s a => ∃ va, env.lookup? a = some (.word s va) ∧
      env.lookup? x = some (.word s (s.clamp (-va)))
  | .addConst s a c => ∃ va, env.lookup? a = some (.word s va) ∧
      env.lookup? x = some (.word s (s.clamp (va + c)))
  | .andMask s a m => ∃ va, env.lookup? a = some (.word s va) ∧
      env.lookup? x = some (.word s (s.clamp (va &&& m)))
  | .uremOddConst s a d => ∃ va, env.lookup? a = some (.word s va) ∧
      env.lookup? x = some (.word s (s.clamp (s.clamp va % s.clamp d))) ∧
      (s.clamp d).toNat % 2 = 1
  | .shlConst s a k t => ∃ va, env.lookup? a = some (.word s va) ∧
      env.lookup? x = some (.word s (s.clamp (s.clamp va <<< k))) ∧
      t.mem (s.clamp (s.clamp va <<< k))
  | .lshrConst s a k t => ∃ va, env.lookup? a = some (.word s va) ∧
      env.lookup? x = some (.word s (s.clamp (s.clamp va >>> k))) ∧
      t.mem (s.clamp (s.clamp va >>> k))
  | .deltaSwap s a k mc => validDeltaSwapMask s k mc = true ∧ s.clamp mc = mc ∧
      ∃ va, env.lookup? a = some (.word s va) ∧
        env.lookup? x = some (.word s (bvDeltaSwap k mc (s.clamp va)))
  | .tnum s t => ∃ va, env.lookup? x = some (.word s va) ∧ t.mem va

/-- Every fact of the pass environment holds in the runtime environment. -/
def FactsSound (wenv : WordEnv) (env : VarEnv) : Prop := ∀ p ∈ wenv, FactHolds env p.1 p.2

theorem sty_beq {s t : ScalarTy} (h : (s == t) = true) : s = t := by
  revert h; cases s <;> cases t <;> decide

@[simp] theorem sty_beq_self (s : ScalarTy) : (s == s) = true := by cases s <;> rfl

theorem find_key {wenv : WordEnv} {x : VarId} {p : VarId × WordFact}
    (h : wenv.find? (·.1 == x) = some p) : p.1 = x ∧ p ∈ wenv :=
  ⟨by simpa using List.find?_some h, List.mem_of_find?_eq_some h⟩

theorem lookupFact_sound {wenv : WordEnv} {env : VarEnv} {x : VarId} {f : WordFact}
    (hF : FactsSound wenv env) (h : lookupFact? wenv x = some f) : FactHolds env x f := by
  unfold lookupFact? at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hk, hm⟩ := find_key hp
  have := hF p hm
  rwa [hk] at this

/-- `lookupBaseTnum` soundly over-approximates `s.clamp y` for every `s`-word `y` in `env`. -/
theorem lookupBaseTnum_sound {wenv : WordEnv} {env : VarEnv} {x : VarId} {s : ScalarTy}
    {y : BitVec 64} (hF : FactsSound wenv env) (hx : env.lookup? x = some (.word s y)) :
    (lookupBaseTnum wenv x s).mem (s.clamp y) := by
  unfold lookupBaseTnum
  rcases hf : lookupFact? wenv x with _ | f
  · exact Tnum64Proofs.topMask_mem s.mask64 y
  · have hfs := lookupFact_sound hF hf
    cases f with
    | constWord s' bv =>
      dsimp only; split
      · rename_i hs; cases sty_beq hs
        simp only [FactHolds] at hfs; rw [hx] at hfs; cases hfs
        exact Tnum64Proofs.ofConst_mem _
      · exact Tnum64Proofs.topMask_mem s.mask64 y
    | andMask s' src m =>
      dsimp only; split
      · rename_i hs; cases sty_beq hs
        obtain ⟨va, _, hx'⟩ := hfs; rw [hx] at hx'; cases hx'
        have h1 : s.clamp (s.clamp (va &&& m)) = ((va &&& s.mask64) &&& s.clamp m) &&& s.mask64 := by
          rw [clamp_idem, clamp_and]; simp [ScalarTy.clamp, BitVec.and_assoc]
        rw [h1]
        exact Tnum64Proofs.clamp_mem _
          (Tnum64Proofs.and_mem (Tnum64Proofs.topMask_mem _ va) (Tnum64Proofs.ofConst_mem _))
      · exact Tnum64Proofs.topMask_mem s.mask64 y
    | orPair s' a b t =>
      dsimp only; split
      · rename_i hs; cases sty_beq hs
        obtain ⟨_, _, _, _, hx', hmem⟩ := hfs; rw [hx] at hx'; cases hx'
        exact Tnum64Proofs.clamp_mem s.mask64 hmem
      · exact Tnum64Proofs.topMask_mem s.mask64 y
    | andPair s' a b t =>
      dsimp only; split
      · rename_i hs; cases sty_beq hs
        obtain ⟨_, _, _, _, hx', hmem⟩ := hfs; rw [hx] at hx'; cases hx'
        exact Tnum64Proofs.clamp_mem s.mask64 hmem
      · exact Tnum64Proofs.topMask_mem s.mask64 y
    | shlConst s' a k t =>
      dsimp only; split
      · rename_i hs; cases sty_beq hs
        obtain ⟨_, _, hx', hmem⟩ := hfs; rw [hx] at hx'; cases hx'
        exact Tnum64Proofs.clamp_mem s.mask64 hmem
      · exact Tnum64Proofs.topMask_mem s.mask64 y
    | lshrConst s' a k t =>
      dsimp only; split
      · rename_i hs; cases sty_beq hs
        obtain ⟨_, _, hx', hmem⟩ := hfs; rw [hx] at hx'; cases hx'
        exact Tnum64Proofs.clamp_mem s.mask64 hmem
      · exact Tnum64Proofs.topMask_mem s.mask64 y
    | tnum s' t =>
      dsimp only; split
      · rename_i hs; cases sty_beq hs
        obtain ⟨va, hx', hmem⟩ := hfs; rw [hx] at hx'; cases hx'
        exact Tnum64Proofs.clamp_mem s.mask64 hmem
      · exact Tnum64Proofs.topMask_mem s.mask64 y
    | _ => exact Tnum64Proofs.topMask_mem s.mask64 y

/-- `lookupTnum` soundly over-approximates `s.clamp y` for every `s`-word `y` in `env`. -/
theorem lookupTnum_sound {wenv : WordEnv} {env : VarEnv} {x : VarId} {s : ScalarTy}
    {y : BitVec 64} (hF : FactsSound wenv env) (hx : env.lookup? x = some (.word s y)) :
    (lookupTnum wenv x s).mem (s.clamp y) := by
  unfold lookupTnum
  rcases hf : lookupFact? wenv x with _ | f
  · exact lookupBaseTnum_sound hF hx
  · cases f with
    | bitNot s' src =>
      dsimp only; split
      · rename_i hs; cases sty_beq hs
        have hfs := lookupFact_sound hF hf
        obtain ⟨va, hsrc, hx'⟩ := hfs; rw [hx] at hx'; cases hx'
        have hcl : s.clamp (s.clamp (~~~va)) = (~~~(s.clamp va)) &&& s.mask64 := by
          rw [clamp_idem]
          simp only [ScalarTy.clamp]
          ext i hi; simp; cases va[i] <;> cases s.mask64[i] <;> rfl
        rw [hcl]
        exact Tnum64Proofs.notMask_mem s.mask64 (lookupBaseTnum_sound hF hsrc)
      · exact Tnum64Proofs.topMask_mem s.mask64 y
    | _ => exact lookupBaseTnum_sound hF hx

theorem lookupTnum_sound_norm {wenv : WordEnv} {env : VarEnv} {x : VarId} {s : ScalarTy}
    {y : BitVec 64} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hx : env.lookup? x = some (.word s y)) :
    (lookupTnum wenv x s).mem y := by
  have h := lookupTnum_sound hF hx
  rwa [lookup_norm hN hx] at h

/-- A constant read by `lookupConst?` is the clamped runtime word. -/
theorem lookupConst_sound {wenv : WordEnv} {env : VarEnv} {x : VarId} {s : ScalarTy}
    {c y : BitVec 64} (hF : FactsSound wenv env) (hx : env.lookup? x = some (.word s y))
    (h : lookupConst? wenv x s = some c) : c = s.clamp y :=
  (Tnum64Proofs.isConst_sound (lookupTnum_sound hF hx) h).symm

theorem lookupAnyTnum_sound {wenv : WordEnv} {env : VarEnv} {x : VarId} {s : ScalarTy}
    {t : LeanNative.Analysis.Tnum64} (hF : FactsSound wenv env)
    (h : lookupAnyTnum? wenv x = some (s, t)) :
    ∃ bv, env.lookup? x = some (.word s bv) ∧ t.mem (s.clamp bv) := by
  unfold lookupAnyTnum? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨hk, hm⟩ := find_key hp
  have hf := hF p hm
  rw [hk] at hf
  revert h hf
  rcases p with ⟨_, f⟩
  cases f with
  | constWord s' bv =>
    intro h hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨bv, hf, Tnum64Proofs.ofConst_mem _⟩
  | andMask s' src m =>
    intro h ⟨va, _, hx'⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨s'.clamp (va &&& m), hx', ?_⟩
    have h1 : s'.clamp (s'.clamp (va &&& m)) = ((va &&& s'.mask64) &&& s'.clamp m) &&& s'.mask64 := by
      rw [clamp_idem, clamp_and]; simp [ScalarTy.clamp, BitVec.and_assoc]
    rw [h1]
    exact Tnum64Proofs.clamp_mem _
      (Tnum64Proofs.and_mem (Tnum64Proofs.topMask_mem _ va) (Tnum64Proofs.ofConst_mem _))
  | orPair s' a b t' =>
    intro h ⟨va, vb, _, _, hx', hmem⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨s'.clamp (va ||| vb), hx', Tnum64Proofs.clamp_mem _ hmem⟩
  | andPair s' a b t' =>
    intro h ⟨va, vb, _, _, hx', hmem⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨s'.clamp (va &&& vb), hx', Tnum64Proofs.clamp_mem _ hmem⟩
  | shlConst s' a k t' =>
    intro h ⟨va, _, hx', hmem⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨s'.clamp (s'.clamp va <<< k), hx', Tnum64Proofs.clamp_mem _ hmem⟩
  | lshrConst s' a k t' =>
    intro h ⟨va, _, hx', hmem⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨s'.clamp (s'.clamp va >>> k), hx', Tnum64Proofs.clamp_mem _ hmem⟩
  | tnum s' t' =>
    intro h ⟨bv, hbv, hmem⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨bv, hbv, Tnum64Proofs.clamp_mem _ hmem⟩
  | _ => intro h; cases h

theorem lookupAnyConst_sound {wenv : WordEnv} {env : VarEnv} {x : VarId} {s : ScalarTy}
    {c : BitVec 64} (hF : FactsSound wenv env) (h : lookupAnyConst? wenv x = some (s, c)) :
    ∃ bv, env.lookup? x = some (.word s bv) ∧ c = s.clamp bv := by
  unfold lookupAnyConst? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨s', t⟩, ht, c', hc', rfl, rfl⟩ := h
  obtain ⟨bv, hbv, hmem⟩ := lookupAnyTnum_sound hF ht
  exact ⟨bv, hbv, (Tnum64Proofs.isConst_sound hmem hc').symm⟩

/-! ## What a rewritten step must compute -/

/-- The rewritten step computes `v` in `env`/`h`: a literal denoting `v`, an operation over
    `env` evaluating to `v`, or an operation reading a source and a fresh
    temporary bound to the literal. -/
def StepSound (env : VarEnv) (h : Heap) : RewrittenStep → Val → Prop
  | .lit l, v => evalLit l = v
  | .op op args, v => ∃ vs, args.mapM env.lookup? = some vs ∧ evalPrimOp op vs h = some v
  | .litThenOp l op a, v => ∃ va, env.lookup? a = some va ∧ evalPrimOp op [va, evalLit l] h = some v
  | .litThenFactOp s bv op a, v =>
    ∃ va, env.lookup? a = some va ∧ evalPrimOp op [va, evalLit (.word s bv)] h = some v
  | .mulOddDivCmp s inv bnd isNe a, v =>
    ∃ x, env.lookup? a = some (.word s x) ∧
      v = .word .i1 (if (if isNe then (s.clamp bnd).ult (s.clamp (x * s.clamp inv))
                         else (s.clamp (x * s.clamp inv)).ule (s.clamp bnd))
                     then 1#64 else 0#64)

theorem mapM2 {env : VarEnv} {a b : VarId} {vs : List Val}
    (h : [a, b].mapM env.lookup? = some vs) :
    ∃ va vb, env.lookup? a = some va ∧ env.lookup? b = some vb ∧ vs = [va, vb] := by
  obtain ⟨va, r, ha, hr, rfl⟩ := AiPccJoinProofs.mapM_cons_some h
  obtain ⟨vb, r', hb, hr', rfl⟩ := AiPccJoinProofs.mapM_cons_some hr
  simp at hr'; subst hr'
  exact ⟨va, vb, ha, hb, rfl⟩

theorem step_copy {env : VarEnv} {h : Heap} {a : VarId} {s : ScalarTy} {x : BitVec 64} {v : Val}
    (ha : env.lookup? a = some (.word s x)) (hv : Val.word s x = v) :
    StepSound env h (.op .copy [a]) v :=
  ⟨[.word s x], by simp [ha], by simp [evalPrimOp, valWellFormed, hv]⟩

theorem step_lit {env : VarEnv} {h : Heap} {s : ScalarTy} {c : BitVec 64} {v : Val}
    (hv : Val.word s (s.clamp c) = v) : StepSound env h (.lit (.word s c)) v := hv

/-- Inversion: a successful two-operand word primitive of width `s` read two `s`-words. -/
theorem inv_word2 {op : PrimOp} {s : ScalarTy} {va vb v : Val} {h : Heap}
    (hop : op = .add s ∨ op = .sub s ∨ op = .mul s ∨ op = .udiv s ∨ op = .urem s ∨
      op = .band s ∨ op = .bor s ∨ op = .bxor s ∨ op = .shl s ∨ op = .lshr s)
    (hOp : evalPrimOp op [va, vb] h = some v) :
    ∃ x y, va = .word s x ∧ vb = .word s y := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  cases va <;> cases vb <;> simp [evalPrimOp] at hOp <;>
  exact ⟨_, _, by rw [sty_beq hOp.1.1], by rw [sty_beq hOp.1.2]⟩

theorem inv_word1 {op : PrimOp} {s : ScalarTy} {va v : Val} {h : Heap}
    (hop : op = .not s ∨ op = .neg s) (hOp : evalPrimOp op [va] h = some v) :
    ∃ x, va = .word s x := by
  rcases hop with rfl | rfl <;> cases va <;> simp [evalPrimOp] at hOp <;>
  exact ⟨_, by rw [sty_beq hOp.1]⟩

theorem step_same {env : VarEnv} {h : Heap} {op : PrimOp} {args : List VarId} {vs : List Val}
    {v : Val} (hA : args.mapM env.lookup? = some vs) (hOp : evalPrimOp op vs h = some v) :
    StepSound env h (.op op args) v := ⟨vs, hA, hOp⟩

theorem sameVar {env : VarEnv} {a : VarId} {s : ScalarTy} {x y : BitVec 64}
    (ha : env.lookup? a = some (.word s x)) (hb : env.lookup? a = some (.word s y)) : y = x := by
  rw [ha] at hb; cases hb; rfl

private theorem clamp_add_assoc (s : ScalarTy) (x c y : BitVec 64) :
    s.clamp (s.clamp (x + c) + y) = s.clamp (x + s.clamp (c + y)) := by
  calc
    _ = s.clamp ((x + c) + y) := by rw [← clamp_add, clamp_idem, clamp_add]
    _ = _ := by
      rw [BitVec.add_assoc, ← clamp_add s x (s.clamp (c + y)), clamp_idem, clamp_add]

theorem clamp_shl_nat (s : ScalarTy) (x : BitVec 64) (k : Nat) :
    s.clamp (s.clamp x <<< k) = s.clamp (x <<< k) := by
  rw [clamp_eq_iff, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, clamp_toNat,
    Nat.mod_mod_of_dvd _ (pow_dvd s), Nat.mod_mod_of_dvd _ (pow_dvd s),
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mod_two_pow_succ_bit (n k : Nat) :
    n % 2 ^ (k + 1) = n % 2 ^ k + (n.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  by_cases h : (n / 2 ^ k) % 2 = 0
  · simp [h]
  · have h1 : (n / 2 ^ k) % 2 = 1 := by omega
    simp [h1]

private theorem two_csa_bit (x y : BitVec 64) (k : Nat) :
    (x.toNat.testBit k).toNat + (y.toNat.testBit k).toNat =
      ((x ^^^ y).toNat.testBit k).toNat + 2 * ((x &&& y).toNat.testBit k).toNat := by
  have hx : x.toNat.testBit k = x.getLsbD k := rfl
  have hy : y.toNat.testBit k = y.getLsbD k := rfl
  have hxy : (x ^^^ y).toNat.testBit k = (x ^^^ y).getLsbD k := rfl
  have ha : (x &&& y).toNat.testBit k = (x &&& y).getLsbD k := rfl
  rw [hx, hy, hxy, ha, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD k <;> cases y.getLsbD k <;> rfl

private theorem two_csa_mod (x y : BitVec 64) :
    ∀ k : Nat,
      x.toNat % 2 ^ k + y.toNat % 2 ^ k =
        (x ^^^ y).toNat % 2 ^ k + 2 * ((x &&& y).toNat % 2 ^ k)
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    rw [mod_two_pow_succ_bit x.toNat k, mod_two_pow_succ_bit y.toNat k,
      mod_two_pow_succ_bit (x ^^^ y).toNat k, mod_two_pow_succ_bit (x &&& y).toNat k]
    have ih := two_csa_mod x y k
    have hmul := congrArg (· * 2 ^ k) (two_csa_bit x y k)
    simp only [Nat.add_mul, Nat.mul_assoc] at hmul
    omega

/-- Width-64 2-input Harley–Seal Carry-Save Addition identity `(x ^^^ y) + ((x &&& y) <<< 1) = x + y`. -/
theorem bv64_csa_two_add (x y : BitVec 64) :
    (x ^^^ y) + ((x &&& y) <<< 1) = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
  have h := two_csa_mod x y 64
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt,
    Nat.mod_eq_of_lt (x ^^^ y).isLt, Nat.mod_eq_of_lt (x &&& y).isLt] at h
  rw [Nat.add_mod_mod, show (x &&& y).toNat * 2 = 2 * (x &&& y).toNat by omega, ← h]

theorem clamp_csa_two_add (s : ScalarTy) (x y : BitVec 64) :
    s.clamp (s.clamp (x ^^^ y) + s.clamp (s.clamp (x &&& y) <<< 1)) = s.clamp (x + y) := by
  rw [clamp_shl_nat, clamp_add, bv64_csa_two_add]

theorem matchCsaTwoAdd_sound {wenv : WordEnv} {env : VarEnv} {s : ScalarTy}
    {xorVar shlVar x y : VarId} {va vb : BitVec 64}
    (hF : FactsSound wenv env)
    (ha : env.lookup? xorVar = some (.word s va))
    (hb : env.lookup? shlVar = some (.word s vb))
    (hm : matchCsaTwoAdd? wenv s xorVar shlVar = some (x, y)) :
    ∃ vx vy, env.lookup? x = some (.word s vx) ∧ env.lookup? y = some (.word s vy) ∧
      s.clamp (va + vb) = s.clamp (vx + vy) := by
  unfold matchCsaTwoAdd? at hm
  split at hm; · cases hm
  split at hm
  · rename_i sx x0 y0 ss z _ hfx hfs
    split at hm
    · rename_i hss
      simp only [Bool.and_eq_true] at hss
      cases sty_beq hss.1; cases sty_beq hss.2
      split at hm
      · rename_i sa u v _ hfz
        split at hm
        · rename_i huv
          cases hm
          simp only [Bool.and_eq_true] at huv
          cases sty_beq huv.1
          obtain ⟨vx, vy, hx, hy, hxor⟩ := lookupFact_sound hF hfx
          obtain ⟨vz, hz, hshl, _⟩ := lookupFact_sound hF hfs
          obtain ⟨vu, vv, hu, hv, hand, _⟩ := lookupFact_sound hF hfz
          rw [ha] at hxor; cases hxor
          rw [hb] at hshl; cases hshl
          rw [hz] at hand; cases hand
          refine ⟨vx, vy, hx, hy, ?_⟩
          rcases Bool.or_eq_true_iff.mp huv.2 with h1 | h2
          · simp only [Bool.and_eq_true, beq_iff_eq] at h1
            rcases h1 with ⟨rfl, rfl⟩
            rw [hx] at hu; cases hu
            rw [hy] at hv; cases hv
            rw [clamp_idem]; exact clamp_csa_two_add s vx vy
          · simp only [Bool.and_eq_true, beq_iff_eq] at h2
            rcases h2 with ⟨rfl, rfl⟩
            rw [hy] at hu; cases hu
            rw [hx] at hv; cases hv
            rw [clamp_idem, BitVec.and_comm vy vx]; exact clamp_csa_two_add s vx vy
        · cases hm
      · cases hm
    · cases hm
  · cases hm

theorem matchCsaAdd_sound {wenv : WordEnv} {env : VarEnv} {s : ScalarTy}
    {a b x y : VarId} {va vb : BitVec 64}
    (hF : FactsSound wenv env)
    (ha : env.lookup? a = some (.word s va))
    (hb : env.lookup? b = some (.word s vb))
    (hm : matchCsaAdd? wenv s a b = some (x, y)) :
    ∃ vx vy, env.lookup? x = some (.word s vx) ∧ env.lookup? y = some (.word s vy) ∧
      s.clamp (va + vb) = s.clamp (vx + vy) := by
  unfold matchCsaAdd? at hm
  cases h1 : matchCsaTwoAdd? wenv s a b with
  | some p =>
    rw [h1] at hm; cases hm
    exact matchCsaTwoAdd_sound hF ha hb h1
  | none =>
    rw [h1] at hm
    obtain ⟨vx, vy, hx, hy, heq⟩ := matchCsaTwoAdd_sound hF hb ha hm
    exact ⟨vx, vy, hx, hy, by rw [BitVec.add_comm va vb]; exact heq⟩

theorem add_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.add s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.add s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have ny : s.clamp y = y := lookup_norm hN hb
  have csaFallback : StepSound env h
      (match matchCsaAdd? wenv s a b with
       | some (x0, y0) => .op (.add s) [x0, y0]
       | none => .op (.add s) [a, b]) (.word s (s.clamp (x + y))) := by
    rcases hm : matchCsaAdd? wenv s a b with _ | ⟨x0, y0⟩
    · exact step_same hA (by simp [evalPrimOp])
    · obtain ⟨vx, vy, hx0, hy0, heq⟩ := matchCsaAdd_sound hF ha hb hm
      exact ⟨[.word s vx, .word s vy], by simp [hx0, hy0], by simp [evalPrimOp, heq]⟩
  simp [evalPrimOp] at hOp; subst hOp
  rw [WordAlgRules.rewriteOp_add]
  rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
    dsimp only
  · rcases hfa : lookupFact? wenv a with _ | fa <;>
      rcases hfb : lookupFact? wenv b with _ | fb <;> try dsimp only
    · exact csaFallback
    · exact csaFallback
    · cases fa <;> exact csaFallback
    · cases fa <;> cases fb <;> try (exact csaFallback)
      · rename_i s1 x1 y1 _ s2 x2 y2 _
        dsimp only; split
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨hs1, hs2⟩, hpair⟩ := hcond
          cases sty_beq hs1; cases sty_beq hs2
          obtain ⟨u1, v1, hu1, hv1, hxa, _⟩ := lookupFact_sound hF hfa
          obtain ⟨u2, v2, hu2, hv2, hxb, _⟩ := lookupFact_sound hF hfb
          have hxa' : x = s.clamp (u1 ||| v1) := by simpa [ha] using hxa
          have hxb' : y = s.clamp (u2 &&& v2) := by simpa [hb] using hxb
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain rfl := sameVar hu2 hu1
            obtain rfl := sameVar hv2 hv1
            exact ⟨[.word s u1, .word s v1], by simp [List.mapM_cons, hu1, hv1],
              by simp [evalPrimOp, hxa', hxb', ModularDivMbaRules.clamp_mba_or_add_and]⟩
          · obtain rfl := sameVar hv2 hu1
            obtain rfl := sameVar hu2 hv1
            exact ⟨[.word s u1, .word s v1], by simp [List.mapM_cons, hu1, hv1],
              by simp [evalPrimOp, hxa', hxb', BitVec.and_comm v1 u1,
                ModularDivMbaRules.clamp_mba_or_add_and]⟩
        · exact step_same hA (by simp [evalPrimOp])
      · rename_i s1 x1 y1 _ s2 x2 y2 _
        dsimp only; split
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨hs1, hs2⟩, hpair⟩ := hcond
          cases sty_beq hs1; cases sty_beq hs2
          obtain ⟨u1, v1, hu1, hv1, hxa, _⟩ := lookupFact_sound hF hfa
          obtain ⟨u2, v2, hu2, hv2, hxb, _⟩ := lookupFact_sound hF hfb
          have hxa' : x = s.clamp (u1 &&& v1) := by simpa [ha] using hxa
          have hxb' : y = s.clamp (u2 ||| v2) := by simpa [hb] using hxb
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain rfl := sameVar hu2 hu1
            obtain rfl := sameVar hv2 hv1
            exact ⟨[.word s u1, .word s v1], by simp [List.mapM_cons, hu1, hv1],
              by simp [evalPrimOp, hxa', hxb', BitVec.add_comm (s.clamp (u1 &&& v1)),
                ModularDivMbaRules.clamp_mba_or_add_and]⟩
          · obtain rfl := sameVar hv2 hu1
            obtain rfl := sameVar hu2 hv1
            exact ⟨[.word s u1, .word s v1], by simp [List.mapM_cons, hu1, hv1],
              by simp [evalPrimOp, hxa', hxb', BitVec.or_comm v1 u1,
                BitVec.add_comm (s.clamp (u1 &&& v1)),
                ModularDivMbaRules.clamp_mba_or_add_and]⟩
        · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF hb hcb]
    split
    · rename_i hz; simp at hz
      refine step_copy ha ?_
      rw [← clamp_add, hz, BitVec.add_zero, clamp_idem, nx]
    · split
      · rename_i t src c hf
        split
        · rename_i ht
          obtain rfl := sty_beq ht
          obtain ⟨u, hu, hx⟩ := lookupFact_sound hF hf
          have hx' : x = s.clamp (u + c) := by simpa [ha] using hx
          exact ⟨_, hu, by simp [evalPrimOp, evalLit, hx', ny, clamp_idem, clamp_add_assoc]⟩
        · exact step_same hA (by simp [evalPrimOp])
      · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca]
    split
    · rename_i hz; simp at hz
      refine step_copy hb ?_
      rw [← clamp_add, hz, BitVec.zero_add, clamp_idem, ny]
    · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
    exact step_lit (by rw [clamp_idem, clamp_add])

theorem one_shl_ne_zero {k : Nat} (hk : k < 64) : (1#64 <<< BitVec.ofNat 64 k) ≠ 0#64 := by
  intro h
  have := one_shl_toNat hk
  rw [h] at this
  simp at this
  exact absurd this (Nat.ne_of_gt (Nat.two_pow_pos k)).symm

theorem sub_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.sub s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.sub s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have ny : s.clamp y = y := lookup_norm hN hb
  simp [evalPrimOp] at hOp; subst hOp
  rw [WordAlgRules.rewriteOp_sub]
  split
  · rename_i hab; simp at hab; subst hab
    obtain rfl := sameVar ha hb
    exact step_lit (congrArg (Val.word s) (by
      rw [show s.clamp (y - y) = (Transform.WordAlg.WOp.sub).evalConst s y y from rfl,
          WordAlgRules.wop_selfLaw_zero_sound s .sub rfl y]
      simp [ScalarTy.clamp]))
  · rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
      dsimp only
    · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF hb hcb]
      split
      · rename_i hz; simp at hz
        refine step_copy ha ?_
        rw [← clamp_sub, hz, BitVec.sub_zero, clamp_idem, nx]
      · split
        · rename_i t src c hf
          split
          · rename_i ht
            simp only [Bool.and_eq_true] at ht
            obtain ⟨ht, hc⟩ := ht
            obtain rfl := sty_beq ht
            have hc' : c = y := by simpa [ny] using hc
            obtain ⟨u, hu, hx⟩ := lookupFact_sound hF hf
            have hx' : x = s.clamp (u + c) := by simpa [ha] using hx
            refine step_copy hu ?_
            rw [hx', ← hc', ← clamp_sub, clamp_idem, clamp_sub, BitVec.add_sub_cancel,
              lookup_norm hN hu]
          · exact step_same hA (by simp [evalPrimOp])
        · exact step_same hA (by simp [evalPrimOp])
    · exact step_same hA (by simp [evalPrimOp])
    · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
      exact step_lit (by rw [clamp_idem, clamp_sub])

theorem mul_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.mul s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.mul s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have ny : s.clamp y = y := lookup_norm hN hb
  simp [evalPrimOp] at hOp; subst hOp
  rw [WordAlgRules.rewriteOp_mul]
  rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
    dsimp only
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF hb hcb]
    split
    · rename_i hz; simp at hz
      exact step_lit (by rw [← clamp_mul, hz, BitVec.mul_zero])
    · split
      · rename_i _ h1; simp at h1
        refine step_copy ha ?_
        rw [← clamp_mul, h1, BitVec.mul_one, clamp_idem, nx]
      · split
        · rename_i _ _ k hk
          obtain ⟨_, hkb, hc⟩ := exactPow2Shift_spec hk
          rw [clamp_idem] at hc
          exact ⟨_, ha, by simp [evalPrimOp, evalLit, clamp_mul_pow2 hkb hc]⟩
        · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca]
    split
    · rename_i hz; simp at hz
      exact step_lit (by rw [← clamp_mul, hz, BitVec.zero_mul])
    · split
      · rename_i _ h1; simp at h1
        refine step_copy hb ?_
        rw [← clamp_mul, h1, BitVec.one_mul, clamp_idem, ny]
      · split
        · rename_i _ _ k hk
          obtain ⟨_, hkb, hc⟩ := exactPow2Shift_spec hk
          rw [clamp_idem] at hc
          exact ⟨_, hb, by simp [evalPrimOp, evalLit, BitVec.mul_comm x y, clamp_mul_pow2 hkb hc]⟩
        · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
    exact step_lit (by rw [clamp_idem, clamp_mul])

theorem clamp_ite (s : ScalarTy) (c : Prop) [Decidable c] (u w : BitVec 64) :
    s.clamp (if c then s.clamp u else s.clamp w) = if c then s.clamp u else s.clamp w := by
  split <;> exact clamp_idem _ _

theorem clamp_zero (s : ScalarTy) : s.clamp 0#64 = 0#64 := by simp [ScalarTy.clamp]

theorem udiv_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.udiv s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.udiv s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have ny : s.clamp y = y := lookup_norm hN hb
  simp [evalPrimOp] at hOp; subst hOp
  rw [WordAlgRules.rewriteOp_udiv]
  rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
    dsimp only
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF hb hcb]
    split
    · rename_i h1; simp at h1
      refine step_copy ha ?_
      simp [h1, BitVec.udiv_one, nx]
    · split
      · rename_i _ k hk
        obtain ⟨_, hkb, hc⟩ := exactPow2Shift_spec hk
        rw [clamp_idem] at hc
        refine ⟨_, ha, ?_⟩
        rw [clamp_udiv_pow2 hkb hc]
        have hne : s.clamp y ≠ 0#64 := hc ▸ one_shl_ne_zero (pow_lt_64 hkb)
        simp [evalPrimOp, evalLit, hne]
      · exact step_same hA (by simp [evalPrimOp])
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
    refine step_lit ?_
    split <;> simp_all [clamp_zero, clamp_idem]

theorem urem_sound {wenv : WordEnv} {env : VarEnv} {h : Heap} {s : ScalarTy} {a b : VarId}
    {vs : List Val} {v : Val} (hF : FactsSound wenv env) (hN : EnvNorm env)
    (hA : [a, b].mapM env.lookup? = some vs) (hOp : evalPrimOp (.urem s) vs h = some v) :
    StepSound env h (rewriteOp wenv (.urem s) [a, b]) v := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := mapM2 hA
  obtain ⟨x, y, rfl, rfl⟩ := inv_word2 (s := s) (by simp) hOp
  have nx : s.clamp x = x := lookup_norm hN ha
  have ny : s.clamp y = y := lookup_norm hN hb
  simp [evalPrimOp] at hOp; subst hOp
  rw [WordAlgRules.rewriteOp_urem]
  rcases hca : lookupConst? wenv a s with _ | ca <;> rcases hcb : lookupConst? wenv b s with _ | cb <;>
    dsimp only
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF hb hcb]
    split
    · rename_i h1; simp at h1
      exact step_lit (by simp [h1, BitVec.umod_one, clamp_zero])
    · split
      · rename_i _ k hk
        obtain ⟨_, hkb, hc⟩ := exactPow2Shift_spec hk
        rw [clamp_idem] at hc
        refine ⟨_, ha, ?_⟩
        rw [clamp_urem_pow2 hkb hc]
        have hne : s.clamp y ≠ 0#64 := hc ▸ one_shl_ne_zero (pow_lt_64 hkb)
        simp [evalPrimOp, evalLit, hne]
      · exact step_same hA (by simp [evalPrimOp])
  · exact step_same hA (by simp [evalPrimOp])
  · rw [lookupConst_sound hF ha hca, lookupConst_sound hF hb hcb]
    refine step_lit ?_
    split <;> simp_all [clamp_idem]

end LeanNative.Proofs.Passes.WordPeepholeRules
