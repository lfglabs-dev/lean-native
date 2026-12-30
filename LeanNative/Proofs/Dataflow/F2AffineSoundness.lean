import LeanNative.Dataflow.F2Affine
import LeanNative.Semantics.HeapAndPrim
import LeanNative.Proofs.Dataflow.UnifiedAlgebraSoundness
import LeanNative.Proofs.Passes.F2SimdProofs

/-!
# Soundness of `𝔽₂^64` Linear/Affine Operators, `clmulFold` & `K`-Block Stream Folding (`F2AffineSoundness`)

Pure-kernel proofs (`0 sorry`, `0 bv_decide`, `0 native_decide`) establishing:
1. `BitMat64` XOR-linearity, unit-vector recovery, extensionality, `MonoidLaw`, and `O(log k)`
   binary powering (`BitMat64.iter_eq_binPow`, `BitMat64.pow_add`).
2. `F2Aff64` noncommutative affine composition `MonoidLaw` and `O(log k)` powering
   (`F2Aff64.iter_eq_binPow`).
3. Word-to-`Nat` `IsF2Linear` bridge (`f2NatLift_linear`, `checkWordLinearBasis_sound`),
   `clmulFold_linear`, and `O(64)` basis-checked `F2LaneOp.checkAgainst_sound`.
4. **Consumer #1**: `F2Stream.run_closed` (`s_{t+k} = A^k s_t ⊕ ⊕_{j<k} A^{k-1-j}(b ⊕ M u_{t+j})`)
   and load-bearing `CertifiedGate` soundness `checkedF2StreamPlan_raw_sound`.
5. **Consumer #2**: `F2LinearStep.composeChain_apply`, `chainIsIdentity_sound`, and symbolic
   half-width xorshift involution `xorshiftLeft_halfWidth_involution` (`32 ≤ k < 64`).
6. Four two-sided `FALSE_GOAL` refutation theorems (`0 native_decide`, `0 bv_decide`).
-/

namespace LeanNative.Dataflow

open LeanNative.Certs.F2Simd
open LeanNative.Proofs.Passes.F2Simd

/-! ## `BitVec 64` `𝔽₂` Abelian Group Helpers (Zero Bit-Blasting) -/

private theorem bool_xor_comm (a b : Bool) : (a ^^ b) = (b ^^ a) := by
  cases a <;> cases b <;> rfl

private theorem bool_xor_assoc (a b c : Bool) : ((a ^^ b) ^^ c) = (a ^^ (b ^^ c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_self (a : Bool) : (a ^^ a) = false := by
  cases a <;> rfl

private theorem bool_xor_xor_comm (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem bv64_xor_comm (a b : F2Word) : a ^^^ b = b ^^^ a := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor]
  exact bool_xor_comm (a.getLsbD i) (b.getLsbD i)

theorem bv64_xor_assoc (a b c : F2Word) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  exact bool_xor_assoc (a.getLsbD i) (b.getLsbD i) (c.getLsbD i)

theorem bv64_xor_self (a : F2Word) : a ^^^ a = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_zero]
  exact bool_xor_self (a.getLsbD i)

theorem bv64_xor_zero (a : F2Word) : a ^^^ 0#64 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_zero]
  cases a.getLsbD i <;> rfl

theorem bv64_zero_xor (a : F2Word) : 0#64 ^^^ a = a := by
  rw [bv64_xor_comm, bv64_xor_zero]

theorem bv64_xor_xor_comm (a b c d : F2Word) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  exact bool_xor_xor_comm (a.getLsbD i) (b.getLsbD i) (c.getLsbD i) (d.getLsbD i)

/-! ## `BitMat64` Linearity, Basis Recovery & Extensionality -/

namespace BitMat64

@[simp] theorem col_ofFn (f : Fin 64 → F2Word) (i : Fin 64) :
    (ofFn f).col i = f i := by
  simp [col, ofFn]

theorem ext_col {A B : BitMat64} (h : ∀ i : Fin 64, A.col i = B.col i) : A = B := by
  cases A with | mk ca ha =>
  cases B with | mk cb hb =>
  congr
  apply Array.ext (ha.trans hb.symm)
  intro idx hia _
  have hlt : idx < 64 := ha ▸ hia
  exact h ⟨idx, hlt⟩

-- Prevent kernel unification from unfolding 64-element `Array.ofFn` literals; all reasoning goes
-- through `col_ofFn` and `ext_col`.
attribute [local irreducible] BitMat64.ofFn BitMat64.col

theorem applyAux_zero (A : BitMat64) : ∀ n : Nat, A.applyAux 0#64 n = 0#64
  | 0 => rfl
  | n + 1 => by
    simp [applyAux, applyAux_zero A n]

theorem apply_zero (A : BitMat64) : A.apply 0#64 = 0#64 :=
  A.applyAux_zero 64

theorem applyAux_xor (A : BitMat64) (x y : F2Word) :
    ∀ n : Nat, A.applyAux (x ^^^ y) n = A.applyAux x n ^^^ A.applyAux y n
  | 0 => (bv64_xor_zero 0#64).symm
  | n + 1 => by
    simp only [applyAux, applyAux_xor A x y n]
    by_cases h : n < 64
    · simp only [h, ↓reduceDIte, BitVec.getLsbD_xor]
      rw [bv64_xor_xor_comm]
      congr 1
      cases x.getLsbD n <;> cases y.getLsbD n
      · exact (bv64_xor_zero 0#64).symm
      · exact (bv64_zero_xor _).symm
      · exact (bv64_xor_zero _).symm
      · exact (bv64_xor_self _).symm
    · simp [h]

private theorem testBit_one (d : Nat) : Nat.testBit 1 d = decide (d = 0) := by
  rcases d with _ | n
  · rfl
  · simp [Nat.testBit_succ]

theorem basis_getLsbD (i : Fin 64) (j : Nat) :
    (basis i).getLsbD j = decide (j = i.val) := by
  simp only [basis, BitVec.getLsbD_shiftLeft]
  by_cases hj : j < 64
  · by_cases hij : j < i.val
    · have hne : j ≠ i.val := by omega
      simp [hj, hij, hne]
    · have hlt : j - i.val < 64 := by omega
      have h1 : (1#64).getLsbD (j - i.val) = decide (j - i.val = 0) := by
        rw [show (1#64 : F2Word) = BitVec.ofNat 64 1 from rfl, BitVec.getLsbD_ofNat]
        simp [hlt, testBit_one]
      by_cases heq : j = i.val
      · subst heq
        simp [i.isLt] at h1 ⊢
      · have hpos : j - i.val ≠ 0 := by omega
        simp [hj, hij, h1, hpos, heq]
  · have hne : j ≠ i.val := by have := i.isLt; omega
    simp [hj, hne]

theorem applyAux_basis (A : BitMat64) (i : Fin 64) :
    ∀ n : Nat, A.applyAux (basis i) n = if i.val < n then A.col i else 0#64
  | 0 => by simp [applyAux]
  | n + 1 => by
    simp only [applyAux, applyAux_basis A i n, basis_getLsbD]
    by_cases hlt : i.val < n
    · have hne : ¬ (n = i.val) := by omega
      have hlt1 : i.val < n + 1 := by omega
      simp [hlt, hlt1, hne]
    · by_cases heq : n = i.val
      · subst heq
        simp [i.isLt]
      · have hnot1 : ¬ (i.val < n + 1) := by omega
        simp [hlt, hnot1, heq]

@[simp] theorem apply_basis (A : BitMat64) (i : Fin 64) :
    A.apply (basis i) = A.col i := by
  simp [apply, applyAux_basis, i.isLt]

theorem apply_xor (A : BitMat64) (x y : F2Word) :
    A.apply (x ^^^ y) = A.apply x ^^^ A.apply y :=
  A.applyAux_xor x y 64

theorem apply_linear (A : BitMat64) : F2WordLinear A.apply :=
  ⟨A.apply_zero, A.apply_xor⟩

theorem ext_apply {A B : BitMat64} (h : ∀ x : F2Word, A.apply x = B.apply x) : A = B :=
  ext_col fun i => by rw [← A.apply_basis i, ← B.apply_basis i, h]

end BitMat64

/-! ## Word-to-`Nat` `IsF2Linear` Bridge & Basis Extensionality -/

theorem ofNat64_xor (a b : Nat) :
    BitVec.ofNat 64 (a ^^^ b) = BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp [hi, Nat.testBit_xor]

theorem ofNat64_one_shiftLeft (i : Fin 64) :
    BitVec.ofNat 64 (1 <<< i.val) = BitMat64.basis i := by
  apply BitVec.eq_of_toNat_eq
  simp [BitMat64.basis, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]

theorem f2NatLift_linear {f : F2Word → F2Word} (hf : F2WordLinear f) :
    IsF2Linear (f2NatLift f) := by
  refine ⟨?_, fun a b => ?_⟩
  · change (f 0#64).toNat = 0
    rw [hf.1]; rfl
  · simp only [f2NatLift, ofNat64_xor, hf.2, BitVec.toNat_xor]

theorem f2WordLinear_ext {f g : F2Word → F2Word}
    (hf : F2WordLinear f) (hg : F2WordLinear g)
    (h : ∀ i : Fin 64, f (BitMat64.basis i) = g (BitMat64.basis i)) :
    ∀ x : F2Word, f x = g x := by
  intro x
  have hnat := basis_agree (f2NatLift_linear hf) (f2NatLift_linear hg) 64
    (fun k hk => by
      simp only [f2NatLift, ofNat64_one_shiftLeft ⟨k, hk⟩]
      exact congrArg BitVec.toNat (h ⟨k, hk⟩))
    x.toNat x.isLt
  apply BitVec.eq_of_toNat_eq
  simpa [f2NatLift] using hnat

theorem checkWordLinearBasis_sound {f g : F2Word → F2Word}
    (hf : F2WordLinear f) (hg : F2WordLinear g)
    (h : checkF2LinearBasis 64 (f2NatLift f) (f2NatLift g) = true)
    (x : F2Word) :
    f x = g x := by
  have hnat := checkF2LinearBasis_sound (f2NatLift_linear hf) (f2NatLift_linear hg) h x.toNat x.isLt
  apply BitVec.eq_of_toNat_eq
  simpa [f2NatLift] using hnat

/-! ## `BitMat64` & `F2Aff64` Monoid Laws and `O(log k)` Binary Powering -/

namespace BitMat64

attribute [local irreducible] BitMat64.ofFn BitMat64.col

@[simp] theorem id_apply (x : F2Word) : id.apply x = x :=
  f2WordLinear_ext (f := id.apply) (g := fun y => y) id.apply_linear ⟨rfl, fun _ _ => rfl⟩
    (fun i => by simp [id]) x

theorem ofLinear_apply {f : F2Word → F2Word} (hf : F2WordLinear f) (x : F2Word) :
    (ofLinear f).apply x = f x :=
  f2WordLinear_ext (ofLinear f).apply_linear hf
    (fun i => by simp [ofLinear]) x

theorem add_apply (A B : BitMat64) (x : F2Word) :
    (add A B).apply x = A.apply x ^^^ B.apply x :=
  f2WordLinear_ext (f := (add A B).apply) (g := fun y => A.apply y ^^^ B.apply y)
    (add A B).apply_linear
    ⟨by dsimp only; rw [A.apply_zero, B.apply_zero]; rfl,
     fun u v => by dsimp only; rw [A.apply_xor, B.apply_xor, bv64_xor_xor_comm]⟩
    (fun i => by simp [add]) x

@[simp] theorem comp_apply (A B : BitMat64) (x : F2Word) :
    (comp A B).apply x = A.apply (B.apply x) :=
  f2WordLinear_ext (f := (comp A B).apply) (g := fun y => A.apply (B.apply y))
    (comp A B).apply_linear
    ⟨by dsimp only; rw [B.apply_zero, A.apply_zero],
     fun u v => by dsimp only; rw [B.apply_xor, A.apply_xor]⟩
    (fun i => by simp [comp]) x

theorem monoidLaw : MonoidLaw comp id := by
  refine ⟨fun A B C => ?_, ⟨fun A => ?_, fun A => ?_⟩⟩
  · exact ext_apply fun x => by simp
  · exact ext_apply fun x => by simp
  · exact ext_apply fun x => by simp

theorem iter_eq_binPow (A : BitMat64) (n : Nat) (s : F2Word) :
    Nat.repeat A.apply n s = (A.pow n).apply s := by
  unfold pow
  rw [monoidBinPow_eq_powSeq monoidLaw A n]
  induction n with
  | zero => simp [Nat.repeat, monoidPowSeq]
  | succ n ih => simp only [Nat.repeat, monoidPowSeq, ih, comp_apply]

theorem pow_add (A : BitMat64) (m n : Nat) :
    A.pow (m + n) = comp (A.pow m) (A.pow n) := by
  unfold pow
  rw [monoidBinPow_eq_powSeq monoidLaw A (m + n),
      monoidBinPow_eq_powSeq monoidLaw A m,
      monoidBinPow_eq_powSeq monoidLaw A n]
  exact (monoidPowSeq_add monoidLaw A m n).symm

@[simp] theorem pow_zero (A : BitMat64) : A.pow 0 = id := by
  unfold pow
  rw [monoidBinPow_eq_powSeq monoidLaw A 0]
  rfl

@[simp] theorem pow_one_apply (A : BitMat64) (x : F2Word) : (A.pow 1).apply x = A.apply x := by
  rw [← iter_eq_binPow]; rfl

theorem pow_succ_apply (A : BitMat64) (n : Nat) (x : F2Word) :
    (A.pow (n + 1)).apply x = A.apply ((A.pow n).apply x) := by
  rw [Nat.add_comm n 1, pow_add, comp_apply, pow_one_apply]

end BitMat64

namespace F2Aff64

attribute [local irreducible] BitMat64.ofFn BitMat64.col

@[simp] theorem eval_id (x : F2Word) : id.eval x = x := by
  simp [id, eval]

@[simp] theorem eval_comp (u v : F2Aff64) (x : F2Word) :
    (comp u v).eval x = u.eval (v.eval x) := by
  simp only [comp, eval, BitMat64.comp_apply, BitMat64.apply_xor, bv64_xor_assoc]

theorem ext_eval {u v : F2Aff64} (h : ∀ x : F2Word, u.eval x = v.eval x) : u = v := by
  have hbias : u.bias = v.bias := by
    have h0 := h 0#64
    simpa [eval, BitMat64.apply_zero, bv64_zero_xor] using h0
  cases u with | mk lu bu =>
  cases v with | mk lv bv =>
  dsimp only at hbias
  subst hbias
  congr
  apply BitMat64.ext_apply
  intro x
  have hx := congrArg (· ^^^ bu) (h x)
  simpa [eval, bv64_xor_assoc, bv64_xor_self, bv64_xor_zero] using hx

theorem monoidLaw : MonoidLaw comp id := by
  refine ⟨fun u v w => ?_, ⟨fun u => ?_, fun u => ?_⟩⟩
  · exact ext_eval fun x => by simp
  · exact ext_eval fun x => by simp
  · exact ext_eval fun x => by simp

/-- `O(log n)` binary powering of any noncommutative affine `𝔽₂^64` endomorphism equals `n`
sequential steps. -/
theorem iter_eq_binPow (u : F2Aff64) (n : Nat) (s : F2Word) :
    Nat.repeat u.eval n s = (u.pow n).eval s := by
  unfold pow
  rw [monoidBinPow_eq_powSeq monoidLaw u n]
  induction n with
  | zero => simp [Nat.repeat, monoidPowSeq]
  | succ n ih => simp only [Nat.repeat, monoidPowSeq, ih, eval_comp]

end F2Aff64

/-! ## `clmulFold` Linearity & `O(64)` Basis-Checked Lane Operator Soundness -/

private theorem nat_shiftRight_xor (a b k : Nat) :
    (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_shiftRight, Nat.testBit_xor]

/-- `clmulFold R c` is `F2WordLinear` in its 64-bit input word `x` for EVERY `R, c : BitVec 64`. -/
theorem clmulFold_linear (R c : F2Word) : F2WordLinear (clmulFold R c) := by
  have hc := clmulNat_isF2Linear_right 64 c.toNat
  have hR := clmulNat_isF2Linear_right 64 R.toNat
  refine ⟨?_, fun x y => ?_⟩
  · simp only [clmulFold, clmul64, BitVec.toNat_ofNat, Nat.zero_mod, hc.1, Nat.zero_shiftRight,
      hR.1]
    rfl
  · simp only [clmulFold, clmul64, BitVec.toNat_xor, hc.2, nat_shiftRight_xor, hR.2, ofNat64_xor]
    have hswap : ∀ a1 a2 b1 b2 c1 c2 : F2Word,
        ((a1 ^^^ a2) ^^^ (b1 ^^^ b2)) ^^^ (c1 ^^^ c2) =
          ((a1 ^^^ b1) ^^^ c1) ^^^ ((a2 ^^^ b2) ^^^ c2) := by
      intro a1 a2 b1 b2 c1 c2
      rw [bv64_xor_xor_comm a1 a2 b1 b2]
      rw [bv64_xor_xor_comm (a1 ^^^ b1) (a2 ^^^ b2) c1 c2]
    exact hswap ..

/-- If `op.checkAgainst expected = true`, then `op.eval x = expected.apply x` for all `2^64` words. -/
theorem F2LaneOp.checkAgainst_sound {op : F2LaneOp} {expected : BitMat64}
    (h : op.checkAgainst expected = true) (x : F2Word) :
    op.eval x = expected.apply x := by
  cases op with
  | matrix actual =>
    simp only [F2LaneOp.checkAgainst, beq_iff_eq] at h
    subst h; rfl
  | polynomial R c =>
    simp only [F2LaneOp.checkAgainst] at h
    exact checkWordLinearBasis_sound (clmulFold_linear R c) expected.apply_linear h x

/-! ## Consumer #1: Input-Driven `F2Stream` Closed Form & `CertifiedGate` Soundness -/

namespace F2Stream

attribute [local irreducible] BitMat64.ofFn BitMat64.col

theorem run_split (r : F2Stream) (s : F2Word) (xs ys : List F2Word) :
    r.run s (xs ++ ys) = r.run (r.run s xs) ys := by
  simp [run, List.foldl_append]

/-- **Closed-Form `𝔽₂^64` State-Space Convolution Theorem**:
`r.run s xs = A^|xs| s ⊕ ⊕_{j=0}^{|xs|-1} A^{|xs|-1-j} (b ⊕ M xs[j])`. -/
theorem run_closed (r : F2Stream) (s : F2Word) (xs : List F2Word) :
    r.run s xs = (r.state.pow xs.length).apply s ^^^ r.weighted xs := by
  induction xs generalizing s with
  | nil =>
    simp [run, weighted]
  | cons u us ih =>
    simp only [run, List.foldl_cons, step] at ih ⊢
    rw [ih (r.state.apply s ^^^ r.inject u)]
    simp only [List.length_cons, weighted, BitMat64.apply_xor, BitMat64.pow_succ_apply]
    have h1 : BitMat64.comp (r.state.pow us.length) r.state = r.state.pow (us.length + 1) := by
      rw [BitMat64.pow_add]; congr 1
      exact BitMat64.ext_apply fun x => (BitMat64.pow_one_apply r.state x).symm
    have hcomp : (r.state.pow us.length).apply (r.state.apply s) =
        r.state.apply ((r.state.pow us.length).apply s) := by
      rw [← BitMat64.comp_apply, h1, BitMat64.pow_succ_apply]
    rw [hcomp, bv64_xor_assoc]

private theorem nat_repeat_step_comm {α : Type} (f : α → α) :
    ∀ (k : Nat) (s : α), Nat.repeat f k (f s) = f (Nat.repeat f k s)
  | 0, _ => rfl
  | k + 1, s => congrArg f (nat_repeat_step_comm f k s)

/-- `O(log k)` constant-input `F2Stream.jumpConst` via `F2Aff64.pow` equals `k` sequential steps. -/
theorem jumpConst_sound (r : F2Stream) (k : Nat) (u s : F2Word) :
    r.jumpConst k u s = r.run s (List.replicate k u) := by
  unfold jumpConst
  rw [← F2Aff64.iter_eq_binPow]
  have hrep : ∀ (n : Nat) (acc : F2Word),
      Nat.repeat (r.toAffine u).eval n acc = r.run acc (List.replicate n u) := by
    intro n
    induction n with
    | zero => intro acc; rfl
    | succ n ih =>
      intro acc
      simp only [Nat.repeat, List.replicate_succ, run, List.foldl_cons]
      rw [← nat_repeat_step_comm (r.toAffine u).eval n acc, ih ((r.toAffine u).eval acc)]
      rfl
  exact hrep k s

end F2Stream

section StreamPlanSoundness

attribute [local irreducible] BitMat64.ofFn BitMat64.col

theorem splitExact?_some {α : Type} :
    ∀ (k : Nat) (xs blk rest : List α),
      splitExact? k xs = some (blk, rest) → blk.length = k ∧ blk ++ rest = xs
  | 0, xs, blk, rest, h => by
    simp only [splitExact?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | _ + 1, [], _, _, h => by simp [splitExact?] at h
  | k + 1, x :: xs, blk, rest, h => by
    simp only [splitExact?, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨pre, suf, hrec, hblk, hsuf⟩ := h
    subst hblk hsuf
    obtain ⟨hlen, happ⟩ := splitExact?_some k xs pre suf hrec
    exact ⟨by simp [hlen], by simp [happ]⟩

theorem checkF2Lanes_sound (r : F2Stream) :
    ∀ (lanes : List F2LaneOp) (blk : List F2Word),
      checkF2Lanes r.state lanes blk.length = true →
      evalBlockLanes r lanes blk = r.weighted blk
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [checkF2Lanes] at h
  | _ :: _, [], h => by simp [checkF2Lanes] at h
  | op :: ops, u :: us, h => by
    simp only [List.length_cons, checkF2Lanes, Bool.and_eq_true] at h
    simp only [evalBlockLanes, F2Stream.weighted,
      F2LaneOp.checkAgainst_sound h.1 (r.inject u),
      checkF2Lanes_sound r ops us h.2]

private theorem execF2StreamRawAux_sound (r : F2Stream) (plan : F2StreamPlan)
    (hok : checkF2StreamPlan r plan = true) :
    ∀ (fuel : Nat) (s : F2Word) (xs : List F2Word),
      execF2StreamRawAux r plan fuel s xs = r.run s xs
  | 0, s, xs => rfl
  | fuel + 1, s, xs => by
    unfold execF2StreamRawAux
    by_cases hw0 : (plan.width == 0) = true
    · rw [ite_eq_left hw0]
    · rw [ite_eq_right hw0]
      rcases hsp : splitExact? plan.width xs with _ | ⟨blk, rest⟩
      · rfl
      · dsimp only
        have hok_orig := hok
        unfold checkF2StreamPlan at hok
        rw [ite_eq_right hw0] at hok
        simp only [Bool.and_eq_true] at hok
        obtain ⟨⟨_, hjump⟩, hlanes⟩ := hok
        obtain ⟨hblen, hbent⟩ := splitExact?_some plan.width xs blk rest hsp
        rw [execF2StreamRawAux_sound r plan hok_orig]
        have hlanes' : checkF2Lanes r.state plan.lanes blk.length = true := by
          rw [hblen]; exact hlanes
        have hclosed := F2Stream.run_closed r s blk
        rw [hblen] at hclosed
        rw [F2LaneOp.checkAgainst_sound hjump s,
            checkF2Lanes_sound r plan.lanes blk hlanes',
            ← hclosed,
            ← F2Stream.run_split r s blk rest,
            hbent]

/-- Load-bearing `CertifiedGate` theorem for `K`-block `F2Stream` folding: `execF2StreamRaw`
does NOT re-check `plan.jump` or `plan.lanes`, so soundness relies directly on
`checkedF2StreamPlan` rejecting malformed block plans. -/
theorem checkedF2StreamPlan_raw_sound (r : F2Stream) (cand : F2StreamPlan)
    (s : F2Word) (xs : List F2Word) :
    execF2StreamRaw r (checkedF2StreamPlan r cand) s xs = r.run s xs := by
  unfold execF2StreamRaw
  have hok : checkF2StreamPlan r (checkedF2StreamPlan r cand) = true := by
    change checkF2StreamPlan r
      ((if checkF2StreamPlan r cand then some cand else none).getD seqF2StreamPlan) = true
    by_cases h : checkF2StreamPlan r cand = true
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]; rfl
  exact execF2StreamRawAux_sound r (checkedF2StreamPlan r cand) hok xs.length s xs

end StreamPlanSoundness

/-! ## Consumer #2: `F2LinearStep` SSA Chain Composition & Involution Cancellation -/

namespace F2LinearStep

attribute [local irreducible] BitMat64.ofFn BitMat64.col

theorem shl_wordLinear (k : Nat) : F2WordLinear (fun x : F2Word => x <<< k) := by
  refine ⟨by simp, fun x y => ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, BitVec.getLsbD_xor]
  cases decide (i < k) <;> cases x.getLsbD (i - k) <;> cases y.getLsbD (i - k) <;> rfl

theorem lshr_wordLinear (k : Nat) : F2WordLinear (fun x : F2Word => x >>> k) := by
  refine ⟨by simp, fun x y => ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

theorem rotl_wordLinear (k : Nat) : F2WordLinear (fun x : F2Word => BitVec.rotateLeft x (k % 64)) := by
  refine ⟨?_, fun x y => ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    split <;> rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_rotateLeft, hi, decide_true, Bool.true_and]
    split <;> rfl

theorem eval_linear (st : F2LinearStep) : F2WordLinear st.eval := by
  cases st with
  | id => exact ⟨rfl, fun _ _ => rfl⟩
  | shl k =>
    by_cases hk : k < 64
    · refine ⟨by simp [eval, hk], fun x y => ?_⟩
      simp only [eval, hk, ↓reduceIte]
      exact (shl_wordLinear k).2 x y
    · exact ⟨by simp [eval, hk], fun x y => by simp [eval, hk]⟩
  | lshr k =>
    by_cases hk : k < 64
    · refine ⟨by simp [eval, hk], fun x y => ?_⟩
      simp only [eval, hk, ↓reduceIte]
      exact (lshr_wordLinear k).2 x y
    · exact ⟨by simp [eval, hk], fun x y => by simp [eval, hk]⟩
  | rotl k => exact rotl_wordLinear k
  | xorshiftLeft k =>
    by_cases hk : k < 64
    · refine ⟨by simp [eval, hk], fun x y => ?_⟩
      simp only [eval, hk, ↓reduceIte, (shl_wordLinear k).2]
      exact bv64_xor_xor_comm ..
    · exact ⟨by simp [eval, hk], fun x y => by simp [eval, hk]⟩
  | xorshiftRight k =>
    by_cases hk : k < 64
    · refine ⟨by simp [eval, hk], fun x y => ?_⟩
      simp only [eval, hk, ↓reduceIte, (lshr_wordLinear k).2]
      exact bv64_xor_xor_comm ..
    · exact ⟨by simp [eval, hk], fun x y => by simp [eval, hk]⟩

@[simp] theorem toMat_apply (st : F2LinearStep) (x : F2Word) :
    st.toMat.apply x = st.eval x :=
  BitMat64.ofLinear_apply st.eval_linear x

theorem composeChain_apply (steps : List F2LinearStep) (x : F2Word) :
    (composeChain steps).apply x = evalChain steps x := by
  induction steps generalizing x with
  | nil => simp [composeChain, evalChain]
  | cons st sts ih =>
    simp [composeChain, evalChain, BitMat64.comp_apply, toMat_apply, ih]

/-- If `chainIsIdentity steps = true`, the multi-step `𝔽₂`-linear chain simplifies to `x` for
every 64-bit word `x`. -/
theorem chainIsIdentity_sound {steps : List F2LinearStep}
    (h : chainIsIdentity steps = true) (x : F2Word) :
    evalChain steps x = x := by
  simp only [chainIsIdentity, beq_iff_eq] at h
  rw [← composeChain_apply, h, BitMat64.id_apply]

/-- Symbolic Frobenius involution law: for every half-width or wider shift `32 ≤ k < 64`,
`x ↦ x ⊕ (x <<< k)` is an exact involution on 64-bit words (`(I + S^k)^2 = I + S^{2k} = I`). -/
theorem xorshiftLeft_halfWidth_involution (k : Nat) (hk32 : 32 ≤ k) (hk64 : k < 64) (x : F2Word) :
    evalChain [.xorshiftLeft k, .xorshiftLeft k] x = x := by
  simp only [evalChain, eval, hk64, ↓reduceIte, (shl_wordLinear k).2]
  have h2k : (x <<< k) <<< k = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
    by_cases h1 : i < k
    · simp [h1]
    · have h2 : i - k < k := by omega
      simp [h1, h2]
  rw [h2k, bv64_xor_zero, bv64_xor_assoc, bv64_xor_self, bv64_xor_zero]

/-- Symbolic Frobenius involution law for logical right shifts (`32 ≤ k < 64`). -/
theorem xorshiftRight_halfWidth_involution (k : Nat) (hk32 : 32 ≤ k) (hk64 : k < 64) (x : F2Word) :
    evalChain [.xorshiftRight k, .xorshiftRight k] x = x := by
  simp only [evalChain, eval, hk64, ↓reduceIte, (lshr_wordLinear k).2]
  have h2k : (x >>> k) >>> k = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    exact BitVec.getLsbD_of_ge x (k + (k + i)) (by omega)
  rw [h2k, bv64_xor_zero, bv64_xor_assoc, bv64_xor_self, bv64_xor_zero]

/-- Explicit 64-bit shift-semantics bridge between `LNIR0` masked shifts (`shiftWord &&& 63#64`,
valid for ALL `2^64` shift words including oversized `shiftWord ≥ 64`) and `F2LinearStep.eval`. -/
theorem ofMaskedLNIR64Xorshift_eval (isRight : Bool) (shiftWord x : F2Word) :
    (ofMaskedLNIR64Xorshift isRight shiftWord).eval x =
      if isRight then
        x ^^^ (x >>> (shiftWord &&& LeanNative.IR.ScalarTy.i64.shiftMask64))
      else
        x ^^^ (x <<< (shiftWord &&& LeanNative.IR.ScalarTy.i64.shiftMask64)) := by
  have hk : (shiftWord &&& LeanNative.IR.ScalarTy.i64.shiftMask64).toNat < 64 := by
    simp only [LeanNative.IR.ScalarTy.shiftMask64, BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  dsimp only [ofMaskedLNIR64Xorshift]
  cases isRight <;>
    simp only [Bool.false_eq_true, ↓reduceIte, eval, hk, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']

/-- Direct `LNIR0` `Semantics.evalPrimOp` corollary: evaluating `.shl .i64` / `.lshr .i64` followed
by `.bxor .i64` in any heap `h` yields `some (.word .i64 ((ofMaskedLNIR64Xorshift isRight shiftWord).eval x))`
for ALL 64-bit words `x` and `shiftWord`. -/
theorem ofMaskedLNIR64Xorshift_evalPrimOp (isRight : Bool) (shiftWord x : F2Word)
    (h : LeanNative.Semantics.Heap) :
    (do
      let sh ← LeanNative.Semantics.evalPrimOp
        (if isRight then .lshr .i64 else .shl .i64)
        [.word .i64 x, .word .i64 shiftWord] h
      LeanNative.Semantics.evalPrimOp (.bxor .i64) [.word .i64 x, sh] h) =
      some (.word .i64 ((ofMaskedLNIR64Xorshift isRight shiftWord).eval x)) := by
  have hcl : ∀ w : BitVec 64, LeanNative.IR.ScalarTy.i64.clamp w = w := fun w => by
    change w &&& BitVec.allOnes 64 = w
    exact BitVec.and_allOnes
  rw [ofMaskedLNIR64Xorshift_eval]
  cases isRight
  · have h1 : LeanNative.Semantics.evalPrimOp (.shl .i64)
        [.word .i64 x, .word .i64 shiftWord] h =
        some (.word .i64 (x <<< (shiftWord &&& LeanNative.IR.ScalarTy.i64.shiftMask64))) := by
      dsimp only [LeanNative.Semantics.evalPrimOp]
      rw [hcl, hcl]; rfl
    change (LeanNative.Semantics.evalPrimOp (.shl .i64)
      [.word .i64 x, .word .i64 shiftWord] h).bind
      (fun sh => LeanNative.Semantics.evalPrimOp (.bxor .i64) [.word .i64 x, sh] h) = _
    rw [h1]
    dsimp only [Option.bind, LeanNative.Semantics.evalPrimOp]
    rw [hcl]; rfl
  · have h1 : LeanNative.Semantics.evalPrimOp (.lshr .i64)
        [.word .i64 x, .word .i64 shiftWord] h =
        some (.word .i64 (x >>> (shiftWord &&& LeanNative.IR.ScalarTy.i64.shiftMask64))) := by
      dsimp only [LeanNative.Semantics.evalPrimOp]
      rw [hcl, hcl]; rfl
    change (LeanNative.Semantics.evalPrimOp (.lshr .i64)
      [.word .i64 x, .word .i64 shiftWord] h).bind
      (fun sh => LeanNative.Semantics.evalPrimOp (.bxor .i64) [.word .i64 x, sh] h) = _
    rw [h1]
    dsimp only [Option.bind, LeanNative.Semantics.evalPrimOp]
    rw [hcl]; rfl

/-- Bridge theorem connecting `WordAlg.validFrobeniusXorshift .i64 k = true` directly to
2-step `F2LinearStep.evalChain` involution cancellation in both directions. -/
theorem wordAlg_i64_frobenius_bridge (k : Nat)
    (hv : LeanNative.Transform.WordAlg.validFrobeniusXorshift .i64 k = true) (x : F2Word) :
    evalChain [.xorshiftLeft k, .xorshiftLeft k] x = x ∧
      evalChain [.xorshiftRight k, .xorshiftRight k] x = x := by
  unfold LeanNative.Transform.WordAlg.validFrobeniusXorshift at hv
  simp only [LeanNative.IR.ScalarTy.bits, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hk64 : k < 64 := by
    rcases hv with ⟨⟨_, h1⟩, _⟩
    exact of_decide_eq_true h1
  have hk2 : 64 ≤ 2 * k := by
    rcases hv with ⟨_, h2⟩
    exact of_decide_eq_true h2
  exact ⟨xorshiftLeft_halfWidth_involution k (by omega) hk64 x,
         xorshiftRight_halfWidth_involution k (by omega) hk64 x⟩

end F2LinearStep

namespace F2AffineStep

attribute [local irreducible] BitMat64.ofFn BitMat64.col

@[simp] theorem toAff_eval (st : F2AffineStep) (x : F2Word) :
    st.toAff.eval x = st.eval x := by
  cases st with
  | linear lst => simp [toAff, eval, F2Aff64.eval]
  | xorConst c => simp [toAff, eval, F2Aff64.eval, BitMat64.id_apply]

theorem composeChain_eval (steps : List F2AffineStep) (x : F2Word) :
    (composeChain steps).eval x = evalChain steps x := by
  induction steps generalizing x with
  | nil => simp [composeChain, evalChain]
  | cons st sts ih =>
    simp [composeChain, evalChain, F2Aff64.eval_comp, toAff_eval, ih]

/-- Second `F2Aff64` consumer soundness: any multi-step `F2AffineStep` chain (mixing shifts,
rotations, xorshifts, and `xorConst` round constants) that composes to `F2Aff64.id` simplifies
to `x` for every 64-bit word `x`. -/
theorem chainIsIdentity_sound {steps : List F2AffineStep}
    (h : chainIsIdentity steps = true) (x : F2Word) :
    evalChain steps x = x := by
  simp only [chainIsIdentity, beq_iff_eq] at h
  rw [← composeChain_eval, h, F2Aff64.eval_id]

end F2AffineStep

/-! ## Two-Sided `FALSE_GOAL` Refutation Mutants (Fast Kernel Proofs) -/

section FalseGoalMutants

attribute [local irreducible] BitMat64.ofFn BitMat64.col

/-- **`FALSE_GOAL` Refutation #1**: Integer carry multiplication `(3 * x)` is NOT `𝔽₂`-linear on
64-bit words (`3 * (1 ⊕ 3) = 6 ≠ 10 = (3 * 1) ⊕ (3 * 3)`), whereas `clmulFold` is `𝔽₂`-linear. -/
theorem false_goal_integer_mul_not_f2Linear_refuted :
    (3#64 * (1#64 ^^^ 3#64)) ≠ ((3#64 * 1#64) ^^^ (3#64 * 3#64)) ∧
      clmulFold 0x1B#64 3#64 (1#64 ^^^ 3#64) =
        (clmulFold 0x1B#64 3#64 1#64 ^^^ clmulFold 0x1B#64 3#64 3#64) :=
  ⟨by decide, (clmulFold_linear 0x1B#64 3#64).2 1#64 3#64⟩

/-- **`FALSE_GOAL` Refutation #2**: `F2Aff64.comp` is noncommutative (`u ∘ v ≠ v ∘ u`), falsifying
any unguarded commutative `K`-way reordering of heterogeneous affine transitions. -/
theorem false_goal_f2Aff_nonCommutative_refuted :
    let u : F2Aff64 := ⟨BitMat64.shlMat 1, 1#64⟩
    let v : F2Aff64 := ⟨BitMat64.id, 1#64⟩
    (F2Aff64.comp u v).eval 0#64 ≠ (F2Aff64.comp v u).eval 0#64 := by
  dsimp only
  rw [F2Aff64.eval_comp, F2Aff64.eval_comp]
  simp only [F2Aff64.eval, BitMat64.shlMat,
    BitMat64.ofLinear_apply (F2LinearStep.shl_wordLinear 1), BitMat64.id_apply]
  decide

/-- **`FALSE_GOAL` Refutation #3**: A malformed 2-lane `F2StreamPlan` with reversed lane weights
`[I, A]` instead of `[A, I]` diverges under `execF2StreamRaw`, while `checkedF2StreamPlan`
rejects it and falls back to sequential `r.run`. -/
theorem false_goal_unchecked_f2StreamPlan_refuted :
    let A := BitMat64.shlMat 1
    let r : F2Stream := ⟨A, BitMat64.id, 0#64⟩
    let badPlan : F2StreamPlan := ⟨2, .matrix (A.pow 2), [.matrix BitMat64.id, .matrix A]⟩
    execF2StreamRaw r badPlan 0#64 [1#64, 0#64] ≠ r.run 0#64 [1#64, 0#64] ∧
      execF2StreamRaw r (checkedF2StreamPlan r badPlan) 0#64 [1#64, 0#64] =
        r.run 0#64 [1#64, 0#64] := by
  refine ⟨?_, checkedF2StreamPlan_raw_sound _ _ _ _⟩
  have hbad : execF2StreamRaw
      ⟨BitMat64.shlMat 1, BitMat64.id, 0#64⟩
      ⟨2, .matrix ((BitMat64.shlMat 1).pow 2), [.matrix BitMat64.id, .matrix (BitMat64.shlMat 1)]⟩
      0#64 [1#64, 0#64] = 1#64 := by
    simp only [execF2StreamRaw, execF2StreamRawAux, splitExact?, List.length_cons, List.length_nil]
    change (((BitMat64.shlMat 1).pow 2).apply 0#64 ^^^
      (BitMat64.id.apply (0#64 ^^^ BitMat64.id.apply 1#64) ^^^
        ((BitMat64.shlMat 1).apply (0#64 ^^^ BitMat64.id.apply 0#64) ^^^ 0#64))) = 1#64
    simp only [BitMat64.apply_zero, BitMat64.id_apply, BitMat64.shlMat,
      BitMat64.ofLinear_apply (F2LinearStep.shl_wordLinear 1)]
    decide
  have hgood : F2Stream.run ⟨BitMat64.shlMat 1, BitMat64.id, 0#64⟩ 0#64 [1#64, 0#64] = 2#64 := by
    simp only [F2Stream.run, List.foldl, F2Stream.step, F2Stream.inject,
      BitMat64.id_apply, BitMat64.shlMat,
      BitMat64.ofLinear_apply (F2LinearStep.shl_wordLinear 1)]
    decide
  show execF2StreamRaw ⟨BitMat64.shlMat 1, BitMat64.id, 0#64⟩
      ⟨2, .matrix ((BitMat64.shlMat 1).pow 2), [.matrix BitMat64.id, .matrix (BitMat64.shlMat 1)]⟩
      0#64 [1#64, 0#64] ≠
    F2Stream.run ⟨BitMat64.shlMat 1, BitMat64.id, 0#64⟩ 0#64 [1#64, 0#64]
  rw [hbad, hgood]
  decide

/-- **`FALSE_GOAL` Refutation #4**: Sub-half-width `xorshiftLeft 16` is NOT a 2-step involution
(`(I + S^16)^2 = I + S^32 ≠ I`), so `chainIsIdentity [.xorshiftLeft 16, .xorshiftLeft 16] = false`,
whereas 4 applications ARE the identity on `1#64` (`(I + S^16)^4 = I + S^64 = I`). -/
theorem false_goal_subHalfWidth_xorshift_not_involution_refuted :
    F2LinearStep.chainIsIdentity [.xorshiftLeft 16, .xorshiftLeft 16] = false ∧
      F2LinearStep.evalChain [.xorshiftLeft 16, .xorshiftLeft 16] 1#64 ≠ 1#64 ∧
      F2LinearStep.evalChain
        [.xorshiftLeft 16, .xorshiftLeft 16, .xorshiftLeft 16, .xorshiftLeft 16] 1#64 = 1#64 := by
  have hneq : F2LinearStep.evalChain [.xorshiftLeft 16, .xorshiftLeft 16] 1#64 ≠ 1#64 := by decide
  refine ⟨?_, hneq, by decide⟩
  cases hcid : F2LinearStep.chainIsIdentity [.xorshiftLeft 16, .xorshiftLeft 16]
  · rfl
  · exfalso; exact hneq (F2LinearStep.chainIsIdentity_sound hcid 1#64)

end FalseGoalMutants

end LeanNative.Dataflow
