import LeanNative.Transform.RangeSpec
import LeanNative.Proofs.Passes.RangeFactsProofs
import LeanNative.Proofs.Passes.NatCountdownSpecProofs
import LeanNative.Proofs.Passes.OmniEvalUnused

/-!
# Single steps of `Transform.RangeSpec` (`LeanNative.Proofs.Passes.RangeSpecRules`)

`RangeShimSpec` is the contract on the runtime shims. `litRule_ok`, `opRule_ok` and `callRule_ok` show
that the code emitted for one binding reaches the continuation with the same value and true facts,
`branch_ok` that a run-time test may choose between two correct continuations.
-/

namespace LeanNative.Proofs.Passes.RangeSpecRules
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Analysis.RangeFacts LeanNative.Transform.RangeSpec
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.RangeFactsProofs
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some i64_clamp)
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (small)
open LeanNative.Proofs.Ingest (isObjVal)

/-- Contract on the shims, stated for immediate `Nat`s below `2^63`. `test` speaks only of objects: the C code
    looks at the lowest bit of its argument, so `1` is the answer for the word `3` too. `ObjTypes.typed_run`
    shows the premise at each test that the pass inserts. A pointer need not be live, as the C code does not
    read through it. `unbox` may return any word on
    other values, and a different one at each call: for a pointer the C code gives a word that comes from its address,
    which this heap does not have. A word of `2^63` or more may become any object, as the C code then allocates a big
    number. It constrains an oracle; it does not prove the C shims. That they do this is an assumption
    about runtime code which `TRUSTED.md` already lists: the Lean runtime with `lean.h`, and that each
    `lean_native_rt_*` function of `runtime/lean_native_rt.c` forwards its `lean.h` primitive unchanged.
    `size` also assumes that no allocation is larger than `2^63 - 1` bytes. -/
structure RangeShimSpec (ext : ExtOracle) : Prop where
  test : ∀ v, isObjVal v = true → ∀ h Q, Q (.word .i8 (if small v then 1 else 0)) h → ext "lean_native_rt_is_scalar" [v] h Q
  unbox : ∀ v h Q, (∀ w, (∀ n, v = .imm n → n < 2 ^ 63 → w = BitVec.ofNat 64 n) → Q (.word .i64 w) h) →
    ext "lean_native_rt_unbox" [v] h Q
  box : ∀ n, n < 2 ^ 63 → ∀ h Q, Q (.imm n) h → ext "lean_native_rt_box" [word64 n] h Q
  arith : ∀ op n m, n < 2 ^ 63 → m < 2 ^ 63 → Arith.eval op n m < 2 ^ 63 → ∀ h Q,
    ext op.sym [.imm n, .imm m] h Q → Q (.imm (op.eval n m)) h
  cmp : ∀ op n m, n < 2 ^ 63 → m < 2 ^ 63 → ∀ h Q,
    ext (cmpSym op) [.imm n, .imm m] h Q → Q (.word .i8 (if op.eval n m then 1 else 0)) h
  ofNat : ∀ f s, (f, s) ∈ ofNat → ∀ n, n < 2 ^ 63 → ∀ h Q,
    ext f [.imm n] h Q → Q (.word s (s.clamp (BitVec.ofNat 64 n))) h
  toNat : ∀ f s, (f, s) ∈ toNat → ∀ v h Q, ext f [v] h Q →
    ∃ b, v = .word s b ∧ ((s.clamp b).toNat < 2 ^ 63 → Q (.imm (s.clamp b).toNat) h)
  size : ∀ f hi, (f, hi) ∈ sizes → ∀ v h Q, ext f [v] h Q →
    ext f [v] h fun r h' => Q r h' ∧ ∃ n, n ≤ hi ∧ r = .imm n

/-- On an immediate `Nat` below `2^63` there is one answer. -/
theorem RangeShimSpec.unbox_imm {ext : ExtOracle} (S : RangeShimSpec ext) {n : Nat} (hn : n < 2 ^ 63) {h : Heap}
    {Q : Val → Heap → Prop} (hq : Q (word64 n) h) : ext "lean_native_rt_unbox" [.imm n] h Q :=
  S.unbox _ h Q fun w hw => by rw [hw n rfl hn]; exact hq

variable {M : Nat} {e o : VarEnv} {Γ Δ fs : Facts} {x y z d a b : VarId} {v : Val} {h : Heap}
  {Q : Val → Heap → Prop} {ks : JPEnv} {t : ProgEnv} {ty : LNIRType} {k : Code}

structure Inv (M : Nat) (Γ : Facts) (e o : VarEnv) (h : Heap) : Prop where
  agree : ∀ x, x < M → ∀ v, e.lookup? x = some v → o.lookup? x = some v
  facts : All M e o h Γ

theorem Inv.weaken (i : Inv M Γ e o h) (hs : ∀ f ∈ Δ, f ∈ Γ) : Inv M Δ e o h := ⟨i.agree, fun f hf => i.facts f (hs f hf)⟩

theorem Inv.add (i : Inv M Γ e o h) (ha : All M e o h Δ) : Inv M (Δ ++ Γ) e o h := ⟨i.agree, all_append.mpr ⟨ha, i.facts⟩⟩

/-- The heap may change once the facts about it are gone. -/
theorem Inv.calm {h' : Heap} (i : Inv M Γ e o h) : Inv M (calm Γ) e o h' := ⟨i.agree, calm_sound i.facts⟩

theorem at?_bind : at? (e.bind d v) x = if x = d then num v else at? e x := by
  simp only [at?, lookup_bind]; split <;> rfl

/-- Binding a variable that is no live shadow. -/
theorem Holds.high {f : Fact} (hf : Holds M e o h f) (hn : ∀ y, f = .nat y → z ≠ M + y) :
    Holds M e (o.bind z v) h f := by
  cases f with
  | nat y =>
    obtain ⟨h1, n, h2, h3, h4⟩ := hf
    exact ⟨h1, n, h2, h3, by rw [lookup_bind, ite_eq_right (Ne.symm (hn y rfl)), h4]⟩
  | _ => exact hf

theorem Inv.high (i : Inv M Γ e o h) (hz : M ≤ z) (hn : ∀ y, .nat y ∈ Γ → z ≠ M + y) :
    Inv M Γ e (o.bind z v) h := by
  refine ⟨fun x hx w hw => ?_, fun f hf => Holds.high (i.facts f hf) (fun y hy => hn y (hy ▸ hf))⟩
  rw [lookup_bind, ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx hz)), i.agree x hx w hw]

theorem Inv.nat_lt (i : Inv M Γ e o h) (hy : .nat y ∈ Γ) : y < M := (i.facts _ hy).1

theorem Inv.temp (i : Inv M Γ e o h) (hz : 2 * M ≤ z) : Inv M Γ e (o.bind z v) h :=
  i.high (by change (_ : Nat) ≤ z; omega) fun y hy eq => by have := i.nat_lt hy; simp only [VarId] at *; omega

theorem Inv.drop (i : Inv M Γ e o h) : Inv M (kill Γ d) e o h := i.weaken fun _ hf => (mem_kill.mp hf).1

theorem Inv.shadow (i : Inv M Γ e o h) : Inv M (kill Γ d) e (o.bind (M + d) v) h := by
  refine i.drop.high (Nat.le_add_right _ _) fun y hy eq => ?_
  have hu := (mem_kill.mp hy).2
  have : y = d := by simp only [VarId] at *; omega
  simp [Fact.uses, this] at hu

/-- Binding the same value on both sides. -/
theorem Inv.both (i : Inv M Γ e o h) (hd : d < M) : Inv M (kill Γ d) (e.bind d v) (o.bind d v) h := by
  refine ⟨fun x hx w hw => ?_, fun f hf => ?_⟩
  · rw [lookup_bind] at hw ⊢
    split
    · simpa only [‹x = d›, ↓reduceIte] using hw
    · exact i.agree x hx w (by simpa only [‹¬x = d›, ↓reduceIte] using hw)
  · obtain ⟨hf, hu⟩ := mem_kill.mp hf
    have H := i.facts f hf
    cases f <;> simp only [Fact.uses, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hu <;>
      simp only [Holds, at?_bind, lookup_bind, hu, ↓reduceIte] at H ⊢
    · obtain ⟨h1, n, h2, h3, h4⟩ := H
      exact ⟨h1, n, h2, h3, by rw [ite_eq_right (by simp only [VarId] at *; omega), h4]⟩
    · exact H
    · exact H
    · exact H
    · exact H

/-- The pair of bindings a rewritten `Nat` leaves. -/
theorem Inv.num (i : Inv M Γ e o h) (hd : d < M) {r : Nat} (hr : r < 2 ^ 63)
    (hs : o.lookup? (M + d) = some (word64 r)) :
    Inv M (.nat d :: kill Γ d) (e.bind d (.imm r)) (o.bind d (.imm r)) h := by
  have j := i.both (v := .imm r) hd
  refine ⟨j.agree, all_cons.mpr ⟨⟨hd, r, hr, by rw [lookup_bind, ite_eq_left rfl], ?_⟩, j.facts⟩⟩
  rw [lookup_bind, ite_eq_right (fun eq => by simp only [VarId] at *; omega), hs]

theorem nat_get (H : All M e o h Γ) (hx : isNat Γ x = true) :
    x < M ∧ ∃ n, n < 2 ^ 63 ∧ e.lookup? x = some (.imm n) ∧ o.lookup? (M + x) = some (word64 n) ∧ at? e x = some n := by
  obtain ⟨h1, n, h2, h3, h4⟩ := isNat_sound H hx
  exact ⟨h1, n, h2, h3, h4, by simp [at?, h3, RangeFactsProofs.num]⟩

/-! ## Machine arithmetic on small numbers -/

theorem clamp_toNat (s : ScalarTy) (w : BitVec 64) : (s.clamp w).toNat = w.toNat % 2 ^ s.bits := by
  cases s <;> simp only [ScalarTy.clamp, ScalarTy.mask64, ScalarTy.bits, BitVec.toNat_and]
  · exact Nat.and_two_pow_sub_one_eq_mod w.toNat 1
  · exact Nat.and_two_pow_sub_one_eq_mod w.toNat 8
  · exact Nat.and_two_pow_sub_one_eq_mod w.toNat 16
  · exact Nat.and_two_pow_sub_one_eq_mod w.toNat 32
  · exact Nat.and_two_pow_sub_one_eq_mod w.toNat 64
  · exact Nat.and_two_pow_sub_one_eq_mod w.toNat 64

theorem bits_le (s : ScalarTy) : s.bits ≤ 64 := by cases s <;> decide

theorem fits (s : ScalarTy) : decide (s.bits ≤ ScalarTy.i64.bits) = true := decide_eq_true (bits_le s)

theorem clamp_lt (s : ScalarTy) (w : BitVec 64) : (s.clamp w).toNat < 2 ^ s.bits := by
  rw [clamp_toNat]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem clamp_fix {s : ScalarTy} {w : BitVec 64} (hw : w.toNat < 2 ^ s.bits) : s.clamp w = w :=
  BitVec.eq_of_toNat_eq (by rw [clamp_toNat, Nat.mod_eq_of_lt hw])

theorem clamp_idem (s : ScalarTy) (w : BitVec 64) : s.clamp (s.clamp w) = s.clamp w := clamp_fix (clamp_lt s w)

theorem toNat_small {n : Nat} (hn : n < 2 ^ 63) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem word64_num {n : Nat} (hn : n < 2 ^ 63) : num (word64 n) = some n := by
  simp only [RangeFactsProofs.num, word64, i64_clamp, toNat_small hn]

theorem beq_ty {s u : ScalarTy} (hs : (s == u) = true) : s = u := by
  cases s <;> cases u <;> first | rfl | cases hs
theorem beq_ty' {s : ScalarTy} : (s == s) = true := by cases s <;> rfl
theorem beq64 : (ScalarTy.i64 == ScalarTy.i64) = true := by decide

theorem eval_add (n m : Nat) : evalPrimOp (.add .i64) [word64 n, word64 m] h = some (word64 (n + m)) := by
  simp [evalPrimOp, word64, beq64, i64_clamp, BitVec.ofNat_add]
theorem eval_mul (n m : Nat) : evalPrimOp (.mul .i64) [word64 n, word64 m] h = some (word64 (n * m)) := by
  simp [evalPrimOp, word64, beq64, i64_clamp, BitVec.ofNat_mul]
theorem eval_sub {n m : Nat} (hn : n < 2 ^ 63) (hm : m ≤ n) :
    evalPrimOp (.sub .i64) [word64 n, word64 m] h = some (word64 (n - m)) := by
  have : BitVec.ofNat 64 n - BitVec.ofNat 64 m = BitVec.ofNat 64 (n - m) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_small hn, toNat_small (by omega : m < 2 ^ 63), toNat_small (by omega)]
    omega
  simp [evalPrimOp, word64, beq64, i64_clamp, this]
theorem eval_wrap (n m : Nat) : ∃ w, evalPrimOp (.sub .i64) [word64 n, word64 m] h = some (.word .i64 w) :=
  ⟨_, by simp only [evalPrimOp, word64, beq64, Bool.and_self, ↓reduceIte]; rfl⟩

theorem word_zero {m : Nat} (hm : m < 2 ^ 63) : BitVec.ofNat 64 m = 0#64 ↔ m = 0 := by
  constructor
  · intro eq; have := congrArg BitVec.toNat eq; rwa [toNat_small hm] at this
  · intro eq; rw [eq]

theorem eval_div {n m : Nat} (hn : n < 2 ^ 63) (hm : m < 2 ^ 63) :
    evalPrimOp (.udiv .i64) [word64 n, word64 m] h = some (word64 (n / m)) := by
  simp only [evalPrimOp, word64, i64_clamp, beq64, Bool.and_self, ↓reduceIte, beq_iff_eq, word_zero hm]
  split
  · subst m; simp
  · congr 2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, toNat_small hn, toNat_small hm,
      toNat_small (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]
theorem eval_mod {n m : Nat} (hn : n < 2 ^ 63) (hm : m < 2 ^ 63) :
    evalPrimOp (.urem .i64) [word64 n, word64 m] h = some (word64 (n % m)) := by
  simp only [evalPrimOp, word64, i64_clamp, beq64, Bool.and_self, ↓reduceIte, beq_iff_eq, word_zero hm]
  split
  · subst m; simp
  · congr 2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, toNat_small hn, toNat_small hm,
      toNat_small (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn)]

def bit (s : ScalarTy) (c : Bool) : Val := .word s (if c then 1#64 else 0#64)

theorem word_eq {n m : Nat} (hn : n < 2 ^ 63) (hm : m < 2 ^ 63) :
    (BitVec.ofNat 64 n == BitVec.ofNat 64 m) = decide (n = m) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun eq => by have := congrArg BitVec.toNat eq; rwa [toNat_small hn, toNat_small hm] at this, fun eq => by rw [eq]⟩

theorem eval_zext (s : ScalarTy) (w : BitVec 64) :
    evalPrimOp (.zext s .i64) [.word s w] h = some (word64 (s.clamp w).toNat) := by
  simp only [evalPrimOp, word64, i64_clamp, beq_ty', Bool.true_and, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [ite_eq_left (fits s)]

theorem eval_cmp {op : Cmp} {n m : Nat} (hn : n < 2 ^ 63) (hm : m < 2 ^ 63) :
    evalPrimOp (cmpOp op .i64) [word64 n, word64 m] h = some (bit .i1 (op.eval n m)) := by
  cases op <;>
    simp only [cmpOp, evalPrimOp, word64, i64_clamp, beq64, Bool.and_self, ↓reduceIte, bit, Cmp.eval,
      BitVec.ult, BitVec.ule, toNat_small hn, toNat_small hm, word_eq hn hm] <;> rfl

theorem eval_widen (c : Bool) : evalPrimOp (.zext .i1 .i8) [bit .i1 c] h = some (bit .i8 c) := by
  cases c <;> rfl
theorem eval_and (c c' : Bool) : evalPrimOp (.band .i8) [bit .i8 c, bit .i8 c'] h = some (bit .i8 (c && c')) := by
  cases c <;> cases c' <;> rfl

theorem num_bit (s : ScalarTy) (c : Bool) : num (bit s c) = some (if c then 1 else 0) := by
  cases s <;> cases c <;> rfl

/-! ## Emitted code -/

theorem hit : (o.bind d v).lookup? d = some v := by rw [lookup_bind, ite_eq_left rfl]
theorem skip {u : Val} (hne : x ≠ d) (hx : o.lookup? x = some u) : (o.bind d v).lookup? x = some u := by
  rw [lookup_bind, ite_eq_right hne, hx]

/-- Arithmetic on variable numbers. -/
local macro "tmp" : tactic => `(tactic| (simp only [VarId, ne_eq] at *; omega))

theorem emit_op {op : PrimOp} {xs : List VarId} {vs : List Val} (ha : xs.mapM o.lookup? = some vs)
    (hv : evalPrimOp op vs h = some v) (hk : OmniEval t (o.bind d v) ks h k Q) :
    OmniEval t o ks h (.letOp d ty op xs k) Q := .letOp ha hv hk

theorem two {xs : List VarId} {u w : Val} (hx : o.lookup? x = some u) (hy : o.lookup? y = some w)
    (eq : xs = [x, y]) : xs.mapM o.lookup? = some [u, w] := by subst eq; simp [hx, hy]
theorem one {u : Val} (hx : o.lookup? x = some u) : [x].mapM o.lookup? = some [u] := by simp [hx]

/-- Call a shim that the oracle resolves. -/
theorem emit_call {f : String} {xs : List VarId} {vs : List Val} (ha : xs.mapM o.lookup? = some vs)
    (hf : t.decls.find? (·.name == f) = none) (hx : ∀ q, q v h → t.extCall f vs h q)
    (hk : OmniEval t (o.bind d v) ks h k Q) : OmniEval t o ks h (.call d ty f xs k) Q := by
  refine .callExtern (Qmid := fun w h' => w = v ∧ h' = h) ha hf (hx _ ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩; exact hk

/-- No declaration of the program shadows a shim, and the shims keep their contract. -/
structure Shims (t : ProgEnv) : Prop where
  spec : RangeShimSpec t.extCall
  free : ∀ f ∈ shims, t.decls.find? (·.name == f) = none

theorem finish_ok (S : Shims t) (i : Inv M Γ e o h) (hd : d < M) {r : Nat} (hr : r < 2 ^ 63)
    (hs : o.lookup? (M + d) = some (word64 r)) (hf : ∀ o', All M (e.bind d (.imm r)) o' h fs)
    (hk : ∀ o', Inv M (.nat d :: fs ++ kill Γ d) (e.bind d (.imm r)) o' h → OmniEval t o' ks h k Q) :
    OmniEval t o ks h (finish M d ty k) Q := by
  have j := i.num hd hr hs
  obtain ⟨j1, j2⟩ := all_cons.mp j.facts
  have hEv := hk _ ⟨j.agree, all_cons.mpr ⟨j1, all_append.mpr ⟨hf _, j2⟩⟩⟩
  unfold finish
  cases hu : k.usesVar d
  · simpa using OmniEvalUnused.omniEval_drop_bind_unused hu hEv
  · simpa using emit_call (one hs) (S.free _ (by decide)) (fun q => S.spec.box r hr h q) hEv

theorem Inv.fresh (i : Inv M Γ e o h) (hd : d < M) {n : Nat} (hn : n < 2 ^ 63) :
    Inv M (.nat d :: kill Γ d) (e.bind d (.imm n)) ((o.bind d (.imm n)).bind (M + d) (word64 n)) h := by
  have j := ((i.both (v := .imm n) hd).shadow (d := d) (v := word64 n)).weaken (Δ := kill Γ d)
    fun f hf => mem_kill.mpr ⟨hf, (mem_kill.mp hf).2⟩
  exact ⟨j.agree, all_cons.mpr ⟨⟨hd, n, hn, by rw [lookup_bind, ite_eq_left rfl], by rw [lookup_bind, ite_eq_left rfl]⟩, j.facts⟩⟩

theorem Inv.look (i : Inv M Γ e o h) (hx : x < M) (he : e.lookup? x = some v) : o.lookup? x = some v := i.agree x hx v he

theorem Inv.args (i : Inv M Γ e o h) : ∀ {xs : List VarId} {vs : List Val}, xs.all (· < M) = true →
    xs.mapM e.lookup? = some vs → xs.mapM o.lookup? = some vs
  | [], _, _, h => h
  | x :: xs, vs, hx, h => by
    obtain ⟨v, vs', h1, h2, rfl⟩ := mapM_cons_some h
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hx
    simp [i.look hx.1 h1, i.args hx.2 h2]

/-- A value kept as it is, with facts that do not name a shadow. -/
theorem Inv.same (i : Inv M Γ e o h) (hd : d < M) (hf : ∀ o', All M (e.bind d v) o' h fs) :
    Inv M (fs ++ kill Γ d) (e.bind d v) (o.bind d v) h := (i.both hd).add (hf _)

theorem at?_new (hv : num v = some x) : at? (e.bind d v) d = some x := by rw [at?_bind, ite_eq_left rfl, hv]
theorem at?_old {n : Nat} (hne : a ≠ d) (ha : at? e a = some n) : at? (e.bind d v) a = some n := by
  rw [at?_bind, ite_eq_right hne, ha]

theorem litRule_ok {l : Lit} (i : Inv M Γ e o h) (hd : d < M)
    (hk : ∀ o', Inv M ((litRule M d ty l).2 ++ kill Γ d) (e.bind d (evalLit l)) o' h → OmniEval t o' ks h k Q) :
    OmniEval t o ks h ((litRule M d ty l).1 k) Q := by
  cases l with
  | unit => exact .letLit (hk _ (i.same hd fun _ => all_nil))
  | word s w =>
    refine .letLit (hk _ (i.same hd fun _ => all_cons.mpr ⟨⟨_, at?_new rfl, ?_, ?_⟩, all_nil⟩)) <;>
      rw [clamp_idem] <;> exact Nat.le_refl _
  | imm n =>
    unfold litRule at hk ⊢
    dsimp only at hk ⊢
    split at hk
    · rename_i hn
      rw [ite_eq_left hn]
      refine .letLit ?_
      have E : evalLit (.word .i64 (BitVec.ofNat 64 n)) = word64 n := by simp only [evalLit, i64_clamp, word64]
      rw [E]
      have j := ((i.shadow (d := d) (v := word64 n)).num hd hn (by rw [lookup_bind, ite_eq_left rfl])).weaken
        (Δ := .nat d :: kill Γ d) fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (mem_kill.mpr ⟨hf, (mem_kill.mp hf).2⟩)
      obtain ⟨j1, j2⟩ := all_cons.mp j.facts
      have hEv : OmniEval t ((o.bind (M + d) (word64 n)).bind d (.imm n)) ks h k Q :=
        hk _ ⟨j.agree, all_cons.mpr ⟨j1, all_cons.mpr ⟨⟨n, at?_new rfl, Nat.le_refl _, Nat.le_refl _⟩, j2⟩⟩⟩
      cases hu : k.usesVar d
      · simpa using OmniEvalUnused.omniEval_drop_bind_unused hu hEv
      · simpa using OmniEval.letLit hEv
    · rename_i hn
      rw [ite_eq_right hn]
      exact .letLit (hk _ (i.same hd fun _ => all_nil))

/-- One word operation, then `finish`. -/
theorem word_ok (S : Shims t) (i : Inv M Γ e o h) (hd : d < M) {op : PrimOp} {n m r : Nat} (hr : r < 2 ^ 63)
    (ha : o.lookup? (M + a) = some (word64 n)) (hb : o.lookup? (M + b) = some (word64 m))
    (hv : evalPrimOp op [word64 n, word64 m] h = some (word64 r)) (hf : ∀ o', All M (e.bind d (.imm r)) o' h fs)
    (hk : ∀ o', Inv M (.nat d :: fs ++ kill Γ d) (e.bind d (.imm r)) o' h → OmniEval t o' ks h k Q) :
    OmniEval t o ks h (.letOp (M + d) i64 op [M + a, M + b] (finish M d ty k)) Q := by
  refine emit_op (two ha hb rfl) hv (finish_ok S i.shadow hd hr (by rw [lookup_bind, ite_eq_left rfl]) hf ?_)
  intro o' j
  refine hk o' (j.weaken fun f hf => ?_)
  simp only [List.mem_append, List.mem_cons, mem_kill] at hf ⊢
  rcases hf with hf | hf
  · exact .inl hf
  · exact .inr ⟨hf, hf.2⟩

/-- `n - m` stops at 0: the machine difference, or 0 when `n < m`. -/
theorem eval_choose {n m : Nat} (hn : n < 2 ^ 63) :
    ∃ w, evalPrimOp (.sub .i64) [word64 n, word64 m] h = some (.word .i64 w) ∧
      evalPrimOp (.select .i64) [bit .i1 (Cmp.eval .lt n m), .word .i64 0#64, .word .i64 w] h =
        some (word64 (n - m)) := by
  by_cases hlt : n < m
  · refine ⟨_, (eval_wrap n m).choose_spec, ?_⟩
    have : n - m = 0 := by omega
    simp only [Cmp.eval, hlt, decide_true, this]; rfl
  · refine ⟨_, eval_sub hn (by omega), ?_⟩
    simp only [Cmp.eval, hlt, decide_false, evalPrimOp, bit, beq64, Bool.and_self, ↓reduceIte, i64_clamp]; rfl

theorem stepped_ok {n m r hi : Nat} (ea : at? e a = some n) (hm : m ≤ hi) (hr : r = n + m) (o' : VarEnv) :
    ∀ {Γ : Facts}, All M e o h Γ → All M (e.bind d (.imm r)) o' h (stepped a hi d Γ)
  | [], _ => all_nil
  | f :: Γ, H => by
    obtain ⟨hf, Ht⟩ := all_cons.mp H
    have ih := stepped_ok ea hm hr o' Ht
    cases f with
    | le x y k =>
      simp only [stepped]
      split
      · rename_i hc
        obtain ⟨rfl, hy, hk⟩ := hc
        obtain ⟨p, q, h1, h2, h3⟩ := hf
        rw [ea] at h1; cases h1
        exact all_cons.mpr ⟨⟨r, q, at?_new rfl, at?_old hy h2, by omega⟩, ih⟩
      · exact ih
    | _ => simpa only [stepped] using ih

theorem arith_ok (S : Shims t) (i : Inv M Γ e o h) (hd : d < M) {op : Arith} {c : Code → Code} {n m : Nat}
    (hr : arith M Γ op d a b ty = some (c, fs)) (had : a ≠ d) (hbd : b ≠ d) (hn : n < 2 ^ 63) (hm : m < 2 ^ 63)
    (haM : a < M) (hbM : b < M) (ea : at? e a = some n) (eb : at? e b = some m)
    (oa : o.lookup? (M + a) = some (word64 n)) (ob : o.lookup? (M + b) = some (word64 m)) :
    op.eval n m < 2 ^ 63 ∧ ∀ k, (∀ o', Inv M (.nat d :: fs ++ kill Γ d) (e.bind d (.imm (op.eval n m))) o' h →
      OmniEval t o' ks h k Q) → OmniEval t o ks h (c k) Q := by
  unfold arith at hr
  split at hr <;> try contradiction
  rename_i la ha lb hb ra rb
  obtain ⟨n', e1, a1, a2⟩ := rngOf_sound i.facts ra
  obtain ⟨m', e2, b1, b2⟩ := rngOf_sound i.facts rb
  rw [ea] at e1; rw [eb] at e2; cases e1; cases e2
  have ea' : ∀ v, at? (e.bind d v) a = some n := fun v => at?_old had ea
  have eb' : ∀ v, at? (e.bind d v) b = some m := fun v => at?_old hbd eb
  have ed : ∀ r, at? (e.bind d (.imm r)) d = some r := fun r => at?_new rfl
  dsimp only at hr
  cases op <;> dsimp only at hr <;> simp only [Arith.eval]
  · split at hr <;> cases hr
    have : n + m < 2 ^ 63 := by omega
    refine ⟨this, fun k => word_ok S i hd this oa ob (eval_add n m) fun o' => ?_⟩
    refine all_append.mpr ⟨?_, all_append.mpr ⟨stepped_ok ea b2 rfl o' i.facts, stepped_ok eb a2 (Nat.add_comm ..) o' i.facts⟩⟩
    simp only [all_cons, all_nil, and_true]
    exact ⟨⟨_, ed _, by omega, by omega⟩, ⟨_, _, ea' _, ed _, by omega⟩, ⟨_, _, eb' _, ed _, by omega⟩⟩
  · split at hr
    · rename_i hg
      have hle := (atLeast_sound (gap_sound i.facts) hg).le eb ea
      cases hr
      have : n - m < 2 ^ 63 := by omega
      refine ⟨this, fun k => word_ok S i hd this oa ob (eval_sub hn (by omega)) fun o' => ?_⟩
      simp only [all_cons, all_nil, and_true]
      exact ⟨⟨_, ed _, by omega, by omega⟩, ⟨_, _, ed _, ea' _, by omega⟩⟩
    · cases hr
      have : n - m < 2 ^ 63 := by omega
      refine ⟨this, fun k hk => ?_⟩
      refine .letLit (emit_op (two (skip (by tmp) oa) (skip (by tmp) ob) rfl) (eval_cmp (op := .lt) hn hm) ?_)
      obtain ⟨w, hw, hs⟩ := eval_choose (h := h) (m := m) hn
      refine emit_op (two (skip (by tmp) (skip (by tmp) oa)) (skip (by tmp) (skip (by tmp) ob)) rfl) hw ?_
      have hsel : [2 * M + 1, 2 * M, 2 * M + 2].mapM
          ((((o.bind (2 * M) (evalLit (.word .i64 0))).bind (2 * M + 1) (bit .i1 (Cmp.eval .lt n m))).bind
            (2 * M + 2) (.word .i64 w)).lookup?) =
          some [bit .i1 (Cmp.eval .lt n m), .word .i64 0#64, .word .i64 w] := by
        simp [skip, hit, evalLit, i64_clamp]
      refine emit_op hsel hs (finish_ok (fs := [.rng d 0 ha, .le d a 0]) S (i.temp (by tmp) |>.temp (by tmp) |>.temp (by tmp) |>.shadow) hd this hit (fun o' => ?_) ?_)
      · simp only [all_cons, all_nil, and_true]
        exact ⟨⟨_, ed _, Nat.zero_le _, by omega⟩, ⟨_, _, ed _, ea' _, by omega⟩⟩
      · intro o' j
        refine hk o' (j.weaken fun f hf => ?_)
        simp only [List.mem_append, List.mem_cons, mem_kill] at hf ⊢
        rcases hf with hf | hf
        · exact .inl hf
        · exact .inr ⟨hf, hf.2⟩
  · split at hr <;> cases hr
    have h1 : n * m ≤ ha * hb := Nat.mul_le_mul a2 b2
    have h2 : la * lb ≤ n * m := Nat.mul_le_mul a1 b1
    have : n * m < 2 ^ 63 := by omega
    refine ⟨this, fun k => word_ok S i hd this oa ob (eval_mul n m) fun o' => ?_⟩
    simp only [all_cons, all_nil, and_true]
    exact ⟨_, ed _, h2, h1⟩
  · cases hr
    have h1 : n / m ≤ n := Nat.div_le_self _ _
    have : n / m < 2 ^ 63 := by omega
    refine ⟨this, fun k => word_ok S i hd this oa ob (eval_div hn hm) fun o' => ?_⟩
    simp only [all_cons, all_nil, and_true]
    exact ⟨_, ed _, Nat.zero_le _, by omega⟩
  · have h1 : n % m ≤ n := Nat.mod_le _ _
    have : n % m < 2 ^ 63 := by omega
    cases hr
    refine ⟨this, fun k => word_ok S i hd this oa ob (eval_mod hn hm) fun o' => ?_⟩
    split
    · have h2 : n % m < m := Nat.mod_lt _ (by omega)
      simp only [all_cons, all_nil, and_true]
      exact ⟨⟨_, ed _, Nat.zero_le _, by omega⟩, ⟨_, _, ed _, eb' _, by omega⟩⟩
    · simp only [all_cons, all_nil, and_true]
      exact ⟨_, ed _, Nat.zero_le _, by omega⟩

theorem mem_lookup {α : Type} {f : String} {s : α} : ∀ {l : List (String × α)}, l.lookup f = some s → (f, s) ∈ l
  | (g, u) :: l, hl => by
    rw [List.lookup_cons] at hl
    split at hl
    · rename_i heq
      cases hl; rw [eq_of_beq heq]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_lookup hl)

theorem arith?_sym {f : String} {op : Arith} (hf : arith? f = some op) : op.sym = f := by
  have := List.find?_some hf; exact eq_of_beq this
theorem cmp?_sym {f : String} {op : Cmp} (hf : cmp? f = some op) : cmpSym op = f := by
  have := List.find?_some hf; exact eq_of_beq this

theorem shims_mem {f : String} (hf : f ∈ [Arith.add, .sub, .mul, .div, .mod].map Arith.sym ∨
    f ∈ [Cmp.lt, .le, .eq].map cmpSym ∨ f ∈ ofNat.map (·.1) ∨ f ∈ toNat.map (·.1) ∨ f ∈ sizes.map (·.1)) :
    f ∈ shims := by
  simp only [shims, List.mem_append]
  rcases hf with h | h | h | h | h <;> simp only [h, true_or, or_true]

theorem callRule_shim {f : String} {args : List VarId} {st : Step} (hr : callRule M Γ d ty f args = some st) :
    f ∈ shims := by
  unfold callRule at hr
  split at hr
  · split at hr <;> try contradiction
    split at hr
    · rename_i op hop
      rw [← arith?_sym hop]; exact shims_mem (.inl (List.mem_map_of_mem (by cases op <;> decide)))
    · obtain ⟨op, hop, -⟩ := Option.map_eq_some_iff.mp hr
      rw [← cmp?_sym hop]; exact shims_mem (.inr (.inl (List.mem_map_of_mem (by cases op <;> simp))))
  · split at hr <;> try contradiction
    split at hr
    · rename_i hl
      exact shims_mem (.inr (.inr (.inl (List.mem_map_of_mem (f := (·.1)) (mem_lookup hl)))))
    · split at hr
      · rename_i hl
        exact shims_mem (.inr (.inr (.inr (.inl (List.mem_map_of_mem (f := (·.1)) (mem_lookup hl))))))
      · obtain ⟨hi, hl, -⟩ := Option.map_eq_some_iff.mp hr
        exact shims_mem (.inr (.inr (.inr (.inr (List.mem_map_of_mem (f := (·.1)) (mem_lookup hl))))))
  · contradiction

theorem cmp_fact {op : Cmp} {n m : Nat} {s : ScalarTy} (had : a ≠ d) (hbd : b ≠ d) (ea : at? e a = some n)
    (eb : at? e b = some m) (o' : VarEnv) :
    All M (e.bind d (bit s (op.eval n m))) o' h [.cmp d op.rel a b] := by
  refine all_cons.mpr ⟨⟨_, _, _, at?_new (num_bit s _), at?_old had ea, at?_old hbd eb, ?_⟩, all_nil⟩
  rw [rel_eval]
  cases op.eval n m <;> rfl

theorem bit_lit (s : ScalarTy) (c : Bool) : evalLit (.word s (if c then 1 else 0)) = bit s c := by
  cases s <;> cases c <;> rfl

/-- Only the shims in `sizes` may change the heap. -/
theorem sizes_none : ∀ f ∈ [Arith.add, .sub, .mul, .div, .mod].map Arith.sym ++ [Cmp.lt, .le, .eq].map cmpSym ++
    ofNat.map (·.1) ++ toNat.map (·.1), sizes.lookup f = none := by decide

theorem callRule_ok (S : Shims t) (i : Inv M Γ e o h) {f : String} {args : List VarId} {c : Code → Code}
    {vs : List Val} {Qmid : Val → Heap → Prop} (hr : callRule M Γ d ty f args = some (c, fs)) (hd : d < M)
    (hb : args.all (· < M) = true) (ha : args.mapM e.lookup? = some vs) (hx : t.extCall f vs h Qmid)
    (hk : ∀ v h', Qmid v h' → ∀ o', Inv M (fs ++ kill (after M Γ d ty f args) d) (e.bind d v) o' h' →
      OmniEval t o' ks h' k Q) :
    OmniEval t o ks h (c k) Q := by
  have oargs := i.args hb ha
  have hfree := S.free _ (callRule_shim hr)
  have keep : f ∈ [Arith.add, .sub, .mul, .div, .mod].map Arith.sym ++ [Cmp.lt, .le, .eq].map cmpSym ++
      ofNat.map (·.1) ++ toNat.map (·.1) → after M Γ d ty f args = Γ := fun hf => by
    simp [after, hr, sizes_none f hf]
  have lose : ∀ hi, sizes.lookup f = some hi → after M Γ d ty f args = calm Γ := fun hi hl => by
    simp [after, hl]
  simp only [List.mem_append] at keep
  unfold callRule at hr
  split at hr
  · rename_i a b
    split at hr <;> try contradiction
    rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨had, hbd⟩, na⟩, nb⟩ := hc
    obtain ⟨la, n, hn, l1, l2, ea⟩ := nat_get i.facts na
    obtain ⟨lb, m, hm, l3, l4, eb⟩ := nat_get i.facts nb
    rw [two l1 l3 rfl] at ha; cases ha
    split at hr
    · rename_i op hop
      obtain ⟨⟨c', fs'⟩, hr', heq⟩ := Option.map_eq_some_iff.mp hr
      cases heq
      rw [keep (.inl (.inl (.inl (arith?_sym hop ▸ List.mem_map_of_mem (by cases op <;> decide)))))] at hk
      obtain ⟨hlt, H⟩ := arith_ok (h := h) (Q := Q) (ks := ks) S i hd hr' had hbd hn hm la lb ea eb l2 l4
      rw [← arith?_sym hop] at hx
      exact H k (hk _ _ (S.spec.arith op n m hn hm hlt h _ hx))
    · obtain ⟨op, hop, hr'⟩ := Option.map_eq_some_iff.mp hr
      rw [keep (.inl (.inl (.inr (cmp?_sym hop ▸ List.mem_map_of_mem (by cases op <;> simp)))))] at hk
      rw [← cmp?_sym hop] at hx
      have hq : Qmid (bit .i8 (op.eval n m)) h := S.spec.cmp op n m hn hm h _ hx
      split at hr' <;> cases hr'
      · rename_i t' hdec
        have := (rel_eval _ _ _).symm.trans (decided_sound i.facts ea eb hdec)
        refine .letLit ?_
        rw [← this, bit_lit]
        exact hk _ _ hq _ (i.same hd (cmp_fact had hbd ea eb))
      · refine emit_op (two l2 l4 rfl) (eval_cmp hn hm) (emit_op (one hit) (eval_widen _) (hk _ _ hq _ ?_))
        exact (i.temp (Nat.le_refl _)).same hd (cmp_fact had hbd ea eb)
  · rename_i a
    split at hr <;> try contradiction
    rename_i had
    replace had : a ≠ d := fun eq => had (beq_iff_eq.mpr eq)
    obtain ⟨u, _, hu, h2, rfl⟩ := mapM_cons_some ha
    cases h2
    simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hb
    split at hr
    · rename_i s hs
      split at hr <;> cases hr
      rename_i na
      obtain ⟨la, n, hn, l1, l2, ea⟩ := nat_get i.facts na
      rw [l1] at hu; cases hu
      rw [keep (.inl (.inr (List.mem_map_of_mem (f := (·.1)) (mem_lookup hs))))] at hk
      refine emit_op (v := .word s (s.clamp (BitVec.ofNat 64 n))) (one l2) ?_ (hk _ _ (S.spec.ofNat f s (mem_lookup hs) n hn h _ hx) _ (i.same hd fun _ => all_nil))
      simp only [evalPrimOp, word64, beq64, Bool.true_and]
      rw [ite_eq_left (fits s)]
    · split at hr
      · rename_i s hs
        obtain ⟨w, rfl, hq⟩ := S.spec.toNat f s (mem_lookup hs) u h _ hx
        have hw : (s.clamp w).toNat ≤ 2 ^ s.bits - 1 := Nat.le_sub_one_of_lt (clamp_lt s w)
        have ea : at? e a = some (s.clamp w).toNat := by simp [at?, hu, RangeFactsProofs.num]
        have hle : (s.clamp w).toNat ≤ top Γ a s := by
          unfold top
          split
          · rename_i hrng
            obtain ⟨n, e1, -, e2⟩ := rngOf_sound i.facts hrng
            rw [ea] at e1; cases e1; exact Nat.le_min.mpr ⟨e2, hw⟩
          · exact hw
        split at hr <;> cases hr
        rename_i hhi
        have hlt := Nat.lt_of_le_of_lt hle hhi
        rw [keep (.inr (List.mem_map_of_mem (f := (·.1)) (mem_lookup hs)))] at hk
        refine emit_op (v := word64 (s.clamp w).toNat) (one (i.look hb hu)) (eval_zext s w) (finish_ok (fs := [.rng d 0 (top Γ a s)]) S i.shadow hd hlt hit (fun o' => ?_) ?_)
        · exact all_cons.mpr ⟨⟨_, at?_new rfl, Nat.zero_le _, hle⟩, all_nil⟩
        · intro o' j
          refine hk _ _ (hq hlt) o' (j.weaken fun f hf => ?_)
          simp only [List.mem_append, List.mem_cons, mem_kill] at hf ⊢
          rcases hf with hf | hf
          · exact .inl hf
          · exact .inr ⟨hf, hf.2⟩
      · obtain ⟨hi, hl, heq⟩ := Option.map_eq_some_iff.mp hr
        cases heq
        rw [lose hi hl] at hk
        refine .callExtern oargs hfree (S.spec.size f hi (mem_lookup hl) u h _ hx) ?_
        rintro r h' ⟨hq, n, hn, rfl⟩
        have hhi : hi < 2 ^ 63 := by
          have := mem_lookup hl
          simp only [sizes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
          rcases this with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
        have hlt : n < 2 ^ 63 := by omega
        refine emit_call (one hit) (S.free _ (by decide)) (fun _ => S.spec.unbox_imm hlt) (hk _ _ hq _ ?_)
        have j := (i.calm (h' := h')).fresh hd hlt
        obtain ⟨j1, j2⟩ := all_cons.mp j.facts
        exact ⟨j.agree, all_cons.mpr ⟨j1, all_cons.mpr ⟨⟨n, at?_new rfl, Nat.zero_le _, hn⟩, j2⟩⟩⟩
  · contradiction

theorem word_num {s : ScalarTy} {w : BitVec 64} : num (.word s w) = some (s.clamp w).toNat := rfl

theorem cmp_word {op : Cmp} {s : ScalarTy} {p : PrimOp} (hp : p = cmpOp op s) {u w : Val}
    (hv : evalPrimOp p [u, w] h = some v) :
    ∃ n m, num u = some n ∧ num w = some m ∧ v = bit .i1 (op.eval n m) := by
  subst hp
  cases op <;> cases u <;> cases w <;> simp only [cmpOp, evalPrimOp, reduceCtorEq] at hv <;>
    split at hv <;> cases hv <;> rename_i hs <;>
    rw [Bool.and_eq_true] at hs <;> cases beq_ty hs.1 <;> cases beq_ty hs.2 <;>
    refine ⟨_, _, rfl, rfl, ?_⟩
  · rfl
  · rfl
  · refine congrArg (fun c : Bool => Val.word .i1 (if c then 1#64 else 0#64)) ?_
    rw [Bool.eq_iff_iff, beq_iff_eq]
    simp only [Cmp.eval, decide_eq_true_eq]
    exact BitVec.toNat_inj.symm

theorem carry_ok (i : Inv M Γ e o h) (hd : d < M) (hne : a ≠ d) (hv : at? (e.bind d v) d = at? e a) (o' : VarEnv) :
    All M (e.bind d v) o' h (carry a d (kill Γ d)) := by
  have H := carry_sound (a := a) (d := d) (by rw [hv, at?_bind, ite_eq_right hne]) (i.both (v := v) hd).facts
  intro f hf
  have := H f hf
  have hn : ∀ Γ : Facts, ∀ x, .nat x ∉ carry a d Γ := by
    intro Γ x
    induction Γ with
    | nil => simp [carry]
    | cons g Γ ih => cases g <;> simp only [carry] <;> (try split) <;> simp [ih]
  cases f with
  | nat x => exact absurd hf (hn _ x)
  | _ => exact this

theorem opRule_ok (S : Shims t) (i : Inv M Γ e o h) {op : PrimOp} {args : List VarId} {vs : List Val} {c : Code → Code}
    (hr : opRule M Γ d ty op args = (c, fs)) (hd : d < M)
    (hb : args.all (· < M) = true) (ha : args.mapM e.lookup? = some vs) (hv : evalPrimOp op vs h = some v)
    (hk : ∀ o', Inv M (fs ++ kill Γ d) (e.bind d v) o' h → OmniEval t o' ks h k Q) :
    OmniEval t o ks h (c k) Q := by
  have oargs := i.args hb ha
  have same : ∀ {fs' : Facts}, (Code.letOp d ty op args, fs') = (c, fs) → (∀ o', All M (e.bind d v) o' h fs') →
      OmniEval t o ks h (c k) Q := by
    intro fs' heq hf
    cases heq
    exact emit_op oargs hv (hk _ (i.same hd hf))
  have binary : ∀ {a b : VarId}, args = [a, b] → ∃ u w, vs = [u, w] ∧ e.lookup? a = some u ∧ e.lookup? b = some w := by
    rintro a b rfl
    obtain ⟨u, _, hu, h2, rfl⟩ := mapM_cons_some ha
    obtain ⟨w, _, hw, h3, rfl⟩ := mapM_cons_some h2
    cases h3
    exact ⟨u, w, rfl, hu, hw⟩
  have unary : ∀ {a : VarId}, args = [a] → ∃ u, vs = [u] ∧ e.lookup? a = some u ∧ a < M := by
    rintro a rfl
    obtain ⟨u, _, hu, h2, rfl⟩ := mapM_cons_some ha
    cases h2
    exact ⟨u, rfl, hu, by simpa using hb⟩
  have cmp : ∀ {p : Cmp} {s : ScalarTy} {a b : VarId}, op = cmpOp p s → args = [a, b] →
      (if a == d || b == d then (Code.letOp d ty op args, []) else
        match decided Γ p.rel a b with
        | some t => (Code.letLit d ty (.word .i1 (if t then 1 else 0)), [Fact.cmp d p.rel a b])
        | none => (Code.letOp d ty op args, [.cmp d p.rel a b])) = (c, fs) → OmniEval t o ks h (c k) Q := by
    intro p s a b hop hargs hr
    split at hr
    · exact same hr fun _ => all_nil
    · rename_i hne
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne
      obtain ⟨u, w, rfl, hu, hw⟩ := binary hargs
      obtain ⟨n, m, h1, h2, h3⟩ := cmp_word hop hv
      have ea : at? e a = some n := by simp [at?, hu, h1]
      have eb : at? e b = some m := by simp [at?, hw, h2]
      split at hr
      · rename_i t' hdec
        cases hr
        have := (rel_eval _ _ _).symm.trans (decided_sound i.facts ea eb hdec)
        refine .letLit ?_
        rw [← this, bit_lit, ← h3]
        exact hk _ (i.same hd (h3 ▸ cmp_fact hne.1 hne.2 ea eb))
      · exact same hr (h3 ▸ cmp_fact hne.1 hne.2 ea eb)
  unfold opRule at hr
  dsimp only at hr
  split at hr
  · exact cmp (p := .lt) rfl rfl hr
  · exact cmp (p := .le) rfl rfl hr
  · exact cmp (p := .eq) rfl rfl hr
  · rename_i s s' a
    split at hr
    · exact same hr fun _ => all_nil
    · rename_i hne
      refine same hr (carry_ok i hd (by simpa using hne) ?_)
      obtain ⟨u, rfl, hu, -⟩ := unary rfl
      cases u <;> simp only [evalPrimOp, reduceCtorEq] at hv
      split at hv <;> cases hv
      rename_i hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      cases beq_ty hs.1
      rw [at?_new word_num, at?, hu, clamp_idem, clamp_fix (s := s')]
      · rfl
      · exact Nat.lt_of_lt_of_le (clamp_lt _ _) (Nat.pow_le_pow_right (by decide) hs.2)
  · rename_i s a
    split at hr
    · exact same hr fun _ => all_nil
    · rename_i hne
      cases hr
      obtain ⟨u, rfl, hu, haM⟩ := unary rfl
      cases u <;> simp only [evalPrimOp, reduceCtorEq] at hv
      split at hv <;> cases hv
      rename_i s' w hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      cases beq_ty hs.1
      have hw := clamp_lt s w
      have hp : 2 ^ s.bits ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hs.2
      have hlt : (s.clamp w).toNat < 2 ^ 63 := by omega
      have had : a ≠ d := by simpa using hne
      refine emit_op oargs (v := .imm (s.clamp w).toNat) ?_ (emit_op (one (skip had (i.look haM hu))) (eval_zext s w) (hk _ ?_))
      · simp only [evalPrimOp, beq_ty', Bool.true_and]
        rw [ite_eq_left (decide_eq_true hs.2)]
      · have j := i.fresh hd hlt
        obtain ⟨j1, j2⟩ := all_cons.mp j.facts
        exact ⟨j.agree, all_cons.mpr ⟨j1, all_cons.mpr ⟨⟨_, at?_new rfl, Nat.zero_le _, by omega⟩, j2⟩⟩⟩
  · rename_i s a
    split at hr
    · rename_i na
      cases hr
      obtain ⟨u, rfl, hu, -⟩ := unary rfl
      obtain ⟨la, n, hn, l1, l2, ea⟩ := nat_get i.facts na
      rw [l1] at hu; cases hu
      simp only [evalPrimOp] at hv
      split at hv <;> cases hv
      refine emit_op (one l2) ?_ (hk _ (i.same hd fun _ => all_nil))
      simp only [evalPrimOp, word64, beq64, Bool.true_and]
      rw [ite_eq_left (fits s)]
    · exact same hr fun _ => all_nil
  · rename_i s a b
    split at hr
    · exact same hr fun _ => all_nil
    · rename_i hne
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne
      split at hr
      · rename_i la ha' lb hb' ra rb
        split at hr
        · rename_i hlt
          refine same hr fun o' => ?_
          obtain ⟨u, w, rfl, hu, hw⟩ := binary rfl
          cases u <;> cases w <;> simp only [evalPrimOp, reduceCtorEq] at hv
          split at hv <;> cases hv
          rename_i s1 w1 s2 w2 hs
          rw [Bool.and_eq_true] at hs
          cases beq_ty hs.1; cases beq_ty hs.2
          obtain ⟨n, e1, a1, a2⟩ := rngOf_sound i.facts ra
          obtain ⟨m, e2, b1, b2⟩ := rngOf_sound i.facts rb
          have e1' := e1
          have e2' := e2
          simp only [at?, hu, hw, Option.bind_some, word_num, Option.some.injEq, clamp_toNat] at e1' e2'
          have hsum : (s.clamp (s.clamp (w1 + w2))).toNat = n + m := by
            have hdvd : 2 ^ s.bits ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (bits_le s)
            rw [clamp_idem, clamp_toNat, BitVec.toNat_add, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, e1', e2',
              Nat.mod_eq_of_lt (by omega)]
          have ed : at? (e.bind d (.word s (s.clamp (w1 + w2)))) d = some (n + m) := by rw [at?_new word_num, hsum]
          simp only [all_cons, all_nil, and_true]
          exact ⟨⟨_, ed, by omega, by omega⟩, ⟨_, _, at?_old hne.1 e1, ed, by omega⟩, ⟨_, _, at?_old hne.2 e2, ed, by omega⟩⟩
        · exact same hr fun _ => all_nil
      · exact same hr fun _ => all_nil
  · rename_i s a b
    split at hr
    · exact same hr fun _ => all_nil
    · rename_i hne
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne
      split at hr
      · rename_i la ha' lb hb' ra rb
        split at hr
        · rename_i hlt
          refine same hr fun o' => ?_
          obtain ⟨u, w, rfl, hu, hw⟩ := binary rfl
          cases u <;> cases w <;> simp only [evalPrimOp, reduceCtorEq] at hv
          split at hv <;> cases hv
          rename_i s1 w1 s2 w2 hs
          rw [Bool.and_eq_true] at hs
          cases beq_ty hs.1; cases beq_ty hs.2
          obtain ⟨n, e1, a1, a2⟩ := rngOf_sound i.facts ra
          obtain ⟨m, e2, b1, b2⟩ := rngOf_sound i.facts rb
          have e1' := e1
          have e2' := e2
          simp only [at?, hu, hw, Option.bind_some, word_num, Option.some.injEq] at e1' e2'
          have hz : (s.clamp w2 == 0#64) = false := by
            rw [beq_eq_false_iff_ne]; intro h0; rw [h0] at e2'; simp at e2'; omega
          have hm : n % m < m := Nat.mod_lt _ (by omega)
          have hm' : n % m ≤ n := Nat.mod_le _ _
          have hrem : (s.clamp (if (s.clamp w2 == 0#64) = true then s.clamp w1 else s.clamp (s.clamp w1 % s.clamp w2))).toNat
              = n % m := by
            rw [hz]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [clamp_idem, clamp_toNat, BitVec.toNat_umod, e1', e2', Nat.mod_eq_of_lt]
            have := clamp_lt s w1
            omega
          have ed : at? (e.bind d (.word s (if (s.clamp w2 == 0#64) = true then s.clamp w1 else s.clamp (s.clamp w1 % s.clamp w2)))) d
              = some (n % m) := by rw [at?_new word_num, hrem]
          simp only [all_cons, all_nil, and_true]
          exact ⟨⟨_, ed, Nat.zero_le _, by omega⟩, ⟨_, _, ed, at?_old hne.2 e2, by omega⟩⟩
        · exact same hr fun _ => all_nil
      · exact same hr fun _ => all_nil
  · rename_i j a
    split at hr
    · exact same hr fun _ => all_nil
    · rename_i hne
      split at hr
      · rename_i hi hf
        cases hr
        obtain ⟨u, rfl, hu, -⟩ := unary rfl
        obtain ⟨u', n, hu', hp, hlt, hn⟩ := fieldOf_sound i.facts hf
        rw [hu] at hu'; cases hu'
        rw [hv] at hp; cases hp
        refine emit_op oargs hv (emit_call (one hit) (S.free _ (by decide)) (fun _ => S.spec.unbox_imm hlt) (hk _ ?_))
        have j := i.fresh hd hlt
        obtain ⟨j1, j2⟩ := all_cons.mp j.facts
        exact ⟨j.agree, all_cons.mpr ⟨j1, all_cons.mpr ⟨⟨n, at?_new rfl, Nat.zero_le _, hn⟩, j2⟩⟩⟩
      · exact same hr fun _ => all_nil
  · exact same hr fun _ => all_nil

end LeanNative.Proofs.Passes.RangeSpecRules
