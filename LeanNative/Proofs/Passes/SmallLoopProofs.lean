import LeanNative.Transform.SmallLoop
import LeanNative.Proofs.Passes.NatCountdownSpecProofs
import LeanNative.Proofs.Passes.WordPeepholeSimEnv

/-! `SmallLoop` refines every module. One induction over the source run covers both copies of a
body: with no context the code is unchanged, with a context it is the loop copy, whose
environment holds the source one below `bound` and whose join points include the loop. -/
namespace LeanNative.Proofs.Passes.SmallLoopProofs
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform.SmallLoop LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some i64_clamp)
open LeanNative.Proofs.Passes.WordPeepholeSim (le_foldl_max le_foldl_maxf foldl_maxf_ge_init)
open LeanNative.Proofs.Passes.NatCountdownSpecProofs (NatShimSpec word)

/-- The runtime calls on small naturals that the loop adds or replaces, beside `NatShimSpec`. -/
structure WordSpec (ext : ExtOracle) : Prop where
  /-- Boxing the word of a small natural gives the tagged immediate. -/
  box : ∀ n, n < 2^63 → ∀ h Q, ext "lean_native_rt_box" [word n] h Q ↔ Q (.imm n) h
  lt : ∀ n m, n < 2^63 → m < 2^63 → ∀ h Q, ext "lean_native_rt_nat_dec_lt" [.imm n, .imm m] h Q ↔
    Q (.word .i8 (if n < m then 1 else 0)) h
  add : ∀ n m, n + m < 2^63 → ∀ h Q, ext "lean_native_rt_nat_add" [.imm n, .imm m] h Q ↔ Q (.imm (n + m)) h

/-- Every parameter has a value on entry. Calls always satisfy this. -/
def admitted : DeclAdmitted := fun _ ps _ e _ => ∀ p ∈ ps, e.lookup? p.id ≠ none

abbrev isSmall := NatCountdownSpecProofs.small
abbrev Post := Val → Heap → Prop

variable {t : ProgEnv} {e o cap : VarEnv} {js ks : JPEnv} {h : Heap} {Q R : Post} {b c k : Code}
  {d : Decl} {m : Module} {ext : ExtOracle}

private theorem lookup_ne {x y : VarId} {v : Val} (ne : y ≠ x) : (e.bind x v).lookup? y = e.lookup? y := by
  rw [lookup_bind, ite_eq_right ne]

private theorem lookup_eq {x : VarId} {v : Val} : (e.bind x v).lookup? x = some v := by
  rw [lookup_bind, ite_eq_left rfl]

private theorem bind_same {z u : VarId} {v : Val} (h : e.lookup? u = o.lookup? u) :
    (e.bind z v).lookup? u = (o.bind z v).lookup? u := by simp only [lookup_bind, h]

/-! ### Words of naturals -/

/-- `x` holds the small natural `n`, and its slot holds the word of `n`. -/
def IsNat (w : Nat) (o : VarEnv) (x : VarId) (n : Nat) : Prop :=
  o.lookup? x = some (.imm n) ∧ o.lookup? (w + x) = some (word n) ∧ n < 2^63

def bit (s : ScalarTy) (p : Prop) [Decidable p] : Val := .word s (if p then 1 else 0)

private theorem toNat_word {n : Nat} (hn : n < 2^63) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))

private theorem eval_ult' {n a : Nat} (hn : n < 2^64) (ha : a < 2^64) :
    evalPrimOp (.ult .i64) [word n, word a] h = some (bit .i1 (n < a)) := by
  simp [evalPrimOp, word, i64_clamp, bit, BitVec.ult, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt ha]

private theorem eval_ult {n a : Nat} (hn : n < 2^63) (ha : a < 2^63) :
    evalPrimOp (.ult .i64) [word n, word a] h = some (bit .i1 (n < a)) :=
  eval_ult' (Nat.lt_trans hn (by decide)) (Nat.lt_trans ha (by decide))

private theorem eval_eq {n a : Nat} (hn : n < 2^63) (ha : a < 2^63) :
    evalPrimOp (.eq .i64) [word n, word a] h = some (bit .i1 (n = a)) := by
  have : (BitVec.ofNat 64 n = BitVec.ofNat 64 a) ↔ n = a :=
    ⟨fun q => by rw [← toNat_word hn, ← toNat_word ha, q], fun q => by rw [q]⟩
  simp [evalPrimOp, word, i64_clamp, bit, this]

private theorem eval_zext {p : Prop} [Decidable p] : evalPrimOp (.zext .i1 .i8) [bit .i1 p] h = some (bit .i8 p) := by
  unfold bit; split <;> rfl

private theorem eval_sub {n a : Nat} :
    evalPrimOp (.sub .i64) [word n, word a] h = some (.word .i64 (BitVec.ofNat 64 n - BitVec.ofNat 64 a)) := by
  simp [evalPrimOp, word, i64_clamp]

private theorem ofNat_sub {n a : Nat} (le : a ≤ n) (hn : n < 2^63) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 a = BitVec.ofNat 64 (n - a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

private theorem eval_sub_le {n a : Nat} (le : a ≤ n) (hn : n < 2^63) :
    evalPrimOp (.sub .i64) [word n, word a] h = some (word (n - a)) := by
  rw [eval_sub, ofNat_sub le hn, word]

private theorem eval_select {n a : Nat} (hn : n < 2^63) :
    evalPrimOp (.select .i64) [bit .i1 (n < a), word 0, .word .i64 (BitVec.ofNat 64 n - BitVec.ofNat 64 a)] h =
      some (word (n - a)) := by
  have keep : ∀ b, ScalarTy.i64.clamp b = b := i64_clamp
  by_cases lt : n < a
  · rw [show n - a = 0 by omega]
    simp only [bit, lt, ite_true]; rfl
  · have := ofNat_sub (Nat.not_lt.mp lt) hn
    simp only [bit, lt, ite_false, this, word, evalPrimOp, keep]; rfl

private theorem eval_add {n a : Nat} : evalPrimOp (.add .i64) [word n, word a] h = some (word (n + a)) := by
  simp [evalPrimOp, word, i64_clamp, BitVec.ofNat_add]

/-! ### What the copy knows -/

/-- `K` says something about `x`. -/
def Men (K : Known) (x : VarId) : Prop :=
  x ∈ K.small ∨ x ∈ K.one ∨ (∃ f ∈ K.flag, x = f.1 ∨ x = f.2.1 ∨ x = f.2.2) ∨
    (∃ f ∈ K.lt, x = f.1 ∨ x = f.2) ∨ ∃ f ∈ K.le, x = f.1 ∨ x = f.2

/-- The facts of `K` hold in `o`. `Facts.lt` and `Facts.le` are the range facts for later passes. -/
structure Facts (w : Nat) (K : Known) (o : VarEnv) : Prop where
  below : ∀ x, Men K x → x < w
  small : ∀ x ∈ K.small, ∃ n, IsNat w o x n
  one : ∀ x ∈ K.one, o.lookup? x = some (.imm 1)
  flag : ∀ f ∈ K.flag, ∃ i n, IsNat w o f.2.1 i ∧ IsNat w o f.2.2 n ∧ o.lookup? f.1 = some (bit .i8 (i < n))
  lt : ∀ f ∈ K.lt, ∃ i n, IsNat w o f.1 i ∧ IsNat w o f.2 n ∧ i < n
  le : ∀ f ∈ K.le, ∃ i n, IsNat w o f.1 i ∧ IsNat w o f.2 n ∧ i ≤ n

variable {w : Nat} {K : Known}

/-- **Range of a counter.** Where the copy knows `i < n`, both words are in their slots, the one of
`i` is below the one of `n`, and `n` is below `2^63`. -/
theorem Facts.range (F : Facts w K o) {x y : VarId} (hm : (x, y) ∈ K.lt) :
    ∃ i n, o.lookup? (w + x) = some (word i) ∧ o.lookup? (w + y) = some (word n) ∧ i < n ∧ n < 2^63 := by
  obtain ⟨i, n, hi, hn, lt⟩ := F.lt _ hm
  exact ⟨i, n, hi.2.1, hn.2.1, lt, hn.2.2⟩

/-- The same for `i ≤ n`, such as a counter that goes down from its bound or the index `n - i`. -/
theorem Facts.upTo (F : Facts w K o) {x y : VarId} (hm : (x, y) ∈ K.le) :
    ∃ i n, o.lookup? (w + x) = some (word i) ∧ o.lookup? (w + y) = some (word n) ∧ i ≤ n ∧ n < 2^63 := by
  obtain ⟨i, n, hi, hn, le⟩ := F.le _ hm
  exact ⟨i, n, hi.2.1, hn.2.1, le, hn.2.2⟩

private theorem Facts.frame {o' : VarEnv} (F : Facts w K o)
    (eq : ∀ x, Men K x → o'.lookup? x = o.lookup? x ∧ o'.lookup? (w + x) = o.lookup? (w + x)) : Facts w K o' := by
  have nat : ∀ x n, Men K x → IsNat w o x n → IsNat w o' x n := fun x n hx a =>
    ⟨(eq x hx).1.trans a.1, (eq x hx).2.trans a.2.1, a.2.2⟩
  refine ⟨F.below, fun x hx => ?_, fun x hx => ?_, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨n, a⟩ := F.small x hx; exact ⟨n, nat x n (.inl hx) a⟩
  · exact (eq x (.inr (.inl hx))).1.trans (F.one x hx)
  · have mn : ∀ x, (x = f.1 ∨ x = f.2.1 ∨ x = f.2.2) → Men K x := fun x hx => .inr (.inr (.inl ⟨f, hf, hx⟩))
    obtain ⟨i, n, a, b, c⟩ := F.flag f hf
    exact ⟨i, n, nat _ _ (mn _ (by simp)) a, nat _ _ (mn _ (by simp)) b, (eq _ (mn _ (by simp))).1.trans c⟩
  · have mn : ∀ x, (x = f.1 ∨ x = f.2) → Men K x := fun x hx => .inr (.inr (.inr (.inl ⟨f, hf, hx⟩)))
    obtain ⟨i, n, a, b, c⟩ := F.lt f hf
    exact ⟨i, n, nat _ _ (mn _ (by simp)) a, nat _ _ (mn _ (by simp)) b, c⟩
  · have mn : ∀ x, (x = f.1 ∨ x = f.2) → Men K x := fun x hx => .inr (.inr (.inr (.inr ⟨f, hf, hx⟩)))
    obtain ⟨i, n, a, b, c⟩ := F.le f hf
    exact ⟨i, n, nat _ _ (mn _ (by simp)) a, nat _ _ (mn _ (by simp)) b, c⟩

private theorem Men.kill {x z : VarId} (hx : Men (K.kill z) x) : Men K x ∧ x ≠ z := by
  simp only [Men, Known.kill, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hx
  rcases hx with ⟨h, ne⟩ | ⟨h, ne⟩ | ⟨f, ⟨h, ne⟩, eq⟩ | ⟨f, ⟨h, ne⟩, eq⟩ | ⟨f, ⟨h, ne⟩, eq⟩
  · exact ⟨.inl h, ne⟩
  · exact ⟨.inr (.inl h), ne⟩
  · refine ⟨.inr (.inr (.inl ⟨f, h, eq⟩)), ?_⟩
    rcases eq with rfl | rfl | rfl <;> simp_all
  · refine ⟨.inr (.inr (.inr (.inl ⟨f, h, eq⟩))), ?_⟩
    rcases eq with rfl | rfl <;> simp_all
  · refine ⟨.inr (.inr (.inr (.inr ⟨f, h, eq⟩))), ?_⟩
    rcases eq with rfl | rfl <;> simp_all

private theorem Facts.kill (F : Facts w K o) (z : VarId) : Facts w (K.kill z) o :=
  ⟨fun x hx => F.below x hx.kill.1, fun x hx => F.small x (List.mem_filter.mp hx).1,
    fun x hx => F.one x (List.mem_filter.mp hx).1, fun x hx => F.flag x (List.mem_filter.mp hx).1,
    fun x hx => F.lt x (List.mem_filter.mp hx).1, fun x hx => F.le x (List.mem_filter.mp hx).1⟩

private theorem Facts.bind (F : Facts w K o) {z : VarId} (hz : z < w) (v : Val) : Facts w (K.kill z) (o.bind z v) :=
  (F.kill z).frame fun _ hx => ⟨lookup_ne hx.kill.2, lookup_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hz (Nat.le_add_right ..)))⟩

/-- A slot of `z` or a temporary. -/
private theorem Facts.high (F : Facts w K o) {z : VarId} (v : Val) (hz : w ≤ z) (off : ∀ x, Men K x → w + x ≠ z) :
    Facts w K (o.bind z v) :=
  F.frame fun x hx => ⟨lookup_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (F.below x hx) hz)), lookup_ne (off x hx)⟩

private theorem Facts.temp (F : Facts w K o) {z : VarId} (v : Val) (hz : w + w ≤ z) : Facts w K (o.bind z v) :=
  F.high v (Nat.le_trans (Nat.le_add_right ..) hz) fun x hx =>
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (F.below x hx) w) hz)

private theorem Facts.slot {z : VarId} (F : Facts w (K.kill z) o) (v : Val) : Facts w (K.kill z) (o.bind (w + z) v) :=
  F.high v (Nat.le_add_right ..) fun _ hx eq => hx.kill.2 (Nat.add_left_cancel eq)

private theorem Facts.go (F : Facts w K o) : Facts w K.go o := ⟨F.below, F.small, F.one, F.flag, F.lt, F.le⟩

private theorem Facts.learn (F : Facts w K o) {z : VarId} {n : Nat} {b : Bool} (hz : z < w) (a : IsNat w o z n)
    (h1 : b = true → n = 1) : Facts w (K.learn z b) o := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, F.flag, F.lt, F.le⟩
  · rcases hx with h | h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact hz
      · exact F.below x (.inl h)
    · simp only [Known.learn] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact hz
        · exact F.below x (.inr (.inl h))
      · exact F.below x (.inr (.inl h))
    · exact F.below x (.inr (.inr h))
  · rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨n, a⟩
    · exact F.small x h
  · simp only [Known.learn] at hx
    split at hx
    · rename_i hb
      rcases List.mem_cons.mp hx with rfl | h
      · rw [a.1, h1 hb]
      · exact F.one x h
    · exact F.one x hx

/-- Where the flag is set, its comparison holds. -/
private theorem Facts.on (F : Facts w K o) {x : VarId} (hx : ∀ p [Decidable p], o.lookup? x = some (bit .i8 p) → p) :
    Facts w (K.on x) o := by
  have from_flag : ∀ f ∈ (K.flag.filter (·.1 == x)).map (·.2), ∃ z, (z, f) ∈ K.flag ∧ z = x := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    have := List.mem_filter.mp hg
    exact ⟨g.1, this.1, by simpa using this.2⟩
  refine ⟨fun y hy => ?_, F.small, F.one, F.flag, fun f hf => ?_, F.le⟩
  · rcases hy with h | h | h | ⟨f, h, eq⟩ | h
    · exact F.below y (.inl h)
    · exact F.below y (.inr (.inl h))
    · exact F.below y (.inr (.inr (.inl h)))
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨z, hz, _⟩ := from_flag f h
        exact F.below y (.inr (.inr (.inl ⟨_, hz, .inr eq⟩)))
      · exact F.below y (.inr (.inr (.inr (.inl ⟨f, h, eq⟩))))
    · exact F.below y (.inr (.inr (.inr (.inr h))))
  · rcases List.mem_append.mp hf with h | h
    · obtain ⟨z, hz, rfl⟩ := from_flag f h
      obtain ⟨i, n, a, b, c⟩ := F.flag _ hz
      exact ⟨i, n, a, b, hx _ c⟩
    · exact F.lt f h

/-- After `z := x - y`. -/
private theorem Facts.minus {z x : VarId} {n a : Nat} (F : Facts w ((K.kill z).learn z false) o) (hx : x ∈ K.small)
    (hz : o.lookup? z = some (.imm (n - a))) (hn : z ≠ x → o.lookup? x = some (.imm n)) : Facts w (K.minus z x) o := by
  have known : ∀ {u m}, u ∈ ((K.kill z).learn z false).small → o.lookup? u = some (.imm m) → IsNat w o u m := by
    intro u m hu hm
    obtain ⟨k, hk⟩ := F.small u hu
    obtain rfl : k = m := by simpa using hk.1.symm.trans hm
    exact hk
  have all : ∀ f ∈ (K.minus z x).le, f ∈ ((K.kill z).learn z false).le ∨ (z ≠ x ∧ f.1 = z ∧
      (f.2 = x ∨ (x, f.2) ∈ ((K.kill z).learn z false).le)) := by
    intro f hf
    simp only [Known.minus] at hf
    by_cases eq : z = x
    · rw [ite_eq_left (beq_iff_eq.mpr eq)] at hf; exact .inl hf
    · rw [ite_eq_right (by simpa using eq), List.cons_append] at hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact .inr ⟨eq, rfl, .inl rfl⟩
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        obtain ⟨hg, ex⟩ := List.mem_filter.mp hg
        exact .inr ⟨eq, rfl, .inr (beq_iff_eq.mp ex ▸ hg)⟩
      · exact .inl hf
  have hzs : z ∈ ((K.kill z).learn z false).small := List.mem_cons_self ..
  have hxs : z ≠ x → x ∈ ((K.kill z).learn z false).small := fun ne =>
    List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx, by simpa using Ne.symm ne⟩)
  have le : ∀ f ∈ (K.minus z x).le, ∃ i n, IsNat w o f.1 i ∧ IsNat w o f.2 n ∧ i ≤ n := by
    intro f hf
    rcases all f hf with h | ⟨ne, h1, h2⟩
    · exact F.le f h
    · rw [h1]
      rcases h2 with h2 | h2
      · rw [h2]; exact ⟨_, _, known hzs hz, known (hxs ne) (hn ne), Nat.sub_le ..⟩
      · obtain ⟨i, m, hi, hm, le⟩ := F.le _ h2
        obtain rfl : i = n := by simpa using hi.1.symm.trans (hn ne)
        exact ⟨_, _, known hzs hz, hm, Nat.le_trans (Nat.sub_le ..) le⟩
  refine ⟨fun u hu => ?_, F.small, F.one, F.flag, F.lt, le⟩
  rcases hu with h | h | h | h | ⟨f, hf, eq⟩
  · exact F.below u (.inl h)
  · exact F.below u (.inr (.inl h))
  · exact F.below u (.inr (.inr (.inl h)))
  · exact F.below u (.inr (.inr (.inr (.inl h))))
  · rcases all f hf with h | ⟨ne, h1, h2⟩
    · exact F.below u (.inr (.inr (.inr (.inr ⟨f, h, eq⟩))))
    · rcases eq with rfl | rfl
      · rw [h1]; exact F.below z (.inl hzs)
      · rcases h2 with h2 | h2
        · rw [h2]; exact F.below x (.inl (hxs ne))
        · exact F.below _ (.inr (.inr (.inr (.inr ⟨_, h2, .inr rfl⟩))))

/-! ### Entering the loop -/

def raw : Val → Val
  | .imm n => word n
  | v => v

/-- The loop arguments, when all marked values are small. -/
def pass : List (Bool × Val) → Option (List Val)
  | [] => some []
  | (false, v) :: r => (pass r).map (v :: ·)
  | (true, v) :: r => if isSmall v then (pass r).map (raw v :: ·) else none

private theorem invoke {x y : VarId} {ty : LNIRType} {f : String} {v r : Val}
    (hf : t.decls.find? (·.name == f) = none) (hv : e.lookup? y = some v)
    (spec : ∀ q, t.extCall f [v] h q ↔ q r h) (hk : OmniEval t (e.bind x r) js h k Q) :
    OmniEval t e js h (.call x ty f [y] k) Q := by
  refine .callExtern (argVals := [v]) (Qmid := fun w h' => w = r ∧ h' = h)
    (by simp [List.mapM_cons, hv]) hf ((spec _).mpr ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩; exact hk

structure Shims (ext : ExtOracle) (m : Module) (t : ProgEnv) : Prop where
  nat : NatShimSpec ext
  word : WordSpec ext
  call : t.extCall = ext
  clear : ∀ f ∈ shims,
    t.decls.find? (·.name == f) = none
  decls : ∀ f, t.decls.find? (·.name == f) = (m.decls.find? (·.name == f)).map runDecl

/-- The two values are in order. -/
def Le (o : VarEnv) (p : VarId × VarId) : Prop :=
  ∃ a b, o.lookup? p.1 = some (.imm a) ∧ o.lookup? p.2 = some (.imm b) ∧ a ≤ b
/-- Both are small naturals. -/
def Smalls (o : VarEnv) (p : VarId × VarId) : Prop :=
  ∃ a b, o.lookup? p.1 = some (.imm a) ∧ o.lookup? p.2 = some (.imm b) ∧ a < 2^63 ∧ b < 2^63

private theorem ordered_sim (S : Shims ext m t) {j : JoinPointId} {B : Nat} {ids : List VarId} {ws : List Val} :
    ∀ {le : List (VarId × VarId)} {o : VarEnv} {n : Nat}, (∀ p ∈ le, p.1 < B ∧ p.2 < B) → B ≤ n → (∀ a ∈ ids, a < n) →
    (∀ p ∈ le, Smalls o p) → ids.mapM o.lookup? = some ws →
    (∀ o', (∀ x, x < B → o'.lookup? x = o.lookup? x) → OmniEval t o' ks h c R) →
    ((∀ p ∈ le, Le o p) → ∀ o', ids.mapM o'.lookup? = some ws → OmniEval t o' ks h (.jmp j ids) R) →
    OmniEval t o ks h (ordered j c ids n le) R
  | [], o, _, _, _, _, _, hi, _, yes => yes nofun o hi
  | (x, y) :: r, o, n, hB, hn, hids, hs, hi, no, yes => by
    obtain ⟨a, b, hx, hy, ha, hb⟩ := hs _ (List.mem_cons_self ..)
    obtain ⟨xB, yB⟩ := hB _ (List.mem_cons_self ..)
    have ne : ∀ {u i}, u < n → u ≠ n + i := fun hu => Nat.ne_of_lt (Nat.lt_of_lt_of_le hu (Nat.le_add_right ..))
    refine invoke (S.clear _ (by simp [shims])) hx (by rw [S.call]; exact S.nat.unbox a ha h) ?_
    refine invoke (S.clear _ (by simp [shims])) ((lookup_ne (ne (i := 0) (Nat.lt_of_lt_of_le yB hn))).trans hy)
      (by rw [S.call]; exact S.nat.unbox b hb h) ?_
    refine .letOp (argVals := [word b, word a]) ?_ (eval_ult hb ha) ?_
    · simp only [List.mapM_cons, List.mapM_nil, lookup_eq, lookup_ne (Nat.ne_of_lt (Nat.lt_succ_self n))]; rfl
    have keep : ∀ u, u < n → ((((o.bind n (word a)).bind (n + 1) (word b)).bind (n + 2) (bit .i1 (b < a))).lookup? u) = o.lookup? u :=
      fun u hu => ((lookup_ne (ne hu)).trans (lookup_ne (ne hu))).trans (lookup_ne (ne (i := 0) hu))
    by_cases lt : b < a
    · exact .cases (scrutVal := .word .i1 1) (by rw [lookup_eq, bit, ite_eq_left lt]) rfl
        (no _ fun u hu => keep u (Nat.lt_of_lt_of_le hu hn))
    · refine .cases (scrutVal := .word .i1 0) (by rw [lookup_eq, bit, ite_eq_right lt]) rfl ?_
      have low := fun p hp => hB p (List.mem_cons_of_mem _ hp)
      refine ordered_sim S (le := r) low (Nat.le_trans hn (Nat.le_add_right ..))
        (fun a ha => Nat.lt_of_lt_of_le (hids a ha) (Nat.le_add_right ..)) (fun p hp => ?_)
        ((WordPeepholeSim.mapM_congr fun u hu => keep u (hids u hu)).trans hi)
        (fun o' ag => no o' fun u hu => (ag u hu).trans (keep u (Nat.lt_of_lt_of_le hu hn)))
        fun all => yes fun p hp => ?_
      · obtain ⟨a, b, h1, h2, h3⟩ := hs p (List.mem_cons_of_mem _ hp)
        exact ⟨a, b, (keep _ (Nat.lt_of_lt_of_le (low p hp).1 hn)).trans h1,
          (keep _ (Nat.lt_of_lt_of_le (low p hp).2 hn)).trans h2, h3⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨a, b, hx, hy, Nat.not_lt.mp lt⟩
        · obtain ⟨a, b, h1, h2, h3⟩ := all p hp
          exact ⟨a, b, (keep _ (Nat.lt_of_lt_of_le (low p hp).1 hn)).symm.trans h1,
            (keep _ (Nat.lt_of_lt_of_le (low p hp).2 hn)).symm.trans h2, h3⟩

private theorem enter_sim (S : Shims ext m t) {j : JoinPointId} {B : Nat} {kn : List VarId} {le : List (VarId × VarId)}
    (hle : ∀ p ∈ le, p.1 < B ∧ p.2 < B) :
    ∀ {ms : List (Bool × VarId)} {vs avs : List Val} {o : VarEnv} {n : Nat} {acc : List VarId},
    (ms.map (·.2)).mapM o.lookup? = some vs → (∀ q ∈ ms, q.2 < B) → B + B ≤ n → (∀ a ∈ acc, a < n) →
    (∀ q ∈ ms, q.2 ∈ kn → ∃ m, IsNat B o q.2 m) →
    acc.reverse.mapM o.lookup? = some avs →
    ((pass ((ms.map (·.1)).zip vs)).isSome → ∀ p ∈ le, Smalls o p) →
    (∀ o', (∀ x, x < B → o'.lookup? x = o.lookup? x) → OmniEval t o' ks h c R) →
    (∀ ws, pass ((ms.map (·.1)).zip vs) = some ws → (∀ p ∈ le, Le o p) → ∀ o' ids,
      ids.mapM o'.lookup? = some (avs ++ ws) → OmniEval t o' ks h (.jmp j ids) R) →
    OmniEval t o ks h (enter B kn le j c n ms acc) R
  | [], vs, avs, o, n, acc, hv, _, hn, hacc, _, ha, sm, no, yes => by
    cases hv
    exact ordered_sim S hle (Nat.le_trans (Nat.le_add_right ..) hn) (fun a h => hacc a (List.mem_reverse.mp h)) (sm rfl)
      ha no fun all o' hi => yes [] rfl all o' _ (by simpa using hi)
  | (false, x) :: r, vs, avs, o, n, acc, hv, hB, hn, hacc, hkn, ha, sm, no, yes => by
    have hn1 : B ≤ n := Nat.le_trans (Nat.le_add_right ..) hn
    obtain ⟨v, vs, hx, hr, rfl⟩ := mapM_cons_some hv
    refine enter_sim S hle (ms := r) (avs := avs ++ [v]) hr (fun q hq => hB q (List.mem_cons_of_mem _ hq)) hn ?_
      (fun q hq => hkn q (List.mem_cons_of_mem _ hq)) ?_ (fun some => sm (by
        obtain ⟨ws, hw⟩ := Option.isSome_iff_exists.mp some
        show ((pass ((r.map (·.1)).zip vs)).map (v :: ·)).isSome; rw [hw]; rfl)) no ?_
    · intro a h
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.lt_of_lt_of_le (hB _ (List.mem_cons_self ..)) hn1
      · exact hacc a h
    · simp [List.mapM_append, ha, hx]
    · intro ws hw all o' ids hi
      refine yes (v :: ws) ?_ all o' ids (by simpa using hi)
      show (pass ((r.map (·.1)).zip vs)).map (v :: ·) = _
      rw [hw]; rfl
  | (true, x) :: r, vs, avs, o, n, acc, hv, hB, hn, hacc, hkn, ha, sm, no, yes => by
    have hn1 : B ≤ n := Nat.le_trans (Nat.le_add_right ..) hn
    obtain ⟨v, vs, hx, hr, rfl⟩ := mapM_cons_some hv
    have hxB : x < B := hB (true, x) (List.mem_cons_self ..)
    by_cases hc : kn.contains x = true
    · obtain ⟨m, h1, h2, h3⟩ := hkn _ (List.mem_cons_self ..) (List.contains_iff_mem.mp hc)
      obtain rfl : v = .imm m := Option.some.inj (hx.symm.trans h1)
      simp only [enter, hc, ite_true]
      refine enter_sim S hle (ms := r) (avs := avs ++ [word m]) hr (fun q hq => hB q (List.mem_cons_of_mem _ hq)) hn ?_
        (fun q hq => hkn q (List.mem_cons_of_mem _ hq)) ?_ (fun some => sm (by
          obtain ⟨ws, hw⟩ := Option.isSome_iff_exists.mp some
          show (if isSmall (.imm m) then (pass ((r.map (·.1)).zip vs)).map (raw (.imm m) :: ·) else none).isSome
          rw [show isSmall (.imm m) = true from decide_eq_true h3, hw]; rfl)) no ?_
      · intro a h
        rcases List.mem_cons.mp h with rfl | h
        · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hxB B) hn
        · exact hacc a h
      · simp [List.mapM_append, ha, h2]
      · intro ws hw all o' ids hi
        refine yes (word m :: ws) ?_ all o' ids (by simpa using hi)
        show (if isSmall (.imm m) then (pass ((r.map (·.1)).zip vs)).map (raw (.imm m) :: ·) else none) = _
        rw [show isSmall (.imm m) = true from decide_eq_true h3, hw]; rfl
    simp only [enter, hc]
    refine invoke (S.clear _ (by simp [shims])) hx (by rw [S.call]; exact S.nat.test v h) ?_
    cases hs : isSmall v with
    | false =>
      simp only [show NatCountdownSpecProofs.small v = false from hs, Bool.false_eq_true, ite_false]
      refine .cases (scrutVal := .word .i8 0) lookup_eq rfl (no _ fun y hy => lookup_ne ?_)
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hy hn1)
    | true =>
      simp only [show NatCountdownSpecProofs.small v = true from hs, ite_true]
      refine .cases (scrutVal := .word .i8 1) lookup_eq rfl ?_
      have hu : ∀ q, t.extCall "lean_native_rt_unbox" [v] h q ↔ q (raw v) h := by
        rw [S.call]
        cases v <;> simp only [NatCountdownSpecProofs.small, decide_eq_true_eq] at hs <;> try contradiction
        exact S.nat.unbox _ hs h
      refine invoke (S.clear _ (by simp [shims]))
        (by rw [lookup_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hxB hn1))]; exact hx) hu ?_
      have keep : ∀ y, y < n → (((o.bind n (.word .i8 1)).bind (n+1) (raw v)).lookup? y) = o.lookup? y := by
        intro y hy
        rw [lookup_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hy)), lookup_ne (Nat.ne_of_lt hy)]
      refine enter_sim S hle (ms := r) (avs := avs ++ [raw v]) (vs := vs) ?_ (fun q hq => hB q (List.mem_cons_of_mem _ hq))
        (Nat.le_succ_of_le (Nat.le_succ_of_le hn)) ?_ ?_ ?_ ?_ ?_ ?_
      · rw [← hr]
        refine WordPeepholeSim.mapM_congr fun y hy => keep y ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
        exact Nat.lt_of_lt_of_le (hB q (List.mem_cons_of_mem _ hq)) hn1
      · intro a h
        rcases List.mem_cons.mp h with rfl | h
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (hacc a h))
      · intro q hq hk
        obtain ⟨m, h1, h2, h3⟩ := hkn q (List.mem_cons_of_mem _ hq) hk
        have hqB := hB q (List.mem_cons_of_mem _ hq)
        exact ⟨m, (keep _ (Nat.lt_of_lt_of_le hqB hn1)).trans h1,
          (keep _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hqB B) hn)).trans h2, h3⟩
      · rw [List.reverse_cons, List.mapM_append,
          WordPeepholeSim.mapM_congr (fun y hy => keep y (hacc y (List.mem_reverse.mp hy))), ha]
        simp [lookup_eq]
      · intro some p hp
        obtain ⟨a, b, h1, h2, h3⟩ := sm (by
          obtain ⟨ws, hw⟩ := Option.isSome_iff_exists.mp some
          show (if isSmall v then (pass ((r.map (·.1)).zip vs)).map (raw v :: ·) else none).isSome
          rw [hs, hw]; rfl) p hp
        exact ⟨a, b, (keep _ (Nat.lt_of_lt_of_le (hle p hp).1 hn1)).trans h1,
          (keep _ (Nat.lt_of_lt_of_le (hle p hp).2 hn1)).trans h2, h3⟩
      · intro o' ho
        exact no o' fun y hy => (ho y hy).trans (keep y (Nat.lt_of_lt_of_le hy hn1))
      · intro ws hw all o' ids hi
        refine yes (raw v :: ws) ?_ (fun p hp => ?_) o' ids (by simpa using hi)
        show (if isSmall v then (pass ((r.map (·.1)).zip vs)).map (raw v :: ·) else none) = _
        rw [hs, hw]; rfl
        obtain ⟨a, b, h1, h2, h3⟩ := all p hp
        exact ⟨a, b, (keep _ (Nat.lt_of_lt_of_le (hle p hp).1 hn1)).symm.trans h1,
          (keep _ (Nat.lt_of_lt_of_le (hle p hp).2 hn1)).symm.trans h2, h3⟩

/-! ### Operations on words -/

private theorem mem_of {x : VarId} {xs : List VarId} (h : xs.contains x = true) : x ∈ xs := List.contains_iff_mem.mp h

private theorem isNat_arg {x : VarId} {vs : List Val} {n : Nat} (a : IsNat w o x n) (ha : [x].mapM o.lookup? = some vs) :
    vs = [.imm n] := by
  simpa [List.mapM_cons, a.1] using ha.symm

private theorem isNat_args {x y : VarId} {vs : List Val} {n m : Nat} (a : IsNat w o x n) (b : IsNat w o y m)
    (ha : [x, y].mapM o.lookup? = some vs) : vs = [.imm n, .imm m] := by
  simpa [List.mapM_cons, a.1, b.1] using ha.symm

/-- `z` becomes the box of the word in its slot. -/
private theorem boxed (S : Shims ext m t) {z : VarId} {n : Nat} {o₁ : VarEnv} (F : Facts w (K.kill z) o₁) (hz : z < w)
    (hn : n < 2^63) (hv : o₁.lookup? (w + z) = some (word n)) (same : ∀ x < w, o₁.lookup? x = o.lookup? x)
    (hk : ∀ o₂, Facts w ((K.kill z).learn z false) o₂ → (∀ x < w, o₂.lookup? x = (o.bind z (.imm n)).lookup? x) →
      OmniEval t o₂ ks h k R) :
    OmniEval t o₁ ks h (.call z .obj "lean_native_rt_box" [w + z] k) R := by
  refine invoke (S.clear _ (by simp [shims])) hv (by rw [S.call]; exact S.word.box n hn h) (hk _ ?_ fun x hx => ?_)
  · have F' : Facts w (K.kill z) (o₁.bind z (.imm n)) := F.frame fun x hx =>
      ⟨lookup_ne hx.kill.2, lookup_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hz (Nat.le_add_right ..)))⟩
    exact F'.learn hz ⟨lookup_eq, (lookup_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hz (Nat.le_add_right ..)))).trans hv, hn⟩ nofun
  · exact bind_same (same x hx)

private theorem addOne_sim (S : Shims ext m t) {l : Loop} {x y z : VarId} {vs : List Val} {q : Post}
    (F : Facts l.w K o) (hz : z < l.w) (hy : ∃ n, IsNat l.w o y n) (h1 : o.lookup? y = some (.imm 1))
    (hlt : K.lt.any (·.1 == x) = true) (ha : [x, y].mapM o.lookup? = some vs) (hx : ext "lean_native_rt_nat_add" vs h q)
    (hk : ∀ r o₂, q r h → Facts l.w ((K.kill z).learn z false) o₂ →
      (∀ x < l.w, o₂.lookup? x = (o.bind z r).lookup? x) → OmniEval t o₂ ks h k R) :
    OmniEval t o ks h (addOne l z x y k) R := by
  obtain ⟨f, hf, fx⟩ := List.any_eq_true.mp hlt
  obtain ⟨i, n, hi, hn, lt⟩ := F.lt f hf
  rw [beq_iff_eq.mp fx] at hi
  obtain ⟨m, hm⟩ := hy
  obtain rfl : m = 1 := by have := hm.1.symm.trans h1; simpa using this
  have small : i + 1 < 2^63 := Nat.lt_of_le_of_lt lt hn.2.2
  rw [isNat_args hi hm ha] at hx
  refine .letOp (argVals := [word i, word 1]) (by simp [List.mapM_cons, hi.2.1, hm.2.1]) eval_add ?_
  refine boxed S (K := K) (o := o) ((F.kill z).slot (word (i + 1))) hz small lookup_eq
    (fun x hx => lookup_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right ..)))) fun o₂ F₂ ag => ?_
  exact hk _ _ ((S.word.add i 1 small h q).mp hx) F₂ ag

private theorem natWord_spec {l : Loop} {K' : Known} {g : Code → Code} {z : VarId} {ty : LNIRType} {f : String}
    {xs : List VarId} (hw : natWord l K z ty f xs = some (K', g)) : K'.back = (K.kill z).back ∧ f ∈ shims := by
  unfold natWord at hw
  split at hw
  · split at hw <;> cases hw
    rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c
    exact ⟨rfl, by simp [shims, c.1.2]⟩
  · split at hw
    · split at hw
      · cases hw; rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c
        exact ⟨rfl, by simp [shims, c.2]⟩
      split at hw
      · cases hw; rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c
        exact ⟨rfl, by simp [shims, c.2]⟩
      split at hw
      · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c
        split at hw <;> cases hw <;> exact ⟨rfl, by simp [shims, c.2]⟩
      split at hw <;> cases hw
      rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c
      exact ⟨rfl, by simp [shims, c.1.1.2]⟩
    · cases hw
  · cases hw

/-- The word form of a call has a run where the call has one, with the same result. -/
private theorem natWord_sim (S : Shims ext m t) {l : Loop} {K' : Known} {g : Code → Code} {z : VarId} {ty : LNIRType}
    {f : String} {xs : List VarId} {vs : List Val} {q : Post}
    (hw : natWord l K z ty f xs = some (K', g)) (F : Facts l.w K o) (hz : z < l.w)
    (ha : xs.mapM o.lookup? = some vs) (hx : ext f vs h q)
    (hk : ∀ r o₂, q r h → Facts l.w K' o₂ → (∀ x < l.w, o₂.lookup? x = (o.bind z r).lookup? x) → OmniEval t o₂ ks h k R) :
    OmniEval t o ks h (g k) R := by
  have tmp : ∀ (o : VarEnv) i v, ∀ x < l.w + l.w, (o.bind (l.w + l.w + i) v).lookup? x = o.lookup? x := fun o i v x hx =>
    lookup_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right ..)))
  have up : ∀ {x}, x < l.w → x < l.w + l.w := fun hx => Nat.lt_of_lt_of_le hx (Nat.le_add_right ..)
  have ge : ∀ i, l.w + l.w ≤ l.w + l.w + i := fun i => Nat.le_add_right ..
  unfold natWord at hw
  split at hw
  · split at hw <;> cases hw
    rename_i x c; simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨⟨_, rfl⟩, c⟩ := c
    obtain ⟨n, hn⟩ := F.small _ (mem_of c)
    rw [isNat_arg hn ha] at hx
    exact .letOp (argVals := [word n]) (by simp [List.mapM_cons, hn.2.1]) rfl
      (hk _ _ ((S.nat.cast n hn.2.2 h q).mp hx) (F.bind hz _) fun _ _ => rfl)
  · rename_i x y
    split at hw
    case isFalse => cases hw
    rename_i c; simp only [Bool.and_eq_true] at c
    have cx := c.1
    obtain ⟨n, hn⟩ := F.small _ (mem_of c.1)
    obtain ⟨a, hy⟩ := F.small _ (mem_of c.2)
    have args : [l.w + x, l.w + y].mapM o.lookup? = some [word n, word a] := by
      simp [List.mapM_cons, hn.2.1, hy.2.1]
    have hxw := F.below x (.inl (mem_of c.1))
    have hyw := F.below y (.inl (mem_of c.2))
    split at hw
    · cases hw
      rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c
      obtain ⟨_, rfl⟩ := c
      rw [isNat_args hn hy ha] at hx
      refine .letOp args (eval_ult hn.2.2 hy.2.2) (.letOp (argVals := [bit .i1 (n < a)])
        (by simp [List.mapM_cons, lookup_eq]) eval_zext (hk (bit .i8 (n < a)) _ ((S.word.lt n a hn.2.2 hy.2.2 h q).mp hx) ?_ ?_))
      · have F₁ := (F.temp (z := l.n) (bit .i1 (n < a)) (Nat.le_refl _)).bind hz (bit .i8 (n < a))
        split
        · exact F₁
        rename_i ne
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at ne
        have nat : ∀ u v, IsNat l.w o u v → u < l.w → z ≠ u →
            IsNat l.w ((o.bind l.n (bit .i1 (n < a))).bind z (bit .i8 (n < a))) u v := fun u v hu hw ne =>
          ⟨((lookup_ne (Ne.symm ne)).trans (tmp o 0 _ _ (up hw))).trans hu.1,
            ((lookup_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hz (Nat.le_add_right ..)))).trans
              (tmp o 0 _ _ (Nat.add_lt_add_left hw _))).trans hu.2.1, hu.2.2⟩
        refine ⟨fun u hu => ?_, F₁.small, F₁.one, fun f hf => ?_, F₁.lt, F₁.le⟩
        · rcases hu with hu | hu | ⟨f, hf, hu⟩ | hu
          · exact F₁.below u (.inl hu)
          · exact F₁.below u (.inr (.inl hu))
          · rcases List.mem_cons.mp hf with rfl | hf
            · rcases hu with rfl | rfl | rfl <;> assumption
            · exact F₁.below u (.inr (.inr (.inl ⟨f, hf, hu⟩)))
          · exact F₁.below u (.inr (.inr (.inr hu)))
        · rcases List.mem_cons.mp hf with rfl | hf
          · exact ⟨n, a, nat _ _ hn hxw ne.1, nat _ _ hy hyw ne.2, lookup_eq⟩
          · exact F₁.flag f hf
      · intro u hu
        exact bind_same (tmp o 0 _ u (up hu))
    split at hw
    · cases hw
      rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c
      obtain ⟨_, rfl⟩ := c
      rw [isNat_args hn hy ha] at hx
      refine .letOp args (eval_eq hn.2.2 hy.2.2) (.letOp (argVals := [bit .i1 (n = a)])
        (by simp [List.mapM_cons, lookup_eq]) eval_zext (hk (bit .i8 (n = a)) _ ((S.nat.eq n a hn.2.2 hy.2.2 h q).mp hx)
          ((F.temp (z := l.n) _ (Nat.le_refl _)).bind hz _) fun u hu => ?_))
      exact bind_same (tmp o 0 _ u (up hu))
    split at hw
    · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c
      obtain ⟨_, rfl⟩ := c
      rw [isNat_args hn hy ha] at hx
      have run := (S.nat.sub n a hn.2.2 hy.2.2 h q).mp hx
      have last : ∀ o₂, Facts l.w ((K.kill z).learn z false) o₂ →
          (∀ x < l.w, o₂.lookup? x = (o.bind z (.imm (n - a))).lookup? x) → OmniEval t o₂ ks h k R ∨ K' ≠ K.minus z x :=
        fun o₂ F₂ ag => Classical.or_iff_not_imp_right.mpr fun eq => hk _ _ run (Classical.not_not.mp eq ▸
          F₂.minus (mem_of cx) ((ag z hz).trans lookup_eq) fun ne =>
            ((ag x hxw).trans (lookup_ne (Ne.symm ne))).trans hn.1) ag
      have small := Nat.lt_of_le_of_lt (Nat.sub_le n a) hn.2.2
      split at hw
      · rename_i known
        cases hw
        have le : a ≤ n := by
          rcases Bool.or_eq_true _ _ ▸ known with hm | hm
          · obtain ⟨i, m, hi, hm, le⟩ := F.le _ (List.contains_iff_mem.mp hm)
            obtain rfl : i = a := by simpa using hi.1.symm.trans hy.1
            obtain rfl : m = n := by simpa using hm.1.symm.trans hn.1
            exact le
          · obtain ⟨i, m, hi, hm, lt⟩ := F.lt _ (List.contains_iff_mem.mp hm)
            obtain rfl : i = a := by simpa using hi.1.symm.trans hy.1
            obtain rfl : m = n := by simpa using hm.1.symm.trans hn.1
            exact Nat.le_of_lt lt
        refine .letOp args (eval_sub_le le hn.2.2) (boxed S (o := o) (n := n - a) ((F.kill z).slot _) hz small lookup_eq
          (fun u hu => lookup_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hu (Nat.le_add_right ..)))) fun o₂ F₂ ag =>
            (last o₂ F₂ ag).resolve_right fun ne => ne rfl)
      cases hw
      have l1 : l.n ≠ l.n + 1 := by omega
      have l2 : l.n ≠ l.n + 2 := by omega
      have l3 : l.n + 1 ≠ l.n + 2 := by omega
      refine .letOp args (eval_ult hn.2.2 hy.2.2) (.letOp (argVals := [word n, word a]) ?_ eval_sub
        (.letLit (.letOp (argVals := [bit .i1 (n < a), word 0, _]) ?_ (eval_select (n := n) (a := a) hn.2.2) ?_)))
      · rw [← args]
        exact WordPeepholeSim.mapM_congr fun u hu => tmp o 0 _ u (by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact Nat.add_lt_add_left hxw _
          · rw [List.mem_singleton.mp hu]; exact Nat.add_lt_add_left hyw _)
      · simp only [List.mapM_cons, List.mapM_nil, lookup_eq, lookup_ne l1, lookup_ne l2, lookup_ne l3]; rfl
      · refine boxed S (o := o) (n := n - a) (Facts.slot ((((F.kill z).temp _ (ge 0)).temp _ (ge 1)).temp _ (ge 2)) _) hz
          small lookup_eq (fun u hu => ?_) fun o₂ F₂ ag => (last o₂ F₂ ag).resolve_right fun ne => ne rfl
        rw [lookup_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hu (Nat.le_add_right ..)))]
        exact ((tmp _ 2 _ u (up hu)).trans (tmp _ 1 _ u (up hu))).trans (tmp _ 0 _ u (up hu))
    split at hw <;> cases hw
    rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨⟨⟨_, rfl⟩, c1⟩, c2⟩ := c
    exact addOne_sim S F hz ⟨a, hy⟩ (F.one _ (mem_of c1)) c2 ha hx hk
  · cases hw

private theorem stepAt_spec {l : Loop} {x y : VarId} {ty : LNIRType} {f : String} {xs : List VarId} {k : Code}
    (hs : stepAt l K ty f xs k = some (x, y)) :
    f = "lean_native_rt_nat_add" ∧ xs = [x, y] ∧ x ∈ K.small ∧ y ∈ K.small ∧ K.lt.any (·.1 == x) = true := by
  unfold stepAt at hs
  split at hs
  · split at hs <;> cases hs
    rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c
    exact ⟨c.1.1.1.1.1.2, rfl, mem_of c.1.1.1.1.2, mem_of c.1.1.1.2, c.1.2⟩
  · cases hs

private theorem testOne_sim {l : Loop} {y : VarId} {yes no : Code} (F : Facts l.w K o) (hy : y ∈ K.small)
    (hyes : ∀ o₂, Facts l.w K o₂ → (∀ x < l.w, o₂.lookup? x = o.lookup? x) → o₂.lookup? y = some (.imm 1) →
      OmniEval t o₂ ks h yes R)
    (hno : ∀ o₂, Facts l.w K o₂ → (∀ x < l.w, o₂.lookup? x = o.lookup? x) → OmniEval t o₂ ks h no R) :
    OmniEval t o ks h (testOne l y yes no) R := by
  obtain ⟨n, hn⟩ := F.small y hy
  have hyw := F.below y (.inl hy)
  have ne : ∀ {x}, x < l.w + l.w → x ≠ l.n := fun hx => Nat.ne_of_lt hx
  have ne1 : ∀ {x}, x < l.w + l.w → x ≠ l.n + 1 := fun hx => Nat.ne_of_lt (Nat.lt_succ_of_lt hx)
  have same : ∀ p, ∀ x < l.w, ((o.bind l.n (word 1)).bind (l.n + 1) p).lookup? x = o.lookup? x := fun p x hx =>
    have hx := Nat.lt_of_lt_of_le hx (Nat.le_add_right l.w l.w)
    (lookup_ne (ne1 hx)).trans (lookup_ne (ne hx))
  have F₂ : ∀ p, Facts l.w K ((o.bind l.n (word 1)).bind (l.n + 1) p) := fun p =>
    (F.temp (z := l.n) _ (Nat.le_refl _)).temp p (Nat.le_succ _)
  refine .letLit (.letOp (argVals := [word n, word 1]) ?_ (eval_eq hn.2.2 (by decide)) ?_)
  · simp only [List.mapM_cons, List.mapM_nil, lookup_ne (ne (Nat.add_lt_add_left hyw l.w)), hn.2.1]
    rw [show (o.bind l.n (evalLit (.word .i64 1))).lookup? l.n = some (word 1) from lookup_eq]; rfl
  · by_cases one : n = 1
    · subst one
      exact .cases (scrutVal := .word .i1 1) lookup_eq rfl (hyes _ (F₂ _) (same _) ((same _ y hyw).trans hn.1))
    · refine .cases (scrutVal := .word .i1 0) (by rw [lookup_eq, bit, ite_eq_right one]) rfl (hno _ (F₂ _) (same _))

private theorem addStep_sim (S : Shims ext m t) {l : Loop} {x y z : VarId} {vs : List Val} {q : Post} {no : Code}
    (F : Facts l.w K o) (hz : z < l.w) (hx : x ∈ K.small) (hy : y ∈ K.small)
    (ha : [x, y].mapM o.lookup? = some vs) (he : ext "lean_native_rt_nat_add" vs h q)
    (hk : ∀ r o₂, q r h → Facts l.w ((K.kill z).learn z false) o₂ →
      (∀ x < l.w, o₂.lookup? x = (o.bind z r).lookup? x) → OmniEval t o₂ ks h k R)
    (hno : ∀ o₂, (∀ x < l.w, o₂.lookup? x = o.lookup? x) → OmniEval t o₂ ks h no R) :
    OmniEval t o ks h (addStep l z x y k no) R := by
  obtain ⟨i, hi⟩ := F.small x hx
  obtain ⟨j, hj⟩ := F.small y hy
  rw [isNat_args hi hj ha] at he
  have wide : i + j < 2^64 := Nat.lt_of_lt_of_le (Nat.add_lt_add hi.2.2 hj.2.2) (by decide)
  have hzn : l.w + z < l.w + l.w := Nat.add_lt_add_left hz l.w
  have ne : ∀ {x}, x < l.w + l.w → x ≠ l.n := fun hx => Nat.ne_of_lt hx
  have ne1 : ∀ {x}, x < l.w + l.w → x ≠ l.n + 1 := fun hx => Nat.ne_of_lt (Nat.lt_succ_of_lt hx)
  let o₁ := (o.bind (l.w + z) (word (i + j))).bind l.n (word (2^63))
  have same : ∀ p, ∀ x < l.w, (o₁.bind (l.n + 1) p).lookup? x = o.lookup? x := fun p x hx =>
    have hx' := Nat.lt_of_lt_of_le hx (Nat.le_add_right l.w l.w)
    (lookup_ne (ne1 hx')).trans ((lookup_ne (ne hx')).trans
      (lookup_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right ..)))))
  have sum : o₁.lookup? (l.w + z) = some (word (i + j)) := (lookup_ne (ne hzn)).trans lookup_eq
  refine .letOp (argVals := [word i, word j]) (by simp [List.mapM_cons, hi.2.1, hj.2.1]) eval_add
    (.letLit ?_)
  rw [show evalLit (.word .i64 (BitVec.ofNat 64 (2^63))) = word (2^63) by simp [evalLit, i64_clamp, word]]
  refine .letOp (env := o₁) (argVals := [word (i + j), word (2^63)]) ?_ (eval_ult' wide (by decide)) ?_
  · simp only [List.mapM_cons, List.mapM_nil, sum]
    rw [show o₁.lookup? l.n = some (word (2^63)) from lookup_eq]; rfl
  · by_cases lt : i + j < 2^63
    · refine .cases (scrutVal := .word .i1 1) (by rw [lookup_eq, bit, ite_eq_left lt]) rfl ?_
      have F₁ : ∀ p, Facts l.w (K.kill z) (o₁.bind (l.n + 1) p) := fun p =>
        (((F.kill z).slot (word (i + j))).temp (z := l.n) _ (Nat.le_refl _)).temp p (Nat.le_succ _)
      refine boxed S (K := K) (o := o) (F₁ _) hz lt ((lookup_ne (ne1 hzn)).trans sum) (same _) fun o₂ F₂ ag => ?_
      exact hk _ _ ((S.word.add i j lt h q).mp he) F₂ ag
    · exact .cases (scrutVal := .word .i1 0) (by rw [lookup_eq, bit, ite_eq_right lt]) rfl (hno _ (same _))

/-! ### The loop head -/

def slot (w : Nat) (q : Bool × Param) : VarId := if q.1 then w + q.2.id else q.2.id

/-- The loop parameters hold the source arguments. -/
def Holds (w : Nat) (o : VarEnv) : List (Bool × Param) → List Val → Prop
  | [], [] => True
  | q :: r, v :: vs => (o.lookup? (slot w q) = some (if q.1 then raw v else v) ∧
      (q.1 = true → isSmall v = true)) ∧ Holds w o r vs
  | _, _ => False

private theorem Holds.congr {w : Nat} : ∀ {mp : List (Bool × Param)} {vs : List Val},
    (∀ q ∈ mp, o.lookup? (slot w q) = e.lookup? (slot w q)) → Holds w e mp vs → Holds w o mp vs
  | [], [], _, _ => trivial
  | q :: _, _ :: _, a, hh => ⟨⟨(a q (List.mem_cons_self ..)).trans hh.1.1, hh.1.2⟩,
      Holds.congr (fun q hq => a q (List.mem_cons_of_mem _ hq)) hh.2⟩
  | [], _ :: _, _, hh | _ :: _, [], _, hh => hh

private theorem words_bind {w : Nat} : ∀ {mp : List (Bool × Param)} {vs ws : List Val} {o : VarEnv},
    pass ((mp.map (·.1)).zip vs) = some ws → vs.length = mp.length → (mp.map (slot w)).Nodup →
    ∃ o', bindParamList (words w mp) ws o = some o' ∧ Holds w o' mp vs ∧
      ∀ x, x ∉ mp.map (slot w) → o'.lookup? x = o.lookup? x
  | [], [], ws, o, hp, _, _ => by cases hp; exact ⟨o, rfl, trivial, fun _ _ => rfl⟩
  | [], _ :: _, _, _, _, hl, _ | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | (m, p) :: r, v :: vs, ws, o, hp, hl, nd => by
    simp only [List.map_cons, List.nodup_cons] at nd
    have step : ∃ us, pass ((r.map (·.1)).zip vs) = some us ∧
        ws = (if m then raw v else v) :: us ∧ (m = true → isSmall v = true) := by
      cases m with
      | false =>
        obtain ⟨us, h, rfl⟩ := Option.map_eq_some_iff.mp (show (pass ((r.map (·.1)).zip vs)).map (v :: ·) = _ from hp)
        exact ⟨us, h, rfl, nofun⟩
      | true =>
        change (if isSmall v then (pass ((r.map (·.1)).zip vs)).map (raw v :: ·) else none) = _ at hp
        split at hp
        · rename_i hs
          obtain ⟨us, h, rfl⟩ := Option.map_eq_some_iff.mp hp
          exact ⟨us, h, rfl, fun _ => hs⟩
        · cases hp
    obtain ⟨us, hu, rfl, hs⟩ := step
    obtain ⟨o', hb, hh, fr⟩ := words_bind (o := o.bind (slot w (m, p)) (if m then raw v else v)) hu
      (Nat.succ.inj hl) nd.2
    refine ⟨o', ?_, ⟨⟨(fr _ nd.1).trans lookup_eq, hs⟩, hh⟩, ?_⟩
    · cases m <;> exact hb
    · intro x hx
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      exact (fr x hx.2).trans (lookup_ne hx.1)

private theorem rebox_sim (S : Shims ext m t) {w : Nat} :
    ∀ {mp : List (Bool × Param)} {vs : List Val} {o : VarEnv}, Holds w o mp vs →
    (mp.map (·.2.id)).Nodup → (∀ q ∈ mp, q.2.id < w) →
    (∀ o', (∀ q ∈ (mp.map (·.2.id)).zip vs, o'.lookup? q.1 = some q.2) →
      (∀ x, x ∉ mp.map (·.2.id) → o'.lookup? x = o.lookup? x) → OmniEval t o' js h b R) →
    OmniEval t o js h (rebox w b mp) R
  | [], [], o, _, _, _, fin => fin o (by simp) (fun _ _ => rfl)
  | [], _ :: _, _, hh, _, _, _ | _ :: _, [], _, hh, _, _, _ => hh.elim
  | (m, p) :: r, v :: vs, o, hh, nd, lt, fin => by
    simp only [List.map_cons, List.nodup_cons] at nd
    have lp : p.id < w := lt (m, p) (List.mem_cons_self ..)
    have lr : ∀ q ∈ r, q.2.id < w := fun q hq => lt q (List.mem_cons_of_mem _ hq)
    have done : ∀ o₁ : VarEnv, o₁.lookup? p.id = some v → (∀ x, x ≠ p.id → o₁.lookup? x = o.lookup? x) →
        Holds w o₁ r vs → OmniEval t o₁ js h (rebox w b r) R := by
      intro o₁ hv same hr
      refine rebox_sim S hr nd.2 lr fun o' full fr => fin o' ?_ ?_
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact (fr _ nd.1).trans hv
        · exact full q hq
      · intro x hn
        simp only [List.map_cons, List.mem_cons, not_or] at hn
        exact (fr x hn.2).trans (same x hn.1)
    cases m with
    | false => exact done o hh.1.1 (fun _ _ => rfl) hh.2
    | true =>
      have hs := hh.1.2 rfl
      cases v <;> simp only [NatCountdownSpecProofs.small, decide_eq_true_eq] at hs <;> try contradiction
      refine invoke (S.clear _ (by simp [shims])) hh.1.1 (by rw [S.call]; exact S.word.box _ hs h) ?_
      refine done _ lookup_eq (fun x hx => lookup_ne hx) (hh.2.congr fun q hq => lookup_ne ?_)
      intro eq
      cases hq1 : q.1 with
      | false =>
        simp only [slot, hq1] at eq
        exact nd.1 (eq ▸ List.mem_map_of_mem (f := fun q : Bool × Param => q.2.id) hq)
      | true =>
        simp only [slot, hq1, ite_true] at eq
        exact absurd lp (by rw [← eq]; exact Nat.not_lt.mpr (Nat.le_add_right ..))

private theorem bind_source : ∀ {ps : List Param} {vs : List Val} {e r : VarEnv},
    bindParamList ps vs e = some r → vs.length = ps.length ∧ ∀ x v, r.lookup? x = some v →
      (x, v) ∈ (ps.map (·.id)).zip vs ∨ (x ∉ ps.map (·.id) ∧ e.lookup? x = some v)
  | [], [], _, _, hb => by cases hb; exact ⟨rfl, fun x v hx => .inr ⟨by simp, hx⟩⟩
  | [], _ :: _, _, _, hb | _ :: _, [], _, _, hb => by simp [bindParamList] at hb
  | p :: ps, v :: vs, e, r, hb => by
    obtain ⟨hl, hx⟩ := bind_source (ps := ps) (vs := vs) hb
    refine ⟨congrArg (· + 1) hl, fun x u hu => ?_⟩
    rcases hx x u hu with h | ⟨hn, h⟩
    · exact .inl (List.mem_cons_of_mem _ h)
    · by_cases eq : x = p.id
      · subst eq; rw [lookup_eq] at h; cases h; exact .inl (List.mem_cons_self ..)
      · rw [lookup_ne eq] at h
        exact .inr ⟨by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨eq, hn⟩, h⟩

/-! ### Contexts -/

structure Ctx where
  d : Decl
  cap : VarEnv

abbrev get (js : JPEnv) (i : JoinPointId) := js.find? (fun r => r.id == i)

def first (d : Decl) (e : VarEnv) : JPEntry := .mk (orig d) d.params e [] d.body
def loop (d : Decl) (e : VarEnv) : JPEntry :=
  .mk (loopOf d).j (words (bound d) (marked d)) e [first d e] (head d)

def In : Option Ctx → Nat → Prop
  | none, _ => True
  | some C, x => x < bound C.d
def InJ : Option Ctx → Nat → Prop
  | none, _ => True
  | some C, i => i < orig C.d
def Ok (C : Option Ctx) (c : Code) : Prop := In C c.maxVar ∧ InJ C c.maxJp
def tr : Option Ctx → Known → Code → Code
  | none, _, c => c
  | some C, K, c => tails (loopOf C.d) K c
def Has : Option Ctx → JPEnv → Prop
  | none, _ => True
  | some C, ks => get ks (loopOf C.d).j = some (loop C.d C.cap) ∧ get ks (orig C.d) = some (first C.d C.cap)
def Good (m : Module) : Option Ctx → Prop
  | none => True
  | some C => m.decls.find? (·.name == C.d.name) = some C.d ∧ fires C.d = true
def Sub (C : Option Ctx) (e o : VarEnv) : Prop :=
  ∀ x, In C x → ∀ v, e.lookup? x = some v → o.lookup? x = some v

/-- While `K.back` holds the parameters, the original body can still take over this turn. -/
def Back (t : ProgEnv) (C : Ctx) (K : Known) (o : VarEnv) (h : Heap) (Q : Post) : Prop :=
  ∀ ps, K.back = some ps → (∀ x ∈ ps, x < bound C.d) ∧ ∀ o' ks, (∀ x ∈ ps, o'.lookup? x = o.lookup? x) →
    Has (some C) ks → OmniEval t o' ks h (.jmp (orig C.d) ps) Q
def Inv (t : ProgEnv) (C : Option Ctx) (K : Known) (o : VarEnv) (h : Heap) (Q : Post) : Prop :=
  ∀ D, C = some D → Facts (bound D.d) K o ∧ Back t D K o h Q

private theorem men_kills {x : VarId} : ∀ {l : List VarId} {K : Known}, Men (l.foldl Known.kill K) x → Men K x ∧ x ∉ l
  | [], _, hx => ⟨hx, nofun⟩
  | z :: l, K, hx => by
    obtain ⟨a, b⟩ := men_kills (l := l) hx
    exact ⟨a.kill.1, fun hm => (List.mem_cons.mp hm).elim a.kill.2 b⟩

private theorem back_kill {z : VarId} {ps : List VarId} (hb : (K.kill z).back = some ps) : K.back = some ps ∧ z ∉ ps := by
  obtain ⟨a, b⟩ := Option.filter_eq_some_iff.mp hb
  exact ⟨a, by simpa using b⟩

private theorem back_kills {ps : List VarId} : ∀ {l : List VarId} {K : Known}, (l.foldl Known.kill K).back = some ps →
    K.back = some ps ∧ ∀ z ∈ l, z ∉ ps
  | [], _, hb => ⟨hb, nofun⟩
  | z :: l, K, hb => by
    obtain ⟨a, b⟩ := back_kills (l := l) hb
    exact ⟨(back_kill a).1, fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq ▸ (back_kill a).2) (b y)⟩

private theorem Facts.kills {o' : VarEnv} {l : List VarId} (F : Facts w K o) (hl : ∀ x ∈ l, x < w)
    (same : ∀ y, y ∉ l → o'.lookup? y = o.lookup? y) : Facts w (l.foldl Known.kill K) o' := by
  have F' : ∀ (l : List VarId) (K : Known), Facts w K o → Facts w (l.foldl Known.kill K) o := by
    intro l; induction l with
    | nil => exact fun _ F => F
    | cons z l ih => exact fun K F => ih _ (F.kill z)
  exact (F' l K F).frame fun x hx => ⟨same x (men_kills hx).2,
    same _ fun hm => Nat.not_lt.mpr (Nat.le_add_right ..) (hl _ hm)⟩

private theorem Inv.kills {C : Option Ctx} {Q : Post} {o' : VarEnv} {l : List VarId} (I : Inv t C K o h Q)
    (hl : ∀ x ∈ l, In C x) (same : ∀ y, y ∉ l → o'.lookup? y = o.lookup? y) :
    Inv t C (l.foldl Known.kill K) o' h Q := by
  rintro D rfl
  obtain ⟨F, B⟩ := I D rfl
  refine ⟨F.kills hl same, fun ps hb => ?_⟩
  obtain ⟨hb, off⟩ := back_kills hb
  obtain ⟨lt, run⟩ := B ps hb
  exact ⟨lt, fun o₂ ks ag hh => run o₂ ks (fun x hx => (ag x hx).trans (same x fun hm => off x hm hx)) hh⟩

private theorem Inv.bind {C : Option Ctx} {Q : Post} {z : VarId} (I : Inv t C K o h Q) (hz : In C z) (v : Val) :
    Inv t C (K.kill z) (o.bind z v) h Q :=
  I.kills (l := [z]) (fun _ hx => List.mem_singleton.mp hx ▸ hz) fun _ hy => lookup_ne fun eq => hy (eq ▸ List.mem_singleton_self _)

private theorem Inv.go {C : Option Ctx} {Q R : Post} {h' : Heap} (I : Inv t C K o h Q) : Inv t C K.go o h' R :=
  fun D eq => ⟨(I D eq).1.go, nofun⟩

private theorem Inv.move {D : Ctx} {Q : Post} {K' : Known} {o' : VarEnv} (I : Inv t (some D) K o h Q)
    (F : Facts (bound D.d) K' o') (hb : K'.back = K.back) (same : ∀ x < bound D.d, o'.lookup? x = o.lookup? x) :
    Inv t (some D) K' o' h Q := by
  intro D' eq
  cases eq
  refine ⟨F, fun ps hp => ?_⟩
  obtain ⟨lt, run⟩ := (I _ rfl).2 ps (hb ▸ hp)
  exact ⟨lt, fun o₂ ks ag hh => run o₂ ks (fun x hx => (ag x hx).trans (same x (lt x hx))) hh⟩

private theorem Inv.empty {C : Option Ctx} {Q : Post} {b : Bool} : Inv t C { out := b } o h Q := by
  refine fun _ _ => ⟨⟨fun _ hx => ?_, nofun, nofun, nofun, nofun, nofun⟩, nofun⟩
  rcases hx with h | h | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h

private theorem Inv.on {C : Option Ctx} {Q : Post} {x : VarId} (I : Inv t C K o h Q)
    (hx : ∀ p [Decidable p], o.lookup? x = some (bit .i8 p) → p) : Inv t C (K.on x) o h Q :=
  fun D eq => ⟨(I D eq).1.on hx, (I D eq).2⟩

inductive JR (C : Option Ctx) : JPEntry → JPEntry → Prop
  | mk {i : JoinPointId} {ps : List Param} {e o : VarEnv} {js ks : JPEnv} {b : Code} {K : Known} :
    Ok C b → Sub C e o → Has C ks → (∀ i r, get js i = some r → get ks i ≠ none) →
    (∀ i r r', get js i = some r → get ks i = some r' → JR C r r') → K.back = none →
    (∀ vs o', bindParamList ps vs o = some o' → ∀ D, C = some D → Facts (bound D.d) K o') →
    JR C (.mk i ps e js b) (.mk i ps o ks (tr C K b))

structure Js (C : Option Ctx) (js ks : JPEnv) : Prop where
  has : Has C ks
  dom : ∀ i r, get js i = some r → get ks i ≠ none
  rel : ∀ i r r', get js i = some r → get ks i = some r' → JR C r r'

private theorem get_push (r : JPEntry) (i : JoinPointId) :
    get (r :: js.filter (fun s => s.id != r.id)) i = if r.id = i then some r else get js i := by
  unfold get
  rw [List.find?_cons]
  by_cases eq : r.id = i
  · simp [eq]
  · rw [ite_eq_right eq, show (r.id == i) = false from beq_eq_false_iff_ne.mpr eq]
    simp only [List.find?_filter]
    congr 1; funext s
    by_cases hs : s.id = i
    · simp [hs, Ne.symm eq]
    · simp [hs]

variable {C : Option Ctx}

private theorem Js.nil (hh : Has C ks) : Js C [] ks := ⟨hh, nofun, nofun⟩

private theorem Js.push {i : JoinPointId} {ps : List Param} {c' : Code} {js' ks' : JPEnv} (a : Js C js ks)
    (hi : InJ C i) (r : JR C (.mk i ps e js' b) (.mk i ps o ks' c')) :
    Js C (.mk i ps e js' b :: js.filter (fun s => s.id != i)) (.mk i ps o ks' c' :: ks.filter (fun s => s.id != i)) := by
  have g1 : ∀ k, get (.mk i ps e js' b :: js.filter (fun s => s.id != i)) k =
      if i = k then some (.mk i ps e js' b) else get js k := fun k => get_push _ k
  have g2 : ∀ k, get (.mk i ps o ks' c' :: ks.filter (fun s => s.id != i)) k =
      if i = k then some (.mk i ps o ks' c') else get ks k := fun k => get_push _ k
  refine ⟨?_, ?_, ?_⟩
  · cases C with
    | none => trivial
    | some C =>
      exact ⟨(g2 _).trans ((ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_lt hi))).trans a.has.1),
        (g2 _).trans ((ite_eq_right (Nat.ne_of_lt hi)).trans a.has.2)⟩
  · intro k s hs
    rw [g1] at hs; rw [g2]
    split at hs
    · simp [*]
    · simp only [*, ite_false]; exact a.dom k s hs
  · intro k s s' hs hs'
    rw [g1] at hs; rw [g2] at hs'
    split at hs
    · rename_i eq; subst eq; simp only [ite_true] at hs'; cases hs; cases hs'; exact r
    · simp only [*, ite_false] at hs'; exact a.rel k s s' hs hs'

private theorem Sub.bind (a : Sub C e o) (x : VarId) (v : Val) : Sub C (e.bind x v) (o.bind x v) := by
  intro y hy w hw
  rw [lookup_bind] at hw ⊢
  split at hw <;> simp_all only [ite_true, ite_false]
  exact a y hy w hw

private theorem Sub.foldl : ∀ (l : List (VarId × Val)) {e o : VarEnv}, Sub C e o →
    Sub C (l.foldl (fun e (x, v) => e.bind x v) e) (l.foldl (fun e (x, v) => e.bind x v) o)
  | [], _, _, a => a
  | (x, v) :: r, _, _, a => Sub.foldl r (a.bind x v)

private theorem Sub.params : ∀ {ps : List Param} {vs : List Val} {e o r : VarEnv}, Sub C e o →
    bindParamList ps vs e = some r → ∃ r', bindParamList ps vs o = some r' ∧ Sub C r r'
  | [], [], _, o, _, a, hb => by cases hb; exact ⟨o, rfl, a⟩
  | p :: ps, v :: vs, _, _, _, a, hb => Sub.params (ps := ps) (vs := vs) (a.bind p.id v) hb
  | [], _ :: _, _, _, _, _, hb | _ :: _, [], _, _, _, _, hb => by simp [bindParamList] at hb

private theorem mapM_imp {α β : Type} {f g : α → Option β} : ∀ {xs : List α} {vs : List β},
    (∀ x ∈ xs, ∀ v, f x = some v → g x = some v) → xs.mapM f = some vs → xs.mapM g = some vs
  | [], _, _, hm => hm
  | x :: xs, vs, a, hm => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm ⊢
    obtain ⟨v, hv, us, hu, eq⟩ := hm
    exact ⟨v, a x (List.mem_cons_self ..) v hv, us,
      mapM_imp (fun y hy => a y (List.mem_cons_of_mem _ hy)) hu, eq⟩

private theorem Sub.args {xs : List VarId} {vs : List Val} (a : Sub C e o) (hx : ∀ x ∈ xs, In C x)
    (hm : xs.mapM e.lookup? = some vs) : xs.mapM o.lookup? = some vs :=
  mapM_imp (fun x h v hv => a x (hx x h) v hv) hm

private theorem Sub.scalars {ss : List (VarId × ScalarTy)} {vs : List (ScalarTy × BitVec 64)}
    (a : Sub C e o) (hx : ∀ x ∈ ss, In C x.1)
    (hm : ss.mapM (fun (x, s) => do
      match ← e.lookup? x with
      | .word s' bv => if s == s' then some (s, s.clamp bv) else none
      | _ => none) = some vs) :
    ss.mapM (fun (x, s) => do
      match ← o.lookup? x with
      | .word s' bv => if s == s' then some (s, s.clamp bv) else none
      | _ => none) = some vs := by
  refine mapM_imp (fun x h v hv => ?_) hm
  obtain ⟨x, s⟩ := x
  cases hl : e.lookup? x with
  | none => simp [hl] at hv
  | some u => simpa [hl, a x (hx _ h) u hl] using hv

private theorem Sub.guard (a : Sub C e o) : ∀ {g : GuardCond} {r : Bool}, (∀ x ∈ g.readVars, In C x) →
    evalGuard g e h = some r → evalGuard g o h = some r
  | .constBool _, _, _, hg => hg
  | .varTrue x, _, hx, hg | .nonZero _ x, _, hx, hg | .hasTag x _, _, hx, hg | .isUniqueObj x, _, hx, hg => by
    cases hl : e.lookup? x with
    | none => simp [evalGuard, hl] at hg
    | some u => simpa [evalGuard, hl, a x (hx x (by simp [GuardCond.readVars])) u hl] using hg
  | .wordEq _ x y, _, hx, hg | .wordUlt _ x y, _, hx, hg | .ptrDisjoint x y, _, hx, hg => by
    cases hl : e.lookup? x with
    | none => simp [evalGuard, hl] at hg
    | some u =>
      cases hr : e.lookup? y with
      | none => simp [evalGuard, hl, hr] at hg
      | some v =>
        have hl' := a x (hx x (by simp [GuardCond.readVars])) u hl
        have hr' := a y (hx y (by simp [GuardCond.readVars])) v hr
        simpa [evalGuard, hl, hr, hl', hr'] using hg
  | .conj f g, _, hx, hg => by
    simp only [evalGuard, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg ⊢
    obtain ⟨p, hp, q, hq, eq⟩ := hg
    exact ⟨p, a.guard (fun x h => hx x (by simp [GuardCond.readVars, h])) hp, q,
      a.guard (fun x h => hx x (by simp [GuardCond.readVars, h])) hq, eq⟩

private theorem In.le {x y : Nat} (h : x ≤ y) (a : In C y) : In C x := by
  cases C with
  | none => trivial
  | some C => exact Nat.lt_of_le_of_lt h a

private theorem InJ.le {x y : Nat} (h : x ≤ y) (a : InJ C y) : InJ C x := by
  cases C with
  | none => trivial
  | some C => exact Nat.lt_of_le_of_lt h a

private theorem Ok.le (a : Ok C c) (hv : b.maxVar ≤ c.maxVar) (hj : b.maxJp ≤ c.maxJp) : Ok C b :=
  ⟨a.1.le hv, a.2.le hj⟩

private theorem Ok.cases {x : VarId} {as : List (Alt Code)} {df : Option Code} (a : Ok C (.cases x as df)) :
    In C x ∧ In C (Code.maxVarAltList as) ∧ InJ C (Code.maxJpAltList as) ∧ ∀ c, df = some c → Ok C c := by
  obtain ⟨hv, hj⟩ := a
  cases df <;> simp only [Code.maxVar, Code.maxJp] at hv hj
  · exact ⟨hv.le (by omega), hv.le (by omega), hj.le (by omega), nofun⟩
  · exact ⟨hv.le (by omega), hv.le (by omega), hj.le (by omega),
      fun c eq => by cases eq; exact ⟨hv.le (by omega), hj.le (by omega)⟩⟩

def trAlts : Option Ctx → Known → VarId → List (Alt Code) → List (Alt Code)
  | none, _, _, as => as
  | some C, K, x, as => tailsAlts (loopOf C.d) K x as
def trOpt : Option Ctx → Known → Option Code → Option Code
  | none, _, as => as
  | some C, K, as => tailsOpt (loopOf C.d) K as

private theorem foldl_frame {y : VarId} : ∀ {l : List (VarId × Val)} {o : VarEnv}, y ∉ l.map (·.1) →
    (l.foldl (fun e (x, v) => e.bind x v) o).lookup? y = o.lookup? y
  | [], _, _ => rfl
  | (x, v) :: r, o, hy => by
    simp only [List.map_cons, List.mem_cons, not_or] at hy
    exact (foldl_frame (l := r) hy.2).trans (lookup_ne hy.1)

private theorem zip_fst {xs : List VarId} {vs : List Val} {y : VarId} (hy : y ∉ xs) : y ∉ (xs.zip vs).map (·.1) := by
  intro hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  exact hy (List.of_mem_zip hq).1

private theorem isFlag_eq {b : BitVec 64} {l : Lit} (h : isFlag b l = true) : l = .word .i8 b := by
  unfold isFlag at h
  split at h
  · rw [beq_iff_eq.mp h]
  · cases h

private theorem cases_sim {v : Val} {df : Option Code} {e' : VarEnv} {x : VarId} {Kd : Known} (a : Sub C e o)
    (I : Inv t C K o h Q) (hx : o.lookup? x = some v)
    (hd : ∀ c, df = some c → Ok C c) : ∀ {as : List (Alt Code)},
    In C (Code.maxVarAltList as) → InJ C (Code.maxJpAltList as) →
    ((as.any isZero = true → v ≠ .word .i8 0) → Inv t C Kd o h Q) →
    matchCases v h e as df = some (e', b) →
    ∃ o' K', matchCases v h o (trAlts C K x as) (trOpt C Kd df) = some (o', tr C K' b) ∧ Sub C e' o' ∧ Ok C b ∧
      Inv t C K' o' h Q
  | [], _, _, dv, hm => by
    cases df with
    | none => simp [matchCases] at hm
    | some c =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨o, Kd, by cases C <;> rfl, a, hd _ rfl, dv nofun⟩
  | .litAlt l k :: as, hv, hj, dv, hm => by
    simp only [Code.maxVarAltList, Code.maxVarAlt, Code.maxJpAltList, Code.maxJpAlt] at hv hj
    have ok : Ok C k := ⟨hv.le (Nat.le_max_left ..), hj.le (Nat.le_max_left ..)⟩
    rw [show trAlts C K x (.litAlt l k :: as) = .litAlt l (tr C (if isFlag 1 l then K.on x else K) k) :: trAlts C K x as by
      cases C <;> rfl]
    simp only [matchCases] at hm ⊢
    split at hm
    · rename_i hc
      cases hm
      refine ⟨o, _, by rw [ite_eq_left hc], a, ok, ?_⟩
      split
      · rename_i one
        rw [isFlag_eq one] at hc
        refine I.on fun p _ hp => ?_
        rw [hx] at hp; cases hp
        by_cases q : p
        · exact q
        · rw [bit, ite_eq_right q] at hc; cases hc
      · exact I
    · rename_i hc
      rw [ite_eq_right hc]
      refine cases_sim a I hx hd (hv.le (Nat.le_max_right ..)) (hj.le (Nat.le_max_right ..)) (fun hz => dv fun hz' => ?_) hm
      rw [List.any_cons, Bool.or_eq_true] at hz'
      rcases hz' with hz' | hz'
      · rintro rfl
        rw [isFlag_eq (l := l) hz'] at hc
        exact hc rfl
      · exact hz hz'
  | .ctorAlt tag os ss k :: as, hv, hj, dv, hm => by
    simp only [Code.maxVarAltList, Code.maxVarAlt, Code.maxJpAltList, Code.maxJpAlt] at hv hj
    have ih := cases_sim (v := v) (e' := e') (Kd := Kd) a I hx hd (as := as) (hv.le (Nat.le_max_right ..)) (hj.le (Nat.le_max_right ..))
      (fun hz => dv fun hz' => hz (by simpa [isZero] using hz'))
    have ok : Ok C k := ⟨hv.le (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)),
      hj.le (Nat.le_max_left ..)⟩
    have ids : ∀ y ∈ os ++ ss.map (·.1), In C y := by
      intro y hy
      refine hv.le (Nat.le_trans ?_ (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)))
      rcases List.mem_append.mp hy with hy | hy
      · exact Nat.le_trans (le_foldl_max 0 hy) (Nat.le_max_left ..)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
        exact Nat.le_trans (le_foldl_maxf Prod.fst 0 hq) (Nat.le_max_right ..)
    have Ik := I.kills ids fun _ _ => rfl
    rw [show trAlts C K x (.ctorAlt tag os ss k :: as) =
        .ctorAlt tag os ss (tr C ((os ++ ss.map (·.1)).foldl Known.kill K) k) :: trAlts C K x as by
      cases C <;> rfl]
    simp only [matchCases] at hm ⊢
    split at hm
    · split at hm
      · rename_i hc; cases hm; exact ⟨o, _, by simp only [hc, ite_true], a, ok, Ik⟩
      · rename_i hc; simp only [hc]; exact ih hm
    · split at hm
      · cases hm
      · split at hm
        · rename_i ht
          simp only [ht, ite_true]
          split at hm
          · rename_i hc; cases hm; exact ⟨o, _, by simp only [hc, ite_true], a, ok, Ik⟩
          · rename_i hc
            simp only [hc]
            split at hm
            · rename_i hl; cases hm
              refine ⟨_, _, by simp only [hl, ite_true]; rfl, Sub.foldl _ (Sub.foldl _ a), ok, I.kills ids fun y hy => ?_⟩
              rw [List.mem_append, not_or] at hy
              exact (foldl_frame (zip_fst hy.2)).trans (foldl_frame (zip_fst hy.1))
            · cases hm
        · rename_i ht; simp only [ht]; exact ih hm
    · cases hm

/-! ### Simulation -/

private theorem tails_call (l : Loop) (K : Known) (z : VarId) (ty : LNIRType) (f : String) (xs : List VarId) (k : Code) :
    (∃ K₂, (K₂ = (K.kill z).go ∨ K₂ = {}) ∧ tails l K (.call z ty f xs k) = .call z ty f xs (tails l K₂ k)) ∨
    (k = .ret z ∧ f = l.fn ∧ xs.length = l.mask.length ∧
      tails l K (.call z ty f xs k) = enter l.w K.small (l.todo K xs) l.j (.call z ty f xs (.ret z)) l.n (l.mask.zip xs) []) ∨
    (∃ K' g, natWord l K z ty f xs = some (K', g) ∧ tails l K (.call z ty f xs k) = g (tails l K' k)) ∨
    ∃ x y, stepAt l K ty f xs k = some (x, y) ∧ tails l K (.call z ty f xs k) =
      testOne l y (addOne l z x y (tails l ((K.kill z).learn z false) k)) (addStep l z x y (tails l ((K.kill z).learn z false) k) (.call z ty f xs (tails l { out := true } k))) := by
  have other : (∀ z', k ≠ .ret z') → tails l K (.call z ty f xs k) = match natWord l K z ty f xs with
      | some (K', g) => g (tails l K' k)
      | none => match stepAt l K ty f xs k with
        | some (x, y) => testOne l y (addOne l z x y (tails l ((K.kill z).learn z false) k)) <|
            addStep l z x y (tails l ((K.kill z).learn z false) k) <|
            .call z ty f xs (tails l { out := true } k)
        | none => .call z ty f xs (tails l (K.kill z).go k) := by
    intro ne
    cases k with
    | ret z' => exact absurd rfl (ne z')
    | _ => rw [tails] <;> first | rfl | exact fun z' h => ne z' h
  by_cases hr : ∃ z', k = .ret z'
  · obtain ⟨z', rfl⟩ := hr
    by_cases ok : (!K.out && f == l.fn && z == z' && xs.length == l.mask.length) = true
    · have ok' := ok
      simp only [Bool.and_eq_true, beq_iff_eq] at ok'
      obtain ⟨⟨⟨_, rfl⟩, rfl⟩, hl⟩ := ok'
      exact .inr (.inl ⟨rfl, rfl, hl, by simp only [tails, ok, ite_true]⟩)
    · exact .inl ⟨_, .inl rfl, by simp only [tails, ok]; rfl⟩
  · have eq := other fun z' h => hr ⟨z', h⟩
    cases hw : natWord l K z ty f xs with
    | some p => rw [hw] at eq; exact .inr (.inr (.inl ⟨p.1, p.2, rfl, eq⟩))
    | none =>
      rw [hw] at eq
      cases hs : stepAt l K ty f xs k with
      | some p => rw [hs] at eq; exact .inr (.inr (.inr ⟨p.1, p.2, rfl, eq⟩))
      | none => rw [hs] at eq; exact .inl ⟨_, .inl rfl, eq⟩

private theorem tails_lit (l : Loop) (K : Known) (z : VarId) (ty : LNIRType) (v : Lit) (k : Code) :
    tails l K (.letLit z ty v k) = .letLit z ty v (tails l (K.kill z) k) ∨
    ∃ n, n < 2^63 ∧ v = .imm n ∧ tails l K (.letLit z ty v k) =
      .letLit z ty v (.letLit (l.w + z) (.scalar .i64) (.word .i64 (BitVec.ofNat 64 n)) (tails l ((K.kill z).learn z (n == 1)) k)) := by
  by_cases c : ∃ n, ty = .obj ∧ v = .imm n
  · obtain ⟨n, rfl, rfl⟩ := c
    by_cases hn : n < 2^63
    · exact .inr ⟨n, hn, rfl, by simp only [tails, hn, ite_true]⟩
    · exact .inl (by simp only [tails, hn, ite_false])
  · exact .inl (by rw [tails]; exact fun n h1 h2 => c ⟨n, h1, h2⟩)

private theorem tails_op (l : Loop) (K : Known) (z : VarId) (ty : LNIRType) (op : PrimOp) (xs : List VarId) (k : Code) :
    tails l K (.letOp z ty op xs k) = .letOp z ty op xs (tails l (K.kill z) k) ∨
    ∃ ps, (K.kill z).back = some ps ∧ tails l K (.letOp z ty op xs k) =
      .letOp z ty op xs (testSmall l (.jmp l.o ps) z (tails l ((K.kill z).learn z false) k)) := by
  simp only [tails]
  split
  · rename_i ps h
    split at h
    · exact .inr ⟨ps, h, rfl⟩
    · cases h
  · exact .inl rfl


private theorem params_lt : ∀ q ∈ marked d, q.2.id < bound d := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact Nat.lt_succ_of_le (Nat.le_trans (le_foldl_maxf (fun p : Param => p.id) 0 hp) (Nat.le_max_left ..))

private theorem marked_ids : (marked d).map (·.2.id) = d.params.map (·.id) := by
  simp [marked]

private theorem slot_inj {w x y : Nat} {a b : Bool} (hx : x < w) (hy : y < w)
    (eq : (if a then w + x else x) = if b then w + y else y) : x = y := by
  cases a <;> cases b <;> simp at eq <;> omega

private theorem slots_nodup {w : Nat} : ∀ {mp : List (Bool × Param)}, (mp.map (·.2.id)).Nodup →
    (∀ q ∈ mp, q.2.id < w) → (mp.map (slot w)).Nodup
  | [], _, _ => List.nodup_nil
  | q :: r, nd, lt => by
    simp only [List.map_cons, List.nodup_cons] at nd ⊢
    refine ⟨fun hm => ?_, slots_nodup nd.2 fun q hq => lt q (List.mem_cons_of_mem _ hq)⟩
    obtain ⟨p, hp, eq⟩ := List.mem_map.mp hm
    have h1 := lt q (List.mem_cons_self ..)
    have h2 := lt p (List.mem_cons_of_mem _ hp)
    have : p.2.id = q.2.id := slot_inj h2 h1 eq
    exact nd.1 (this ▸ List.mem_map_of_mem (f := fun q : Bool × Param => q.2.id) hp)

private theorem body_ok : Ok (some ⟨d, cap⟩) d.body :=
  ⟨Nat.lt_succ_of_le (Nat.le_max_right ..), Nat.lt_succ_self _⟩

/-- What the proof uses of a declaration without a reason against the loop. -/
theorem fires_spec (on : fires d = true) :
    (marked d).any (·.1) = true ∧ (d.params.map (·.id)).Nodup := by
  unfold fires refusal? at on
  split at on; · cases on
  split at on; · cases on
  rename_i h
  split at on; · cases on
  split at on; · cases on
  split at on
  · rename_i nd
    exact ⟨by simpa using h, nd⟩
  · cases on

/-- A module that is not blocked defines none of the runtime calls of the loop. -/
theorem blocked_spec (off : (blocked? m).isNone = true) {f : String}
(hf : f ∈ shims) :
    m.decls.find? (·.name == f) = none := by
  rw [blocked?, Option.isNone_map, Option.isNone_iff_eq_none, List.find?_eq_none] at off
  exact Option.not_isSome_iff_eq_none.mp (off f hf)

private theorem holds_nat : ∀ {mp : List (Bool × Param)} {vs : List Val}, Holds w o mp vs → ∀ q ∈ mp, q.1 = true →
    ∃ n, (q.2.id, Val.imm n) ∈ (mp.map (·.2.id)).zip vs ∧ o.lookup? (w + q.2.id) = some (word n) ∧ n < 2^63
  | [], [], _, _, hq, _ => nomatch hq
  | [], _ :: _, hh, _, _, _ | _ :: _, [], hh, _, _, _ => hh.elim
  | p :: r, v :: vs, hh, q, hq, on => by
    rcases List.mem_cons.mp hq with rfl | hq
    · have hs := hh.1.2 on
      have hv := hh.1.1
      simp only [slot, on, ite_true] at hv
      cases v <;> simp only [NatCountdownSpecProofs.small, decide_eq_true_eq] at hs <;> try contradiction
      exact ⟨_, List.mem_cons_self .., hv, hs⟩
    · obtain ⟨n, a, b⟩ := holds_nat hh.2 q hq on
      exact ⟨n, List.mem_cons_of_mem _ a, b⟩

private theorem mapM_zip {f : VarId → Option Val} : ∀ {xs : List VarId} {vs : List Val}, vs.length = xs.length →
    (∀ q ∈ xs.zip vs, f q.1 = some q.2) → xs.mapM f = some vs
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl
  | x :: xs, v :: vs, hl, a => by
    simp [List.mapM_cons, a (x, v) (List.mem_cons_self ..),
      mapM_zip (Nat.succ.inj hl) fun q hq => a q (List.mem_cons_of_mem _ hq)]

/-! ### Counters below their bounds -/

/-- The pairs of the loop are in order in the source arguments. -/
def Ordered (d : Decl) (vs : List Val) : Prop := ∀ p ∈ pairs d, ∃ a b,
  (p.1, Val.imm a) ∈ (d.params.map (·.id)).zip vs ∧ (p.2, Val.imm b) ∈ (d.params.map (·.id)).zip vs ∧ a ≤ b

private theorem pairs_nats {p : VarId × VarId} (hp : p ∈ pairs d) : p.1 ∈ nats d ∧ p.2 ∈ nats d := by
  unfold pairs at hp
  obtain ⟨c, _, hc⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hp)
  split at hc
  · split at hc <;> cases hc
    rename_i on
    simp only [Bool.and_eq_true] at on
    exact ⟨List.contains_iff_mem.mp on.1.1.2, List.contains_iff_mem.mp on.1.1.1.2⟩
  · cases hc

private theorem nats_lt {x : VarId} (hx : x ∈ nats d) : x < bound d := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  exact params_lt q (List.mem_filter.mp hq).1

private theorem pass_nat : ∀ {mp : List (Bool × Param)} {vs ws : List Val}, vs.length = mp.length →
    pass ((mp.map (·.1)).zip vs) = some ws → ∀ q ∈ mp, q.1 = true →
    ∃ n, (q.2.id, Val.imm n) ∈ (mp.map (·.2.id)).zip vs ∧ n < 2^63
  | (m, p) :: r, v :: vs, ws, hl, hp, q, hq, on => by
    have rest : ∃ us, pass ((r.map (·.1)).zip vs) = some us := by
      cases m with
      | false => exact ⟨_, (Option.map_eq_some_iff.mp (show (pass ((r.map (·.1)).zip vs)).map (v :: ·) = _ from hp)).choose_spec.1⟩
      | true =>
        change (if isSmall v then (pass ((r.map (·.1)).zip vs)).map (raw v :: ·) else none) = _ at hp
        split at hp
        · exact ⟨_, (Option.map_eq_some_iff.mp hp).choose_spec.1⟩
        · cases hp
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain rfl : m = true := on
      change (if isSmall v then (pass ((r.map (·.1)).zip vs)).map (raw v :: ·) else none) = _ at hp
      split at hp
      · rename_i hs
        cases v <;> simp only [NatCountdownSpecProofs.small, decide_eq_true_eq] at hs <;> try contradiction
        exact ⟨_, List.mem_cons_self .., hs⟩
      · cases hp
    · obtain ⟨us, hu⟩ := rest
      obtain ⟨n, a, b⟩ := pass_nat (Nat.succ.inj hl) hu q hq on
      exact ⟨n, List.mem_cons_of_mem _ a, b⟩
  | [], _, _, _, _, _, hq, _ => nomatch hq
  | _ :: _, [], _, hl, _, _, _, _ => by simp at hl

private theorem nats_val {vs ws : List Val} (hl : vs.length = d.params.length)
    (hp : pass ((loopOf d).mask.zip vs) = some ws) {x : VarId} (hx : x ∈ nats d) :
    ∃ n, (x, Val.imm n) ∈ (d.params.map (·.id)).zip vs ∧ n < 2^63 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hq, on⟩ := List.mem_filter.mp hq
  have := pass_nat (by simpa [marked] using hl) hp q hq on
  rwa [marked_ids] at this

private theorem arg_lt {l : Loop} {xs : List VarId} {p B : Nat} (hx : ∀ x ∈ xs, x < B) (hp : p < B) : l.arg xs p < B := by
  unfold Loop.arg
  cases hf : (l.ps.zip xs).find? (·.1 == p) with
  | none => exact hp
  | some q => exact hx _ (List.of_mem_zip (List.mem_of_find?_eq_some hf)).2

private theorem arg_val {f : VarId → Option Val} {p : VarId} {v : Val} : ∀ {ps xs : List VarId} {vs : List Val}, ps.Nodup →
    xs.mapM f = some vs → (p, v) ∈ ps.zip vs → f ((((ps.zip xs).find? (·.1 == p)).map (·.2)).getD p) = some v
  | [], _, _, _, _, hv => by simp at hv
  | _ :: _, [], _, _, hm, hv => by cases hm; simp at hv
  | a :: ps, x :: xs, _, nd, hm, hv => by
    obtain ⟨u, us, hu, hr, rfl⟩ := mapM_cons_some hm
    rw [List.nodup_cons] at nd
    rcases List.mem_cons.mp hv with eq | hv
    · cases eq; simpa using hu
    · have ne : a ≠ p := fun eq => nd.1 (eq ▸ (List.of_mem_zip hv).1)
      simpa [List.find?_cons, beq_eq_false_iff_ne.mpr ne] using arg_val nd.2 hr hv

/-- What the tests of a jump with the arguments `xs` need and give. -/
private theorem todo_sim {vs ws : List Val} {xs : List VarId} (nd : (d.params.map (·.id)).Nodup)
    (hl : vs.length = d.params.length) (hp : pass ((loopOf d).mask.zip vs) = some ws)
    (hv : xs.mapM o.lookup? = some vs) (F : ∀ f ∈ K.le, Le o f) :
    (∀ p ∈ (loopOf d).todo K xs, Smalls o p) ∧ ((∀ p ∈ (loopOf d).todo K xs, Le o p) → Ordered d vs) := by
  have val : ∀ p ∈ pairs d, ∃ a b, (p.1, Val.imm a) ∈ (d.params.map (·.id)).zip vs ∧
      (p.2, Val.imm b) ∈ (d.params.map (·.id)).zip vs ∧ o.lookup? ((loopOf d).arg xs p.1) = some (.imm a) ∧
      o.lookup? ((loopOf d).arg xs p.2) = some (.imm b) ∧ a < 2^63 ∧ b < 2^63 := by
    intro p hq
    obtain ⟨a, h1, ha⟩ := nats_val hl hp (pairs_nats hq).1
    obtain ⟨b, h2, hb⟩ := nats_val hl hp (pairs_nats hq).2
    exact ⟨a, b, h1, h2, arg_val nd hv h1, arg_val nd hv h2, ha, hb⟩
  refine ⟨fun p hq => ?_, fun all p hq => ?_⟩
  · obtain ⟨p, mem, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
    obtain ⟨a, b, _, _, h⟩ := val p mem
    exact ⟨a, b, h⟩
  · obtain ⟨a, b, h1, h2, h3, h4, _⟩ := val p hq
    have le : Le o ((loopOf d).arg xs p.1, (loopOf d).arg xs p.2) := by
      by_cases known : ((loopOf d).arg xs p.1, (loopOf d).arg xs p.2) ∈ K.le
      · exact F _ known
      · exact all _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p, hq, rfl⟩, by simpa using known⟩)
    obtain ⟨i, j, h5, h6, le⟩ := le
    obtain rfl : i = a := by simpa using h5.symm.trans h3
    obtain rfl : j = b := by simpa using h6.symm.trans h4
    exact ⟨i, j, h1, h2, le⟩

private theorem todo_lt {xs : List VarId} (hx : ∀ x ∈ xs, x < bound d) :
    ∀ p ∈ (loopOf d).todo K xs, p.1 < bound d ∧ p.2 < bound d := by
  intro p hq
  obtain ⟨p, mem, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
  exact ⟨arg_lt hx (nats_lt (pairs_nats mem).1), arg_lt hx (nats_lt (pairs_nats mem).2)⟩

/-- A jump to the loop runs its copy of the body on the source arguments. `old` is the original body. -/
private theorem loop_sim (S : Shims ext m t) {ids : List VarId} {vs ws : List Val}
    (fd : fires d = true) (hk : get ks (loopOf d).j = some (loop d cap))
    (hp : pass ((loopOf d).mask.zip vs) = some ws) (hl : vs.length = d.params.length) (ord : Ordered d vs)
    (hi : ids.mapM o.lookup? = some ws)
    (src : ∀ x v, e.lookup? x = some v → (x, v) ∈ (d.params.map (·.id)).zip vs ∨
      (x ∉ d.params.map (·.id) ∧ cap.lookup? x = some v))
    (old : ∀ o' ks', (d.params.map (·.id)).mapM o'.lookup? = some vs → Has (some ⟨d, cap⟩) ks' →
      OmniEval t o' ks' h (.jmp (orig d) (d.params.map (·.id))) R)
    (ih : ∀ o' ks', Sub (some ⟨d, cap⟩) e o' → Has (some ⟨d, cap⟩) ks' → Inv t (some ⟨d, cap⟩) (known d) o' h R →
      OmniEval t o' ks' h (tails (loopOf d) (known d) d.body) R) :
    OmniEval t o ks h (.jmp (loopOf d).j ids) R := by
  have nd : (d.params.map (·.id)).Nodup := (fires_spec fd).2
  rw [← marked_ids] at nd src
  obtain ⟨o', hb, hh, fr⟩ := words_bind (w := bound d) (mp := marked d) (o := cap) hp
    (by simpa [marked] using hl) (slots_nodup nd params_lt)
  refine .jmp hi hk hb (rebox_sim S hh nd params_lt fun o₂ full fr₂ => ih o₂ _ ?_ ?_ ?_)
  · intro x hx v hv
    rcases src x v hv with hm | ⟨hn, hc⟩
    · exact full _ hm
    · rw [fr₂ x hn, fr x ?_, hc]
      intro hm
      obtain ⟨q, hq, eq⟩ := List.mem_map.mp hm
      unfold slot at eq
      split at eq
      · exact absurd hx (by rw [← eq]; exact Nat.not_lt.mpr (Nat.le_add_right ..))
      · exact hn (eq ▸ List.mem_map_of_mem (f := fun q : Bool × Param => q.2.id) hq)
  · exact ⟨(get_push (js := [first d cap]) (loop d cap) _).trans (ite_eq_left rfl),
      (get_push (js := [first d cap]) (loop d cap) (orig d)).trans ((ite_eq_right (Nat.succ_ne_self _)).trans
        (by simp [get, first, JPEntry.id]))⟩
  · rintro _ ⟨⟩
    have small : ∀ x ∈ nats d, ∃ n, IsNat (bound d) o₂ x n := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hq, on⟩ := List.mem_filter.mp hq
      obtain ⟨n, a, b, c⟩ := holds_nat hh q hq on
      refine ⟨n, full _ a, (fr₂ _ fun hm => ?_).trans b, c⟩
      obtain ⟨p, hp, eq⟩ := List.mem_map.mp hm
      exact absurd (params_lt p hp) (by rw [eq]; exact Nat.not_lt.mpr (Nat.le_add_right ..))
    have val : ∀ x ∈ nats d, ∀ n, (x, Val.imm n) ∈ (d.params.map (·.id)).zip vs → IsNat (bound d) o₂ x n := by
      intro x hx n hn
      obtain ⟨m, hm⟩ := small x hx
      rw [← marked_ids] at hn
      obtain rfl : m = n := by simpa using hm.1.symm.trans (full _ hn)
      exact hm
    refine ⟨⟨fun x hx => ?_, small, nofun, nofun, nofun, fun p hp => ?_⟩, ?_⟩
    · rcases hx with hx | hx | ⟨_, hx, _⟩ | ⟨_, hx, _⟩ | ⟨p, hx, eq⟩
      · exact nats_lt hx
      iterate 3 cases hx
      · rcases eq with rfl | rfl
        · exact nats_lt (pairs_nats hx).1
        · exact nats_lt (pairs_nats hx).2
    · obtain ⟨a, b, h1, h2, le⟩ := ord p hp
      exact ⟨a, b, val _ (pairs_nats hp).1 _ h1, val _ (pairs_nats hp).2 _ h2, le⟩
    · rintro _ ⟨⟩
      refine ⟨fun x hx => ?_, fun o₃ ks' ag hk' => old o₃ ks' ?_ hk'⟩
      · rw [← marked_ids] at hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact params_lt p hp
      · refine mapM_zip (by simpa using hl) fun q hq => (ag _ (List.of_mem_zip hq).1).trans (full q ?_)
        rwa [marked_ids]

/-- What the induction proves about a source run. -/
def Runs (m : Module) (t : ProgEnv) (e : VarEnv) (js : JPEnv) (h : Heap) (c : Code) (Q : Post) : Prop :=
  ∀ C K o ks, Good m C → Sub C e o → Js C js ks → Ok C c → Inv t C K o h Q → OmniEval t o ks h (tr C K c) Q

private theorem zip_mem {f : VarId → Option Val} : ∀ {xs : List VarId} {vs : List Val} {x : VarId} {v : Val},
    xs.mapM f = some vs → x ∈ xs → f x = some v → (x, v) ∈ xs.zip vs
  | y :: xs, vs, x, v, hm, hx, hv => by
    obtain ⟨u, us, hu, hr, rfl⟩ := mapM_cons_some hm
    by_cases eq : x = y
    · subst eq; rw [hu] at hv; cases hv; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (zip_mem hr ((List.mem_cons.mp hx).resolve_left eq) hv)

private theorem mapM_total {f : VarId → Option Val} : ∀ {xs : List VarId},
    (∀ x ∈ xs, f x ≠ none) → ∃ vs, xs.mapM f = some vs ∧ vs.length = xs.length
  | [], _ => ⟨[], rfl, rfl⟩
  | x :: xs, a => by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (a x (List.mem_cons_self ..))
    obtain ⟨vs, hs, hl⟩ := mapM_total fun y hy => a y (List.mem_cons_of_mem x hy)
    exact ⟨v :: vs, by simp [List.mapM_cons, hv, hs], congrArg (· + 1) hl⟩

/-- Binding the parameters again to the values they have changes nothing. -/
private theorem rebind : ∀ {ps : List Param} {vs : List Val} {e' : VarEnv}, (∀ x, e'.lookup? x = e.lookup? x) →
    (ps.map (·.id)).mapM e.lookup? = some vs → ∃ r, bindParamList ps vs e' = some r ∧ ∀ x, r.lookup? x = e.lookup? x
  | [], _, e', same, hv => by cases hv; exact ⟨e', rfl, same⟩
  | p :: ps, _, e', same, hv => by
    obtain ⟨v, vs, hx, hr, rfl⟩ := mapM_cons_some hv
    refine rebind (ps := ps) (e' := e'.bind p.id v) (fun x => ?_) hr
    rw [lookup_bind]; split
    · rename_i eq; rw [eq, hx]
    · exact same x

/-- The original body, entered by a jump. -/
private theorem orig_run (ih : Runs m t e [] h d.body Q) {r : VarEnv} {ids : List VarId} {vs : List Val}
    (hi : ids.mapM o.lookup? = some vs) (hk : get ks (orig d) = some (first d cap))
    (hb : bindParamList d.params vs cap = some r) (sub : Sub none e r) :
    OmniEval t o ks h (.jmp (orig d) ids) Q :=
  .jmp hi hk hb (ih none {} r _ trivial sub (.nil trivial) ⟨trivial, trivial⟩ nofun)

private theorem entry (S : Shims ext m t) (hd : m.decls.find? (·.name == d.name) = some d)
    (ad : ∀ p ∈ d.params, e.lookup? p.id ≠ none) (ih : Runs m t e [] h d.body Q) :
    OmniEval t e [] h (runDecl d).body Q := by
  unfold runDecl
  split
  case isFalse => exact ih none {} e [] trivial (fun _ _ _ q => q) (.nil trivial) ⟨trivial, trivial⟩ nofun
  rename_i fd
  have hids : ((marked d).map fun q => (q.1, q.2.id)).map (·.2) = d.params.map (·.id) := by simp [marked]
  have hmask : ((marked d).map fun q => (q.1, q.2.id)).map (·.1) = (loopOf d).mask := by simp [marked, loopOf]
  obtain ⟨vs, hv, hl⟩ := mapM_total (f := e.lookup?) (xs := d.params.map (·.id)) (by
    intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact ad p hp)
  obtain ⟨r, hb, same⟩ := rebind (e := e) (fun _ => rfl) hv
  have sub : Sub none e r := fun x _ v hx => (same x).trans hx
  have ne : (loopOf d).j ≠ orig d := Nat.succ_ne_self _
  have hf : get [first d e] (orig d) = some (first d e) := by simp [get, first, JPEntry.id]
  refine .jp (.jp ?_)
  have low : ∀ x ∈ d.params.map (·.id), x < bound d := by
    rw [← marked_ids]; intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact params_lt p hp
  have todo : ∀ {ws}, pass ((loopOf d).mask.zip vs) = some ws → _ := fun hw =>
    todo_sim (K := {}) (fires_spec fd).2 (by simpa using hl) hw hv nofun
  refine enter_sim S (B := bound d) (avs := []) (todo_lt low) (hids ▸ hv) ?_ (Nat.le_refl _) nofun nofun rfl
    (fun some => ?_) ?_ ?_
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact params_lt p hp
  · obtain ⟨ws, hw⟩ := Option.isSome_iff_exists.mp some
    exact (todo (hmask ▸ hw)).1
  · intro o' ag
    refine orig_run ih ?_ ((get_push (js := [first d e]) (loop d e) (orig d)).trans ((ite_eq_right ne).trans hf)) hb sub
    rw [← hv]
    refine WordPeepholeSim.mapM_congr fun x hx => ag x ?_
    rw [← marked_ids] at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact params_lt p hp
  · intro ws hw all o' ids hi
    rw [hmask] at hw
    refine loop_sim S (cap := e) (e := e) fd ((get_push (js := [first d e]) (loop d e) _).trans (ite_eq_left rfl))
      hw (by simpa using hl) ((todo hw).2 all) hi ?_ (fun o' ks' hi hk => orig_run ih hi hk.2 hb sub)
      fun o' ks' hs hk I => ih (some ⟨d, e⟩) _ o' ks' ⟨hd, fd⟩ hs (.nil hk) body_ok I
    intro x v hx
    by_cases hm : x ∈ d.params.map (·.id)
    · exact .inl (zip_mem hv hm hx)
    · exact .inr ⟨hm, hx⟩

private theorem runDecl_params (d : Decl) : (runDecl d).params = d.params := by
  unfold runDecl; split <;> rfl

private theorem bound_params : ∀ {ps : List Param} {vs : List Val} {e r : VarEnv},
    bindParamList ps vs e = some r → (∀ x, e.lookup? x ≠ none → r.lookup? x ≠ none) ∧
      ∀ p ∈ ps, r.lookup? p.id ≠ none
  | [], [], _, _, hb => by cases hb; exact ⟨fun _ q => q, nofun⟩
  | [], _ :: _, _, _, hb | _ :: _, [], _, _, hb => by simp [bindParamList] at hb
  | p :: ps, v :: vs, e, r, hb => by
    obtain ⟨h1, h2⟩ := bound_params (ps := ps) (vs := vs) hb
    refine ⟨fun x hx => h1 x ?_, fun q hq => ?_⟩
    · rw [lookup_bind]; split <;> simp_all
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact h1 _ (by rw [lookup_eq]; nofun)
      · exact h2 q hq

private theorem bind_frame {y : VarId} : ∀ {ps : List Param} {vs : List Val} {e r : VarEnv},
    bindParamList ps vs e = some r → y ∉ ps.map (·.id) → r.lookup? y = e.lookup? y
  | [], [], _, _, hb, _ => by cases hb; rfl
  | [], _ :: _, _, _, hb, _ | _ :: _, [], _, _, hb, _ => by simp [bindParamList] at hb
  | p :: ps, v :: vs, e, r, hb, hy => by
    simp only [List.map_cons, List.mem_cons, not_or] at hy
    exact (bind_frame (ps := ps) (vs := vs) hb hy.2).trans (lookup_ne hy.1)

private theorem testSmall_sim (S : Shims ext m t) {l : Loop} {z : VarId} {v : Val} {no : Code}
    (F : Facts l.w (K.kill z) o) (hz : z < l.w) (hv : o.lookup? z = some v)
    (hno : ∀ o₂, (∀ x < l.w, o₂.lookup? x = o.lookup? x) → OmniEval t o₂ ks h no R)
    (hk : ∀ o₂, Facts l.w ((K.kill z).learn z false) o₂ → (∀ x < l.w, o₂.lookup? x = o.lookup? x) → OmniEval t o₂ ks h k R) :
    OmniEval t o ks h (testSmall l no z k) R := by
  have low : ∀ {x}, x < l.w → x ≠ l.n := fun hx => Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right ..))
  refine invoke (S.clear _ (by simp [shims])) hv (by rw [S.call]; exact S.nat.test v h) ?_
  cases hs : isSmall v with
  | false =>
    simp only [show NatCountdownSpecProofs.small v = false from hs, Bool.false_eq_true, ite_false]
    exact .cases (scrutVal := .word .i8 0) lookup_eq rfl (hno _ fun x hx => lookup_ne (low hx))
  | true =>
    simp only [show NatCountdownSpecProofs.small v = true from hs, ite_true]
    cases v <;> simp only [NatCountdownSpecProofs.small, decide_eq_true_eq] at hs <;> try contradiction
    rename_i n
    refine .cases (scrutVal := .word .i8 1) lookup_eq rfl (invoke (S.clear _ (by simp [shims]))
      ((lookup_ne (low hz)).trans hv) (by rw [S.call]; exact S.nat.unbox n hs h) ?_)
    have same : ∀ x < l.w, ((o.bind l.n (.word .i8 1)).bind (l.w + z) (word n)).lookup? x = o.lookup? x := fun x hx =>
      (lookup_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right ..)))).trans (lookup_ne (low hx))
    exact hk _ (((F.temp (z := l.n) _ (Nat.le_refl _)).slot _).learn hz ⟨(same z hz).trans hv, lookup_eq, hs⟩ (by simp)) same

private theorem sim (S : Shims ext m t) (he : OmniEval (progOf ext m) e js h c Q) : Runs m t e js h c Q := by
  induction he with
  | ret hx hw hq =>
    intro C K o ks _ s _ ok _
    rw [show ∀ x, tr C K (.ret x) = .ret x by intro x; cases C <;> rfl]
    exact .ret (s _ ok.1 _ hx) hw hq
  | @letLit _ _ _ z ty v k _ _ ih =>
    intro C K o ks g s a ok I
    have okk := ok.le (Nat.le_max_right ..) (Nat.le_refl _)
    have hz : In C _ := ok.1.le (Nat.le_max_left ..)
    cases C with
    | none => exact .letLit (ih none {} _ ks g (s.bind _ _) a okk nofun)
    | some D =>
      rcases tails_lit (loopOf D.d) K z ty v k with eq | ⟨n, hn, rfl, eq⟩
      · rw [show tr (some D) K _ = _ from eq]
        exact .letLit (ih (some D) _ _ ks g (s.bind _ _) a okk (I.bind hz _))
      · rw [show tr (some D) K _ = _ from eq]
        have J := I.bind hz (.imm n)
        have F := (J D rfl).1.slot (word n)
        have same : ∀ (o : VarEnv) y, ∀ x < bound D.d, (o.bind (bound D.d + y) (word n)).lookup? x = o.lookup? x := fun o y x hx =>
          lookup_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right ..)))
        refine .letLit (.letLit ?_)
        rw [show evalLit (.word .i64 (BitVec.ofNat 64 n)) = word n by simp [evalLit, i64_clamp, word]]
        refine ih (some D) _ _ ks g (fun x hx v hv => (same _ _ x hx).trans (s.bind _ _ x hx v hv)) a okk
          (J.move (F.learn hz ⟨(same _ _ _ hz).trans lookup_eq, lookup_eq, hn⟩ (by simp)) rfl (same _ _))
  | @letOp _ _ _ z ty op xs _ v k _ ha hv _ ih =>
    intro C K o ks g s a ok I
    have okk : Ok C k := ok.le (by simp only [Code.maxVar]; omega) (Nat.le_refl _)
    have hz : In C _ := ok.1.le (Nat.le_max_left ..)
    have ha' := s.args (fun x hx => ok.1.le (by have := le_foldl_max 0 hx; simp only [Code.maxVar]; omega)) ha
    cases C with
    | none => exact .letOp ha' hv (ih none {} _ ks g (s.bind _ _) a okk nofun)
    | some D =>
      have J := I.bind hz v
      rcases tails_op (loopOf D.d) K z ty op xs k with eq | ⟨ps, hb, eq⟩
      · rw [show tr (some D) K (.letOp z ty op xs k) = _ from eq]
        exact .letOp ha' hv (ih (some D) _ _ ks g (s.bind _ _) a okk J)
      · rw [show tr (some D) K (.letOp z ty op xs k) = _ from eq]
        refine .letOp ha' hv (testSmall_sim S (l := loopOf D.d) (J D rfl).1 hz lookup_eq (fun o₂ ag => ?_) fun o₂ F ag => ?_)
        · obtain ⟨lt, run⟩ := (J D rfl).2 ps hb
          exact run o₂ ks (fun x hx => ag x (lt x hx)) a.has
        · exact ih (some D) _ o₂ ks g (fun x hx v hv => (ag x hx).trans (s.bind _ _ x hx v hv)) a okk (J.move F rfl ag)
  | @alloc _ _ _ _ _ _ os ss _ _ _ k _ ha hs hh _ ih =>
    intro C K o ks g s a ok I
    rw [show ∀ x tag os ss k, tr C K (.alloc x tag os ss k) = .alloc x tag os ss (tr C (K.kill x).go k) by
      intros; cases C <;> rfl]
    refine .alloc (s.args (fun x hx => ok.1.le ?_) ha) (s.scalars (fun x hx => ok.1.le ?_) hs) hh
      (ih C _ _ ks g (s.bind _ _) a (ok.le ?_ (Nat.le_refl _)) (I.bind (ok.1.le ?_) _).go)
    · have h1 := le_foldl_max 0 hx
      refine Nat.le_trans ?_ (Nat.le_max_left ..)
      exact Nat.le_trans (Nat.le_trans h1 (Nat.le_max_right ..)) (foldl_maxf_ge_init Prod.fst ss _)
    · exact Nat.le_trans (le_foldl_maxf Prod.fst (l := ss) _ hx) (Nat.le_max_left ..)
    · exact Nat.le_max_right ..
    · refine Nat.le_trans ?_ (Nat.le_max_left ..)
      exact Nat.le_trans (Nat.le_max_left ..) (foldl_maxf_ge_init Prod.fst ss _)
  | @reuse _ _ _ _ _ _ _ _ os ss _ _ _ k _ hx ha hs hh _ ih =>
    intro C K o ks g s a ok I
    rw [show ∀ x y tag os ss k, tr C K (.reuse x y tag os ss k) = .reuse x y tag os ss (tr C (K.kill x).go k) by
      intros; cases C <;> rfl]
    refine .reuse (s _ (ok.1.le ?_) _ hx) (s.args (fun x hx => ok.1.le ?_) ha)
      (s.scalars (fun x hx => ok.1.le ?_) hs) hh (ih C _ _ ks g (s.bind _ _) a (ok.le ?_ (Nat.le_refl _)) (I.bind (ok.1.le ?_) _).go)
    · refine Nat.le_trans ?_ (Nat.le_max_left ..)
      exact Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)) (foldl_maxf_ge_init Prod.fst ss _)
    · have h1 := le_foldl_max 0 hx
      refine Nat.le_trans ?_ (Nat.le_max_left ..)
      exact Nat.le_trans (Nat.le_trans h1 (Nat.le_max_right ..)) (foldl_maxf_ge_init Prod.fst ss _)
    · exact Nat.le_trans (le_foldl_maxf Prod.fst (l := ss) _ hx) (Nat.le_max_left ..)
    · exact Nat.le_max_right ..
    · refine Nat.le_trans ?_ (Nat.le_max_left ..)
      exact Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)) (foldl_maxf_ge_init Prod.fst ss _)
  | rcInc hx hh _ ih =>
    intro C K o ks g s a ok I
    rw [show ∀ x n k, tr C K (.rcInc x n k) = .rcInc x n (tr C K.go k) by intros; cases C <;> rfl]
    exact .rcInc (s _ (ok.1.le (Nat.le_max_left ..)) _ hx) hh
      (ih C _ o ks g s a (ok.le (Nat.le_max_right ..) (Nat.le_refl _)) I.go)
  | rcDec hx hh _ ih =>
    intro C K o ks g s a ok I
    rw [show ∀ x n k, tr C K (.rcDec x n k) = .rcDec x n (tr C K.go k) by intros; cases C <;> rfl]
    exact .rcDec (s _ (ok.1.le (Nat.le_max_left ..)) _ hx) hh
      (ih C _ o ks g s a (ok.le (Nat.le_max_right ..) (Nat.le_refl _)) I.go)
  | @callInternal _ _ _ z ty fn xs vs d ce k r q ha hd hp hc hk ihc ihk =>
    intro C K o ks g s a ok I
    have name : d.name = fn := by simpa using List.find?_some hd
    subst name
    have hxs : ∀ x ∈ xs, In C x := fun x hx => ok.1.le (by
      have := le_foldl_max 0 hx; simp only [Code.maxVar]; omega)
    have okk : Ok C k := ok.le (by simp only [Code.maxVar]; omega) (Nat.le_refl _)
    have hz : In C z := ok.1.le (Nat.le_max_left ..)
    have plain : ∀ o K₂, Sub C _ o → (∀ v h', Inv t C K₂ (o.bind z v) h' r) →
        OmniEval t o ks _ (.call z ty d.name xs (tr C K₂ k)) r := fun o K₂ s I =>
      .callInternal (d := runDecl d) (s.args hxs ha) ((S.decls _).trans (congrArg (Option.map runDecl) hd))
        ((runDecl_params d).symm ▸ hp) (entry S hd (bound_params hp).2 ihc)
        fun v h' hq => ihk v h' hq C _ _ ks g (s.bind _ _) a okk (I v h')
    cases C with
    | none => exact plain o {} s fun _ _ => nofun
    | some C =>
      have own : ∀ f ∈ shims, d.name ≠ f := by
        rintro f hf rfl
        have := (S.decls _).trans (congrArg (Option.map runDecl) hd)
        rw [S.clear _ hf] at this; cases this
      rcases tails_call (loopOf C.d) K z ty d.name xs k with ⟨K₂, hK, eq⟩ | ⟨rfl, fn, hl, eq⟩ | ⟨K', w, hw, _⟩ | ⟨x, y, hs, _⟩
      · rw [show tr (some C) K _ = _ from eq]
        refine plain o K₂ s fun v h' => ?_
        rcases hK with rfl | rfl
        · exact (I.bind hz v).go
        · exact Inv.empty
      · obtain ⟨d', cap⟩ := C
        obtain rfl : d = d' := by
          have := g.1
          rw [show d'.name = d.name from fn.symm] at this
          exact Option.some.inj (hd.symm.trans this)
        change OmniEval t o ks _ (tails (loopOf d) K (.call z ty d.name xs (.ret z))) _
        rw [show tails (loopOf d) K _ = _ from eq]
        have h2 : ((loopOf d).mask.zip xs).map (·.2) = xs := List.map_snd_zip (Nat.le_of_eq hl)
        have h1 : ((loopOf d).mask.zip xs).map (·.1) = (loopOf d).mask := List.map_fst_zip (Nat.le_of_eq hl.symm)
        have hv := s.args hxs ha
        obtain ⟨len, src⟩ := bind_source hp
        have F := (I _ rfl).1
        have todo : ∀ {ws}, pass ((loopOf d).mask.zip vs) = some ws → _ := fun hw =>
          todo_sim (fires_spec g.2).2 len hw hv fun f hf => by
            obtain ⟨i, n, hi, hn, le⟩ := F.le f hf
            exact ⟨i, n, hi.1, hn.1, le⟩
        refine enter_sim S (B := bound d) (avs := []) (todo_lt hxs) (h2.symm ▸ hv) ?_ (Nat.le_refl _) nofun
          (fun q _ hq => F.small _ hq) rfl (fun some => ?_) ?_ ?_
        · intro q hq; exact hxs _ (List.of_mem_zip hq).2
        · obtain ⟨ws, hw⟩ := Option.isSome_iff_exists.mp some
          exact (todo (h1 ▸ hw)).1
        · intro o' same
          exact plain o' {} (fun x hx v hv => (same x hx).trans (s x hx v hv)) fun _ _ => Inv.empty
        · intro ws hw all o' ids hi
          rw [h1] at hw
          have back : ∀ v h', q v h' → r v h' := fun v h' hq => by
            cases hk v h' hq with
            | ret hx _ hr => rw [lookup_eq] at hx; cases hx; exact hr
          obtain ⟨r', hb, sub⟩ := Sub.params (C := none) (o := cap) (by intro _ _ _ hx; cases hx) hp
          refine (loop_sim S (cap := cap) (e := ce) (R := q) g.2 a.has.1 hw len ((todo hw).2 all) hi ?_
            (fun o₂ ks₂ hi hk => orig_run ihc hi hk.2 hb sub) fun o₂ ks₂ hs hh I =>
              ihc (some ⟨d, cap⟩) _ o₂ ks₂ g hs (.nil hh) body_ok I).mono back
          · intro x v hx
            rcases src x v hx with hm | ⟨_, hn⟩
            · exact .inl hm
            · cases hn
      · exact absurd rfl (own _ (natWord_spec hw).2)
      · exact absurd (stepAt_spec hs).1 (own _ (by simp [shims]))
  | @callExtern _ _ h₁ z ty fn xs vs k r q ha hd hx _ ihk =>
    intro C K o ks g s a ok I
    have hxs : ∀ x ∈ xs, In C x := fun x hx => ok.1.le (by
      have := le_foldl_max 0 hx; simp only [Code.maxVar]; omega)
    have okk : Ok C k := ok.le (by simp only [Code.maxVar]; omega) (Nat.le_refl _)
    have hz : In C z := ok.1.le (Nat.le_max_left ..)
    have ho : ext fn vs h₁ q := hx
    have plain : ∀ o K₂, Sub C _ o → (∀ v h', Inv t C K₂ (o.bind z v) h' r) →
        OmniEval t o ks _ (.call z ty fn xs (tr C K₂ k)) r := fun o K₂ s I =>
      .callExtern (s.args hxs ha) ((S.decls _).trans (congrArg (Option.map runDecl) hd))
        (by rw [S.call]; exact hx) fun v h' hq => ihk v h' hq C _ _ ks g (s.bind _ _) a okk (I v h')
    cases C with
    | none => exact plain o {} s fun _ _ => nofun
    | some C =>
      have F := (I C rfl).1
      have step : ∀ (o : VarEnv) (K' : Known), Sub (some C) _ o → Inv t (some C) K o h₁ r → K'.back = (K.kill z).back →
          ∀ v o₂, q v h₁ → Facts (bound C.d) K' o₂ → (∀ x < bound C.d, o₂.lookup? x = (o.bind z v).lookup? x) →
          OmniEval t o₂ ks _ (tails (loopOf C.d) K' k) r := fun o K' s I hb v o₂ hq F ag =>
        ihk v _ hq (some C) K' o₂ ks g (fun x hx u hu => (ag x hx).trans (s.bind _ _ x hx u hu)) a okk
          ((I.bind hz v).move F hb ag)
      rcases tails_call (loopOf C.d) K z ty fn xs k with ⟨K₂, hK, eq⟩ | ⟨_, fn, _, _⟩ | ⟨K', w, hw, eq⟩ | ⟨x, y, hs, eq⟩
      · rw [show tr (some C) K _ = _ from eq]
        refine plain o K₂ s fun v h' => ?_
        rcases hK with rfl | rfl
        · exact (I.bind hz v).go
        · exact Inv.empty
      · subst fn
        exact absurd (g.1.symm.trans hd) nofun
      · rw [show tr (some C) K _ = _ from eq]
        exact natWord_sim S hw F hz (s.args hxs ha) ho (step o K' s I (natWord_spec hw).1)
      · rw [show tr (some C) K _ = _ from eq]
        obtain ⟨rfl, rfl, hx, hy, lt⟩ := stepAt_spec hs
        have s₂ : ∀ o₂, (∀ x < bound C.d, o₂.lookup? x = o.lookup? x) → Sub (some C) _ o₂ :=
          fun o₂ ag x hx v hv => (ag x hx).trans (s x hx v hv)
        refine testOne_sim F hy (fun o₂ F₂ ag h1 => ?_) fun o₂ F₂ ag => ?_
        · exact addOne_sim S F₂ hz (F₂.small _ hy) h1 lt ((s₂ o₂ ag).args hxs ha) ho
            (step o₂ _ (s₂ o₂ ag) (I.move F₂ rfl ag) rfl)
        · exact addStep_sim S F₂ hz hx hy ((s₂ o₂ ag).args hxs ha) ho (step o₂ _ (s₂ o₂ ag) (I.move F₂ rfl ag) rfl)
            fun o₃ ag' => plain o₃ _ (s₂ o₃ fun x hx => (ag' x hx).trans (ag x hx)) fun _ _ => Inv.empty
  | @cases _ _ _ x v as df _ _ _ hx hm _ ih =>
    intro C K o ks g s a ok I
    rw [show tr C K (.cases x as df) = .cases x (trAlts C K x as) (trOpt C (if as.any isZero then K.on x else K) df) by
      cases C <;> rfl]
    obtain ⟨okx, okv, okj, okd⟩ := ok.cases
    have hx' := s _ okx _ hx
    obtain ⟨o', K', hm', s', ok', I'⟩ := cases_sim (Kd := if as.any isZero then K.on x else K) s I hx' okd okv okj (fun hz => by
      split
      · rename_i z
        refine I.on fun p _ hp => ?_
        rw [hx'] at hp
        by_cases q : p
        · exact q
        · exact absurd (by simpa [bit, q] using hp) (hz z)
      · exact I) hm
    exact .cases hx' hm' (ih C K' o' ks g s' a ok' I')
  | @jp _ _ _ i ps b k _ _ ih =>
    intro C K o ks g s a ok I
    rw [show tr C K (.jp i ps b k) =
        .jp i ps (tr C (ps.foldl (fun K p => K.kill p.id) K).go b) (tr C K k) by cases C <;> rfl]
    have hv := ok.1; have hj := ok.2
    simp only [Code.maxVar, Code.maxJp] at hv hj
    have okb : Ok C b := ⟨hv.le (by omega), hj.le (by omega)⟩
    refine .jp (ih C K o _ g s (a.push (hj.le (by omega)) (.mk okb s a.has a.dom a.rel rfl fun vs o' hb D eq => ?_))
      ⟨hv.le (by omega), hj.le (by omega)⟩ I)
    have hp : ∀ x ∈ ps.map (·.id), In C x := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact hv.le (Nat.le_trans (le_foldl_maxf (fun p : Param => p.id) 0 hp) (Nat.le_max_left ..))
    subst eq
    refine Facts.go ?_
    rw [← List.foldl_map (f := fun p : Param => p.id) (g := Known.kill)]
    exact (I D rfl).1.kills hp fun y hy => bind_frame hb hy
  | @jmp _ _ _ i xs vs ps ce cj b _ _ ha hf hb _ ih =>
    intro C K o ks g s a ok I
    rw [show tr C K (.jmp i xs) = .jmp i xs by cases C <;> rfl]
    obtain ⟨r', hr⟩ := Option.ne_none_iff_exists'.mp (a.dom i _ hf)
    have rel := a.rel i _ r' hf hr
    have rel' := rel
    cases rel with
    | mk okb sub has dom re none fac =>
      obtain ⟨o', hb', s'⟩ := sub.params hb
      exact .jmp (s.args (fun x hx => ok.1.le (le_foldl_max 0 hx)) ha) hr hb'
        (ih C _ o' _ g s' (Js.push ⟨has, dom, re⟩ ok.2 rel') okb
          fun D eq => ⟨fac _ _ hb' D eq, fun ps hp => by rw [none] at hp; cases hp⟩)
  | guardTrue hg _ ih =>
    intro C K o ks g s a ok I
    rw [show ∀ g f r, tr C K (.guard g f r) = .guard g (tr C K f) (tr C K r) by intros; cases C <;> rfl]
    have hv := ok.1; have hj := ok.2
    simp only [Code.maxVar, Code.maxJp] at hv hj
    exact .guardTrue (s.guard (fun x hx => hv.le (Nat.le_trans (le_foldl_max 0 hx) (Nat.le_max_left ..))) hg)
      (ih C K o ks g s a ⟨hv.le (by omega), hj.le (by omega)⟩ I)
  | guardFalse hg _ ih =>
    intro C K o ks g s a ok I
    rw [show ∀ g f r, tr C K (.guard g f r) = .guard g (tr C K f) (tr C K r) by intros; cases C <;> rfl]
    have hv := ok.1; have hj := ok.2
    simp only [Code.maxVar, Code.maxJp] at hv hj
    exact .guardFalse (s.guard (fun x hx => hv.le (Nat.le_trans (le_foldl_max 0 hx) (Nat.le_max_left ..))) hg)
      (ih C K o ks g s a ⟨hv.le (by omega), hj.le (by omega)⟩ I)


theorem find_runDecl (m : Module) (f : String) :
    (m.decls.map runDecl).find? (·.name == f) = (m.decls.find? (·.name == f)).map runDecl := by
  rw [List.find?_map]
  congr 2; funext d
  simp only [Function.comp, runDecl]; split <;> rfl

theorem smallLoop_passSound (nat : NatShimSpec ext) (word : WordSpec ext) :
    PassSound ext admitted (fun _ => True) runModule := by
  intro m _
  refine ⟨trivial, ?_⟩
  unfold runModule
  split
  case isFalse => exact ModRefines.refl _ _ _
  rename_i on
  have cl := fun f hf => blocked_spec (f := f) (Bool.and_eq_true_iff.mp on).2 hf
  have S : Shims ext m (progOf ext { m with decls := m.decls.map runDecl }) :=
    ⟨nat, word, rfl, fun f hf => (find_runDecl m f).trans (by rw [cl f hf]; rfl), find_runDecl m⟩
  intro fn d hd
  refine ⟨runDecl d, (find_runDecl m fn).trans (by rw [hd]; rfl), runDecl_params d, ?_⟩
  intro roots e h Q ad _ he
  have name : d.name = fn := by simpa using List.find?_some hd
  exact entry S (name ▸ hd) ad (sim S he)

theorem runModule_off (off : enabled m = false) : runModule m = m := by
  rw [runModule, off]; rfl

/-! ### Witnesses -/

open NatCountdownSpecProofs (model model_spec ref sample singleton base exampleTail)

theorem model_word : WordSpec model := by
  refine ⟨fun n hn h Q => ?_, fun _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl⟩
  show Q (.imm (BitVec.ofNat 64 n).toNat) h ↔ _
  rw [toNat_word hn]

def example₁ : Decl := sample (Transform.NatCountdownSpec.source exampleTail)

/-- The countdown example also has the general loop shape: the natural becomes a word and the
    accumulator stays as it is. -/
theorem fires_example : runModule ref = singleton (looped example₁) ∧
    words (bound example₁) (marked example₁) =
      [{ id := 8, ty := .scalar .i64 }, { id := 1, name := "a", ty := .scalar .i64 }] := by
  refine ⟨rfl, rfl⟩

theorem example_refines : ModRefines model admitted ref (singleton (looped example₁)) :=
  fires_example.1 ▸ (smallLoop_passSound model_spec model_word ref trivial).2

/-- Entering the loop without the tag test. -/
def untested : Code :=
  .jp (loopOf example₁).j (words (bound example₁) (marked example₁)) (head example₁) <|
    .call 16 (.scalar .i64) "lean_native_rt_unbox" [0] (.jmp (loopOf example₁).j [16, 1])

/-- Without the test a big natural has no run, while the source program does. -/
theorem untested_not_modRefines : ¬ ModRefines model admitted ref (singleton untested) := by
  intro r
  obtain ⟨d, hd, _, hr⟩ := r "count" example₁ rfl
  change some (sample untested) = some d at hd
  cases hd
  let heap : Heap := { nextAddr := 1, cells := [(0, ⟨2, 0, [], []⟩)] }
  have he : OmniEval (progOf model ref) [(1, word 9), (0, .ptr 0)] [] heap
      example₁.body (fun v _ => v = word 9) :=
    base (u := .ptr 0) (v := word 9) (fun _ => Iff.rfl)
      (by rw [heapRcDec, heapRcDecAux] <;> first | rfl | decide) rfl rfl
  have bad := hr [] [(1, word 9), (0, .ptr 0)] heap _ (by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Option.some_ne_none (Val.ptr 0)
    · cases List.mem_singleton.mp hp; exact Option.some_ne_none (word 9))
    (AiPccJoinProofs.obsClosed_word 9) he
  cases bad with
  | jp bad =>
    cases bad with
    | callInternal _ hf => cases hf
    | callExtern ha _ hx =>
      change some [Val.ptr 0] = _ at ha
      cases ha; exact hx

end LeanNative.Proofs.Passes.SmallLoopProofs
