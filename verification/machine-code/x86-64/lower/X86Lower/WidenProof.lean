import X86Lower.Widen
import LeanNative.Roadmap.Loop.Static

/-!
# `widen` keeps the meaning

Lane `l` of copy `c` holds the variables of round `x + 8 * c + l`. A variable of the body is a value of its round, set
before it is read, or a sum: then the lanes hold what the rounds add. After the last round of the loop with vectors the
sums of the lanes are added to the words; at least one round of the old loop follows and sets all other variables.
-/

namespace X86Lower.Wide

open LeanNative.Loop LeanNative.Backend.TargetIR

abbrev wd (t : St) (w : IntWidth) (y : Nat) : BitVec w.bits := t.vars.get (.int w, y)
abbrev word (t : St) (y : Nat) : BitVec 64 := t.vars.get (.int .i64, y)
abbrev vc (t : St) (i : Nat) : Vector (BitVec 64) 8 := t.vars.get (.vec 8 .i64, i)

/-! ## Reading and writing variables -/

theorem wd_word (t : St) (w w' : IntWidth) (y z : Nat) (v : BitVec w.bits) (h : (w', z) ≠ (w, y)) :
    wd (t.setVar (.int w, y) v) w' z = wd t w' z :=
  Env.get_set_ne _ _ fun e => h (by cases e; rfl)

theorem wd_same (t : St) (w : IntWidth) (y : Nat) (v : BitVec w.bits) : wd (t.setVar (.int w, y) v) w y = v :=
  Env.get_set_same _ _ _

theorem wd_vec (t : St) (w : IntWidth) (i z : Nat) (v : Vector (BitVec 64) 8) :
    wd (t.setVar (.vec 8 .i64, i) v) w z = wd t w z :=
  Env.get_set_ne _ _ (by simp)

theorem vc_word (t : St) (w : IntWidth) (y i : Nat) (v : BitVec w.bits) :
    vc (t.setVar (.int w, y) v) i = vc t i :=
  Env.get_set_ne _ _ (by simp)

theorem vc_other (t : St) (i k : Nat) (v : Vector (BitVec 64) 8) (h : k ≠ i) :
    vc (t.setVar (.vec 8 .i64, i) v) k = vc t k :=
  Env.get_set_ne _ _ (by simpa using h)

theorem vc_same (t : St) (i : Nat) (v : Vector (BitVec 64) 8) : vc (t.setVar (.vec 8 .i64, i) v) i = v :=
  Env.get_set_same _ _ _

/-- The value of an expression depends only on the word variables in it. -/
theorem eval_congr {s t : St} : ∀ {w : IntWidth} (e : Exp w), (∀ w, ∀ y ∈ reads e, wd s w y = wd t w y) →
    e.eval s.vars = e.eval t.vars := by
  intro w e
  induction e with
  | lit v => exact fun _ => rfl
  | var i => exact fun h => h _ i (by simp [reads])
  | bin op a b iha ihb | cmp op a b iha ihb =>
    intro h
    simp only [reads, List.mem_append] at h
    rw [Exp.eval, Exp.eval, iha fun w y m => h w y (.inl m), ihb fun w y m => h w y (.inr m)]
  | sel c a b ihc iha ihb =>
    intro h
    simp only [reads, List.mem_append] at h
    simp only [Exp.eval, ihc fun w y m => h w y (.inl m), iha fun w y m => h w y (.inr (.inl m)),
      ihb fun w y m => h w y (.inr (.inr m))]
  | conv g w' a ih | popcount a ih =>
    intro h
    simp only [reads] at h
    rw [Exp.eval, Exp.eval, ih h]

/-- Only vector variables in `F` change; the flag may too. -/
structure Only (F : Nat → Prop) (s t : St) : Prop where
  wd : ∀ w y, wd t w y = wd s w y
  vc : ∀ i, ¬ F i → vc t i = vc s i
  bufs : t.bufs = s.bufs

variable {F G : Nat → Prop} {s t u : St} {inp : Nat → ByteArray}

theorem Only.refl (s : St) : Only F s s := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem Only.trans (h : Only F s t) (h' : Only G t u) (hF : ∀ i, F i → G i) : Only G s u :=
  ⟨fun w y => (h'.wd w y).trans (h.wd w y), fun i n => (h'.vc i n).trans (h.vc i fun m => n (hF i m)),
    h'.bufs.trans h.bufs⟩

theorem Only.weaken (h : Only F s t) (hF : ∀ i, F i → G i) : Only G s t :=
  ⟨h.wd, fun i n => h.vc i fun m => n (hF i m), h.bufs⟩

theorem Only.put (h : Only F s t) (i : Nat) (v : Vector (BitVec 64) 8) (b : Bool) (hi : G i) (hF : ∀ i, F i → G i) :
    Only G s ((t.need b).setVar (.vec 8 .i64, i) v) :=
  ⟨fun w y => (wd_vec _ w i y v).trans (h.wd w y),
    fun k n => (vc_other _ i k v fun e => n (e ▸ hi)).trans (h.vc k fun m => n (hF k m)), h.bufs⟩

theorem need_true (t : St) : t.need true = t := by simp [St.need]

/-! ## Copies -/

variable {p : Plan}

theorem at_inj {c c' y y' : Nat} (hy : y < p.base) (hy' : y' < p.base) (h : p.at c y = p.at c' y') : c = c' ∧ y = y' := by
  have h0 : 0 < p.base := by omega
  have h1 := congrArg (· % p.base) h
  have h2 := congrArg (· / p.base) h
  simp only [Plan.at, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hy',
    Nat.add_mul_div_right _ _ h0, Nat.div_eq_of_lt hy, Nat.div_eq_of_lt hy', Nat.zero_add] at h1 h2
  exact ⟨h2, h1⟩

theorem at_lt {c y : Nat} (hy : y < p.base) (hc : c < p.copies) : p.at c y < p.words := by
  have := Nat.mul_le_mul_right p.base (show c + 1 ≤ p.copies from hc)
  rw [Nat.add_mul] at this
  simp only [Plan.at, Plan.words]; omega

theorem block_append (a b : List Stmt) (t : St) :
    (block (a ++ b)).exec inp t = (block b).exec inp ((block a).exec inp t) := by
  induction a generalizing t with
  | nil => rfl
  | cons s a ih => exact ih _

/-- One vector for each copy of `y`. -/
theorem each_exec {f : Nat → Stmt} {y : Nat} {v : Nat → Vector (BitVec 64) 8} {P : Nat → Bool} (hy : y < p.base)
    (h : ∀ c < p.copies, ∀ t', Only (fun i => ∃ c' < c, i = p.at c' y) t t' →
      (f c).exec inp t' = (t'.need (P c)).setVar (.vec 8 .i64, p.at c y) (v c)) :
    Only (fun i => ∃ c < p.copies, i = p.at c y) t ((each p f).exec inp t) ∧
      (∀ c < p.copies, vc ((each p f).exec inp t) (p.at c y) = v c) ∧
      (t.ok = true → (∀ c < p.copies, P c = true) → ((each p f).exec inp t).ok = true) := by
  suffices ∀ n ≤ p.copies, let t' := (block ((List.range n).map f)).exec inp t
      Only (fun i => ∃ c < n, i = p.at c y) t t' ∧ (∀ c < n, vc t' (p.at c y) = v c) ∧
        (t.ok = true → (∀ c < n, P c = true) → t'.ok = true) from this _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => exact fun _ => ⟨.refl _, fun c h => absurd h (Nat.not_lt_zero c), fun h _ => h⟩
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    simp only [List.range_succ, List.map_append, block_append, List.map_cons, List.map_nil, block, Stmt.exec]
    rw [h n (by omega) _ h1]
    refine ⟨h1.put _ _ _ ⟨n, by omega, rfl⟩ fun i ⟨c, hc, e⟩ => ⟨c, by omega, e⟩, fun c hc => ?_, fun ho hP => ?_⟩
    · by_cases e : c = n
      · subst e; exact vc_same _ _ _
      · exact (vc_other _ _ _ _ fun e' => e (at_inj hy hy e').1).trans (h2 c (by omega))
    · exact Bool.and_eq_true_iff.2 ⟨h3 ho fun c hc => hP c (by omega), hP n (by omega)⟩

/-! ## One round in each lane -/

/-- Lane `j % 8`. -/
def lane (v : Vector (BitVec 64) 8) (j : Nat) : BitVec 64 := v[j % 8]'(Nat.mod_lt _ (by decide))

/-- Variable `y` in lane `j`, counted over all copies. -/
def val (p : Plan) (t : St) (y j : Nat) : BitVec 64 := lane (vc t (p.at (j / 8) y)) j

theorem lane_same (a : BitVec 64) (j : Nat) : lane (Vector.replicate 8 a) j = a := by simp [lane]

theorem lane_splat (e : Exp .i64) (env : Env) (j : Nat) : lane ((.splat e : V8).eval env) j = e.eval env :=
  lane_same _ j

theorem lane_bin (op : VBin) (a b : V8) (env : Env) (j : Nat) :
    lane ((.bin op a b : V8).eval env) j = op.eval (lane (a.eval env) j) (lane (b.eval env) j) := by
  simp only [lane, VExp.eval]
  exact Vector.getElem_zipWith ..

theorem lane_sel (op : CmpOp) (a b d e : V8) (env : Env) (j : Nat) :
    lane ((.sel op a b d e : V8).eval env) j =
      if op.eval (lane (a.eval env) j) (lane (b.eval env) j) then lane (d.eval env) j else lane (e.eval env) j :=
  Vector.getElem_ofFn ..

abbrev Plan.lanes (p : Plan) : Nat := 8 * p.copies

/-- Vectors with equal lanes are equal; `c` is the copy. -/
theorem vec_ext {u v : Vector (BitVec 64) 8} (c : Nat) (h : ∀ j, j / 8 = c → lane u j = lane v j) : u = v := by
  apply Vector.ext
  intro l hl
  have := h (8 * c + l) (by omega)
  simpa only [lane, Nat.mul_add_mod, Nat.mod_eq_of_lt hl] using this

theorem add_sub_same (a b : BitVec 64) : a + b - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem sum_step (a b c d : BitVec 64) : a + (c - d) + (b + d) = a + b + c := by
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_add, BitVec.toInt_sub, Int.add_bmod_bmod, Int.bmod_add_bmod]
  congr 1; omega

theorem sum_end {a b c d : BitVec 64} (h : a + b = c + b + d) : a = c + d := by
  have := congrArg (· - b) h
  simp only [BitVec.add_sub_cancel] at this
  rw [this]
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_add, BitVec.toInt_sub, Int.bmod_add_bmod, Int.bmod_sub_bmod]
  congr 1; omega

/-- What the loop does not change: words outside `W`, and the vectors made of them. `b` is the state at its start. -/
structure Fixed (p : Plan) (W : List Nat) (b t : St) : Prop where
  wd : ∀ w y, (w = .i64 → y ∉ W) → wd t w y = wd b w y
  pool : ∀ l ∈ p.pool, vc t (p.words + p.pool.idxOf l) = Vector.replicate 8 (l.exp.eval b.vars)
  iota : vc t p.iota = Vector.ofFn fun l : Fin 8 => BitVec.ofNat 64 l

variable {W D D' : List Nat} {x : Nat} {b : St}

theorem lane_op {op : BinOp} {o : VBin} (h : lanewise op = some o) (a b : BitVec 64) : o.eval a b = op.eval a b := by
  cases op <;> cases h <;> rfl

theorem shift_op {op : BinOp} {o : VBin} (h : shifts op = some o) (a b : BitVec 64) : o.eval a b = op.eval a b := by
  cases op <;> cases h <;> rfl

theorem leaf_eval (hf : ∀ l ∈ p.pool, vc t (p.words + p.pool.idxOf l) = Vector.replicate 8 (l.exp.eval b.vars))
    (l : Leaf) (h : l.exp.eval t.vars = l.exp.eval b.vars) :
    (leaf p l).eval t.vars = Vector.replicate 8 (l.exp.eval b.vars) := by
  unfold leaf
  split
  · exact hf l ‹_›
  · exact congrArg _ h

theorem exp_shift {op : BinOp} {o : VBin} (h : shifts op = some o) (c : Nat) (a : Exp .i64) (v : BitVec 64) :
    exp p W c (.bin op a (.lit (w := .i64) v)) = .bin o (exp p W c a) (.splat (.lit (w := .i64) v)) := by
  cases op <;> cases h <;> rfl

theorem exp_bin {op : BinOp} {o : VBin} (h : lanewise op = some o) (c : Nat) (a d : Exp .i64) :
    exp p W c (.bin op a d) = .bin o (exp p W c a) (exp p W c d) := by
  cases op <;> cases h <;> rfl

theorem okE_bin {op : BinOp} {a c : Exp .i64} (h : okE W D (.bin op a c) = true) : okE W D a = true ∧
    ((∃ o v, shifts op = some o ∧ c = .lit (w := .i64) v) ∨ ∃ o, lanewise op = some o ∧ okE W D c = true) := by
  rw [okE.eq_def] at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have h := h.2
  split at h
  · exact .inl ⟨_, _, ‹_›, rfl⟩
  · rw [Bool.and_eq_true] at h
    exact .inr ⟨_, (Option.isSome_iff_exists.1 h.1).choose_spec, h.2⟩

theorem truth_ofBool (b : Bool) : truth (BitVec.ofBool b) = b := by cases b <;> rfl

/-- Lane `j` of an expression is its value in round `j`. -/
theorem exp_eval {j : Nat} (hf : Fixed p W b t) (hu : ∀ y ∉ W, word u y = word b y)
    (hD : ∀ y ∈ D, y ∈ W ∧ val p t y j = word u y) : ∀ e : Exp .i64, okE W D e = true →
    lane ((exp p W (j / 8) e).eval t.vars) j = e.eval u.vars
  | .lit v, _ => by
    rw [exp, leaf_eval hf.pool (.lit v) rfl]
    exact lane_same _ j
  | .var y, h => by
    simp only [okE, decide_eq_true_eq] at h
    rw [exp]
    by_cases hy : y ∈ W
    · rw [ite_eq_left hy]
      exact (hD y (h.resolve_right fun n => n hy)).2
    · rw [ite_eq_right hy, leaf_eval hf.pool (.var y) (hf.wd _ _ fun _ => hy)]
      exact (lane_same _ j).trans (hu y hy).symm
  | .bin op a c, h => by
    obtain ⟨ha, ⟨o, v, ho, rfl⟩ | ⟨o, ho, hc⟩⟩ := okE_bin h
    · refine (congrArg (fun e : V8 => lane (e.eval t.vars) j) (exp_shift ho (j / 8) a v)).trans ?_
      rw [lane_bin, lane_splat, exp_eval hf hu hD a ha]
      exact shift_op ho _ _
    · rw [exp_bin ho, lane_bin, exp_eval hf hu hD a ha, exp_eval hf hu hD c hc]
      exact lane_op ho _ _
  | .sel (.cmp (w := .i64) op a c) d e, h => by
    simp only [okE, Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha, hc⟩, hd⟩, he⟩ := h
    rw [exp, lane_sel, exp_eval hf hu hD a ha, exp_eval hf hu hD c hc, exp_eval hf hu hD d hd, exp_eval hf hu hD e he]
    rw [Exp.eval, Exp.eval, truth_ofBool]; rfl

/-- The state `t` of the wide loop and the states `U j` of the rounds `i + j`, in the middle of the body. The variables
`D` are set. The body began in `t0` and `U0`; `b` is the state before the loop. -/
structure Rounds (p : Plan) (W : List Nat) (x i : Nat) (b t0 : St) (U0 : Nat → St) (D : List Nat) (t : St)
    (U : Nat → St) : Prop where
  fixed : Fixed p W b t
  words : ∀ w y, wd t w y = wd t0 w y
  start : word t x = BitVec.ofNat 64 i
  count : ∀ j < p.lanes, word (U j) x = BitVec.ofNat 64 (i + j)
  rest : ∀ j < p.lanes, ∀ w y, (w = .i64 → y ∉ W) → wd (U j) w y = wd b w y
  vals : ∀ j < p.lanes, ∀ y ∈ D, val p t y j = word (U j) y
  sums : ∀ j < p.lanes, ∀ a ∈ p.sums, word (U j) a = word (U0 j) a + (val p t a j - val p t0 a j)
  bufs : t.bufs = b.bufs
  bufU : ∀ j < p.lanes, (U j).bufs = b.bufs
  ok : (∀ j < p.lanes, (U j).ok = true) → t.ok = true

variable {i : Nat} {t0 : St} {U0 U : Nat → St}

theorem div_lt {j : Nat} (h : j < p.lanes) : j / 8 < p.copies := Nat.div_lt_of_lt_mul h

theorem val_other {t' : St} {y z j : Nat} (h : Only (fun i => ∃ c < p.copies, i = p.at c y) t t') (hy : y < p.base)
    (hz : z < p.base) (e : z ≠ y) : val p t' z j = val p t z j := by
  rw [val, h.vc _ fun ⟨c, _, e'⟩ => e (at_inj hz hy e').2]; rfl

theorem Fixed.only {t' : St} {y : Nat} (hf : Fixed p W b t) (h : Only (fun i => ∃ c < p.copies, i = p.at c y) t t')
    (hy : y < p.base) : Fixed p W b t' where
  wd w z n := (h.wd w z).trans (hf.wd w z n)
  pool l m := (h.vc _ fun ⟨c, hc, e⟩ => by have := at_lt hy hc; omega).trans (hf.pool l m)
  iota := (h.vc _ fun ⟨c, hc, e⟩ => by have := at_lt hy hc; simp only [Plan.iota] at e; omega).trans hf.iota

theorem shift_sum (a b c d : BitVec 64) : d - b + (a + (b - c)) = a + (d - c) := by
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_add, BitVec.toInt_sub, Int.add_bmod_bmod, Int.bmod_add_bmod]
  congr 1; omega

/-- A new value of `y` in all lanes and all rounds. -/
theorem Rounds.put {t' : St} {y : Nat} {v : Nat → Vector (BitVec 64) 8} {q : Nat → Bool} {r : Nat → BitVec 64}
    (R : Rounds p W x i b t0 U0 D t U) (hW : ∀ y ∈ W, y < p.base) (hs : ∀ a ∈ p.sums, a ∈ W) (hD : ∀ y ∈ D, y ∈ W)
    (hy : y ∈ W) (hx : y ≠ x) (h : Only (fun i => ∃ c < p.copies, i = p.at c y) t t') (hv : ∀ c < p.copies, vc t' (p.at c y) = v c)
    (ho : t.ok = true → (∀ j < p.lanes, q j = true) → t'.ok = true) (hD' : ∀ z ∈ D', z = y ∨ z ∈ D)
    (h1 : y ∈ D' → ∀ j < p.lanes, lane (v (j / 8)) j = r j)
    (h2 : y ∈ p.sums → ∀ j < p.lanes, r j - word (U j) y = lane (v (j / 8)) j - val p t y j) :
    Rounds p W x i b t0 U0 D' t' fun j => ((U j).need (q j)).setVar (.int .i64, y) (r j) := by
  have hb := hW y hy
  have here : ∀ j < p.lanes, val p t' y j = lane (v (j / 8)) j := fun j hj => by rw [val, hv _ (div_lt hj)]
  refine ⟨R.fixed.only h hb, fun w z => (h.wd w z).trans (R.words w z), (h.wd _ _).trans R.start, fun j hj => ?_, fun j hj w z n => ?_, fun j hj z hz => ?_, fun j hj a ha => ?_,
    h.bufs.trans R.bufs, R.bufU, fun hk => ho (R.ok fun j hj => ?_) fun j hj => ?_⟩
  · exact (wd_word _ _ _ _ _ _ fun e => hx (by cases e; rfl)).trans (R.count j hj)
  · refine (wd_word _ _ _ _ _ _ fun e => ?_).trans (R.rest j hj w z n)
    cases e; exact n rfl hy
  · by_cases e : z = y
    · subst e
      exact (here j hj).trans ((h1 hz j hj).trans (wd_same _ .i64 z _).symm)
    · have hz := (hD' z hz).resolve_left e
      exact (val_other h hb (hW z (hD z hz)) e).trans
        ((R.vals j hj z hz).trans (wd_word _ _ _ _ _ _ fun e' => e (by cases e'; rfl)).symm)
  · by_cases e : a = y
    · subst e
      refine (wd_same _ .i64 a _).trans ?_
      have h2 := h2 ha j hj
      have h3 := R.sums j hj a ha
      rw [here j hj]
      generalize word (U j) a = A, word (U0 j) a = B, val p t a j = C, val p t0 a j = E, lane (v (j / 8)) j = F at h2 h3 ⊢
      rw [← BitVec.sub_add_cancel (r j) A, h2, h3]
      exact shift_sum B C E F
    · rw [val_other h hb (hW a (hs a ha)) e]
      exact (wd_word _ _ _ _ _ _ fun e' => e (by cases e'; rfl)).trans (R.sums j hj a ha)
  · exact (Bool.and_eq_true_iff.1 (hk j hj)).1
  · exact (Bool.and_eq_true_iff.1 (hk j hj)).2

theorem Rounds.congr {U' : Nat → St} (R : Rounds p W x i b t0 U0 D t U) (h : ∀ j < p.lanes, U j = U' j) :
    Rounds p W x i b t0 U0 D t U' :=
  ⟨R.fixed, R.words, R.start, fun j hj => h j hj ▸ R.count j hj, fun j hj => h j hj ▸ R.rest j hj, fun j hj => h j hj ▸ R.vals j hj,
    fun j hj => h j hj ▸ R.sums j hj, R.bufs, fun j hj => h j hj ▸ R.bufU j hj, fun g => R.ok fun j hj => h j hj ▸ g j hj⟩

theorem shl_nat {n : Nat} (h : n < 2 ^ 60) (v : BitVec 64) (hv : v.toNat = 3) :
    (BinOp.shl.eval (BitVec.ofNat 64 n) v).toNat = 8 * n := by
  simp only [BinOp.eval, hv, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [show (3 % 64) = 3 from rfl]
  omega

theorem src_get {s t : St} (h : s.bufs = t.bufs) (src : Src) : src.get inp s = src.get inp t := by
  cases src <;> simp [Src.get, h]

/-- The wide body does one round in each lane. -/
theorem wide_rounds (hW : ∀ y ∈ W, y < p.base) (hs : ∀ a ∈ p.sums, a ∈ W) (hi : i + p.lanes ≤ 2 ^ 60) :
    ∀ (s : Stmt) {D D' : List Nat} {t : St} {U : Nat → St}, okS p W x s D = some D' → (∀ y ∈ sets s, y ∈ W ∧ y ≠ x) →
      (∀ y ∈ D, y ∈ W ∧ y ∉ p.sums) → Rounds p W x i b t0 U0 D t U →
      (∀ y ∈ D', y ∈ W ∧ y ∉ p.sums) ∧
        Rounds p W x i b t0 U0 D' ((wide p W x s).exec inp t) fun j => s.exec inp (U j) := by
  intro s
  have vset : ∀ {D D' : List Nat} {t : St} {U : Nat → St} {y : Nat} {e : Exp .i64} {f : Nat → V8},
      (∀ y ∈ D, y ∈ W ∧ y ∉ p.sums) → Rounds p W x i b t0 U0 D t U → y ∈ W → y ≠ x → (∀ z ∈ D', z = y ∨ z ∈ D) →
      (∀ c < p.copies, ∀ t', Only (fun i => ∃ c' < c, i = p.at c' y) t t' → (f c).eval t'.vars = (f c).eval t.vars) →
      (y ∈ D' → ∀ j < p.lanes, lane ((f (j / 8)).eval t.vars) j = e.eval (U j).vars) →
      (y ∈ p.sums → ∀ j < p.lanes, (show BitVec 64 from e.eval (U j).vars) - word (U j) y =
        lane ((f (j / 8)).eval t.vars) j - val p t y j) →
      Rounds p W x i b t0 U0 D' ((each p fun c => .vset 8 .i64 (p.at c y) (f c)).exec inp t)
        fun j => (Stmt.set .i64 y e).exec inp (U j) := by
    intro D D' t U y e f hD R hy hx hD' hf h1 h2
    obtain ⟨a, b, c⟩ := each_exec (inp := inp) (f := fun c => .vset 8 .i64 (p.at c y) (f c)) (P := fun _ => true)
      (v := fun c => (f c).eval t.vars) (t := t) (hW y hy) fun c hc t' ht' => by
        rw [need_true, Stmt.exec, hf c hc t' ht']
    have := R.put (q := fun _ => true) hW hs (fun y m => (hD y m).1) hy hx a b (fun h _ => c h fun _ _ => rfl) hD' h1 h2
    simp only [need_true] at this
    exact this
  -- an expression does not see the new values of the copies before
  have same : ∀ {D : List Nat} {t : St} {U : Nat → St} {y : Nat} (e : Exp .i64), okE W D e = true →
      (∀ y ∈ D, y ∈ W ∧ y ∉ p.sums) → Rounds p W x i b t0 U0 D t U → y ∈ W → ∀ c < p.copies, ∀ t',
      Only (fun i => ∃ c' < c, i = p.at c' y) t t' → (exp p W c e).eval t'.vars = (exp p W c e).eval t.vars := by
    intro D t U y e he hD R hy c hc t' ht
    refine vec_ext c fun j hj => ?_
    have hj' : j < p.lanes := by simp only [Plan.lanes]; omega
    subst hj
    have hu : ∀ y ∉ W, word (U j) y = word b y := fun z n => R.rest j hj' .i64 z fun _ => n
    have w : Only (fun i => ∃ c < p.copies, i = p.at c y) t t' := ht.weaken fun i ⟨c, h, e⟩ => ⟨c, by omega, e⟩
    refine (exp_eval (R.fixed.only w (hW y hy)) hu (fun z hz => ⟨(hD z hz).1, ?_⟩) e he).trans
      (exp_eval R.fixed hu (fun z hz => ⟨(hD z hz).1, R.vals j hj' z hz⟩) e he).symm
    refine Eq.trans ?_ (R.vals j hj' z hz)
    refine congrArg (lane · j) (ht.vc _ fun ⟨c', h, e'⟩ => ?_)
    have := (at_inj (hW z (hD z hz).1) (hW y hy) e').1
    omega
  have value : ∀ {D : List Nat} {t : St} {U : Nat → St} (e : Exp .i64), okE W D e = true →
      (∀ y ∈ D, y ∈ W ∧ y ∉ p.sums) → Rounds p W x i b t0 U0 D t U → ∀ j < p.lanes,
      lane ((exp p W (j / 8) e).eval t.vars) j = e.eval (U j).vars := fun e he hD R j hj =>
    exp_eval R.fixed (fun z n => R.rest j hj .i64 z fun _ => n) (fun z hz => ⟨(hD z hz).1, R.vals j hj z hz⟩) e he
  induction s with
  | skip =>
    intro D D' t U h _ hD R
    cases h; exact ⟨hD, R⟩
  | seq a b iha ihb =>
    intro D D' t U h hy hD R
    simp only [okS, Option.bind_eq_some_iff] at h
    obtain ⟨E, h1, h2⟩ := h
    simp only [sets, List.mem_append] at hy
    obtain ⟨hE, R'⟩ := iha h1 (fun y m => hy y (.inl m)) hD R
    exact ihb h2 (fun y m => hy y (.inr m)) hE R'
  | set w y e =>
    intro D D' t U h hy hD R
    cases w <;> try (cases h; done)
    obtain ⟨hyW, hx⟩ := hy y (List.mem_singleton.2 rfl)
    rw [okS.eq_def] at h
    simp only at h
    rw [wide.eq_def]
    simp only
    split at h
    · rename_i hsum
      rw [ite_eq_left hsum]
      split at h
      · rename_i z e
        split at h
        · rename_i hz
          obtain ⟨rfl, he⟩ := hz
          cases h
          refine ⟨hD, vset hD R hyW hx (fun z m => .inr m) (fun c hc t' ht => ?_) (fun m => absurd hsum (hD z m).2)
            fun _ j hj => ?_⟩
          · simp only [VExp.eval]
            rw [same e he hD R hyW c hc t' ht]
            refine congrArg (Vector.zipWith _ · _) (ht.vc _ fun ⟨c', h, e⟩ => ?_)
            have := (at_inj (hW z hyW) (hW z hyW) e).1
            omega
          · rw [lane_bin, value e he hD R j hj]
            change word (U j) z + _ - word (U j) z = val p t z j + _ - val p t z j
            exact (add_sub_same _ _).trans (add_sub_same _ _).symm
        · cases h
      · cases h
    · rename_i hsum
      rw [ite_eq_right hsum]
      split at h
      · rename_i he
        cases h
        exact ⟨List.forall_mem_cons.2 ⟨⟨hyW, hsum⟩, hD⟩, vset hD R hyW hx (fun z m => by simpa using m)
          (same e he hD R hyW) (fun _ => value e he hD R) fun m => absurd m hsum⟩
      · cases h
  | load w y src off =>
    intro D D' t U h hy hD R
    unfold okS at h
    split at h <;> try (cases h; done)
    · rename_i heq; cases heq
    · rename_i heq; cases heq
    · rename_i heq; cases heq
    rename_i y src z c heq
    cases heq
    split at h
    · rename_i hc
      obtain ⟨hsum, rfl, hc⟩ := hc
      cases h
      obtain ⟨hyW, hx⟩ := hy y (List.mem_singleton.2 rfl)
      obtain ⟨h1, h2, h3⟩ := each_exec (inp := inp) (t := t) (y := y)
        (f := fun c => .vload 8 .i64 (p.at c y) src (.bin .shl (.bin .add (.var z) (lit (8 * c))) (lit 3)))
        (v := fun c => Vector.ofFn fun l : Fin 8 => BitVec.ofNat 64 (readLE (src.get inp b) (8 * (i + 8 * c) + l * 8) 8))
        (P := fun c => decide (8 * (i + 8 * c) + 64 ≤ (src.get inp b).size)) (hW y hyW) fun c hc t' ht => by
          have e1 : src.get inp t' = src.get inp b := src_get (ht.bufs.trans R.bufs) src
          have hc8 : 8 * c < p.lanes := by simp only [Plan.lanes]; omega
          have e2 : ((Exp.bin .shl (.bin .add (.var z) (lit (8 * c))) (lit 3) : Exp .i64).eval t'.vars).toNat =
              8 * (i + 8 * c) := by
            have : (Exp.bin .add (.var z) (lit (8 * c)) : Exp .i64).eval t'.vars = BitVec.ofNat 64 (i + 8 * c) := by
              rw [BitVec.ofNat_add, ← R.start]
              exact congrArg (· + BitVec.ofNat 64 (8 * c)) (ht.wd .i64 z)
            rw [Exp.eval, this]
            exact shl_nat (by omega) _ rfl
          simp only [Stmt.exec, e1, e2, show laneOk 8 .i64 = true by decide, Bool.and_true]
          rfl
      refine ⟨List.forall_mem_cons.2 ⟨⟨hyW, hsum⟩, hD⟩, Rounds.congr (R.put
        (q := fun j => decide (8 * (i + j) + 8 ≤ (src.get inp b).size))
        (r := fun j => BitVec.ofNat 64 (readLE (src.get inp b) (8 * (i + j)) 8)) hW hs (fun y m => (hD y m).1) hyW hx h1 h2
        (fun ho hq => h3 ho fun c hc => ?_) (fun z m => by simpa using m) (fun _ j hj => ?_) fun m => absurd m hsum)
        fun j hj => ?_⟩
      · have := hq (8 * c + 7) (by simp only [Plan.lanes]; omega)
        simp only [decide_eq_true_eq] at this ⊢
        omega
      · refine (Vector.getElem_ofFn ..).trans ?_
        simp only
        congr 2
        omega
      · have e1 : src.get inp (U j) = src.get inp b := src_get (R.bufU j hj) src
        have e2 : ((Exp.bin .shl (.var z) (.lit c) : Exp .i64).eval (U j).vars).toNat = 8 * (i + j) := by
          rw [Exp.eval, show (Exp.var z : Exp .i64).eval (U j).vars = _ from R.count j hj]
          exact shl_nat (by omega) _ hc
        simp only [Stmt.exec, e1, e2]
        rfl
    · cases h
  | _ => intro D D' t U h; cases h

/-! ## All rounds of the loop with vectors -/

/-- The sum of the first `n` values. -/
def add (f : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => 0
  | n + 1 => add f n + f n

theorem loop_add (f : Nat → St → St) (d : Nat) : ∀ (n m i : Nat) (s : St),
    loop f d (n + m) i s = loop f d m (i + n * d) (loop f d n i s)
  | 0, m, i, s => by simp [loop]
  | n + 1, m, i, s => by
    rw [show n + 1 + m = (n + m) + 1 by omega, loop, loop, loop_add f d n m (i + d) (f i s)]
    congr 1
    rw [Nat.add_mul]; omega

/-- The body with vectors never sets words, the old body sets only words of `sets`. -/
theorem body_frame : ∀ (s : Stmt) {D D' : List Nat} (u : St), okS p W x s D = some D' → (∀ y ∈ sets s, y ∈ W) →
    (∀ w y, (w = .i64 → y ∉ W) → wd (s.exec inp u) w y = wd u w y) ∧ (s.exec inp u).bufs = u.bufs := by
  intro s
  induction s with
  | skip => intro _ _ u _ _; exact ⟨fun _ _ _ => rfl, rfl⟩
  | seq a b iha ihb =>
    intro D D' u h hy
    simp only [okS, Option.bind_eq_some_iff] at h
    obtain ⟨E, h1, h2⟩ := h
    simp only [sets, List.mem_append] at hy
    have ha := iha u h1 fun y m => hy y (.inl m)
    have hb := ihb (a.exec inp u) h2 fun y m => hy y (.inr m)
    exact ⟨fun w y n => (hb.1 w y n).trans (ha.1 w y n), hb.2.trans ha.2⟩
  | set w y e | load w y src off =>
    intro D D' u h hy
    cases w <;> try (cases h; done)
    exact ⟨fun w z n => wd_word _ _ _ _ _ _ fun e => by cases e; exact n rfl (hy _ (List.mem_singleton.2 rfl)), rfl⟩
  | _ => intro D D' u h; cases h

/-- Before a round of the wide loop, in `T`, and before the first of its rounds in the old loop, in `U`. -/
structure Inv (p : Plan) (W : List Nat) (x : Nat) (b T U : St) : Prop where
  words : ∀ w y, (w = .i64 → y ≠ x) → wd T w y = wd b w y
  pool : ∀ l ∈ p.pool, vc T (p.words + p.pool.idxOf l) = Vector.replicate 8 (l.exp.eval b.vars)
  iota : vc T p.iota = Vector.ofFn fun l : Fin 8 => BitVec.ofNat 64 l
  rest : ∀ w y, (w = .i64 → y ∉ W) → wd U w y = wd b w y
  sums : ∀ a ∈ p.sums, word U a = word b a + add (val p T a) p.lanes
  bufT : T.bufs = b.bufs
  bufU : U.bufs = b.bufs
  ok : U.ok = true → T.ok = true

/-- One round of a `for`. -/
abbrev round (inp : Nat → ByteArray) (x : Nat) (s : Stmt) (i : Nat) (t : St) : St :=
  s.exec inp (t.setVar (.int .i64, x) (BitVec.ofNat 64 i))

theorem round_later (inp : Nat → ByteArray) (x : Nat) (s : Stmt) (i : Nat) (t : St) : Later t (round inp x s i t) :=
  exec_later inp s (t.setVar (.int .i64, x) (BitVec.ofNat 64 i))

variable {T U1 : St} {s0 : Stmt}

theorem Inv.step (I : Inv p W x b T U1) (hx : x ∈ W) (hW : ∀ y ∈ W, y < p.base) (hs : ∀ a ∈ p.sums, a ∈ W ∧ a ≠ x)
    (hi : i + p.lanes ≤ 2 ^ 60) (hok : okS p W x s0 [x] = some D') (hS : ∀ y ∈ sets s0, y ∈ W ∧ y ≠ x) :
    Inv p W x b (round inp x (.seq (counters p x) (wide p W x s0)) i T) (loop (round inp x s0) 1 p.lanes i U1) := by
  have hN : 0 < p.lanes := by have := Nat.two_pow_pos p.log; simp only [Plan.lanes, Plan.copies]; omega
  let V := fun j => loop (round inp x s0) 1 j i U1
  have next : ∀ j, V (j + 1) = round inp x s0 (i + j) (V j) := fun j => by
    show loop _ _ _ _ _ = _
    rw [loop_add, Nat.mul_one]; rfl
  have hV : ∀ j, (∀ w y, (w = .i64 → y ∉ W) → wd (V j) w y = wd b w y) ∧ (V j).bufs = b.bufs := by
    intro j
    induction j with
    | zero => exact ⟨I.rest, I.bufU⟩
    | succ j ih =>
      rw [next]
      have h := body_frame (inp := inp) s0 ((V j).setVar (.int .i64, x) (BitVec.ofNat 64 (i + j))) hok fun y m => (hS y m).1
      refine ⟨fun w y n => ((h.1 w y n).trans (wd_word _ _ _ _ _ _ fun e => ?_)).trans (ih.1 w y n), h.2.trans ih.2⟩
      cases e; exact n rfl hx
  obtain ⟨c1, c2, c3⟩ := each_exec (inp := inp) (t := T.setVar (.int .i64, x) (BitVec.ofNat 64 i)) (y := x)
    (f := fun c => .vset 8 .i64 (p.at c x) (.bin .add (.splat (.bin .add (.var x) (lit (8 * c)))) (.var p.iota)))
    (v := fun c => Vector.ofFn fun l : Fin 8 => BitVec.ofNat 64 (i + 8 * c + l)) (P := fun _ => true) (hW x hx)
    fun c hc t' ht => by
      rw [need_true, Stmt.exec]
      congr 1
      refine vec_ext c fun j hj => ?_
      rw [lane_bin, lane_splat]
      have e1 : (Exp.bin .add (.var x) (lit (8 * c)) : Exp .i64).eval t'.vars = BitVec.ofNat 64 (i + 8 * c) := by
        rw [BitVec.ofNat_add]
        exact congrArg (· + BitVec.ofNat 64 (8 * c)) ((ht.wd .i64 x).trans (wd_same _ .i64 _ _))
      have e2 : vc t' p.iota = Vector.ofFn fun l : Fin 8 => BitVec.ofNat 64 l :=
        ((ht.vc _ fun ⟨c', h, e⟩ => by
          have := at_lt (hW x hx) (show c' < p.copies by omega)
          simp only [Plan.iota] at e; omega).trans (vc_word _ _ _ _ _)).trans I.iota
      rw [e1, show (VExp.var p.iota : V8).eval t'.vars = _ from e2]
      simp only [lane, Vector.getElem_ofFn, VBin.eval, ← BitVec.ofNat_add]
  generalize ht1 : (counters p x).exec inp (T.setVar (.int .i64, x) (BitVec.ofNat 64 i)) = t1
  rw [counters] at ht1
  rw [ht1] at c1 c2 c3
  have old : ∀ a ∈ p.sums, ∀ j < p.lanes, val p t1 a j = val p T a j := fun a ha j hj =>
    (val_other c1 (hW x hx) (hW a (hs a ha).1) (hs a ha).2).trans (congrArg (lane · j) (vc_word _ _ _ _ _))
  have wT : ∀ w y, (w = .i64 → y ≠ x) → wd t1 w y = wd b w y := fun w y n =>
    ((c1.wd w y).trans (wd_word _ _ _ _ _ _ fun e => by cases e; exact n rfl rfl)).trans (I.words w y n)
  have F0 : Fixed p W b (T.setVar (.int .i64, x) (BitVec.ofNat 64 i)) :=
    ⟨fun w y n => (wd_word _ _ _ _ _ _ fun e => by cases e; exact n rfl hx).trans
        (I.words w y fun e e' => n e (e' ▸ hx)),
      fun l m => (vc_word _ _ _ _ _).trans (I.pool l m), (vc_word _ _ _ _ _).trans I.iota⟩
  have R0 : Rounds p W x i b t1 V [x] t1 fun j => (V j).setVar (.int .i64, x) (BitVec.ofNat 64 (i + j)) := by
    refine ⟨F0.only c1 (hW x hx), fun _ _ => rfl, (c1.wd .i64 x).trans (wd_same _ .i64 _ _), fun j _ => wd_same _ .i64 _ _,
      fun j _ w y n => (wd_word _ _ _ _ _ _ fun e => by cases e; exact n rfl hx).trans ((hV j).1 w y n), fun j hj y m => ?_,
      fun j _ a ha => ?_, c1.bufs.trans I.bufT, fun j _ => (hV j).2, fun h => c3 (I.ok (h 0 hN)) fun _ _ => rfl⟩
    · cases List.mem_singleton.1 m
      rw [val, c2 _ (div_lt hj)]
      refine Eq.trans ?_ (wd_same _ .i64 _ _).symm
      simp only [lane, Vector.getElem_ofFn]
      congr 1; omega
    · rw [BitVec.sub_self, BitVec.add_zero]
      exact wd_word _ _ _ _ _ _ fun e => (hs a ha).2 (by cases e; rfl)
  have R := (wide_rounds (inp := inp) hW (fun a m => (hs a m).1) hi s0 hok hS (fun y m => by
    cases List.mem_singleton.1 m; exact ⟨hx, fun h => (hs _ h).2 rfl⟩) R0).2
  have R : Rounds p W x i b t1 V D' ((wide p W x s0).exec inp t1) fun j => V (j + 1) := R.congr fun j _ => (next j).symm
  show Inv p W x b ((wide p W x s0).exec inp ((counters p x).exec inp _)) (V p.lanes)
  rw [counters, ht1]
  refine ⟨fun w y n => (R.words w y).trans (wT w y n), R.fixed.pool, R.fixed.iota, (hV _).1, fun a ha => ?_, R.bufs, (hV _).2,
    fun h => R.ok fun j hj => ?_⟩
  · have key : ∀ n ≤ p.lanes, word (V n) a + add (val p T a) n = word U1 a + add (val p ((wide p W x s0).exec inp t1) a) n := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have h2 := R.sums n (by omega) a ha
        rw [old a ha n (by omega)] at h2
        rw [h2, add, add, sum_step, h1, BitVec.add_assoc]
    have h1 := key _ (Nat.le_refl _)
    rw [I.sums a ha] at h1
    exact sum_end h1
  · have h1 : V p.lanes = loop (round inp x s0) 1 (p.lanes - (j + 1)) (i + (j + 1) * 1) (V (j + 1)) := by
      rw [← loop_add]
      show loop _ _ _ _ _ = _
      congr 1; omega
    rw [h1] at h
    exact (loop_later (round_later inp x s0) _ _ _ _).1 h

theorem Inv.steps (hx : x ∈ W) (hW : ∀ y ∈ W, y < p.base) (hs : ∀ a ∈ p.sums, a ∈ W ∧ a ≠ x)
    (hok : okS p W x s0 [x] = some D') (hS : ∀ y ∈ sets s0, y ∈ W ∧ y ≠ x) :
    ∀ (n i : Nat) {T U1 : St}, Inv p W x b T U1 → i + n * p.lanes ≤ 2 ^ 60 →
      Inv p W x b (loop (round inp x (.seq (counters p x) (wide p W x s0))) p.lanes n i T)
        (loop (round inp x s0) 1 (n * p.lanes) i U1)
  | 0, _, _, _, I, _ => by rw [Nat.zero_mul]; exact I
  | n + 1, i, _, _, I, hi => by
    rw [Nat.add_mul, Nat.one_mul] at hi
    rw [show (n + 1) * p.lanes = p.lanes + n * p.lanes by rw [Nat.add_mul]; omega,
      loop_add (round inp x s0) 1 p.lanes, Nat.mul_one]
    exact Inv.steps hx hW hs hok hS n _ (I.step hx hW hs (by omega) hok hS) (by omega)

/-! ## Before the loop -/

theorem Leaf.eval_same (h : ∀ w y, wd t w y = wd s w y) (l : Leaf) : l.exp.eval t.vars = l.exp.eval s.vars :=
  eval_congr _ fun w y _ => h w y

theorem fill_exec : ∀ (ls : List Leaf) (n : Nat) (t : St),
    Only (fun i => n ≤ i ∧ i < n + ls.length) t ((fill n ls).exec inp t) ∧
      (∀ k (h : k < ls.length), vc ((fill n ls).exec inp t) (n + k) = Vector.replicate 8 (ls[k].exp.eval t.vars)) ∧
      ((fill n ls).exec inp t).ok = t.ok
  | [], n, t => ⟨.refl _, fun k h => absurd h (Nat.not_lt_zero k), rfl⟩
  | l :: ls, n, t => by
    let t1 := t.setVar (.vec 8 .i64, n) (Vector.replicate 8 (l.exp.eval t.vars))
    obtain ⟨h1, h2, h3⟩ := fill_exec ls (n + 1) t1
    have h0 : Only (fun i => i = n) t t1 := ⟨fun w y => wd_vec _ _ _ _ _, fun i m => vc_other _ _ _ _ m, rfl⟩
    refine ⟨h0.trans (h1.weaken fun i h => ?_) fun i h => ?_, fun k hk => ?_, h3⟩
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · cases k with
      | zero => exact (h1.vc n (by omega)).trans (vc_same _ _ _)
      | succ k =>
        rw [show n + (k + 1) = n + 1 + k by omega]
        exact (h2 k (by simpa using hk)).trans (congrArg _ (Leaf.eval_same h0.wd _))

theorem append_get (A B : Vector (BitVec 64) 8) {k : Nat} (h : k < 16) :
    (A ++ B).toArray.getD k 0 = if k < 8 then lane A k else lane B k := by
  rw [Vector.toArray_append, Array.getD_eq_getD_getElem?, Array.getElem?_append]
  simp only [Vector.size_toArray, lane]
  split
  · rw [Vector.getElem?_toArray, Vector.getElem?_eq_getElem ‹_›, Option.getD_some]
    congr 1; omega
  · rw [Vector.getElem?_toArray, Vector.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 1; omega

theorem lane_window {n l : Nat} (hn : n < 8) (hl : l < 8) (a d : V8) (env : Env) :
    lane ((window n a d).eval env) l = if l + n < 8 then lane (a.eval env) (l + n) else lane (d.eval env) (l + n) := by
  have h : maskAt ((List.range 8).map (· + n)) 8 (l % 8) = l + n := by
    simp only [maskAt, Nat.mod_eq_of_lt hl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl, Option.map_some,
      Option.getD_some]
    omega
  refine (Vector.getElem_ofFn ..).trans ?_
  exact (congrArg (fun k => (a.eval env ++ d.eval env).toArray.getD k 0) h).trans (append_get _ _ (by omega))

theorem count_eval (env : Env) : count.eval env = Vector.ofFn fun l : Fin 8 => BitVec.ofNat 64 l := by
  refine vec_ext 0 fun j hj => ?_
  have hj : j < 8 := by omega
  have e : lane (count.eval env) j = BitVec.ofNat 64 j := by
    simp only [count, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldl]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      simp (discharger := decide) only [lane_window, lane_splat, Nat.reduceAdd, Nat.reduceLT]
      rfl
  rw [e]
  simp only [lane, Vector.getElem_ofFn, Nat.mod_eq_of_lt hj]

theorem zeros_exec : ∀ (ls : List Nat) (t : St), (∀ a ∈ ls, a < p.base) →
    let t' := (block (ls.map fun a => each p fun c => .vset 8 .i64 (p.at c a) (.splat (lit 0)))).exec inp t
    Only (fun i => ∃ a ∈ ls, ∃ c < p.copies, i = p.at c a) t t' ∧
      (∀ a ∈ ls, ∀ c < p.copies, vc t' (p.at c a) = Vector.replicate 8 0) ∧ (t.ok = true → t'.ok = true)
  | [], t, _ => ⟨.refl _, fun _ h => absurd h List.not_mem_nil, id⟩
  | a :: ls, t, hb => by
    obtain ⟨a1, a2, a3⟩ := each_exec (inp := inp) (f := fun c => .vset 8 .i64 (p.at c a) (.splat (lit 0))) (P := fun _ => true)
      (v := fun c => Vector.replicate 8 0) (t := t) (hb a (by simp)) fun c hc t' ht' => by rw [need_true]; rfl
    obtain ⟨b1, b2, b3⟩ := zeros_exec ls ((each p fun c => .vset 8 .i64 (p.at c a) (.splat (lit 0))).exec inp t)
      fun a m => hb a (.tail _ m)
    refine ⟨(a1.weaken fun i ⟨c, h, e⟩ => ⟨a, by simp, c, h, e⟩).trans (b1.weaken fun i ⟨a, m, h⟩ => ⟨a, .tail _ m, h⟩)
      fun _ => id, fun z hz c hc => ?_, fun h => b3 (a3 h fun _ _ => rfl)⟩
    by_cases m : z ∈ ls
    · exact b2 z m c hc
    · have e : z = a := by simpa [m] using hz
      subst e
      refine (b1.vc _ fun ⟨a', m', c', _, e⟩ => m ?_).trans (a2 c hc)
      exact (at_inj (hb z (by simp)) (hb a' (.tail _ m')) e).2 ▸ m'

theorem add_zero {f : Nat → BitVec 64} : ∀ n, (∀ j < n, f j = 0) → add f n = 0
  | 0, _ => rfl
  | n + 1, h => by rw [add, add_zero n fun j hj => h j (by omega), h n (by omega)]; rfl

theorem pre_exec (b : St) (hs : ∀ a ∈ p.sums, a < p.base) : Inv p W x b ((pre p).exec inp b) b := by
  unfold pre
  have hc := count_eval
  generalize count = q at hc ⊢
  obtain ⟨a1, a2, a3⟩ := fill_exec (inp := inp) p.pool p.words b
  let t1 := (fill p.words p.pool).exec inp b
  let t2 := t1.setVar (.vec 8 .i64, p.iota) (q.eval t1.vars)
  have h2 : Only (fun i => i = p.iota) t1 t2 := ⟨fun w y => wd_vec _ _ _ _ _, fun i m => vc_other _ _ _ _ m, rfl⟩
  obtain ⟨c1, c2, c3⟩ := zeros_exec (inp := inp) p.sums t2 hs
  have old : ∀ i, p.words ≤ i → ¬ ∃ a ∈ p.sums, ∃ c < p.copies, i = p.at c a := fun i h ⟨a, m, c, hc, e⟩ => by
    have := at_lt (hs a m) hc; omega
  refine ⟨fun w y _ => ((c1.wd w y).trans (h2.wd w y)).trans (a1.wd w y), fun l m => ?_, ?_, fun _ _ _ => rfl, fun a m => ?_,
    (c1.bufs.trans h2.bufs).trans a1.bufs, rfl, fun h => c3 (a3.trans h)⟩
  · have hl := List.idxOf_lt_length_of_mem m
    refine (c1.vc _ (old _ (by omega))).trans ((h2.vc _ fun e => ?_).trans ((a2 _ hl).trans ?_))
    · simp only [Plan.iota] at e; omega
    · rw [List.getElem_idxOf]
  · exact (c1.vc _ (old _ (by simp only [Plan.iota]; omega))).trans ((vc_same _ _ _).trans (hc _))
  · refine ((congrArg (word b a + ·) (add_zero _ fun j hj => ?_)).trans (BitVec.add_zero _)).symm
    exact (congrArg (lane · j) (c2 a m _ (div_lt hj))).trans (lane_same 0 j)

theorem pre_words (b : St) (hs : ∀ a ∈ p.sums, a < p.base) (w : IntWidth) (y : Nat) :
    wd ((pre p).exec inp b) w y = wd b w y :=
  ((zeros_exec p.sums _ hs).1.wd w y).trans ((wd_vec _ _ _ _ _).trans ((fill_exec p.pool p.words b).1.wd w y))

/-! ## The sums of the lanes -/

theorem add_add (f : Nat → BitVec 64) (n : Nat) : ∀ m, add f (n + m) = add f n + add (fun j => f (n + j)) m
  | 0 => (BitVec.add_zero _).symm
  | m + 1 => by rw [← Nat.add_assoc, add, add_add f n m, add, BitVec.add_assoc]

theorem add_both (f g : Nat → BitVec 64) : ∀ n, add (fun j => f j + g j) n = add f n + add g n
  | 0 => rfl
  | n + 1 => by rw [add, add_both f g n, add, add]; ac_rfl

theorem add_congr {f g : Nat → BitVec 64} : ∀ n, (∀ j < n, f j = g j) → add f n = add g n
  | 0, _ => rfl
  | n + 1, h => by rw [add, add, add_congr n fun j hj => h j (by omega), h n (by omega)]

theorem add_rows (f : Nat → BitVec 64) : ∀ n, add f (8 * n) = add (fun l => add (fun c => f (8 * c + l)) n) 8
  | 0 => rfl
  | n + 1 => by
    rw [Nat.mul_add, Nat.mul_one, add_add f (8 * n) 8, add_rows f n, ← add_both]; rfl

theorem turn_exec (n a : Nat) (hn : n < 8) (t : St) :
    let t' := (Stmt.vset 8 .i64 a (.bin .add (.var a) (window n (.var a) (.var a)))).exec inp t
    Only (fun i => i = a) t t' ∧ (∀ l < 8, lane (vc t' a) l = lane (vc t a) l + lane (vc t a) (l + n)) ∧ t'.ok = t.ok := by
  refine ⟨⟨fun w y => wd_vec _ _ _ _ _, fun i m => vc_other _ _ _ _ m, rfl⟩, fun l hl => ?_, rfl⟩
  refine (congrArg (lane · l) (vc_same _ _ _)).trans ((lane_bin _ _ _ _ _).trans ?_)
  rw [lane_window hn hl]
  exact congrArg (lane (vc t a) l + ·) (ite_self _)

theorem at_zero (a : Nat) : p.at 0 a = a := by simp [Plan.at]

/-- Copy 0 gets the sums of the copies. -/
theorem copies_exec {a : Nat} (ha : a < p.base) (t : St) : ∀ n < p.copies,
    let t' := (block ((List.range n).map fun c => .vset 8 .i64 a (.bin .add (.var a) (.var (p.at (c + 1) a))))).exec inp t
    Only (fun i => i = a) t t' ∧ (∀ l < 8, lane (vc t' a) l = add (fun c => val p t a (8 * c + l)) (n + 1)) ∧ t'.ok = t.ok
  | 0, _ => ⟨.refl _, fun l hl => by
      have e : (8 * 0 + l) / 8 = 0 := by omega
      rw [add, add, val, e, at_zero, Nat.mul_zero, Nat.zero_add]
      exact (BitVec.zero_add _).symm, rfl⟩
  | n + 1, hn => by
    obtain ⟨h1, h2, h3⟩ := copies_exec ha t n (by omega)
    simp only [List.range_succ, List.map_append, block_append, List.map_cons, List.map_nil, block, Stmt.exec]
    refine ⟨h1.trans ⟨fun w y => wd_vec _ _ _ _ _, fun i m => vc_other _ _ _ _ m, rfl⟩ fun _ => id, fun l hl => ?_, h3⟩
    refine (congrArg (lane · l) (vc_same _ _ _)).trans ((lane_bin _ _ _ _ _).trans ?_)
    rw [add]
    refine Eq.trans (congrArg (· + _) (h2 l hl)) (congrArg (add (fun c => val p t a (8 * c + l)) (n + 1) + ·) ?_)
    have e : (8 * (n + 1) + l) / 8 = n + 1 := by omega
    have e' : (8 * (n + 1) + l) % 8 = l % 8 := by omega
    have n0 : p.at (n + 1) a ≠ a := fun e => by
      have := (at_inj (p := p) ha ha (e.trans (at_zero a).symm)).1; omega
    simp only [val, lane, e, e']
    exact congrArg (fun v : Vector (BitVec 64) 8 => v[l % 8]'(Nat.mod_lt _ (by decide))) (h1.vc _ n0)

theorem get_zero (v : Vector (BitVec 64) 8) : v.toArray.getD 0 0 = lane v 0 := by simp [lane, Array.getD]

theorem total_exec {a : Nat} (ha : a < p.base) (t : St) :
    let t' := (total p a).exec inp t
    (∀ w y, (w = .i64 → y ≠ a) → wd t' w y = wd t w y) ∧ word t' a = word t a + add (val p t a) p.lanes ∧
      (∀ i, i ≠ a → vc t' i = vc t i) ∧ t'.bufs = t.bufs ∧ t'.ok = t.ok := by
  have hp : 0 < p.copies := Nat.two_pow_pos _
  obtain ⟨a1, a2, a3⟩ := copies_exec (inp := inp) ha t (p.copies - 1) (by omega)
  unfold total
  simp only [Stmt.exec.eq_2]
  generalize (block _).exec inp t = t1 at a1 a2 a3 ⊢
  obtain ⟨b1, b2, b3⟩ := turn_exec (inp := inp) 4 a (by decide) t1
  generalize (Stmt.vset 8 .i64 a _).exec inp t1 = t2 at b1 b2 b3 ⊢
  obtain ⟨c1, c2, c3⟩ := turn_exec (inp := inp) 2 a (by decide) t2
  generalize (Stmt.vset 8 .i64 a _).exec inp t2 = t3 at c1 c2 c3 ⊢
  obtain ⟨d1, d2, d3⟩ := turn_exec (inp := inp) 1 a (by decide) t3
  generalize (Stmt.vset 8 .i64 a _).exec inp t3 = t4 at d1 d2 d3 ⊢
  have o := ((a1.trans b1 fun _ => id).trans c1 fun _ => id).trans d1 fun _ => id
  refine ⟨fun w y n => (wd_word _ _ _ _ _ _ fun e => by cases e; exact n rfl rfl).trans (o.wd w y), ?_,
    fun i n => (vc_word _ _ _ _ _).trans (o.vc i n), o.bufs, d3.trans (c3.trans (b3.trans a3))⟩
  refine (wd_same _ .i64 a _).trans ?_
  refine Eq.trans (get_zero _) ?_
  rw [lane_bin, lane_splat, show p.lanes = 8 * p.copies from rfl, add_rows]
  have e0 : (Exp.var a : Exp .i64).eval t4.vars = word t a := o.wd .i64 a
  rw [e0]
  refine (BitVec.add_comm _ _).trans (congrArg (word t a + ·) ?_)
  have s1 : ∀ l < 8, lane (vc t1 a) l = add (fun c => val p t a (8 * c + l)) p.copies := fun l hl => by
    rw [a2 l hl, show p.copies - 1 + 1 = p.copies by omega]
  refine (d2 0 (by decide)).trans ?_
  rw [c2 0 (by decide), c2 (0 + 1) (by decide), b2 0 (by decide), b2 (0 + 2) (by decide), b2 (0 + 1) (by decide), b2 (0 + 1 + 2) (by decide)]
  simp only [Nat.zero_add, Nat.reduceAdd, add]
  rw [s1 0 (by decide), s1 1 (by decide), s1 2 (by decide), s1 3 (by decide), s1 4 (by decide), s1 5 (by decide),
    s1 6 (by decide), s1 7 (by decide)]
  generalize add _ _ = x0, add _ _ = x1, add _ _ = x2, add _ _ = x3, add _ _ = x4, add _ _ = x5, add _ _ = x6, add _ _ = x7
  rw [show ∀ v : BitVec 64, (0 : BitVec 64) + v = v from fun _ => BitVec.zero_add _]
  ac_rfl

theorem totals_exec : ∀ (ls : List Nat) (t : St), ls.Nodup → (∀ a ∈ ls, a < p.base) →
    let t' := (block (ls.map (total p))).exec inp t
    (∀ w y, (w = .i64 → y ∉ ls) → wd t' w y = wd t w y) ∧ (∀ a ∈ ls, word t' a = word t a + add (val p t a) p.lanes) ∧
      t'.bufs = t.bufs ∧ t'.ok = t.ok
  | [], _, _, _ => ⟨fun _ _ _ => rfl, fun _ h => absurd h List.not_mem_nil, rfl, rfl⟩
  | a :: ls, t, hn, hb => by
    have ha := hb a (.head _)
    obtain ⟨a1, a2, a3, a4, a5⟩ := total_exec (inp := inp) ha t
    obtain ⟨b1, b2, b3, b4⟩ := totals_exec ls ((total p a).exec inp t) (List.nodup_cons.1 hn).2 fun a m => hb a (.tail _ m)
    have hn := (List.nodup_cons.1 hn).1
    refine ⟨fun w y n => (b1 w y fun e m => n e (.tail _ m)).trans (a1 w y fun e m => n e (m ▸ .head _)), fun z hz => ?_,
      b3.trans a4, b4.trans a5⟩
    rcases List.mem_cons.1 hz with rfl | m
    · exact (b1 .i64 z fun _ => hn).trans a2
    · have e : z ≠ a := fun e => hn (e ▸ m)
      refine (b2 z m).trans ?_
      rw [show word ((total p a).exec inp t) z = word t z from a1 .i64 z fun _ => e]
      refine congrArg (word t z + ·) (add_congr _ fun j _ => congrArg (lane · j) (a3 _ fun e' => e ?_))
      exact (at_inj (p := p) (hb z hz) ha (e'.trans (at_zero a).symm)).2

end X86Lower.Wide
