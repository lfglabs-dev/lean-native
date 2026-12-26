import X86Lower.WidenProof

/-!
# `widen` keeps the meaning: whole loops and programs
-/

namespace X86Lower.Wide

open LeanNative.Loop LeanNative.Backend.TargetIR

/-- The words with 64 bits in `Z` and all others agree, and the buffers; if `s` is in contract, so is `t`. -/
structure Agree (Z : Nat → Prop) (s t : St) : Prop where
  wd : ∀ w y, (w = .i64 → Z y) → wd s w y = wd t w y
  bufs : s.bufs = t.bufs
  ok : s.ok = true → t.ok = true

abbrev Rel := Agree fun _ => True

variable {Z Z' : Nat → Prop} {s t u a b : St} {inp : Nat → ByteArray} {p : Plan} {W D D' : List Nat} {x : Nat}

theorem Agree.weaken (h : Agree Z s t) (f : ∀ y, Z' y → Z y) : Agree Z' s t :=
  ⟨fun w y g => h.wd w y fun e => f y (g e), h.bufs, h.ok⟩

theorem Rel.refl (s : St) : Rel s s := ⟨fun _ _ _ => rfl, rfl, id⟩

theorem Rel.trans (h : Rel s t) (h' : Rel t u) : Rel s u :=
  ⟨fun w y e => (h.wd w y e).trans (h'.wd w y e), h.bufs.trans h'.bufs, fun o => h'.ok (h.ok o)⟩

theorem Agree.need (h : Agree Z s t) (c : Bool) : Agree Z (s.need c) (t.need c) :=
  ⟨h.wd, h.bufs, fun o => Bool.and_eq_true_iff.2 ⟨h.ok (Bool.and_eq_true_iff.1 o).1, (Bool.and_eq_true_iff.1 o).2⟩⟩

theorem Agree.setVar (h : Agree Z s t) (w : IntWidth) (y : Nat) (v : BitVec w.bits) (hZ : ∀ z, Z' z → Z z ∨ w = .i64 ∧ z = y) :
    Agree Z' (s.setVar (.int w, y) v) (t.setVar (.int w, y) v) := by
  refine ⟨fun w' z g => ?_, h.bufs, h.ok⟩
  by_cases e : (w', z) = (w, y)
  · cases e; exact (wd_same _ _ _ _).trans (wd_same _ _ _ _).symm
  · refine (wd_word _ _ _ _ _ _ e).trans ((h.wd w' z fun e' => ?_).trans (wd_word _ _ _ _ _ _ e).symm)
    exact (hZ z (g e')).resolve_right fun ⟨e1, e2⟩ => e (by rw [e', e1, e2])

theorem Agree.eval (h : Agree Z s t) {w : IntWidth} (e : Exp w) (hr : ∀ y ∈ reads e, Z y) : e.eval s.vars = e.eval t.vars :=
  eval_congr e fun w y m => h.wd w y fun _ => hr y m

theorem Agree.eval' (h : Rel s t) {w : IntWidth} (e : Exp w) : e.eval s.vars = e.eval t.vars := h.eval e fun _ _ => trivial

theorem Agree.put (h : Rel s t) (w : IntWidth) (y : Nat) (v : BitVec w.bits) : Rel (s.setVar (.int w, y) v) (t.setVar (.int w, y) v) :=
  h.setVar w y v fun _ _ => .inl trivial

/-! ## Statements without vectors, with other bodies -/

theorem loop_rel {f g : Nat → St → St} (h : ∀ i s t, Rel s t → Rel (f i s) (g i t)) (d : Nat) :
    ∀ (n i : Nat) {s t : St}, Rel s t → Rel (loop f d n i s) (loop g d n i t)
  | 0, _, _, _, r => r
  | n + 1, i, _, _, r => loop_rel h d n _ (h i _ _ r)

def Sim (inp : Nat → ByteArray) (s s' : Stmt) : Prop := ∀ a b, Rel a b → Rel (s.exec inp a) (s'.exec inp b)

theorem Sim.for_ {s s' : Stmt} (h : Sim inp s s') (x : Nat) (lo hi d : Exp .i64) : Sim inp (.for_ x lo hi d s) (.for_ x lo hi d s') := by
  intro a b r
  simp only [Stmt.exec, r.eval' lo, r.eval' hi, r.eval' d]
  rw [show a.vars.get (.i64, x) = b.vars.get (.i64, x) from r.wd .i64 x fun _ => trivial]
  exact (loop_rel (fun i s t r => h _ _ (r.put .i64 x (BitVec.ofNat 64 i))) _ _ _ (r.need _)).put .i64 x _

theorem Sim.while_ {s s' : Stmt} (h : Sim inp s s') (f : Exp .i64) (c : Exp .i1) : Sim inp (.while_ f c s) (.while_ f c s') := by
  intro a b r
  simp only [Stmt.exec, r.eval' f]
  generalize (f.eval b.vars).toNat = n
  induction n generalizing a b with
  | zero => simp only [whileLoop, r.eval' c]; exact r.need _
  | succ n ih =>
    simp only [whileLoop, r.eval' c]
    split
    · exact ih _ _ (h _ _ r)
    · exact r

theorem Sim.ite {s s' u u' : Stmt} (h : Sim inp s s') (h' : Sim inp u u') (c : Exp .i1) : Sim inp (.ite c s u) (.ite c s' u') := by
  intro a b r
  simp only [Stmt.exec, r.eval' c]
  split
  · exact h _ _ r
  · exact h' _ _ r

theorem Sim.alloc {s s' : Stmt} (h : Sim inp s s') (b : Nat) (n : Exp .i64) : Sim inp (.alloc b n s) (.alloc b n s') := by
  intro a c r
  simp only [Stmt.exec, r.eval' n]
  have q := h (a.push b (n.eval c.vars).toNat) (c.push b (n.eval c.vars).toNat) ⟨r.wd, by simp only [St.push, r.bufs], fun o => by
    simp only [St.push, Bool.and_eq_true] at o ⊢; exact ⟨r.ok o.1, o.2⟩⟩
  exact ⟨q.wd, by simp only [q.bufs, r.bufs], q.ok⟩

theorem Sim.store (w : IntWidth) (d : Nat) (o : Exp .i64) (e : Exp w) : Sim inp (.store w d o e) (.store w d o e) := by
  intro a b r
  simp only [Stmt.exec, r.eval' o, r.eval' e, r.bufs]
  split
  · exact ⟨r.wd, rfl, r.ok⟩
  · exact r.need false

theorem Sim.load (w : IntWidth) (y : Nat) (src : Src) (o : Exp .i64) : Sim inp (.load w y src o) (.load w y src o) := by
  intro a b r
  simp only [Stmt.exec, r.eval' o, src_get r.bufs]
  exact (r.need _).put w y _

theorem Sim.set (w : IntWidth) (y : Nat) (e : Exp w) : Sim inp (.set w y e) (.set w y e) := by
  intro a b r
  simp only [Stmt.exec, r.eval' e]
  exact r.put w y _

theorem Sim.same (s : Stmt) (h : scalar s = true) : Sim inp s s := by
  induction s with
  | skip => exact fun _ _ => id
  | seq a b iha ihb =>
    simp only [scalar, Bool.and_eq_true] at h
    exact fun s t r => ihb h.2 _ _ (iha h.1 _ _ r)
  | set w y e => exact .set w y e
  | load w y src o => exact .load w y src o
  | store w d o e => exact .store w d o e
  | ite c a b iha ihb =>
    simp only [scalar, Bool.and_eq_true] at h
    exact (iha h.1).ite (ihb h.2) c
  | for_ x lo hi d s ih => exact (ih h).for_ x lo hi d
  | while_ f c s ih => exact (ih h).while_ f c
  | alloc b n s ih => exact (ih h).alloc b n
  | _ => cases h

/-! ## The last rounds -/

theorem okE_reads : ∀ e : Exp .i64, okE W D e = true → ∀ y ∈ reads e, y ∈ D ∨ y ∉ W
  | .lit _, _ => fun _ h => absurd h List.not_mem_nil
  | .var _, h => fun y m => by cases List.mem_singleton.1 m; simpa [okE] using h
  | .bin op a c, h => by
    obtain ⟨ha, hc⟩ := okE_bin h
    intro y m
    rcases List.mem_append.1 m with m | m
    · exact okE_reads a ha y m
    · rcases hc with ⟨o, v, _, rfl⟩ | ⟨o, _, hc⟩
      · exact absurd m List.not_mem_nil
      · exact okE_reads c hc y m
  | .sel (.cmp (w := .i64) op a c) d e, h => by
    simp only [okE, Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha, hc⟩, hd⟩, he⟩ := h
    intro y m
    simp only [reads, List.mem_append] at m
    rcases m with (m | m) | m | m
    · exact okE_reads a ha y m
    · exact okE_reads c hc y m
    · exact okE_reads d hd y m
    · exact okE_reads e he y m

/-- Words that agree when `D` are set. -/
abbrev Known (p : Plan) (W D : List Nat) (y : Nat) : Prop := y ∉ W ∨ y ∈ p.sums ∨ y ∈ D

/-- The body gives equal values to what it sets. -/
theorem body_agree : ∀ (s : Stmt) {D D' : List Nat} {t u : St}, okS p W x s D = some D' → x ∈ D → Agree (Known p W D) t u →
    (∀ y ∈ D, y ∈ D') ∧ Agree (Known p W D') (s.exec inp t) (s.exec inp u) := by
  intro s
  have vset : ∀ {D : List Nat} {t u : St} (e : Exp .i64), okE W D e = true → Agree (Known p W D) t u →
      e.eval t.vars = e.eval u.vars := fun e he r => r.eval e fun y m =>
    (okE_reads e he y m).elim (fun h => .inr (.inr h)) .inl
  induction s with
  | skip => intro D D' t u h _ r; cases h; exact ⟨fun _ => id, r⟩
  | seq a b iha ihb =>
    intro D D' t u h hx r
    simp only [okS, Option.bind_eq_some_iff] at h
    obtain ⟨E, h1, h2⟩ := h
    obtain ⟨a1, a2⟩ := iha h1 hx r
    obtain ⟨b1, b2⟩ := ihb h2 (a1 x hx) a2
    exact ⟨fun y m => b1 y (a1 y m), b2⟩
  | set w y e =>
    intro D D' t u h hx r
    cases w <;> try (cases h; done)
    rw [okS.eq_def] at h
    simp only at h
    split at h
    · rename_i hsum
      split at h
      · rename_i z e
        split at h
        · rename_i hz
          obtain ⟨rfl, he⟩ := hz
          cases h
          refine ⟨fun _ => id, ?_⟩
          have e1 : (Exp.bin .add (.var z) e : Exp .i64).eval t.vars = (Exp.bin .add (.var z) e : Exp .i64).eval u.vars := by
            rw [Exp.eval, vset e he r, show (Exp.var z : Exp .i64).eval t.vars = (Exp.var z : Exp .i64).eval u.vars from
              r.wd .i64 z fun _ => .inr (.inl hsum), ← Exp.eval]
          rw [Stmt.exec, Stmt.exec, e1]
          exact r.setVar .i64 z _ fun _ => .inl
        · cases h
      · cases h
    · split at h
      · rename_i he
        cases h
        refine ⟨fun _ => .tail _, ?_⟩
        rw [Stmt.exec, Stmt.exec, vset e he r]
        refine r.setVar .i64 y _ fun z m => ?_
        rcases m with m | m | m
        · exact .inl (.inl m)
        · exact .inl (.inr (.inl m))
        · rcases List.mem_cons.1 m with e | m
          · exact .inr ⟨rfl, e⟩
          · exact .inl (.inr (.inr m))
      · cases h
  | load w y src off =>
    intro D D' t u h hx r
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
      refine ⟨fun _ => .tail _, ?_⟩
      have e1 := r.eval (Exp.bin .shl (.var z) (.lit c) : Exp .i64) fun y m => by
        cases List.mem_singleton.1 (show y ∈ [z] by simpa [reads] using m); exact .inr (.inr hx)
      simp only [Stmt.exec, e1, src_get r.bufs]
      refine (r.need _).setVar .i64 y _ fun z m => ?_
      rcases m with m | m | m
      · exact .inl (.inl m)
      · exact .inl (.inr (.inl m))
      · rcases List.mem_cons.1 m with e | m
        · exact .inr ⟨rfl, e⟩
        · exact .inl (.inr (.inr m))
    · cases h
  | _ => intro D D' t u h; cases h

theorem tail_rel {s : Stmt} (hok : okS p W x s [x] = some D') (hW : ∀ y, y ∉ W ∨ y ∈ p.sums ∨ y ∈ D') {n : Nat} (hn : 0 < n)
    (i : Nat) {t u : St} (r : Agree (Known p W []) t u) :
    Rel (loop (round inp x s) 1 n i t) (loop (round inp x s) 1 n i u) := by
  have one : ∀ i t u, Agree (Known p W []) t u → Rel (round inp x s i t) (round inp x s i u) := fun i t u r =>
    (body_agree s hok (.head _) (r.setVar .i64 x (BitVec.ofNat 64 i) fun z m => by
      rcases m with m | m | m
      · exact .inl (.inl m)
      · exact .inl (.inr (.inl m))
      · exact .inr ⟨rfl, List.mem_singleton.1 m⟩)).2.weaken fun y _ => hW y
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact loop_rel (fun i s t r => one i s t (r.weaken fun _ _ => trivial)) 1 n (i + 1) (one i t u r)

/-! ## The new loops -/

theorem lit_nat {n : Nat} (h : n < 2 ^ 64) (env : Env) : (show BitVec 64 from (lit n).eval env).toNat = n :=
  Nat.mod_eq_of_lt h

theorem lanes_pow (p : Plan) : p.lanes = 2 ^ (3 + p.log) := by
  simp only [Plan.lanes, Plan.copies, Nat.pow_add]

theorem lanes_lt (h : p.log ≤ 3) : 0 < p.lanes ∧ p.lanes ≤ 64 := by
  have : p.log = 0 ∨ p.log = 1 ∨ p.log = 2 ∨ p.log = 3 := by omega
  rcases this with e | e | e | e <;> simp [Plan.lanes, Plan.copies, e]

theorem long_nat (A B n : BitVec 64) (k : Nat) (hn : n.toNat = k) (h : A.toNat < B.toNat) (h' : n.toNat < (B - A).toNat) :
    k < B.toNat - A.toNat := by
  rwa [hn, BitVec.toNat_sub_of_le (Nat.le_of_lt h)] at h'

/-- One comparison: below `n` the difference wraps and is too large. -/
theorem from_nat (B c d : BitVec 64) (n : Nat) (hc : c.toNat = n) (hd : d.toNat = 2 ^ 60 - n) (h : (B - c).toNat < d.toNat) :
    n ≤ B.toNat ∧ B.toNat < 2 ^ 60 := by
  rw [BitVec.toNat_sub, hc, hd] at h
  omega

theorem long_spec {lo hi : Exp .i64} {env : Env} (h : truth ((long lo hi).eval env) = true) :
    (lo.eval env).toNat < (hi.eval env).toNat ∧ (hi.eval env).toNat < 2 ^ 60 ∧
      least < (hi.eval env).toNat - (lo.eval env).toNat := by
  have ands : ∀ a b : BitVec 1, truth (a &&& b) = true → truth a = true ∧ truth b = true := by decide
  have all : truth ((Exp.bin .and_ (.cmp .ult lo hi) (.bin .and_ (.cmp .ult hi (lit (2 ^ 60)))
      (.cmp .ult (lit least) (.bin .sub hi lo))) : Exp .i1).eval env) = true → (lo.eval env).toNat < (hi.eval env).toNat ∧
      (hi.eval env).toNat < 2 ^ 60 ∧ least < (hi.eval env).toNat - (lo.eval env).toNat := fun h => by
    simp only [Exp.eval, BinOp.eval] at h
    obtain ⟨h1, h⟩ := ands _ _ h
    obtain ⟨h3, h4⟩ := ands _ _ h
    rw [truth_ofBool] at h1 h3 h4
    simp only [CmpOp.eval, BitVec.ult, decide_eq_true_eq] at h1 h3 h4
    exact ⟨h1, Nat.lt_of_lt_of_eq h3 (lit_nat (n := 2 ^ 60) (by decide) env),
      long_nat _ _ _ _ (lit_nat (n := least) (by decide) env) h1 h4⟩
  unfold long at h
  split at h
  · rename_i v
    dsimp only at h
    split at h
    · rename_i hn
      simp only [Exp.eval] at h
      rw [truth_ofBool] at h
      simp only [CmpOp.eval, BitVec.ult, decide_eq_true_eq] at h
      have nat : ∀ V B L : Nat, V + L + 1 ≤ B → V < B ∧ L < B - V := by omega
      obtain ⟨h1, h2⟩ := from_nat _ _ _ (BitVec.toNat v + least + 1) (lit_nat (by omega) env) (lit_nat (by omega) env) h
      exact ⟨(nat _ _ _ h1).1, h2, (nat _ _ _ h1).2⟩
    · exact all h
  · exact all h

theorem middle_nat (A B o m : BitVec 64) (k : Nat) (ho : o.toNat = 1) (hm : m.toNat = 2 ^ k - 1) (h : A.toNat < B.toNat) :
    (B - o - ((B - o - A) &&& m)).toNat = B.toNat - 1 - (B.toNat - 1 - A.toNat) % 2 ^ k := by
  have e3 : (B - o).toNat = B.toNat - 1 := by rw [BitVec.toNat_sub_of_le (show o.toNat ≤ B.toNat by omega), ho]
  have e4 : (B - o - A).toNat = B.toNat - 1 - A.toNat := by rw [BitVec.toNat_sub_of_le (show A.toNat ≤ _ by omega), e3]
  have e5 : ((B - o - A) &&& m).toNat = (B.toNat - 1 - A.toNat) % 2 ^ k := by
    rw [BitVec.toNat_and, e4, hm, Nat.and_two_pow_sub_one_eq_mod]
  have := Nat.mod_le (B.toNat - 1 - A.toNat) (2 ^ k)
  rw [BitVec.toNat_sub_of_le (show BitVec.toNat _ ≤ BitVec.toNat _ by omega), e3, e5]

theorem middle_spec {lo hi : Exp .i64} {env : Env} (hl : p.log ≤ 3) (h : (lo.eval env).toNat < (hi.eval env).toNat) :
    ∃ q, ((middle p lo hi).eval env).toNat = (lo.eval env).toNat + q * p.lanes ∧
      (lo.eval env).toNat + q * p.lanes < (hi.eval env).toNat := by
  have h2 := lanes_lt hl
  have e : ((middle p lo hi).eval env).toNat = (hi.eval env).toNat - 1 -
      ((hi.eval env).toNat - 1 - (lo.eval env).toNat) % p.lanes := by
    rw [lanes_pow]
    exact middle_nat _ _ _ _ _ (lit_nat (by decide) env) (lit_nat (by rw [← lanes_pow]; omega) env) h
  generalize (hi.eval env).toNat = B at *
  generalize (lo.eval env).toNat = A at *
  have d := Nat.div_add_mod (B - 1 - A) p.lanes
  rw [Nat.mul_comm] at d
  exact ⟨(B - 1 - A) / p.lanes, by omega, by omega⟩

theorem trip_mul {d : Nat} (l q : Nat) (h : 0 < d) : trip l (l + q * d) d = q := by
  rw [trip, ite_eq_right (by omega), Nat.add_sub_cancel_left,
    show q * d + d - 1 = d - 1 + q * d by omega, Nat.add_mul_div_right _ _ h, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem trip_one (l h : Nat) : trip l h 1 = h - l := by simp [trip]

theorem for_exec {lo hi d : Exp .i64} {s : Stmt} (t : St) (l h n : Nat) (hl : (lo.eval t.vars).toNat = l)
    (hh : (hi.eval t.vars).toNat = h) (hd : (d.eval t.vars).toNat = n) (h0 : n ≠ 0) (h1 : h + n ≤ 2 ^ 64) :
    (Stmt.for_ x lo hi d s).exec inp t = (loop (round inp x s) n (trip l h n) l t).setVar (.int .i64, x) (word t x) := by
  simp only [Stmt.exec, hl, hh, hd]
  rw [decide_eq_true ⟨h0, h1⟩, need_true]

theorem odd_nat (A B : BitVec 64) (h : A.toNat < B.toNat) :
    (8#64 - ((B - 1#64 - A) &&& 7#64)).toNat = 8 - (B.toNat - 1 - A.toNat) % 8 := by
  have e3 : (B - 1#64).toNat = B.toNat - 1 := BitVec.toNat_sub_of_le (show 1 ≤ B.toNat by omega)
  have e4 : (B - 1#64 - A).toNat = B.toNat - 1 - A.toNat := by rw [BitVec.toNat_sub_of_le (show A.toNat ≤ _ by omega), e3]
  have e5 : ((B - 1#64 - A) &&& 7#64).toNat = (B.toNat - 1 - A.toNat) % 8 := by
    rw [BitVec.toNat_and, e4]; exact Nat.and_two_pow_sub_one_eq_mod _ 3
  rw [BitVec.toNat_sub_of_le (show BitVec.toNat _ ≤ 8 by omega), e5]; rfl

theorem less_nat {k : Nat} (B o : BitVec 64) (ho : o.toNat = k) (h : k ≤ B.toNat) : (B - o).toNat = B.toNat - k := by
  rw [BitVec.toNat_sub_of_le (show o.toNat ≤ B.toNat by omega), ho]

/-- Between the new loops: the vectors have the sums of the first `m` rounds, and all words are as before them. -/
structure Mid (inp : Nat → ByteArray) (p : Plan) (s : Stmt) (x A : Nat) (b : St) (m : Nat) (t : St) : Prop where
  inv : Inv p (x :: sets s) x b t (loop (round inp x s) 1 m A b)
  words : ∀ w y, wd t w y = wd b w y

/-- A loop puts the old value back in its variable. -/
theorem back_words {t : St} (h : ∀ w y, (w = .i64 → y ≠ x) → wd t w y = wd b w y) (v : BitVec 64) (hv : v = word b x) :
    ∀ w y, wd (t.setVar (.int .i64, x) v) w y = wd b w y := fun w y => by
  by_cases e : (w, y) = (.i64, x)
  · cases e; exact (wd_same _ .i64 _ _).trans hv
  · exact (wd_word _ _ _ _ _ _ e).trans (h w y fun e1 e2 => e (by rw [e1, e2]))

theorem Mid.close {t t0 : St} {s : Stmt} {A m : Nat} (h : Inv p (x :: sets s) x b t (loop (round inp x s) 1 m A b))
    (h0 : ∀ w y, wd t0 w y = wd b w y) : Mid inp p s x A b m (t.setVar (.int .i64, x) (word t0 x)) :=
  ⟨⟨h.ready.set _, h.rest, fun a ha => (h.sums a ha).trans (congrArg (_ + ·) (add_congr _ fun j _ =>
      (congrArg (lane · j) (vc_word _ _ _ _ _)).symm)), h.bufU, h.ok⟩,
    back_words h.ready.words _ (h0 .i64 x)⟩

/-- A loop with vectors from round `m` on. -/
theorem Mid.loop {lo' hi' d : Exp .i64} {s : Stmt} {A m q : Nat} {t : St} (h : Mid inp p s x A b m t)
    (hlo : (lo'.eval b.vars).toNat = A + m) (hhi : (hi'.eval b.vars).toNat = A + m + q * p.lanes)
    (hd : ∀ env, (d.eval env).toNat = p.lanes) (hl : p.log ≤ 3) (h60 : A + m + q * p.lanes < 2 ^ 60)
    (hW : ∀ y ∈ x :: sets s, y < p.base) (hs : ∀ a ∈ p.sums, a ∈ x :: sets s ∧ a ≠ x)
    (hok : okS p (x :: sets s) x s [x] = some D') (hS : ∀ y ∈ sets s, y ∈ x :: sets s ∧ y ≠ x) :
    Mid inp p s x A b (m + q * p.lanes)
      ((Stmt.for_ x lo' hi' d (.seq (counters p x) (wide p (x :: sets s) x s))).exec inp t) := by
  obtain ⟨n1, n2⟩ := lanes_lt hl
  have e : ∀ e : Exp .i64, e.eval t.vars = e.eval b.vars := fun e => eval_congr e fun w y _ => h.words w y
  rw [for_exec t _ _ p.lanes ((congrArg BitVec.toNat (e lo')).trans hlo) ((congrArg BitVec.toNat (e hi')).trans hhi) (hd _)
    (by omega) (by omega), trip_mul _ _ n1]
  refine Mid.close ?_ h.words
  rw [loop_add, Nat.mul_one]
  exact Inv.steps (.head _) hW hs hok hS q (A + m) h.inv (by omega)

theorem okS_one : ∀ (s : Stmt) (D : List Nat), okS p.one W x s D = okS p W x s D := by
  intro s
  induction s with
  | seq a b iha ihb =>
    intro D
    simp only [okS, iha]
    exact congrArg _ (funext ihb)
  | set w y e | load w y src o => intro D; unfold okS; split <;> simp_all
  | _ => intro D; rfl

/-- The rounds that are left before the last one. -/
theorem mid_rest {lo hi : Exp .i64} {s : Stmt} {A B : Nat} {t : St} (M : Mid inp p.one s x A b (B - 1 - A - (B - 1 - A) % 8) t)
    (h8 : 8 < B - A) (h60 : B < 2 ^ 60)
    (k4 : (show BitVec 64 from (Exp.bin .sub (lit 8) (odd p.one lo hi) : Exp .i64).eval b.vars).toNat = 8 - (B - 1 - A) % 8)
    (k5 : ((last hi).eval b.vars).toNat = B - 1)
    (k6 : (show BitVec 64 from (Exp.bin .sub hi (lit 9) : Exp .i64).eval b.vars).toNat = B - 9)
    (hr : ∀ y ∈ reads lo ++ reads hi, y ≠ x ∧ y ∉ sets s)
    (hW : ∀ y ∈ x :: sets s, y < p.base) (hs : ∀ a ∈ p.sums, a ∈ x :: sets s ∧ a ≠ x) (hn : p.sums.Nodup)
    (hok : okS p (x :: sets s) x s [x] = some D') (hS : ∀ y ∈ sets s, y ∈ x :: sets s ∧ y ≠ x) :
    Mid inp p.one s x A b (B - 1 - A) ((rest p.one (x :: sets s) x lo hi s).exec inp t) := by
  have e : ∀ e : Exp .i64, e.eval t.vars = e.eval b.vars := fun e => eval_congr e fun w y _ => M.words w y
  let V := fun j => loop (round inp x s) 1 (B - 1 - A - 8 + j) A b
  have hk : B - 1 - A - (B - 1 - A) % 8 = B - 1 - A - 8 + (8 - (B - 1 - A) % 8) := by omega
  have R := rest_step (inp := inp) (p := p) (W := x :: sets s) (x := x) (b := b) (T := t) (i := B - 9) (s0 := s) (V := V)
    (k := 8 - (B - 1 - A) % 8) (e := .bin .sub (lit 8) (odd p.one lo hi)) (by have := M.inv; rw [hk] at this; exact this) (by omega) (.head _) hW hs hn (by omega)
    ((okS_one _ _).trans hok) hS
    (fun j hj => by
      have := loop_next (round inp x s) A (B - 1 - A - 8 + j) b
      rw [show A + (B - 1 - A - 8 + j) = B - 9 + j by omega] at this
      exact this)
    (fun j => old_frame (.head _) hok hS ⟨fun _ _ _ => rfl, rfl⟩ _)
    (fun h j hj => by
      have h1 : V 8 = loop (round inp x s) 1 (8 - j) (A + (B - 1 - A - 8 + j) * 1) (V j) := by
        rw [← loop_add]
        show loop _ _ _ _ _ = _
        congr 1; omega
      rw [h1] at h
      exact (loop_later (round_later inp x s) _ _ _ _).1 h)
    (fun t ht => (congrArg BitVec.toNat (eval_congr _ fun w y m => ht w y fun _ => (hr y (by
      simp only [odd, last, reads, lit, List.mem_append, List.not_mem_nil, false_or, or_false] at m ⊢
      exact m.symm)).1)).trans k4)
  rw [Wide.rest, for_exec t (B - 9) (B - 9 + 1 * 8) 8 ((congrArg BitVec.toNat (e _)).trans k6)
    ((congrArg BitVec.toNat (e _)).trans (k5.trans (by omega))) (lit_nat (by decide) _) (by decide) (by omega), trip_mul _ _ (by decide)]
  refine Mid.close ?_ M.words
  have h8 : V 8 = loop (round inp x s) 1 (B - 1 - A) A b := by
    show loop _ _ _ _ _ = _
    congr 1; omega
  rw [← h8]
  exact R

/-- The loops of `fast` do what the old loop does. -/
theorem fast_exec {lo hi : Exp .i64} {s : Stmt} (h : fits p x lo hi s = true) (b : St) :
    Rel ((Stmt.for_ x lo hi (lit 1) s).exec inp b) ((fast p x lo hi s).exec inp b) := by
  simp only [fits] at h
  split at h
  case h_2 => cases h
  rename_i D hok
  obtain ⟨hx, hxb, hnd, hlog, hsum, hW, hr⟩ := of_decide_eq_true h
  simp only [fast, Stmt.exec.eq_6]
  split
  case isFalse => exact .refl _
  rename_i hlong
  obtain ⟨l1, l2, l3⟩ := long_spec hlong
  have l3 : 8 < (hi.eval b.vars).toNat - (lo.eval b.vars).toNat := Nat.lt_of_le_of_lt (by decide) l3
  have l4 : 9 ≤ (hi.eval b.vars).toNat := by omega
  have hok1 := (okS_one (p := p) (W := x :: sets s) (x := x) s [x]).trans hok
  have hW' : ∀ y ∈ x :: sets s, y < p.base := List.forall_mem_cons.2 ⟨hxb, fun y m => (hW y m).1⟩
  have hs' : ∀ a ∈ p.sums, a ∈ x :: sets s ∧ a ≠ x := fun a m => ⟨.tail _ (hsum a m), fun e => hx (e ▸ hsum a m)⟩
  have hS : ∀ y ∈ sets s, y ∈ x :: sets s ∧ y ≠ x := fun y m => ⟨.tail _ m, fun e => hx (e ▸ m)⟩
  have hb : ∀ a ∈ p.sums, a < p.base := fun a m => hW' a (hs' a m).1
  have few : p.copies ≤ 8 := Nat.pow_le_pow_right (by decide) hlog
  obtain ⟨q1, m1, m2⟩ := middle_spec hlog l1
  obtain ⟨q2, k1, k2⟩ := middle_spec (p := p.one) (Nat.zero_le 3) l1
  have k1 : _ = (lo.eval b.vars).toNat + q2 * 8 := k1
  have k2 : (lo.eval b.vars).toNat + q2 * 8 < _ := k2
  have k3 := middle_nat _ _ _ _ 3 (lit_nat (n := 1) (by decide) b.vars) (lit_nat (n := 2 ^ 3 - 1) (by decide) b.vars) l1
  have k3 : ((middle p.one lo hi).eval b.vars).toNat = _ := k3
  have k3 : (lo.eval b.vars).toNat + q2 * 8 =
      (hi.eval b.vars).toNat - 1 - ((hi.eval b.vars).toNat - 1 - (lo.eval b.vars).toNat) % 8 := k1.symm.trans k3
  have k4 : (show BitVec 64 from (Exp.bin .sub (lit 8) (odd p.one lo hi) : Exp .i64).eval b.vars).toNat = _ :=
    odd_nat _ _ l1
  have k5 : ((last hi).eval b.vars).toNat = _ := less_nat _ _ (lit_nat (n := 1) (by decide) b.vars) (Nat.le_trans (by decide) l4)
  have k6 : (show BitVec 64 from (Exp.bin .sub hi (lit 9) : Exp .i64).eval b.vars).toNat = _ :=
    less_nat _ _ (lit_nat (n := 9) (by decide) b.vars) l4
  simp only [Stmt.exec.eq_2]
  -- before the loops
  have M0 : Mid inp p s x (lo.eval b.vars).toNat b 0 ((pre p).exec inp b) := ⟨pre_exec b few hb, pre_words b hb⟩
  generalize (pre p).exec inp b = t0 at M0 ⊢
  -- all copies
  have M1 : ∃ q, ((if p.log = 0 then lo else middle p lo hi).eval b.vars).toNat = (lo.eval b.vars).toNat + q * 8 ∧
      (lo.eval b.vars).toNat + q * 8 < (hi.eval b.vars).toNat ∧
      Mid inp p.one s x (lo.eval b.vars).toNat b (q * 8) ((if p.log = 0 then .skip else .seq (main p (x :: sets s) x lo hi s)
        (block (p.sums.map (fold p))) : Stmt).exec inp t0) := by
    by_cases e : p.log = 0
    · simp only [ite_eq_left e]
      have : p.one = p := by cases p; cases e; rfl
      exact ⟨0, by omega, by omega, by rw [this, Nat.zero_mul]; exact M0⟩
    · simp only [ite_eq_right e]
      have e8 : q1 * p.lanes = q1 * p.copies * 8 := by
        rw [show p.lanes = 8 * p.copies from rfl, Nat.mul_assoc, Nat.mul_comm 8]
      refine ⟨q1 * p.copies, by omega, by omega, ?_⟩
      have M := M0.loop (lo' := lo) (hi' := middle p lo hi) (d := lit (2 ^ (3 + p.log))) (q := q1) rfl (by omega)
        (fun env => (lit_nat (by rw [← lanes_pow]; have := lanes_lt hlog; omega) env).trans (lanes_pow p).symm) hlog (by omega) hW' hs' hok hS
      rw [Nat.zero_add, e8] at M
      refine ⟨M.inv.fold hnd hb, fun w y => ((folds_exec p.sums _ hnd hb).1.wd w y).trans (M.words w y)⟩
  obtain ⟨q, n1, n2, M1⟩ := M1
  generalize (if p.log = 0 then _ else _ : Stmt).exec inp t0 = t1 at M1 ⊢
  -- one copy
  have hq : q ≤ q2 := by omega
  have h8 : (q2 - q) * p.one.lanes = (q2 - q) * 8 := rfl
  have M2 := M1.loop (lo' := if p.log = 0 then lo else middle p lo hi) (hi' := middle p.one lo hi) (d := lit 8) (q := q2 - q)
    (by omega) (by omega)
    (fun env => lit_nat (by decide) env) (Nat.zero_le 3) (by omega) hW' hs' hok1 hS
  rw [show q * 8 + (q2 - q) * p.one.lanes = q2 * 8 by omega] at M2
  generalize Stmt.exec inp (.for_ x _ _ (lit 8) _) t1 = t2 at M2 ⊢
  -- the rounds that are left before the last
  have ev : ∀ {t : St}, (∀ w y, (w = .i64 → y ∉ sets s) → wd t w y = wd b w y) → lo.eval t.vars = lo.eval b.vars ∧
      hi.eval t.vars = hi.eval b.vars := fun h =>
    ⟨eval_congr _ fun w y m => h w y fun _ => (hr y (List.mem_append.2 (.inl m))).2,
      eval_congr _ fun w y m => h w y fun _ => (hr y (List.mem_append.2 (.inr m))).2⟩
  rw [show q2 * 8 = (hi.eval b.vars).toNat - 1 - (lo.eval b.vars).toNat -
    ((hi.eval b.vars).toNat - 1 - (lo.eval b.vars).toNat) % 8 by omega] at M2
  have M3 := mid_rest M2 l3 l2 k4 k5 k6 hr hW' hs' hnd hok hS
  generalize Stmt.exec inp (rest ..) t2 = t3 at M3 ⊢
  -- the sums
  obtain ⟨b1, b2, b3, b4⟩ := totals_exec (inp := inp) p.sums t3 hnd
  generalize (block (p.sums.map total)).exec inp t3 = t4 at b1 b2 b3 b4 ⊢
  have w4 : ∀ w y, (w = .i64 → y ∉ p.sums) → wd t4 w y = wd b w y := fun w y n => (b1 w y n).trans (M3.words w y)
  have J := M3.inv
  -- the last round
  obtain ⟨_, c2⟩ := ev (t := t4) fun w y n => w4 w y fun e m => n e (hsum y m)
  have c3 : (last hi).eval t4.vars = (last hi).eval b.vars := by simp only [last, Exp.eval, c2]; rfl
  rw [for_exec t4 ((hi.eval b.vars).toNat - 1) (hi.eval b.vars).toNat 1 ((congrArg BitVec.toNat c3).trans k5) (congrArg BitVec.toNat c2) (lit_nat (by decide) _) (by decide) (by omega),
    for_exec b (lo.eval b.vars).toNat (hi.eval b.vars).toNat 1 rfl rfl (lit_nat (by decide) _) (by decide) (by omega), trip_one, trip_one,
    show (hi.eval b.vars).toNat - (lo.eval b.vars).toNat = (hi.eval b.vars).toNat - 1 - (lo.eval b.vars).toNat + 1 by omega,
    show (hi.eval b.vars).toNat - ((hi.eval b.vars).toNat - 1) = 1 by omega, loop_add, Nat.mul_one,
    show (lo.eval b.vars).toNat + ((hi.eval b.vars).toNat - 1 - (lo.eval b.vars).toNat) = (hi.eval b.vars).toNat - 1 by omega,
    show word t4 x = word b x from w4 .i64 x fun _ m => (hs' x m).2 rfl]
  refine (tail_rel hok (fun y => ?_) (by decide) _ ⟨fun w y n => ?_, ?_, fun o => ?_⟩).put .i64 x _
  · by_cases e : y ∈ x :: sets s
    · refine .inr ?_
      rcases List.mem_cons.1 e with rfl | m
      · exact .inr ((body_agree (inp := inp) s hok (.head _) (Agree.weaken (Rel.refl b) fun _ _ => trivial)).1 _ (.head _))
      · exact (hW y m).2
    · exact .inl e
  · by_cases m : w = .i64 ∧ y ∈ p.sums
    · obtain ⟨rfl, m⟩ := m
      refine (J.sums y m).trans (Eq.trans ?_ (b2 y m).symm)
      rw [show word t3 y = word b y from M3.words .i64 y]
      exact congrArg (word b y + ·) (add_congr 8 fun j hj => val_one _ _ hj)
    · refine (J.rest w y fun e => ?_).trans (w4 w y fun e m' => m ⟨e, m'⟩).symm
      exact (n e).elim id fun h => h.elim (fun h => absurd ⟨e, h⟩ m) fun h => absurd h List.not_mem_nil
  · exact J.bufU.trans (b3.trans J.ready.bufs).symm
  · exact b4.trans (J.ok o)

/-! ## Programs -/

theorem stmt_sim (l m : Nat) (s : Stmt) (h : scalar s = true) : Sim inp s (stmt l m s) := by
  induction s with
  | skip => exact fun _ _ => id
  | seq a b iha ihb =>
    simp only [scalar, Bool.and_eq_true] at h
    exact fun s t r => ihb h.2 _ _ (iha h.1 _ _ r)
  | set w y e => exact .set w y e
  | load w y src o => exact .load w y src o
  | store w d o e => exact .store w d o e
  | ite c a b iha ihb =>
    simp only [scalar, Bool.and_eq_true] at h
    exact (iha h.1).ite (ihb h.2) c
  | for_ x lo hi d s ih =>
    cases d with
    | lit d =>
      simp only [stmt]
      split
      · rename_i hd
        have e : d = BitVec.ofNat 64 1 := BitVec.eq_of_toNat_eq hd.1
        subst e
        exact fun a b r => ((Sim.same s h).for_ x lo hi _ a b r).trans (fast_exec hd.2 b)
      · exact (ih h).for_ x lo hi _
    | _ => exact (ih h).for_ x lo hi _
  | while_ f c s ih => exact (ih h).while_ f c
  | alloc b n s ih => exact (ih h).alloc b n
  | _ => cases h

end X86Lower.Wide

namespace X86Lower

open LeanNative.Loop

theorem widen_run (l m : Nat) (k : K) (xs : List Arg) : Wide.Rel (k.run xs) ((widen l m k).run xs) := by
  unfold widen
  split
  · exact Wide.stmt_sim l m k.body ‹_› _ _ (.refl _)
  · exact .refl _

/-- **`widen` keeps the result.** -/
theorem widen_denote (l m : Nat) (k : K) (xs : List Arg) : (widen l m k).denote xs = k.denote xs := by
  have r := widen_run l m k xs
  have e : (widen l m k).out = k.out := by unfold widen; split <;> rfl
  simp only [K.denote, e, r.eval', r.bufs]

/-- **`widen` keeps the contract.** -/
theorem widen_inBounds (l m : Nat) (k : K) (xs : List Arg) (h : k.inBounds xs = true) : (widen l m k).inBounds xs = true :=
  (widen_run l m k xs).ok h

end X86Lower
