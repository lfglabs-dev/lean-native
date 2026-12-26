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

theorem long_spec {lo hi : Exp .i64} {env : Env} (h : truth ((long p lo hi).eval env) = true) (hl : p.log ≤ 3) :
    (lo.eval env).toNat < (hi.eval env).toNat ∧ (hi.eval env).toNat < 2 ^ 60 ∧
      p.lanes < (hi.eval env).toNat - (lo.eval env).toNat := by
  have h2 := lanes_lt hl
  have ands : ∀ a b : BitVec 1, truth (a &&& b) = true → truth a = true ∧ truth b = true := by decide
  simp only [long, Exp.eval, BinOp.eval] at h
  obtain ⟨h1, h⟩ := ands _ _ h
  obtain ⟨h3, h4⟩ := ands _ _ h
  rw [truth_ofBool] at h1 h3 h4
  simp only [CmpOp.eval, BitVec.ult, decide_eq_true_eq] at h1 h3 h4
  have e1 := lit_nat (n := 2 ^ 60) (by decide) env
  have e2 := lit_nat (n := 2 ^ (3 + p.log)) (by rw [← lanes_pow]; omega) env
  exact ⟨h1, Nat.lt_of_lt_of_eq h3 e1, long_nat _ _ _ _ (e2.trans (lanes_pow p).symm) h1 h4⟩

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
  obtain ⟨l1, l2, l3⟩ := long_spec hlong hlog
  obtain ⟨q, m1, m2⟩ := middle_spec hlog l1
  obtain ⟨n1, n2⟩ := lanes_lt hlog
  simp only [Stmt.exec.eq_2]
  have hW' : ∀ y ∈ x :: sets s, y < p.base := List.forall_mem_cons.2 ⟨hxb, fun y m => (hW y m).1⟩
  have hs' : ∀ a ∈ p.sums, a ∈ x :: sets s ∧ a ≠ x := fun a m => ⟨.tail _ (hsum a m), fun e => hx (e ▸ hsum a m)⟩
  have hS : ∀ y ∈ sets s, y ∈ x :: sets s ∧ y ≠ x := fun y m => ⟨.tail _ m, fun e => hx (e ▸ m)⟩
  -- before the loop
  have I := pre_exec (inp := inp) (W := x :: sets s) (x := x) b fun a m => hW' a (hs' a m).1
  have w1 : ∀ w y, wd ((pre p).exec inp b) w y = wd b w y := (pre_words b fun a m => hW' a (hs' a m).1)
  generalize (pre p).exec inp b = t1 at I w1 ⊢
  have ev : ∀ {t : St}, (∀ w y, (w = .i64 → y ∉ sets s) → wd t w y = wd b w y) → lo.eval t.vars = lo.eval b.vars ∧
      hi.eval t.vars = hi.eval b.vars ∧ (middle p lo hi).eval t.vars = (middle p lo hi).eval b.vars := fun h => by
    refine ⟨eval_congr _ fun w y m => h w y fun _ => hr y (List.mem_append.2 (.inl m)),
      eval_congr _ fun w y m => h w y fun _ => hr y (List.mem_append.2 (.inr m)), eval_congr _ fun w y m => h w y fun _ => hr y ?_⟩
    simp only [middle, reads, lit, List.mem_append, List.not_mem_nil, or_false] at m ⊢
    grind
  obtain ⟨a1, _, a3⟩ := ev fun w y _ => w1 w y
  rw [for_exec t1 _ _ p.lanes (congrArg BitVec.toNat a1) ((congrArg BitVec.toNat a3).trans m1)
    ((lit_nat (by rw [← lanes_pow]; omega) _).trans (lanes_pow p).symm) (by omega) (by omega), trip_mul _ _ n1]
  have J := I.steps (inp := inp) (.head _) hW' hs' hok hS q (lo.eval b.vars).toNat (by omega)
  generalize loop _ p.lanes q _ t1 = t2 at J ⊢
  -- the sums
  obtain ⟨b1, b2, b3, b4⟩ := totals_exec (inp := inp) p.sums (t2.setVar (.int .i64, x) (word t1 x)) hnd fun a m => hW' a (hs' a m).1
  have w2 : ∀ w y, wd (t2.setVar (.int .i64, x) (word t1 x)) w y = wd b w y := fun w y => by
    by_cases e : (w, y) = (.i64, x)
    · cases e; exact (wd_same _ .i64 _ _).trans (w1 .i64 x)
    · exact (wd_word _ _ _ _ _ _ e).trans (J.words w y fun e1 e2 => e (by rw [e1, e2]))
  have b2 : ∀ a ∈ p.sums, _ = word b a + add (val p t2 a) p.lanes := fun a m => (b2 a m).trans <| by
    rw [show word _ a = word b a from w2 .i64 a]
    exact congrArg (_ + ·) (add_congr _ fun j _ => congrArg (lane · j) (vc_word _ _ _ _ _))
  generalize (block (p.sums.map (total p))).exec inp _ = t3 at b1 b2 b3 b4 ⊢
  have w3 : ∀ w y, (w = .i64 → y ∉ p.sums) → wd t3 w y = wd b w y := fun w y n => (b1 w y n).trans (w2 w y)
  -- the last rounds
  obtain ⟨_, c2, c3⟩ := ev (t := t3) fun w y n => w3 w y fun e m => n e (hsum y m)
  rw [for_exec t3 _ _ 1 ((congrArg BitVec.toNat c3).trans m1) (congrArg BitVec.toNat c2) (lit_nat (by decide) _) (by decide) (by omega),
    for_exec b _ _ 1 rfl rfl (lit_nat (by decide) _) (by decide) (by omega), trip_one, trip_one,
    show (hi.eval b.vars).toNat - (lo.eval b.vars).toNat = q * p.lanes +
      ((hi.eval b.vars).toNat - ((lo.eval b.vars).toNat + q * p.lanes)) by omega, loop_add, Nat.mul_one,
    show word t3 x = word b x from w3 .i64 x fun _ m => (hs' x m).2 rfl]
  refine (tail_rel hok (fun y => ?_) (by omega) _ ⟨fun w y n => ?_, ?_, fun o => ?_⟩).put .i64 x _
  · by_cases e : y ∈ x :: sets s
    · refine .inr ?_
      rcases List.mem_cons.1 e with rfl | m
      · exact .inr ((body_agree (inp := inp) s hok (.head _) (Agree.weaken (Rel.refl b) fun _ _ => trivial)).1 _ (.head _))
      · exact (hW y m).2
    · exact .inl e
  · by_cases m : w = .i64 ∧ y ∈ p.sums
    · obtain ⟨rfl, m⟩ := m
      exact (J.sums y m).trans (b2 y m).symm
    · refine (J.rest w y fun e => ?_).trans (w3 w y fun e m' => m ⟨e, m'⟩).symm
      exact (n e).elim id fun h => h.elim (fun h => absurd ⟨e, h⟩ m) fun h => absurd h List.not_mem_nil
  · exact J.bufU.trans (b3.trans J.bufT).symm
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
