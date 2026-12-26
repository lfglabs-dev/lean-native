import LeanNative.Roadmap.Loop.Reason

/-!
# Unrolling loops

`Stmt.unroll n` makes from a small innermost loop with vector operations a loop whose body is `n + 1` copies of the
old one, and a second loop, with the old body, for the rounds that are left. The new loops need some instructions
before they start, so a test comes first: if there are fewer than two big rounds, the old loop runs as it was. All
other statements stay as they are.
`unroll_exec`: a run that is in order ends in the same state as before. So a compiler can use the pass on any program.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR

section
set_option allowUnsafeReducibility true
attribute [local reducible] IntWidth.bits

/-! ## The pass -/

def Exp.vars : {w : IntWidth} → Exp w → List Var
  | _, .lit _ => []
  | w, .var i => [(.int w, i)]
  | _, .bin _ a b | _, .cmp _ a b => a.vars ++ b.vars
  | _, .sel c a b => c.vars ++ (a.vars ++ b.vars)
  | _, .conv _ _ a | _, .popcount a => a.vars

/-- `body`, then `n` times: add `d` to the counter, `body`. -/
def Stmt.copies (x : Nat) (d : BitVec 64) (body : Stmt) : Nat → Stmt
  | 0 => body
  | n + 1 => .seq body (.seq (.set .i64 x (.bin .add (.var x) (.lit d))) (body.copies x d n))

/-- The end of the rounds of `m` that fit between the constant `l` and `hi`; `l` if there is none or the counter could
wrap. -/
def roundsEnd (l : BitVec 64) (hi : Exp .i64) (m : BitVec 64) : Exp .i64 :=
  if l = 0 then .sel (.cmp .ule hi (.lit (0 - m))) (.bin .mul (.bin .udiv hi (.lit m)) (.lit m)) (.lit 0)
  else .sel (.cmp .ule (.bin .sub hi (.lit l)) (.lit (0 - m - l)))
    (.bin .add (.bin .mul (.bin .udiv (.bin .sub hi (.lit l)) (.lit m)) (.lit m)) (.lit l)) (.lit l)

/-- Vector operations and no loop inside. -/
def Stmt.vectors : Stmt → Bool
  | .vload .. | .vstore .. | .vset .. => true
  | .seq a b | .ite _ a b => a.vectors || b.vectors
  | _ => false

def Stmt.flat : Stmt → Bool
  | .for_ .. | .while_ .. | .alloc .. => false
  | .seq a b | .ite _ a b => a.flat && b.flat
  | _ => true

/-- About one for each instruction; a choice is a comparison and three logical operations. -/
def VExp.ops : {n : Nat} → {w : IntWidth} → VExp n w → Nat
  | _, _, .splat _ | _, _, .var _ => 0
  | _, _, .bin _ a b | _, _, .shuffle _ a b | _, _, .compress a b =>
    a.ops + b.ops + 1
  | _, _, .sel _ a b t e => a.ops + b.ops + (t.ops + e.ops) + 4

/-- The vector operations, loads and stores in a body. -/
def Stmt.ops : Stmt → Nat
  | .seq a b | .ite _ a b => a.ops + b.ops
  | .vset _ _ _ e => e.ops
  | .vstore _ _ _ _ e | .lane _ _ _ e _ => e.ops + 1
  | .skip | .set .. => 0
  | _ => 1

/-- A larger body gets no copies: they would cost more room in the instruction cache than the counter costs time. -/
def unrollLimit : Nat := 20

/-- The body does not change the counter or what the bound reads, and the first big round does not wrap. -/
def canUnroll (n x : Nat) (l : BitVec 64) (hi : Exp .i64) (d : BitVec 64) (body : Stmt) : Bool :=
  decide (0 < d.toNat ∧ l.toNat + (n + 1) * d.toNat < 2 ^ 64) && !body.assigned.elem (.i64, x) &&
    hi.vars.all fun v => !body.assigned.elem v

/-- The loop with `n + 1` copies, then the rest. -/
def Stmt.split (n x : Nat) (l : BitVec 64) (hi : Exp .i64) (d : BitVec 64) (body : Stmt) : Stmt :=
  let m : BitVec 64 := .ofNat 64 ((n + 1) * d.toNat)
  .seq (.for_ x (.lit l) (roundsEnd l hi m) (.lit m) (body.copies x d n)) (.for_ x (roundsEnd l hi m) hi (.lit d) body)

/-- Fewer than two big rounds of `m`. This is a matter of speed only: both sides of the test do the same. -/
def fewRounds (l : BitVec 64) (hi : Exp .i64) (m : BitVec 64) : Exp .i1 :=
  .cmp .ult (if l = 0 then hi else .bin .sub hi (.lit l)) (.lit (2 * m))

/-- The old loop for short input, else `split`. -/
def Stmt.copied (n x : Nat) (l : BitVec 64) (hi : Exp .i64) (d : BitVec 64) (body : Stmt) : Stmt :=
  .ite (fewRounds l hi (.ofNat 64 ((n + 1) * d.toNat))) (.for_ x (.lit l) hi (.lit d) body) (.split n x l hi d body)

/-- Loops that start at a constant and have a constant step. -/
def Stmt.unroll (n : Nat) : Stmt → Stmt
  | .seq a b => .seq (a.unroll n) (b.unroll n)
  | .ite c a b => .ite c (a.unroll n) (b.unroll n)
  | .for_ x (.lit l) hi (.lit d) body =>
    if body.flat && body.vectors && decide (body.ops ≤ unrollLimit) &&
        canUnroll n x l hi d body then .copied n x l hi d body
    else .for_ x (.lit l) hi (.lit d) (body.unroll n)
  | .for_ x lo hi d body => .for_ x lo hi d (body.unroll n)
  | .while_ f c body => .while_ f c (body.unroll n)
  | c => c

def K.unroll (n : Nat) (k : K) : K := { k with body := k.body.unroll n }

/-! ## Proof -/

theorem Exp.eval_vars {e1 e2 : Env} : {w : IntWidth} → (e : Exp w) → (∀ v ∈ e.vars, e1.get v = e2.get v) →
    e.eval e1 = e.eval e2
  | _, .lit _, _ => rfl
  | _, .var _, h => h _ (List.mem_singleton.2 rfl)
  | _, .bin _ a b, h => by
    simp only [Exp.eval, a.eval_vars fun v hv => h v (List.mem_append_left _ hv),
      b.eval_vars fun v hv => h v (List.mem_append_right _ hv)]
  | _, .cmp _ a b, h => by
    simp only [Exp.eval, a.eval_vars fun v hv => h v (List.mem_append_left _ hv),
      b.eval_vars fun v hv => h v (List.mem_append_right _ hv)]
  | _, .sel c a b, h => by
    simp only [Exp.eval, c.eval_vars fun v hv => h v (List.mem_append_left _ hv),
      a.eval_vars fun v hv => h v (List.mem_append_right _ (List.mem_append_left _ hv)),
      b.eval_vars fun v hv => h v (List.mem_append_right _ (List.mem_append_right _ hv))]
  | _, .conv _ _ a, h => by simp only [Exp.eval, a.eval_vars h]
  | _, .popcount a, h => by simp only [Exp.eval, a.eval_vars h]

theorem Env.set_set (e : Env) (v : Var) (a b : v.1.Val) : (e.set v a).set v b = e.set v b := by
  induction e with
  | nil => simp [Env.set]
  | cons p r ih =>
    obtain ⟨u, c⟩ := p
    by_cases h : u = v
    · simp [Env.set, h]
    · simp [Env.set, h, ih]

theorem setVar_setVar (s : St) (v : Var) (a b : v.1.Val) : (s.setVar v a).setVar v b = s.setVar v b := by
  unfold St.setVar; simp only [Env.set_set]

theorem loop_add (f : Nat → St → St) (d : Nat) : ∀ (a b i : Nat) (s : St),
    loop f d (a + b) i s = loop f d b (i + a * d) (loop f d a i s)
  | 0, b, i, s => by rw [Nat.zero_add, Nat.zero_mul]; rfl
  | a + 1, b, i, s => by
    rw [Nat.add_right_comm]
    show loop f d (a + b) (i + d) (f i s) = _
    rw [loop_add f d a b, Nat.add_assoc, Nat.succ_mul, Nat.add_comm d]; rfl

/-- One round of `for_`. -/
def around (inp : Nat → ByteArray) (x : Nat) (body : Stmt) (i : Nat) (t : St) : St :=
  body.exec inp (t.setVar (.i64, x) (BitVec.ofNat 64 i))

theorem around_later (inp : Nat → ByteArray) (x : Nat) (body : Stmt) (i : Nat) (t : St) :
    Later t (around inp x body i t) :=
  Later.trans (t := t.setVar (.i64, x) (BitVec.ofNat 64 i)) ⟨id, Nat.le_refl _⟩ (exec_later inp body _)

theorem copies_exec {inp : Nat → ByteArray} {x : Nat} {d : BitVec 64} {body : Stmt} (hx : (.i64, x) ∉ body.assigned) :
    ∀ (n i : Nat) (t : St), around inp x (body.copies x d n) i t = loop (around inp x body) d.toNat (n + 1) i t
  | 0, _, _ => rfl
  | n + 1, i, t => by
    show _ = loop (around inp x body) d.toNat (n + 1) (i + d.toNat) (around inp x body i t)
    rw [← copies_exec hx n]
    have h : (around inp x body i t).vars.get (.i64, x) = BitVec.ofNat 64 i :=
      (exec_vars inp body hx _).trans (setVar_same _ _ _)
    show (body.copies x d n).exec inp ((around inp x body i t).setVar (.i64, x)
      ((around inp x body i t).vars.get (.i64, x) + d)) = _
    rw [h, show BitVec.ofNat 64 i + d = BitVec.ofNat 64 (i + d.toNat) by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]]
    rfl

theorem copies_assigned {x : Nat} {d : BitVec 64} {body : Stmt} : ∀ (n : Nat) (v : Var),
    v ∈ (body.copies x d n).assigned → v = (.i64, x) ∨ v ∈ body.assigned
  | 0, _, h => .inr h
  | n + 1, v, h => by
    simp only [Stmt.copies, Stmt.assigned, List.mem_append, List.mem_singleton] at h
    rcases h with h | h | h
    · exact .inr h
    · exact .inl h
    · exact copies_assigned n v h

theorem loop_copies {inp : Nat → ByteArray} {x : Nat} {d : BitVec 64} {body : Stmt} (hx : (.i64, x) ∉ body.assigned)
    (n : Nat) : ∀ (q i : Nat) (t : St), loop (around inp x (body.copies x d n)) ((n + 1) * d.toNat) q i t =
      loop (around inp x body) d.toNat (q * (n + 1)) i t
  | 0, _, _ => by rw [Nat.zero_mul]; rfl
  | q + 1, i, t => by
    rw [Nat.succ_mul q, Nat.add_comm (q * (n + 1)), loop_add (around inp x body), ← loop_copies hx n q,
      ← copies_exec hx]; rfl

/-- `roundsEnd`, as a number: `q` rounds of `m` fit. -/
theorem roundsEnd_eval {env : Env} {l : BitVec 64} {hi : Exp .i64} {m : BitVec 64} (hm : 0 < m.toNat)
    (hl : l.toNat + m.toNat ≤ 2 ^ 64) :
    ∃ q, ((roundsEnd l hi m).eval env).toNat = l.toNat + q * m.toNat ∧ l.toNat + q * m.toNat + m.toNat ≤ 2 ^ 64 ∧
      (q = 0 ∨ l.toNat + q * m.toNat ≤ (hi.eval env).toNat) := by
  have t (b : Bool) : truth (BitVec.ofBool b) = b := by cases b <;> rfl
  have none : ∃ q, l.toNat = l.toNat + q * m.toNat ∧ l.toNat + q * m.toNat + m.toNat ≤ 2 ^ 64 ∧
      (q = 0 ∨ l.toNat + q * m.toNat ≤ (hi.eval env).toNat) :=
    ⟨0, by rw [Nat.zero_mul]; rfl, by rw [Nat.zero_mul]; exact hl, .inl rfl⟩
  have small := m.isLt
  have hsub : (0 - m : BitVec 64).toNat = 2 ^ 64 - m.toNat := by
    rw [BitVec.toNat_sub, show (0 : BitVec 64).toNat = 0 from rfl]; omega
  unfold roundsEnd
  have key : ∀ (H : BitVec 64), l.toNat ≤ H.toNat → H.toNat + m.toNat ≤ 2 ^ 64 →
      ((H - l) / m * m + l).toNat = l.toNat + (H.toNat - l.toNat) / m.toNat * m.toNat ∧
      l.toNat + (H.toNat - l.toNat) / m.toNat * m.toNat ≤ H.toNat := by
    intro H h1 h2
    have h3 := Nat.div_mul_le_self (H.toNat - l.toNat) m.toNat
    have h4 := H.isLt
    refine ⟨?_, by omega⟩
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_sub_of_le h1,
      Nat.mod_eq_of_lt (a := _ * _) (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  split
  · rename_i h0
    simp only [Exp.eval, CmpOp.eval, BinOp.eval, t]
    split
    · rename_i h
      have h : (hi.eval env).toNat ≤ (0 - m : BitVec 64).toNat := of_decide_eq_true h
      obtain ⟨k1, k2⟩ := key (hi.eval env) (by rw [h0]; exact Nat.zero_le _) (by omega)
      refine ⟨_, Eq.trans ?_ k1, by omega, .inr k2⟩
      rw [h0, show ∀ a : BitVec 64, a - 0 = a from BitVec.sub_zero,
        show ∀ a : BitVec 64, a + 0 = a from BitVec.add_zero]
    · rw [h0] at none ⊢; exact none
  · simp only [Exp.eval, CmpOp.eval, BinOp.eval, t]
    split
    · rename_i h
      have h : (hi.eval env - l : BitVec 64).toNat ≤ (0 - m - l : BitVec 64).toNat := of_decide_eq_true h
      have h4 := (hi.eval env).isLt
      rw [BitVec.toNat_sub_of_le (x := 0 - m) (by show l.toNat ≤ _; omega), hsub, BitVec.toNat_sub] at h
      change (2 ^ 64 - l.toNat + (hi.eval env).toNat) % 2 ^ 64 ≤ _ at h
      change (hi.eval env).toNat < 2 ^ 64 at h4
      obtain ⟨k1, k2⟩ := key (hi.eval env) (by omega) (by omega)
      exact ⟨_, k1, by omega, .inr k2⟩
    · exact none

theorem roundsEnd_vars {l : BitVec 64} {hi : Exp .i64} {m : BitVec 64} :
    ∀ v ∈ (roundsEnd l hi m).vars, v ∈ hi.vars := by
  intro v hv
  unfold roundsEnd at hv
  split at hv <;> simpa [Exp.vars] using hv

theorem trip_rounds {l h d q : Nat} (hd : 0 < d) (hq : q = 0 ∨ l + q * d ≤ h) :
    trip l h d = q + trip (l + q * d) h d := by
  unfold trip
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rcases hq with rfl | hq
  · simp
  · rw [show h - l + d - 1 = h - (l + q * d) + d - 1 + q * d by omega, Nat.add_mul_div_right _ _ hd, Nat.add_comm]

theorem trip_whole {l m q : Nat} (hm : 0 < m) : trip l (l + q * m) m = q := by
  unfold trip
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.add_sub_assoc hm, Nat.add_comm,
    Nat.add_mul_div_right _ _ hm,
    Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem set_loop (inp : Nat → ByteArray) (x : Nat) (body : Stmt) (d : Nat) (v w : BitVec 64) : ∀ (k i : Nat) (t : St),
    (loop (around inp x body) d k i (t.setVar (.i64, x) v)).setVar (.i64, x) w =
      (loop (around inp x body) d k i t).setVar (.i64, x) w
  | 0, _, t => setVar_setVar _ _ _ _
  | k + 1, i, t => by
    simp only [loop, around]; rw [setVar_setVar]

theorem exec_split {inp : Nat → ByteArray} {n x : Nat} {l : BitVec 64} {hi : Exp .i64} {d : BitVec 64} {body : Stmt}
    (h : canUnroll n x l hi d body = true) (s : St)
    (ok : ((Stmt.for_ x (.lit l) hi (.lit d) body).exec inp s).ok = true) :
    (Stmt.split n x l hi d body).exec inp s = (Stmt.for_ x (.lit l) hi (.lit d) body).exec inp s := by
  simp only [canUnroll, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true, List.elem_eq_mem,
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨d0, small⟩, hx⟩, hv⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, m = BitVec.ofNat 64 ((n + 1) * d.toNat) := ⟨_, rfl⟩
  have em : m.toNat = (n + 1) * d.toNat := by rw [hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have m0 : 0 < m.toNat := by rw [em]; exact Nat.mul_pos (Nat.succ_pos _) d0
  obtain ⟨H, eH⟩ : ∃ H, H = (hi.eval s.vars).toNat := ⟨_, rfl⟩
  obtain ⟨q, e1, room, e2⟩ := roundsEnd_eval (env := s.vars) (l := l) (hi := hi) m0 (by omega)
  rw [← eH] at e2
  -- the loop as it was
  have was : (Stmt.for_ x (.lit l) hi (.lit d) body).exec inp s =
      (loop (around inp x body) d.toNat (trip l.toNat H d.toNat) l.toNat
        (s.need (decide (d.toNat ≠ 0 ∧ H + d.toNat ≤ 2 ^ 64)))).setVar (.i64, x) (s.vars.get (.i64, x)) := by
    rw [eH]; rfl
  have hok : H + d.toNat ≤ 2 ^ 64 := by
    rw [was] at ok
    have := (loop_later (around_later inp x body) _ _ _ _).1 ok
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp this).2).2
  rw [need_true _ (decide_eq_true ⟨by omega, hok⟩)] at was
  -- the loop with copies
  obtain ⟨t, et⟩ : ∃ t, t = loop (around inp x body) d.toNat (q * (n + 1)) l.toNat s := ⟨_, rfl⟩
  have first : (Stmt.for_ x (.lit l) (roundsEnd l hi m) (.lit m) (body.copies x d n)).exec inp s =
      t.setVar (.i64, x) (s.vars.get (.i64, x)) := by
    show St.setVar (loop (around inp x (body.copies x d n)) m.toNat (trip l.toNat _ m.toNat) l.toNat
      (s.need (decide (m.toNat ≠ 0 ∧ _ + m.toNat ≤ 2 ^ 64)))) _ _ = _
    rw [e1, need_true _ (decide_eq_true ⟨by omega, room⟩), trip_whole m0, em, loop_copies hx, et]
  -- it does not change the bound
  have same : ∀ v ∈ hi.vars, (t.setVar (.i64, x) (s.vars.get (.i64, x))).vars.get v = s.vars.get v := by
    intro v hv'
    rw [← first]
    refine exec_vars inp _ (fun h => ?_) s
    have h := List.mem_filter.1 h
    rcases copies_assigned n v h.1 with e | e
    · exact absurd e (of_decide_eq_true h.2)
    · exact hv v hv' e
  show (Stmt.for_ x (roundsEnd l hi _) hi (.lit d) body).exec inp
    ((Stmt.for_ x (.lit l) (roundsEnd l hi _) (.lit _) (body.copies x d n)).exec inp s) = _
  rw [← hm, first]
  show St.setVar (loop (around inp x body) d.toNat
      (trip (Exp.eval _ (roundsEnd l hi m)).toNat (Exp.eval _ hi).toNat d.toNat)
    (Exp.eval _ (roundsEnd l hi m)).toNat
      (St.need _ (decide (d.toNat ≠ 0 ∧ (Exp.eval _ hi).toNat + d.toNat ≤ 2 ^ 64)))) _
      (Env.get _ (.i64, x)) = _
  rw [Exp.eval_vars _ fun v h => same v (roundsEnd_vars v h), Exp.eval_vars _ same, ← eH, e1,
    need_true _ (decide_eq_true ⟨by omega, hok⟩), set_loop, setVar_same, was,
    show q * m.toNat = q * (n + 1) * d.toNat by rw [em, Nat.mul_assoc]]
  rw [show q * m.toNat = q * (n + 1) * d.toNat by rw [em, Nat.mul_assoc]] at e2
  rw [trip_rounds (l := l.toNat) (h := H) (q := q * (n + 1)) d0
    (e2.imp (fun h => by rw [h, Nat.zero_mul]) id), loop_add, ← et]

theorem exec_copied {inp : Nat → ByteArray} {n x : Nat} {l : BitVec 64} {hi : Exp .i64} {d : BitVec 64} {body : Stmt}
    (h : canUnroll n x l hi d body = true) (s : St)
    (ok : ((Stmt.for_ x (.lit l) hi (.lit d) body).exec inp s).ok = true) :
    (Stmt.copied n x l hi d body).exec inp s = (Stmt.for_ x (.lit l) hi (.lit d) body).exec inp s := by
  show (if truth _ then (Stmt.for_ x (.lit l) hi (.lit d) body).exec inp s
    else (Stmt.split n x l hi d body).exec inp s) = _
  split
  · rfl
  · exact exec_split h s ok

/-- **Unrolling does not change what a run does**, if the run is in order. -/
theorem unroll_exec (n : Nat) {inp : Nat → ByteArray} : ∀ (c : Stmt) (s : St), (c.exec inp s).ok = true →
    (c.unroll n).exec inp s = c.exec inp s := by
  intro c
  induction c with
  | seq a b iha ihb =>
    intro s h
    have ha := iha s ((exec_later inp b _).1 h)
    show (b.unroll n).exec inp ((a.unroll n).exec inp s) = _
    rw [ha]; exact ihb _ h
  | ite c a b iha ihb =>
    intro s h
    simp only [Stmt.unroll, Stmt.exec] at h ⊢
    split at h <;> rename_i e
    · rw [ite_eq_left e, ite_eq_left e]; exact iha s h
    · rw [ite_eq_right e, ite_eq_right e]; exact ihb s h
  | for_ x lo hi step body ih =>
    have old : ∀ s, ((Stmt.for_ x lo hi step body).exec inp s).ok = true →
        (Stmt.for_ x lo hi step (body.unroll n)).exec inp s = (Stmt.for_ x lo hi step body).exec inp s := by
      intro s h
      have go : ∀ (d k i : Nat) (t : St), (loop (around inp x body) d k i t).ok = true →
          loop (around inp x (body.unroll n)) d k i t = loop (around inp x body) d k i t := by
        intro d k
        induction k with
        | zero => intros; rfl
        | succ k ih' =>
          intro i t h
          have h1 := (loop_later (around_later inp x body) d k (i + d) (around inp x body i t)).1 h
          show loop _ d k (i + d) (around inp x (body.unroll n) i t) = loop _ d k (i + d) (around inp x body i t)
          rw [show around inp x (body.unroll n) i t = around inp x body i t from ih _ h1]
          exact ih' _ _ h
      exact congrArg (fun t => St.setVar t (.i64, x) (s.vars.get (.i64, x))) (go _ _ _ _ h)
    intro s h
    unfold Stmt.unroll
    split
    all_goals try (rename_i e; cases e)
    · split
      · rename_i e
        simp only [Bool.and_eq_true] at e
        exact exec_copied e.2 s h
      · exact old s h
    · exact old s h
    · rfl
  | while_ f c body ih =>
    intro s h
    have go : ∀ (k : Nat) (t : St), (whileLoop (fun t => truth (c.eval t.vars)) (body.exec inp) k t).ok = true →
        whileLoop (fun t => truth (c.eval t.vars)) ((body.unroll n).exec inp) k t =
          whileLoop (fun t => truth (c.eval t.vars)) (body.exec inp) k t := by
      intro k
      induction k with
      | zero => intros; rfl
      | succ k ih' =>
        intro t h
        simp only [whileLoop] at h ⊢
        split
        · rename_i e
          rw [ite_eq_left e] at h
          rw [ih _ ((while_later (exec_later inp body) _ _).1 h)]
          exact ih' _ h
        · rfl
    exact go _ _ h
  | _ => intros; rfl

theorem K.unroll_run (n : Nat) {k : K} {xs : List Arg} (h : k.inBounds xs = true) : (k.unroll n).run xs = k.run xs :=
  unroll_exec n k.body _ h

theorem K.unroll_denote (n : Nat) {k : K} {xs : List Arg} (h : k.inBounds xs = true) :
    (k.unroll n).denote xs = k.denote xs := by
  unfold K.denote; rw [K.unroll_run n h]; rfl

end
end LeanNative.Loop
