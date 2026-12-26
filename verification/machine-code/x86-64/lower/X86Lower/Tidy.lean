import LeanNative.Roadmap.Loop.Mach.Assign

/-!
# Values in their final register

`comp` computes a value in a temporary register and then copies it to its variable. `tidy` computes it in the variable
and copies it to the temporary; `assign` drops that copy if nothing reads it. The states after both are equal.
-/

namespace X86Lower

open LeanNative.Loop.Mach

/-- `t := r; x := t` as `x := r; t := x`. -/
def swap : Instr VR → Instr VR → Option (Instr VR × Instr VR)
  | .set t r, .set x (.opd (.reg u)) => if u = t ∧ x ≠ t then some (.set x r, .set t (.opd (.reg x))) else none
  | .vset t r, .vset x (.mov u) => if u = t ∧ x ≠ t then some (.vset x r, .vset t (.mov x)) else none
  | _, _ => none

/-- Does `i` compute without `m`, and leave `m`, `a` and `b`? -/
def aside (m a b : VR) : Instr VR → Bool
  | .set _ r => decide ((true, m) ∉ r.uses)
  | .vset d r => decide ((true, m) ∉ r.uses ∧ d ≠ m ∧ d ≠ a ∧ d ≠ b)
  | _ => false

/-- `m := a op b; c` with the comparison moved to the first use of `m`, if that is a blend, a compress or a count, and
made one operation with it. After a count `m` is still set; `assign` drops that if nothing reads it. -/
def sink (k : Nat) (op : LeanNative.Loop.CmpOp) (m a b : VR) : Code VR → Option (Code VR)
  | .seq (.ins i) c =>
    match i with
    | .vset d (.compress l q e) =>
      if l = k ∧ q = m ∧ d = m ∧ e ≠ m then some (.seq (.ins (.vset m (.compressOp k op a b e))) c)
      else if aside m a b i then (sink k op m a b c).map (.seq (.ins i)) else none
    | .set d (.count l q) =>
      if l = k ∧ q = m then some (.seq (.ins (.set d (.countOp k op a b))) (.seq (.ins (.vset m (.cmp k op a b))) c))
      else if aside m a b i then (sink k op m a b c).map (.seq (.ins i)) else none
    | .vset d (.blend q t e) =>
      if q = m ∧ d = m ∧ t ≠ m ∧ e ≠ m then some (.seq (.ins (.vset m (.sel k op a b t e))) c)
      else if aside m a b i then (sink k op m a b c).map (.seq (.ins i)) else none
    | _ => if aside m a b i then (sink k op m a b c).map (.seq (.ins i)) else none
  | _ => none

def fuse : Code VR → Code VR
  | .seq (.ins i) c =>
    let c := fuse c
    match i with
    | .vset m (.cmp k op a b) => (sink k op m a b c).getD (.seq (.ins i) c)
    | _ => .seq (.ins i) c
  | .seq a b => .seq (fuse a) (fuse b)
  | .ite c a b => .ite c (fuse a) (fuse b)
  | .loop p c b => .loop (fuse p) c (fuse b)
  | c => c

def tidy : Code VR → Code VR
  | .seq (.ins i) (.seq (.ins j) c) =>
    match swap i j with
    | some (i, j) => .seq (.ins i) (.seq (.ins j) (tidy c))
    | none => .seq (.ins i) (tidy (.seq (.ins j) c))
  | .seq a b => .seq (tidy a) (tidy b)
  | .ite c a b => .ite c (tidy a) (tidy b)
  | .loop p c b => .loop (tidy p) c (tidy b)
  | c => c

theorem upd_swap {α : Type} (f : VR → α) {t x : VR} (_ : x ≠ t) (v w : α) :
    upd (upd f t v) x w = upd (upd f x w) t v := by
  funext y
  simp only [upd]
  split <;> split <;> simp_all

variable {W : Nat} {rd wr : BitVec 64 → Prop} {s t : MSt W VR}

theorem swap_runs {i j i' j' : Instr VR} (h : swap i j = some (i', j')) (hi : i.Ok rd wr s) :
    i'.Ok rd wr s ∧ j'.Ok rd wr (i'.exec s) ∧ j'.exec (i'.exec s) = j.exec (i.exec s) := by
  unfold swap at h
  split at h
  · split at h
    · rename_i t r x u e
      obtain ⟨rfl, e⟩ := e
      cases h
      refine ⟨hi, trivial, ?_⟩
      simp only [Instr.exec, Rhs.eval, Opd.eval, upd, ite_true]
      exact congrArg (MSt.mk · s.v s.m) (upd_swap s.x e _ _).symm
    · cases h
  · split at h
    · rename_i t r x u e
      obtain ⟨rfl, e⟩ := e
      cases h
      refine ⟨hi, trivial, ?_⟩
      simp only [Instr.exec, VRhs.eval, upd, ite_true]
      exact congrArg (MSt.mk s.x · s.m) (upd_swap s.v e _ _).symm
    · cases h
  · cases h

/-- `tidy` keeps every run. -/
theorem tidy_runs {c : Code VR} (h : Runs rd wr c s t) : Runs rd wr (tidy c) s t := by
  have go : ∀ n, ∀ {c : Code VR} {s t : MSt W VR}, sizeOf c < n → Runs rd wr c s t → Runs rd wr (tidy c) s t := by
    intro n
    induction n with
    | zero => intro c s t h; omega
    | succ n ih =>
      intro c s t hn h
      induction h with
      | skip => exact .skip
      | ins h => exact .ins h
      | iteT hc h => simp only [Code.ite.sizeOf_spec] at hn; exact .iteT hc (ih (by omega) h)
      | iteF hc h => simp only [Code.ite.sizeOf_spec] at hn; exact .iteF hc (ih (by omega) h)
      | stop h hc => simp only [Code.loop.sizeOf_spec] at hn; exact .stop (ih (by omega) h) hc
      | next h hc hb hl _ _ il =>
        have hn' := hn
        simp only [Code.loop.sizeOf_spec] at hn'
        exact .next (ih (by omega) h) hc (ih (by omega) hb) (il hn)
      | @seq a b s u t ha hb =>
        simp only [Code.seq.sizeOf_spec] at hn
        unfold tidy
        split
        · rename_i i j c heq
          cases heq
          simp only [Code.seq.sizeOf_spec] at hn
          cases ha with | ins hi =>
          split
          · rename_i i' j' e
            cases hb with | seq hj hc =>
            cases hj
            obtain ⟨h1, h2, h3⟩ := swap_runs e hi
            exact .seq (.ins h1) (.seq (.ins h2) (h3 ▸ ih (by omega) hc))
          · exact .seq (.ins hi) (ih (by simp only [Code.seq.sizeOf_spec]; omega) hb)
        · rename_i heq
          cases heq
          exact .seq (ih (by omega) ha) (ih (by omega) hb)
        all_goals simp_all
  exact go _ (Nat.lt_succ_self _) h

/-! ## Comparison and blend as one operation -/

section
variable {x : VR} {y : BitVec W}

theorem rhs_other {r : Rhs VR} (h : (true, x) ∉ r.uses) : r.eval { s with v := upd s.v x y } = r.eval s := by
  cases r with
  | lane k i a =>
    have : a ≠ x := fun e => h (by simp [Rhs.uses, e])
    simp [Rhs.eval, upd, this]
  | count k a =>
    have : a ≠ x := fun e => h (by simp [Rhs.uses, e])
    simp [Rhs.eval, upd, this]
  | countOp k op a b =>
    have ha : a ≠ x := fun e => h (by simp [Rhs.uses, e])
    have hb : b ≠ x := fun e => h (by simp [Rhs.uses, e])
    simp [Rhs.eval, upd, ha, hb]
  | _ => rfl

theorem vrhs_other {r : VRhs VR} (h : (true, x) ∉ r.uses) : r.eval { s with v := upd s.v x y } = r.eval s := by
  have o : ∀ z, (true, z) ∈ r.uses → upd s.v x y z = s.v z := fun z hz =>
    ite_eq_right fun e : z = x => h (e ▸ hz)
  cases r with
  | splat | load => rfl
  | mov a | shift k op a c => simp only [VRhs.eval, o a (by simp [VRhs.uses])]
  | bin k op a b | cmp k op a b | ext n a b | compress k a b | zip k hi a b =>
    simp only [VRhs.eval, o a (by simp [VRhs.uses]), o b (by simp [VRhs.uses])]
  | blend c a b => simp only [VRhs.eval, o a (by simp [VRhs.uses]), o b (by simp [VRhs.uses]), o c (by simp [VRhs.uses])]
  | sel k op c d a b =>
    simp only [VRhs.eval, o a (by simp [VRhs.uses]), o b (by simp [VRhs.uses]), o c (by simp [VRhs.uses]),
      o d (by simp [VRhs.uses])]
  | compressOp k op c d a =>
    simp only [VRhs.eval, o a (by simp [VRhs.uses]), o c (by simp [VRhs.uses]), o d (by simp [VRhs.uses])]

/-- The state after `m := a op b`. -/
def compared (k : Nat) (op : LeanNative.Loop.CmpOp) (m a b : VR) (s : MSt W VR) : MSt W VR :=
  (Instr.vset m (.cmp k op a b)).exec s

theorem aside_runs {k : Nat} {op : LeanNative.Loop.CmpOp} {m a b : VR} {i : Instr VR} (h : aside m a b i = true)
    (hi : i.Ok rd wr (compared k op m a b s)) :
    i.Ok rd wr s ∧ i.exec (compared k op m a b s) = compared k op m a b (i.exec s) := by
  cases i with
  | set d r =>
    simp only [aside, decide_eq_true_eq] at h
    refine ⟨by cases r <;> exact hi, ?_⟩
    simp only [compared, Instr.exec, rhs_other h]
    rfl
  | vset d r =>
    simp only [aside, decide_eq_true_eq] at h
    obtain ⟨h, hm, ha, hb⟩ := h
    refine ⟨by cases r <;> exact hi, ?_⟩
    have e := vrhs_other (y := (VRhs.cmp k op a b).eval s) (s := s) h
    have f : (VRhs.cmp k op a b).eval { s with v := upd s.v d (r.eval s) } = (VRhs.cmp k op a b).eval s :=
      vrhs_other (by simp [VRhs.uses, ha, hb])
    exact (congrArg (fun z => MSt.mk s.x (upd (upd s.v m _) d z) s.m) e).trans
      ((congrArg (MSt.mk s.x · s.m) (upd_swap s.v hm _ _)).trans
        (congrArg (fun z => MSt.mk s.x (upd (upd s.v d _) m z) s.m) f.symm))
  | store | vstore => cases h

theorem sink_runs {k : Nat} {op : LeanNative.Loop.CmpOp} {m a b : VR} : ∀ {c c' : Code VR} {s t : MSt W VR},
    sink k op m a b c = some c' → Runs rd wr c (compared k op m a b s) t → Runs rd wr c' s t
  | .seq (.ins i) c, c', s, t, h, hr => by
    have go : (if aside m a b i then (sink k op m a b c).map (.seq (.ins i)) else none) = some c' → Runs rd wr c' s t := by
      intro h
      split at h
      · rename_i ha
        rw [Option.map_eq_some_iff] at h
        obtain ⟨d, hd, rfl⟩ := h
        cases hr with | seq hi hc =>
        cases hi with | ins hi =>
        obtain ⟨h1, h2⟩ := aside_runs ha hi
        exact .seq (.ins h1) (sink_runs hd (h2 ▸ hc))
      · cases h
    unfold sink at h
    split at h
    · split at h
      · rename_i d l q e hq
        obtain ⟨rfl, rfl, rfl, he⟩ := hq
        cases h
        cases hr with | seq hi hc =>
        cases hi with | ins hi =>
        refine .seq (.ins trivial) ?_
        have e : (Instr.vset d (.compressOp l op a b e)).exec s =
            (Instr.vset d (.compress l d e)).exec (compared l op d a b s) := by
          simp only [compared, Instr.exec, VRhs.eval, upd, he, ite_true, ite_false]
          refine congrArg (MSt.mk s.x · s.m) ?_
          funext z
          simp only [upd]
          split <;> rfl
        exact e ▸ hc
      · exact go h
    · split at h
      · rename_i d l q hq
        obtain ⟨rfl, rfl⟩ := hq
        cases h
        cases hr with | seq hi hc =>
        cases hi with | ins hi =>
        refine .seq (.ins trivial) (.seq (.ins trivial) ?_)
        have e : compared l op q a b ((Instr.set d (.countOp l op a b)).exec s) =
            (Instr.set d (.count l q)).exec (compared l op q a b s) := by
          simp only [compared, Instr.exec, Rhs.eval, VRhs.eval, upd, ite_true]
        exact (congrArg (Runs rd wr c · t) e).mpr hc
      · exact go h
    · split at h
      · rename_i d q u e hq
        obtain ⟨rfl, rfl, hu, he⟩ := hq
        cases h
        cases hr with | seq hi hc =>
        cases hi with | ins hi =>
        refine .seq (.ins trivial) ?_
        have e : (Instr.vset d (.sel k op a b u e)).exec s =
            (Instr.vset d (.blend d u e)).exec (compared k op d a b s) := by
          simp only [compared, Instr.exec, VRhs.eval, upd, hu, he, ite_true, ite_false]
          refine congrArg (MSt.mk s.x · s.m) ?_
          funext z
          simp only [upd]
          split <;> rfl
        exact e ▸ hc
      · exact go h
    · exact go h
  | .skip, _, _, _, h, _ | .ins _, _, _, _, h, _ | .ite .., _, _, _, h, _ | .loop .., _, _, _, h, _
  | .seq .skip _, _, _, _, h, _ | .seq (.seq ..) _, _, _, _, h, _ | .seq (.ite ..) _, _, _, _, h, _
  | .seq (.loop ..) _, _, _, _, h, _ => by cases h

end

/-- `fuse` keeps every run. -/
theorem fuse_runs {c : Code VR} (h : Runs rd wr c s t) : Runs rd wr (fuse c) s t := by
  induction h with
  | skip => exact .skip
  | ins h => exact .ins h
  | iteT hc _ ih => exact .iteT hc ih
  | iteF hc _ ih => exact .iteF hc ih
  | stop _ hc ih => exact .stop ih hc
  | next _ hc _ _ ih jh kh => exact .next ih hc jh kh
  | @seq a b s u t ha hb ih jh =>
    unfold fuse
    split
    · rename_i i c heq
      cases heq
      cases ha with | ins hi =>
      dsimp only
      split
      · rename_i m k op x y
        cases e : sink k op m x y (fuse b) with
        | none => exact .seq (.ins hi) jh
        | some c' => exact sink_runs e jh
      · exact .seq (.ins hi) jh
    · rename_i heq
      cases heq
      exact .seq ih jh
    all_goals simp_all

/-! ## A count next to the compression with the same mask -/

/-- `c; k` as one line. -/
def line : Code VR → Code VR → Code VR
  | .skip, k => k
  | .ins i, k => .seq (.ins i) k
  | .seq a b, k => line a (line b k)
  | .ite c a b, k => .seq (.ite c (line a .skip) (line b .skip)) k
  | .loop p c b, k => .seq (.loop (line p .skip) c (line b .skip)) k

theorem line_runs {c : Code VR} (h : Runs rd wr c s t) : ∀ {k : Code VR} {u : MSt W VR}, Runs rd wr k t u → Runs rd wr (line c k) s u := by
  induction h with
  | skip => exact fun hk => hk
  | ins h => exact fun hk => .seq (.ins h) hk
  | seq _ _ ih jh => exact fun hk => ih (jh hk)
  | iteT hc _ ih => exact fun hk => .seq (.iteT hc (ih .skip)) hk
  | iteF hc _ ih => exact fun hk => .seq (.iteF hc (ih .skip)) hk
  | stop _ hc ih => exact fun hk => .seq (.stop (ih .skip) hc) hk
  | next _ hc _ _ ih jh kh => intro _ _ hk; cases kh hk with | seq hl hk => exact .seq (.next (ih .skip) hc (jh .skip) hl) hk

/-- The comparison whose lanes `r` counts, or by which it compresses. The second word is `none` for the lanes that are not 0. -/
def counted : Rhs VR → Option (Nat × Option LeanNative.Loop.CmpOp × VR × VR)
  | .count k a => some (k, none, a, a)
  | .countOp k op a b => some (k, some op, a, b)
  | _ => none

def packing : VRhs VR → Option (Nat × Option LeanNative.Loop.CmpOp × VR × VR)
  | .compress k c _ => some (k, none, c, c)
  | .compressOp k op a b _ => some (k, some op, a, b)
  | _ => none

/-- Is `l` a count with the comparison of the compression `i`, and may it move before `i` and the store `j`? -/
def joint : Instr VR → Instr VR → Instr VR → Bool
  | .vset d q, .vstore p o _, .set x r =>
    match packing q, counted r with
    | some m, some m' => decide (m' = m ∧ m.2.2.1 ≠ d ∧ m.2.2.2 ≠ d ∧ p ≠ x ∧ (false, x) ∉ o.uses)
    | _, _ => false
  | _, _, _ => false

def near : Code VR → Code VR
  | .seq (.ins i) (.seq (.ins j) (.seq (.ins l) c)) =>
    if joint i j l then .seq (.seq (.ins l) (.ins i)) (.seq (.ins j) (near c)) else .seq (.ins i) (near (.seq (.ins j) (.seq (.ins l) c)))
  | .seq a b => .seq (near a) (near b)
  | .ite c a b => .ite c (near a) (near b)
  | .loop p c b => .loop (near p) c (near b)
  | c => c

theorem joint_is {i j l : Instr VR} (h : joint i j l = true) : ∃ d q p o a x r m, i = .vset d q ∧ j = .vstore p o a ∧ l = .set x r ∧
    packing q = some m ∧ counted r = some m ∧ m.2.2.1 ≠ d ∧ m.2.2.2 ≠ d ∧ p ≠ x ∧ (false, x) ∉ o.uses := by
  unfold joint at h
  split at h
  · split at h
    · rename_i e1 e2
      obtain ⟨rfl, h⟩ := of_decide_eq_true h
      exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, e1, e2, h⟩
    · cases h
  · cases h

theorem joint_runs {i j l : Instr VR} (h : joint i j l = true) (hj : j.Ok rd wr (i.exec s)) :
    j.Ok rd wr (i.exec (l.exec s)) ∧ j.exec (i.exec (l.exec s)) = l.exec (j.exec (i.exec s)) := by
  obtain ⟨d, q, p, o, a, x, r, m, rfl, rfl, rfl, hq, hr, ha, hb, hp, ho⟩ := joint_is h
  have e : ∀ (X : BitVec 64) (V : VR → BitVec W) (m : FlatMem), upd s.x x X p + o.eval (⟨upd s.x x X, V, m⟩ : MSt W VR) =
      s.x p + o.eval (⟨s.x, V, m⟩ : MSt W VR) := by
    intro X V m
    rw [upd_ne _ _ hp]
    refine congrArg _ ?_
    cases o with
    | opd o =>
      cases o with
      | imm => rfl
      | reg r => exact upd_ne _ _ fun e => ho (by simp [Off.uses, Opd.uses, e])
    | idx r k d =>
      have : r ≠ x := fun e => ho (by simp [Off.uses, e])
      simp only [Off.eval, upd_ne _ _ this]
  have e1 : ∀ X, q.eval { s with x := X } = q.eval s := by cases q <;> first | (cases hq; done) | exact fun _ => rfl
  have e2 : ∀ (y : BitVec W) M, r.eval (⟨s.x, upd s.v d y, M⟩ : MSt W VR) = r.eval s := by
    intro y M
    cases r <;> first | (cases hr; done) | skip
    all_goals
      cases hr
      simp only [Rhs.eval, upd_ne _ _ ha, upd_ne _ _ hb]
  refine ⟨?_, ?_⟩
  · simp only [Instr.Ok, Instr.exec] at hj ⊢
    rw [e]; exact hj
  · simp only [Instr.exec, e, e1, e2]

theorem counted_ok {r : Rhs VR} {m} (h : counted r = some m) : r.Ok rd wr s := by cases r <;> first | trivial | cases h

theorem packing_ok {q : VRhs VR} {m} (h : packing q = some m) : q.Ok rd wr s := by cases q <;> first | trivial | cases h

/-- `near` keeps every run. -/
theorem near_runs {c : Code VR} (h : Runs rd wr c s t) : Runs rd wr (near c) s t := by
  have go : ∀ n, ∀ {c : Code VR} {s t : MSt W VR}, sizeOf c < n → Runs rd wr c s t → Runs rd wr (near c) s t := by
    intro n
    induction n with
    | zero => intro c s t h; omega
    | succ n ih =>
      intro c s t hn h
      induction h with
      | skip => exact .skip
      | ins h => exact .ins h
      | iteT hc h => simp only [Code.ite.sizeOf_spec] at hn; exact .iteT hc (ih (by omega) h)
      | iteF hc h => simp only [Code.ite.sizeOf_spec] at hn; exact .iteF hc (ih (by omega) h)
      | stop h hc => simp only [Code.loop.sizeOf_spec] at hn; exact .stop (ih (by omega) h) hc
      | next h hc hb hl _ _ il =>
        have hn' := hn
        simp only [Code.loop.sizeOf_spec] at hn'
        exact .next (ih (by omega) h) hc (ih (by omega) hb) (il hn)
      | @seq a b s u t ha hb =>
        simp only [Code.seq.sizeOf_spec] at hn
        unfold near
        split
        · rename_i i j l c heq
          cases heq
          simp only [Code.seq.sizeOf_spec] at hn
          cases ha with | ins hi =>
          split
          · rename_i e
            cases hb with | seq hj hb =>
            cases hj with | ins hj =>
            cases hb with | seq hl hc =>
            cases hl
            obtain ⟨h1, h2⟩ := joint_runs e hj
            refine .seq (.seq (.ins ?_) (.ins ?_)) (.seq (.ins h1) (h2 ▸ ih (by omega) hc))
            · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, _, hr, _⟩ := joint_is e
              exact counted_ok hr
            · obtain ⟨_, _, _, _, _, _, _, _, rfl, _, _, hq, _⟩ := joint_is e
              exact packing_ok hq
          · exact .seq (.ins hi) (ih (by simp only [Code.seq.sizeOf_spec]; omega) hb)
        · rename_i heq
          cases heq
          exact .seq (ih (by omega) ha) (ih (by omega) hb)
        all_goals simp_all
  exact go _ (Nat.lt_succ_self _) h

end X86Lower
