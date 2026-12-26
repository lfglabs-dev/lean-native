import Entry.Simp
import Entry.SlotsProof

/-!
# Terms as expressions of the loop language, with a table of what is known

A loop computes a word that a body names twice only once, and keeps constants in registers: a `Table` says which variable has the value of
which term. `Term.exp` and `Term.vexp` look every term up there first. `lets` and `vlets` compute terms and put them into the table; which
terms, is free: a wrong choice cannot give a wrong kernel, only a slow one.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower.Programs

/-! ## Operations -/

def Op.bin : Op → BinOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .udiv | .mod => .urem
  | .and => .and_ | .or => .or_ | .xor => .xor | .shl => .shl | .shr => .lshr

def Cmp.op : Cmp → CmpOp
  | .eq => .eq | .ne => .ne | .lt => .ult | .le => .ule

theorem Op.bin_eval {n : Nat} (op : Op) (a b : BitVec n) : op.bin.eval a b = op.den a b := by cases op <;> rfl
theorem Cmp.op_eval {n : Nat} (op : Cmp) (a b : BitVec n) : op.op.eval a b = op.den a b := by cases op <;> rfl

/-- A condition is a word of one bit. -/
@[reducible] def Kind.width (w : IntWidth) : Kind → IntWidth
  | .word => w
  | .cond => .i1

@[reducible] def Kind.bv (w : IntWidth) : (k : Kind) → k.T w.bits → BitVec (k.width w).bits
  | .word, v => v
  | .cond, b => BitVec.ofBool b

theorem ofBool_and (a b : Bool) : BinOp.and_.eval (BitVec.ofBool a) (BitVec.ofBool b) = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> decide
theorem ofBool_or (a b : Bool) : BinOp.or_.eval (BitVec.ofBool a) (BitVec.ofBool b) = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> decide
theorem ofBool_not (a : Bool) : BitVec.ofBool (CmpOp.eq.eval (BitVec.ofBool a) 0#1) = BitVec.ofBool (!a) := by
  cases a <;> decide

/-! ## What is known -/

/-- Terms of the element, and the variables that have their values. -/
abbrev Table (n : Nat) := List (Term n .word × Nat)

def Table.look {n : Nat} (tab : Table n) (t : Term n .word) : Option Nat := (tab.find? fun p => decide (p.1 = t)).map (·.2)

theorem Table.look_mem {n i : Nat} {tab : Table n} {t : Term n .word} (h : tab.look t = some i) : (t, i) ∈ tab := by
  obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.mp h
  have h1 : p.1 = t := by simpa using List.find?_some hp
  have h2 := List.mem_of_find?_eq_some hp
  rw [← h1, ← e]; exact h2

/-- `e x`, or the variable `v i` if the table has `t`. -/
def Table.or {n : Nat} {α : Type} (tab : Table n) (t : Term n .word) (v : Nat → α) (e : α) : α := match tab.look t with
  | some i => v i
  | none => e

/-- The table is right, for the element `x`. -/
def Known {w : IntWidth} (tab : Table w.bits) (x : BitVec w.bits) (env : Env) : Prop :=
  ∀ p ∈ tab, env.get (.int w, p.2) = p.1.den x

/-- The table of vectors is right, for the elements `f`. -/
def VKnown {n : Nat} {w : IntWidth} (tab : Table w.bits) (f : Fin n → BitVec w.bits) (env : Env) : Prop :=
  ∀ p ∈ tab, env.get (.vec n w, p.2) = Vector.ofFn fun i => p.1.den (f i)

theorem or_known {w : IntWidth} {tab : Table w.bits} {x : BitVec w.bits} {env : Env} (h : Known tab x env) {t : Term w.bits .word} {e : Exp w}
    (he : e.eval env = t.den x) : (tab.or t .var e).eval env = t.den x := by
  unfold Table.or
  split
  · rename_i i hi; exact h _ (Table.look_mem hi)
  · exact he

/-- A term where `e` is the element. -/
def Term.exp {w : IntWidth} (tab : Table w.bits) (e : Exp w) : {k : Kind} → Term w.bits k → Exp (k.width w)
  | _, .x => e
  | _, .lit v => .lit (w := w) (BitVec.ofNat w.bits v)
  | _, .bin op a b => tab.or (.bin op a b) (.var (w := w)) (.bin (w := w) op.bin (a.exp tab e) (b.exp tab e))
  | _, .ite c a b => tab.or (.ite c a b) (.var (w := w)) (.sel (w := w) (c.exp tab e) (a.exp tab e) (b.exp tab e))
  | _, .bool b => .lit (w := .i1) (BitVec.ofBool b)
  | _, .cmp op a b => .cmp (w := w) op.op (a.exp tab e) (b.exp tab e)
  | _, .and a b => .bin (w := .i1) .and_ (a.exp tab e) (b.exp tab e)
  | _, .or a b => .bin (w := .i1) .or_ (a.exp tab e) (b.exp tab e)
  | _, .not a => .cmp (w := .i1) .eq (a.exp tab e) (.lit (w := .i1) 0#1)

theorem Term.exp_eval {w : IntWidth} {env : Env} {tab : Table w.bits} {e : Exp w} (h : Known tab (e.eval env) env) {k : Kind}
    (t : Term w.bits k) : (t.exp tab e).eval env = k.bv w (t.den (e.eval env)) := by
  induction t with
  | x | lit | bool => rfl
  | bin op a b ha hb => exact or_known h (by simp only [Exp.eval, ha, hb, Op.bin_eval, Term.den])
  | cmp op a b ha hb => simp only [Term.exp, Exp.eval, ha, hb, Kind.bv, Cmp.op_eval, Term.den]; rfl
  | ite c a b hc ha hb =>
    refine or_known h ?_
    simp only [Exp.eval, hc, ha, hb, Term.den]
    cases c.den (e.eval env) <;> rfl
  | and a b ha hb => simp only [Term.exp, Exp.eval, ha, hb, Term.den]; exact ofBool_and _ _
  | or a b ha hb => simp only [Term.exp, Exp.eval, ha, hb, Term.den]; exact ofBool_or _ _
  | not a ha => simp only [Term.exp, Exp.eval, ha, Term.den]; exact ofBool_not _

/-- The vector operation; there is no division. -/
def Op.vbin : Op → Option VBin
  | .add => some .add | .sub => some .sub | .mul => some .mul | .div | .mod => none
  | .and => some .and_ | .or => some .or_ | .xor => some .xor | .shl => some .shl | .shr => some .lshr

theorem Op.vbin_eval {n : Nat} {op : Op} {v : VBin} (h : op.vbin = some v) (a b : BitVec n) : v.eval a b = op.den a b := by
  cases op <;> cases h <;> rfl

/-- The mask with `b` in every lane. -/
def flag (n : Nat) (b : Bool) : VExp n .i1 := .splat (.lit (w := .i1) (BitVec.ofBool b))

/-- The right operand `b`. The lowering wants the distance of a shift as a number. -/
def right {n : Nat} {w : IntWidth} (shift : Bool) (lit : Option Nat) (b : Option (VExp n w)) : Option (VExp n w) :=
  if shift then lit.map fun v => .splat (.lit (BitVec.ofNat w.bits v)) else b

/-- The comparison that a mask is. -/
def asCmp {n : Nat} : VExp n .i1 → Option ((w : IntWidth) × CmpOp × VExp n w × VExp n w)
  | .sel (w' := w') op a b (.splat (.lit u)) (.splat (.lit v)) => if u.toNat = 1 ∧ v.toNat = 0 then some ⟨w', op, a, b⟩ else none
  | _ => none

/-- `t` in the lanes of the mask, else `e`. A comparison has no mask of its own. -/
def pick {n : Nat} {w : IntWidth} (m : VExp n .i1) (t e : VExp n w) : VExp n w := match asCmp m with
  | some ⟨_, op, a, b⟩ => .sel op a b t e
  | none => .sel (w' := .i1) .ne m (flag n false) t e

/-- A term on `n` lanes, where `e` has the elements. -/
def Term.vexp {w : IntWidth} (n : Nat) (tab : Table w.bits) (e : VExp n w) : {k : Kind} → Term w.bits k → Option (VExp n (k.width w))
  | _, .x => some e
  | _, .lit v => some (tab.or (.lit v) (.var (w := w)) (.splat (.lit (BitVec.ofNat w.bits v))))
  | _, .bin op a b => tab.or (.bin op a b) (fun i => some (.var (w := w) i)) do
    return .bin (w := w) (← op.vbin) (← a.vexp n tab e) (← right (op = .shl ∨ op = .shr) b.lit? (b.vexp n tab e))
  | _, .ite c a b => tab.or (.ite c a b) (fun i => some (.var (w := w) i)) do
    return pick (w := w) (← c.vexp n tab e) (← a.vexp n tab e) (← b.vexp n tab e)
  | _, .bool b => some (.sel (w' := w) (w := .i1) (if b then .eq else .ne) e e (flag n true) (flag n false))
  | _, .cmp op a b => do return .sel (w' := w) (w := .i1) op.op (← a.vexp n tab e) (← b.vexp n tab e) (flag n true) (flag n false)
  | _, .and a b => do return .bin (w := .i1) .and_ (← a.vexp n tab e) (← b.vexp n tab e)
  | _, .or a b => do return .bin (w := .i1) .or_ (← a.vexp n tab e) (← b.vexp n tab e)
  | _, .not a => do return .bin (w := .i1) .xor (← a.vexp n tab e) (flag n true)

theorem zip_ofFn {α β γ : Type} {n : Nat} (o : α → β → γ) (f : Fin n → α) (g : Fin n → β) :
    Vector.zipWith o (Vector.ofFn f) (Vector.ofFn g) = Vector.ofFn fun i => o (f i) (g i) := by
  apply Vector.ext; intros; simp

theorem sel_ofFn {n : Nat} {w' w : IntWidth} {op : CmpOp} {a b : VExp n w'} {t e : VExp n w} {env : Env}
    {fa fb : Fin n → BitVec w'.bits} {ft fe : Fin n → BitVec w.bits} (ha : a.eval env = Vector.ofFn fa) (hb : b.eval env = Vector.ofFn fb)
    (ht : t.eval env = Vector.ofFn ft) (he : e.eval env = Vector.ofFn fe) :
    (VExp.sel op a b t e).eval env = Vector.ofFn fun i => if op.eval (fa i) (fb i) then ft i else fe i := by
  show (Vector.ofFn fun i => if op.eval (a.eval env)[i] (b.eval env)[i] then (t.eval env)[i] else (e.eval env)[i]) = _
  rw [ha, hb, ht, he]
  simp

theorem splat_eval {n : Nat} {w : IntWidth} (v : BitVec w.bits) (env : Env) :
    (VExp.splat (.lit v) : VExp n w).eval env = Vector.ofFn fun _ => v := by
  apply Vector.ext; intros; simp [VExp.eval, Exp.eval]

theorem flag_eval {n : Nat} (b : Bool) (env : Env) : (flag n b).eval env = Vector.ofFn fun _ => BitVec.ofBool b := splat_eval _ _

theorem vbin_ofFn {n : Nat} {w : IntWidth} {v : VBin} {a b : VExp n w} {env : Env} {fa fb : Fin n → BitVec w.bits}
    (ha : a.eval env = Vector.ofFn fa) (hb : b.eval env = Vector.ofFn fb) :
    (VExp.bin v a b).eval env = Vector.ofFn fun i => v.eval (fa i) (fb i) := by
  rw [VExp.eval, ha, hb, zip_ofFn]

theorem vand (a b : Bool) : VBin.and_.eval (BitVec.ofBool a) (BitVec.ofBool b) = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> decide
theorem vor (a b : Bool) : VBin.or_.eval (BitVec.ofBool a) (BitVec.ofBool b) = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> decide
theorem vnot (a : Bool) : VBin.xor.eval (BitVec.ofBool a) (BitVec.ofBool true) = BitVec.ofBool !a := by cases a <;> decide

theorem same_lane {n : Nat} (b : Bool) (x : BitVec n) :
    (if (if b then CmpOp.eq else CmpOp.ne).eval x x then BitVec.ofBool true else BitVec.ofBool false) = BitVec.ofBool b := by
  cases b <;> simp [CmpOp.eval]

theorem asCmp_eval {n : Nat} {w : IntWidth} {m : VExp n .i1} {env : Env} {p : Fin n → Bool} {op : CmpOp} {a b : VExp n w}
    (h : asCmp m = some ⟨w, op, a, b⟩) (hm : m.eval env = Vector.ofFn fun i => BitVec.ofBool (p i)) (i : Fin n) :
    op.eval (a.eval env)[i] (b.eval env)[i] = p i := by
  unfold asCmp at h
  split at h
  · split at h
    · rename_i u v uv
      cases h
      have := congrArg (fun v : Vector (BitVec 1) n => v[i.val]'i.isLt) hm
      rw [show u = 1#1 from BitVec.eq_of_toNat_eq uv.1, show v = 0#1 from BitVec.eq_of_toNat_eq uv.2] at this
      have e : ∀ x : BitVec 1, (Vector.replicate n x)[i.val]'i.isLt = x := fun x => Vector.getElem_replicate ..
      have e : (if op.eval (a.eval env)[i] (b.eval env)[i] then 1#1 else 0#1) = BitVec.ofBool (p i) :=
        (congr (congrArg (ite _) (e _)) (e _)).symm.trans ((Vector.getElem_ofFn _).symm.trans (this.trans (Vector.getElem_ofFn _)))
      revert e
      cases op.eval (a.eval env)[i] (b.eval env)[i] <;> cases p i <;> simp
    · cases h
  · cases h

theorem pick_eval {n : Nat} {w : IntWidth} {m : VExp n .i1} {t e : VExp n w} {env : Env} {p : Fin n → Bool} {ft fe : Fin n → BitVec w.bits}
    (hm : m.eval env = Vector.ofFn fun i => BitVec.ofBool (p i)) (ht : t.eval env = Vector.ofFn ft) (he : e.eval env = Vector.ofFn fe) :
    (pick m t e).eval env = Vector.ofFn fun i => if p i then ft i else fe i := by
  have plain : ∀ m : VExp n .i1, m.eval env = Vector.ofFn (fun i => BitVec.ofBool (p i)) →
      (VExp.sel (w' := .i1) .ne m (flag n false) t e).eval env = Vector.ofFn fun i => if p i then ft i else fe i := fun m hm => by
    refine (sel_ofFn hm (flag_eval _ _) ht he).trans (congrArg Vector.ofFn (funext fun i => ?_))
    cases p i <;> rfl
  unfold pick
  split
  · rename_i w' op a b hc
    show (Vector.ofFn fun i => if op.eval (a.eval env)[i] (b.eval env)[i] then (t.eval env)[i] else (e.eval env)[i]) = _
    refine congrArg Vector.ofFn (funext fun i => ?_)
    rw [asCmp_eval hc hm i, ht, he]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
  · exact plain _ hm

theorem or_vknown {n : Nat} {w : IntWidth} {tab : Table w.bits} {f : Fin n → BitVec w.bits} {env : Env} (h : VKnown tab f env)
    {t : Term w.bits .word} {e : Option (VExp n w)} {r : VExp n w}
    (he : e = some r → r.eval env = Vector.ofFn fun i => t.den (f i)) (hr : tab.or t (fun i => some (.var i)) e = some r) :
    r.eval env = Vector.ofFn fun i => t.den (f i) := by
  unfold Table.or at hr
  split at hr
  · rename_i i hi; cases hr; exact h _ (Table.look_mem hi)
  · exact he hr

theorem Term.vexp_eval {n : Nat} {w : IntWidth} {tab : Table w.bits} {env : Env} {e : VExp n w}
    {f : Fin n → BitVec w.bits} (h : VKnown tab f env) (he : e.eval env = Vector.ofFn f) {k : Kind} (t : Term w.bits k) :
    ∀ {r : VExp n (k.width w)}, t.vexp n tab e = some r → r.eval env = Vector.ofFn fun i => k.bv w (t.den (f i)) := by
  have same : ∀ {m : Nat} {g g' : Fin n → BitVec m}, (∀ i, g i = g' i) → Vector.ofFn g = Vector.ofFn g' := fun h => by rw [funext h]
  induction t with
  | x => intro r hr; cases hr; exact he
  | lit v =>
    intro r hr; cases hr
    unfold Table.or
    split
    · rename_i i hi; exact h _ (Table.look_mem hi)
    · exact splat_eval _ _
  | bool b =>
    intro r hr; cases hr
    exact (sel_ofFn he he (flag_eval _ _) (flag_eval _ _)).trans (same fun i => same_lane b (f i))
  | bin op a b ha hb =>
    intro r hr
    refine or_vknown h (fun hr => ?_) hr
    simp only [ Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
    obtain ⟨v, hv, a', h1, b', h2, rfl⟩ := hr
    have hb' : b'.eval env = Vector.ofFn fun i => b.den (f i) := by
      unfold right at h2
      split at h2
      · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h2
        rw [Term.lit_some hv]; exact splat_eval _ _
      · exact hb h2
    exact (vbin_ofFn (ha h1) hb').trans (same fun i => Op.vbin_eval hv _ _)
  | cmp op a b ha hb =>
    intro r hr
    simp only [Term.vexp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
    obtain ⟨a', h1, b', h2, rfl⟩ := hr
    refine (sel_ofFn (ha h1) (hb h2) (flag_eval _ _) (flag_eval _ _)).trans (same fun i => ?_)
    show (if op.op.eval (a.den (f i)) (b.den (f i)) then _ else _) = BitVec.ofBool (op.den (a.den (f i)) (b.den (f i)))
    rw [Cmp.op_eval]
    cases op.den (a.den (f i)) (b.den (f i)) <;> rfl
  | ite c a b hc ha hb =>
    intro r hr
    refine or_vknown h (fun hr => ?_) hr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
    obtain ⟨c', h0, a', h1, b', h2, rfl⟩ := hr
    refine (pick_eval (hc h0) (ha h1) (hb h2)).trans (same fun i => ?_)
    show _ = bif c.den (f i) then _ else _
    cases c.den (f i) <;> rfl
  | and a b ha hb =>
    intro r hr
    simp only [Term.vexp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
    obtain ⟨a', h1, b', h2, rfl⟩ := hr
    exact (vbin_ofFn (ha h1) (hb h2)).trans (same fun i => vand _ _)
  | or a b ha hb =>
    intro r hr
    simp only [Term.vexp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
    obtain ⟨a', h1, b', h2, rfl⟩ := hr
    exact (vbin_ofFn (ha h1) (hb h2)).trans (same fun i => vor _ _)
  | not a ha =>
    intro r hr
    simp only [Term.vexp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
    obtain ⟨a', h1, rfl⟩ := hr
    exact (vbin_ofFn (ha h1) (flag_eval _ _)).trans (same fun i => vnot _)

/-! ## Statements that make a table -/

/-- Computes the terms, one after the other, in the variables from `i` on. The element is in variable `x`. -/
def lets (w : IntWidth) (x : Nat) : Nat → Table w.bits → List (Term w.bits .word) → Stmt × Table w.bits
  | _, tab, [] => (.skip, tab)
  | i, tab, t :: ts =>
    let r := lets w x (i + 1) ((t, i) :: tab) ts
    (.seq (.set w i (t.exp tab (.var x))) r.1, r.2)

/-- The same for `n` lanes. None: a term has no vector form. -/
def vlets (n : Nat) (w : IntWidth) (x : Nat) : Nat → Table w.bits → List (Term w.bits .word) → Option (Stmt × Table w.bits)
  | _, tab, [] => some (.skip, tab)
  | i, tab, t :: ts => do
    let e ← t.vexp n tab (.var x)
    let r ← vlets n w x (i + 1) ((t, i) :: tab) ts
    return (.seq (.vset n w i e) r.1, r.2)

/-- The constants go into the vector variables from `i` on, before the loop. -/
def hoist (n : Nat) (w : IntWidth) : Nat → List Nat → Stmt
  | _, [] => .skip
  | i, v :: cs => .seq (.vset n w i (.splat (.lit (BitVec.ofNat w.bits v)))) (hoist n w (i + 1) cs)

def hoisted (n : Nat) : Nat → List Nat → Table n
  | _, [] => []
  | i, v :: cs => (.lit v, i) :: hoisted n (i + 1) cs

theorem hoisted_range {n v : Nat} {t : Term n .word} : ∀ {cs : List Nat} {i : Nat}, (t, v) ∈ hoisted n i cs → i ≤ v ∧ v < i + cs.length
  | c :: cs, i, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; simp
    · have := hoisted_range h; simp only [List.length_cons]; omega

/-- Only the variables of type `ty` from `i` on have changed. -/
structure Above (ty : Ty) (i : Nat) (s t : St) : Prop where
  ok : t.ok = s.ok
  bufs : t.bufs = s.bufs
  vars : ∀ v : Var, (∀ j, i ≤ j → v ≠ (ty, j)) → t.vars.get v = s.vars.get v

theorem Above.refl {ty : Ty} {i : Nat} {s : St} : Above ty i s s := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Above.set {ty : Ty} {i : Nat} {s t : St} {a : ty.Val} (h : Above ty (i + 1) (s.setVar (ty, i) a) t) : Above ty i s t :=
  ⟨h.ok, h.bufs, fun v hv => (h.vars v fun j hj => hv j (by omega)).trans (get_setVar_ne _ _ (hv i (Nat.le_refl _)))⟩

theorem Above.low {ty : Ty} {i x : Nat} {s t : St} (h : Above ty i s t) (hx : x < i) : t.vars.get (ty, x) = s.vars.get (ty, x) :=
  h.vars _ fun j hj e => by have : x = j := congrArg Prod.snd e; omega

theorem Above.other {ty ty' : Ty} {i x : Nat} {s t : St} (h : Above ty i s t) (hx : ty' ≠ ty) : t.vars.get (ty', x) = s.vars.get (ty', x) :=
  h.vars _ fun _ _ e => hx (congrArg Prod.fst e)

theorem lets_exec {w : IntWidth} {x : Nat} {inp : Nat → ByteArray} (ts : List (Term w.bits .word)) : ∀ (i : Nat) (tab : Table w.bits) (s : St),
    x < i → (∀ p ∈ tab, p.2 < i) → Known tab (s.vars.get (.int w, x)) s.vars →
    Above (.int w) i s ((lets w x i tab ts).1.exec inp s) ∧
      Known (lets w x i tab ts).2 (s.vars.get (.int w, x)) ((lets w x i tab ts).1.exec inp s).vars := by
  induction ts with
  | nil => intro i tab s _ _ h; exact ⟨.refl, h⟩
  | cons t ts ih =>
    intro i tab s hx ht h
    let s' := s.setVar (.int w, i) ((t.exp tab (.var x)).eval s.vars)
    have low : ∀ {j}, j < i → s'.vars.get (.int w, j) = s.vars.get (.int w, j) := fun hj =>
      get_setVar_ne _ _ fun e => by have := congrArg Prod.snd e; simp only at this; omega
    have hs : s'.vars.get (.int w, x) = s.vars.get (.int w, x) := low hx
    have := ih (i + 1) ((t, i) :: tab) s' (by omega) (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (ht p hp)) (fun p hp => by
      rw [hs]
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (get_setVar _ _ _).trans (t.exp_eval h)
      · exact (low (ht p hp)).trans (h p hp))
    rw [hs] at this
    exact ⟨this.1.set, this.2⟩

theorem vlets_exec {n : Nat} {w : IntWidth} {x : Nat} {inp : Nat → ByteArray} {f : Fin n → BitVec w.bits} (ts : List (Term w.bits .word)) :
    ∀ (i : Nat) (tab : Table w.bits) (s : St) (r : Stmt × Table w.bits), vlets n w x i tab ts = some r →
    x < i → (∀ p ∈ tab, p.2 < i) → s.vars.get (.vec n w, x) = Vector.ofFn f → VKnown tab f s.vars →
    Above (.vec n w) i s (r.1.exec inp s) ∧ VKnown r.2 f (r.1.exec inp s).vars := by
  induction ts with
  | nil => intro i tab s r hr _ _ _ h; cases hr; exact ⟨.refl, h⟩
  | cons t ts ih =>
    intro i tab s r hr hx ht h0 h
    simp only [vlets, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
    obtain ⟨e, he, r, hr, rfl⟩ := hr
    let s' := s.setVar (.vec n w, i) (e.eval s.vars)
    have low : ∀ {j}, j < i → s'.vars.get (.vec n w, j) = s.vars.get (.vec n w, j) := fun hj =>
      get_setVar_ne _ _ fun e => by have := congrArg Prod.snd e; simp only at this; omega
    have := ih (i + 1) ((t, i) :: tab) s' r hr (by omega) (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (ht p hp)) ((low hx).trans h0) (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (get_setVar _ _ _).trans (t.vexp_eval h (e := .var x) h0 he)
      · exact (low (ht p hp)).trans (h p hp))
    exact ⟨this.1.set, this.2⟩

theorem hoist_exec {n : Nat} {w : IntWidth} {inp : Nat → ByteArray} (cs : List Nat) : ∀ (i : Nat) (s : St),
    Above (.vec n w) i s ((hoist n w i cs).exec inp s) ∧
      ∀ f : Fin n → BitVec w.bits, VKnown (hoisted w.bits i cs) f ((hoist n w i cs).exec inp s).vars := by
  induction cs with
  | nil => intro i s; exact ⟨.refl, fun _ _ h => nomatch h⟩
  | cons v cs ih =>
    intro i s
    let s' := s.setVar (.vec n w, i) (Vector.replicate n (BitVec.ofNat w.bits v))
    obtain ⟨h1, h2⟩ := ih (i + 1) s'
    refine ⟨h1.set, fun f p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · refine (h1.low (Nat.lt_succ_self _)).trans ((get_setVar _ _ _).trans ?_)
      apply Vector.ext; intros; simp [Term.den]
    · exact h2 f p hp

/-- A change that spares the variables of the table. -/
theorem VKnown.keep {n : Nat} {w : IntWidth} {tab : Table w.bits} {f : Fin n → BitVec w.bits} {a b : Env} (h : VKnown tab f a)
    (e : ∀ p ∈ tab, b.get (.vec n w, p.2) = a.get (.vec n w, p.2)) : VKnown tab f b := fun p hp => (e p hp).trans (h p hp)

/-! ## Which terms -/

/-- The constants of a term that are worth a register, each once. Those that a mask or a shift has are not. -/
def Term.lits {n : Nat} : {k : Kind} → Term n k → List Nat
  | _, .x | _, .bool _ => []
  | _, .lit v => [v]
  | _, .bin op a b => a.lits ++ if op = .shl ∨ op = .shr then [] else b.lits
  | _, .cmp _ a b | _, .and a b | _, .or a b => a.lits ++ b.lits
  | _, .ite c a b => c.lits ++ a.lits ++ b.lits
  | _, .not a => a.lits

/-- The number of operations. -/
def Term.ops {n : Nat} : {k : Kind} → Term n k → Nat
  | _, .x | _, .lit _ | _, .bool _ => 0
  | _, .bin _ a b | _, .cmp _ a b | _, .and a b | _, .or a b => a.ops + b.ops + 1
  | _, .ite c a b => c.ops + a.ops + b.ops + 1
  | _, .not a => a.ops + 1

/-- The words that a walk through the term meets for the first time, and those that it meets again; it does not go into the latter. -/
def Term.twice {n : Nat} : {k : Kind} → Term n k → List (Term n .word) × List (Term n .word) → List (Term n .word) × List (Term n .word)
  | _, .x, s | _, .lit _, s | _, .bool _, s => s
  | _, .bin op a b, (s, d) => if .bin op a b ∈ s then (s, .bin op a b :: d) else b.twice (a.twice (.bin op a b :: s, d))
  | _, .ite c a b, (s, d) => if .ite c a b ∈ s then (s, .ite c a b :: d) else b.twice (a.twice (c.twice (.ite c a b :: s, d)))
  | _, .cmp _ a b, s | _, .and a b, s | _, .or a b, s => b.twice (a.twice s)
  | _, .not a, s => a.twice s

/-- The words that the terms have more than once, the short ones first. -/
def shared {n : Nat} (d : List (Term n .word)) : List (Term n .word) := (d.eraseDups.mergeSort fun a b => a.ops ≤ b.ops)

end Entry
