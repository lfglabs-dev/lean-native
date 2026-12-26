import Rules.Simp
import Rules.Loops

/-!
# Terms as expressions of the loop language

`Term.exp` is a term as an expression on one word, `Term.vexp` as one on any number of lanes; `hoist` puts constants into vector variables.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop Loops

/-! ## Terms as expressions of the loop language -/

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

/-- A term where `e` is the element. -/
def Term.exp {w : IntWidth} (e : Exp w) : {k : Kind} → Term w.bits k → Exp (k.width w)
  | _, .x => e
  | _, .lit v => .lit (w := w) (BitVec.ofNat w.bits v)
  | _, .bin op a b => .bin (w := w) op.bin (a.exp e) (b.exp e)
  | _, .ite c a b => .sel (w := w) (c.exp e) (a.exp e) (b.exp e)
  | _, .bool b => .lit (w := .i1) (BitVec.ofBool b)
  | _, .cmp op a b => .cmp (w := w) op.op (a.exp e) (b.exp e)
  | _, .and a b => .bin (w := .i1) .and_ (a.exp e) (b.exp e)
  | _, .or a b => .bin (w := .i1) .or_ (a.exp e) (b.exp e)
  | _, .not a => .cmp (w := .i1) .eq (a.exp e) (.lit (w := .i1) 0#1)

theorem Term.exp_eval {w : IntWidth} (env : Env) (e : Exp w) {k : Kind} (t : Term w.bits k) :
    (t.exp e).eval env = k.bv w (t.den (e.eval env)) := by
  induction t with
  | x | lit | bool => rfl
  | bin op a b ha hb => simp only [Term.exp, Exp.eval, ha, hb, Op.bin_eval, Term.den]
  | cmp op a b ha hb => simp only [Term.exp, Exp.eval, ha, hb, Kind.bv, Cmp.op_eval, Term.den]; rfl
  | ite c a b hc ha hb =>
    simp only [Term.exp, Exp.eval, hc, ha, hb, Term.den]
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

/-- The vector variable `first + i` holds the constant `cs[i]`. -/
def first : Nat := 4

def constant (n : Nat) (w : IntWidth) (cs : List Nat) (v : Nat) : VExp n w :=
  if cs[cs.idxOf v]? = some v then .var (first + cs.idxOf v) else .splat (.lit (BitVec.ofNat w.bits v))

/-- The mask with `b` in every lane. -/
def flag (n : Nat) (b : Bool) : VExp n .i1 := .splat (.lit (w := .i1) (BitVec.ofBool b))

/-- The right operand `b`. The lowering wants the distance of a shift as a number. -/
def right {n : Nat} {w : IntWidth} (shift : Bool) (lit : Option Nat) (b : Option (VExp n w)) : Option (VExp n w) :=
  if shift then lit.map fun v => .splat (.lit (BitVec.ofNat w.bits v)) else b

/-- A term on `n` lanes, where `e` has the elements. A choice by a comparison needs no mask in between, and `≠` is the other way round. -/
def Term.vexp {w : IntWidth} (n : Nat) (cs : List Nat) (e : VExp n w) : {k : Kind} → Term w.bits k → Option (VExp n (k.width w))
  | _, .x => some e
  | _, .lit v => some (constant n w cs v)
  | _, .bin op a b => do
    return .bin (w := w) (← op.vbin) (← a.vexp n cs e) (← right (op = .shl ∨ op = .shr) b.lit? (b.vexp n cs e))
  | _, .ite (.cmp .ne c d) a b => do
    return .sel (w' := w) (w := w) .eq (← c.vexp n cs e) (← d.vexp n cs e) (← b.vexp n cs e) (← a.vexp n cs e)
  | _, .ite (.cmp op c d) a b => do
    return .sel (w' := w) (w := w) op.op (← c.vexp n cs e) (← d.vexp n cs e) (← a.vexp n cs e) (← b.vexp n cs e)
  | _, .ite c a b => do return .sel (w' := .i1) (w := w) .ne (← c.vexp n cs e) (flag n false) (← a.vexp n cs e) (← b.vexp n cs e)
  | _, .bool b => some (.sel (w' := w) (w := .i1) (if b then .eq else .ne) e e (flag n true) (flag n false))
  | _, .cmp op a b => do return .sel (w' := w) (w := .i1) op.op (← a.vexp n cs e) (← b.vexp n cs e) (flag n true) (flag n false)
  | _, .and a b => do return .bin (w := .i1) .and_ (← a.vexp n cs e) (← b.vexp n cs e)
  | _, .or a b => do return .bin (w := .i1) .or_ (← a.vexp n cs e) (← b.vexp n cs e)
  | _, .not a => do return .bin (w := .i1) .xor (← a.vexp n cs e) (flag n true)

/-- The constants are where `constant` looks for them. -/
def Hoisted (n : Nat) (w : IntWidth) (cs : List Nat) (env : Env) : Prop :=
  ∀ i v, cs[i]? = some v → env.get (.vec n w, first + i) = Vector.replicate n (BitVec.ofNat w.bits v)

theorem constant_eval {n : Nat} {w : IntWidth} {cs : List Nat} {env : Env} (h : Hoisted n w cs env) (v : Nat) :
    (constant n w cs v).eval env = Vector.ofFn fun _ => BitVec.ofNat w.bits v := by
  have e : Vector.replicate n (BitVec.ofNat w.bits v) = Vector.ofFn fun _ => BitVec.ofNat w.bits v := by
    apply Vector.ext; intros; simp
  unfold constant
  split
  · rename_i hc; exact (h _ _ hc).trans e
  · exact e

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

theorem Term.vexp_eval {n : Nat} {w : IntWidth} {cs : List Nat} {env : Env} (h : Hoisted n w cs env) {e : VExp n w}
    {f : Fin n → BitVec w.bits} (he : e.eval env = Vector.ofFn f) {k : Kind} (t : Term w.bits k) :
    ∀ {r : VExp n (k.width w)}, t.vexp n cs e = some r → r.eval env = Vector.ofFn fun i => k.bv w (t.den (f i)) := by
  have same : ∀ {m : Nat} {g g' : Fin n → BitVec m}, (∀ i, g i = g' i) → Vector.ofFn g = Vector.ofFn g' := fun h => by rw [funext h]
  fun_induction Term.vexp n cs e t with
  | case1 => intro r hr; cases hr; exact he
  | case2 v => intro r hr; cases hr; exact constant_eval h v
  | case7 b =>
    intro r hr; cases hr
    exact (sel_ofFn he he (flag_eval _ _) (flag_eval _ _)).trans (same fun i => same_lane b (f i))
  | case3 op a b ha hb =>
    intro r hr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
    obtain ⟨v, hv, a', h1, b', h2, rfl⟩ := hr
    have hb' : b'.eval env = Vector.ofFn fun i => b.den (f i) := by
      unfold right at h2
      split at h2
      · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h2
        rw [Term.lit_some hv]; exact splat_eval _ _
      · exact hb h2
    exact (vbin_ofFn (ha h1) hb').trans (same fun i => Op.vbin_eval hv _ _)
  | case8 op a b ha hb =>
    intro r hr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
    obtain ⟨a', h1, b', h2, rfl⟩ := hr
    refine (sel_ofFn (ha h1) (hb h2) (flag_eval _ _) (flag_eval _ _)).trans (same fun i => ?_)
    show (if op.op.eval (a.den (f i)) (b.den (f i)) then _ else _) = BitVec.ofBool (op.den (a.den (f i)) (b.den (f i)))
    rw [Cmp.op_eval]
    cases op.den (a.den (f i)) (b.den (f i)) <;> rfl
  | case4 c d a b hc hd hb ha =>
    intro r hr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
    obtain ⟨c', h0, d', h1, b', h2, a', h3, rfl⟩ := hr
    refine (sel_ofFn (hc h0) (hd h1) (hb h2) (ha h3)).trans (same fun i => ?_)
    show (if (c.den (f i) == d.den (f i)) = true then _ else _) = bif c.den (f i) != d.den (f i) then _ else _
    simp only [bne]
    cases c.den (f i) == d.den (f i) <;> rfl
  | case5 op c d a b _ hc hd ha hb =>
    intro r hr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
    obtain ⟨c', h0, d', h1, a', h2, b', h3, rfl⟩ := hr
    refine (sel_ofFn (hc h0) (hd h1) (ha h2) (hb h3)).trans (same fun i => ?_)
    show (if op.op.eval (c.den (f i)) (d.den (f i)) then _ else _) = bif op.den (c.den (f i)) (d.den (f i)) then _ else _
    rw [Cmp.op_eval]
    cases op.den (c.den (f i)) (d.den (f i)) <;> rfl
  | case6 c a b _ _ hc ha hb =>
    intro r hr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
    obtain ⟨c', h0, a', h1, b', h2, rfl⟩ := hr
    refine (sel_ofFn (hc h0) (flag_eval _ _) (ha h1) (hb h2)).trans (same fun i => ?_)
    show (if CmpOp.ne.eval (BitVec.ofBool (c.den (f i))) _ then a.den (f i) else b.den (f i)) = bif c.den (f i) then _ else _
    cases c.den (f i) <;> rfl
  | case9 a b ha hb =>
    intro r hr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
    obtain ⟨a', h1, b', h2, rfl⟩ := hr
    exact (vbin_ofFn (ha h1) (hb h2)).trans (same fun i => vand _ _)
  | case10 a b ha hb =>
    intro r hr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
    obtain ⟨a', h1, b', h2, rfl⟩ := hr
    exact (vbin_ofFn (ha h1) (hb h2)).trans (same fun i => vor _ _)
  | case11 a ha =>
    intro r hr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr
    obtain ⟨a', h1, rfl⟩ := hr
    exact (vbin_ofFn (ha h1) (flag_eval _ _)).trans (same fun i => vnot _)

/-! ## Constants -/

/-- The constants of a term that are worth a register, each once. Those that a mask or a shift has are not. -/
def Term.lits {n : Nat} : {k : Kind} → Term n k → List Nat
  | _, .x | _, .bool _ => []
  | _, .lit v => [v]
  | _, .bin op a b => a.lits ++ if op = .shl ∨ op = .shr then [] else b.lits
  | _, .cmp _ a b | _, .and a b | _, .or a b => a.lits ++ b.lits
  | _, .ite c a b => c.lits ++ a.lits ++ b.lits
  | _, .not a => a.lits

/-- The constants go into the vector variables from `i` on. -/
def hoist (n : Nat) (w : IntWidth) : Nat → List Nat → Stmt
  | _, [] => .skip
  | i, v :: cs => .seq (.vset n w i (.splat (.lit (BitVec.ofNat w.bits v)))) (hoist n w (i + 1) cs)

variable {inp : Nat → ByteArray}

theorem hoist_exec {n : Nat} {w : IntWidth} (cs : List Nat) : ∀ (i : Nat) (s : St), ((hoist n w i cs).exec inp s).ok = s.ok ∧ ((hoist n w i cs).exec inp s).bufs = s.bufs ∧
    (∀ v : Var, (∀ j, v ≠ (.vec n w, i + j)) → ((hoist n w i cs).exec inp s).vars.get v = s.vars.get v) ∧
    ∀ j u, cs[j]? = some u → ((hoist n w i cs).exec inp s).vars.get (.vec n w, i + j) = Vector.replicate n (BitVec.ofNat w.bits u) := by
  induction cs with
  | nil => intro i s; exact ⟨rfl, rfl, fun _ _ => rfl, fun j u h => by simp at h⟩
  | cons v cs ih =>
    intro i s
    let t := s.setVar (.vec n w, i) (Vector.replicate n (BitVec.ofNat w.bits v))
    have e : (hoist n w i (v :: cs)).exec inp s = (hoist n w (i + 1) cs).exec inp t := rfl
    obtain ⟨h1, h2, h3, h4⟩ := ih (i + 1) t
    rw [e]
    refine ⟨h1, h2, fun x hx => (h3 x fun j => ?_).trans (get_setVar_ne _ _ (hx 0)), fun j u hu => ?_⟩
    · rw [show i + 1 + j = i + (j + 1) by omega]; exact hx _
    · cases j with
      | zero =>
        cases Option.some.inj hu
        exact (h3 _ fun j e => by have : i = i + 1 + j := congrArg Prod.snd e; omega).trans (get_setVar _ _ _)
      | succ j => rw [show i + (j + 1) = i + 1 + j by omega]; exact h4 j u hu

end Entry
