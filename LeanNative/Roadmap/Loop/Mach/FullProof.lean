import LeanNative.Roadmap.Loop.Mach.Full
import LeanNative.Roadmap.Loop.Into

/-! # What `fills` accepts does not depend on the start content of the buffer -/

namespace LeanNative.Loop.Mach

namespace Full

open LeanNative.Backend.TargetIR

/-! ## Expressions -/

/-- `e1` and `e2` differ at most in the word variables `ms`. -/
def But (ms : List Word) (e1 e2 : Env) : Prop := ∀ x, x ∉ ms → e1.get (.int x.1, x.2) = e2.get (.int x.1, x.2)

theorem eval_uses {e1 e2 : Env} : {w : IntWidth} → (e : Exp w) →
    (∀ x ∈ uses e, e1.get (.int x.1, x.2) = e2.get (.int x.1, x.2)) → e.eval e1 = e.eval e2
  | _, .lit _, _ => rfl
  | w, .var x, h => h (w, x) (List.mem_singleton.2 rfl)
  | _, .bin _ a b, h | _, .cmp _ a b, h => by
    simp only [uses, List.mem_append] at h
    simp only [Exp.eval, eval_uses a fun x hx => h x (.inl hx), eval_uses b fun x hx => h x (.inr hx)]
    try rfl
  | _, .sel c a b, h => by
    simp only [uses, List.mem_append] at h
    simp only [Exp.eval, eval_uses c fun x hx => h x (.inl hx), eval_uses a fun x hx => h x (.inr (.inl hx)),
      eval_uses b fun x hx => h x (.inr (.inr hx))]
  | _, .conv _ _ a, h | _, .popcount a, h => by
    simp only [Exp.eval, eval_uses a h]
    try rfl

theorem But.eval {ms : List Word} {e1 e2 : Env} (h : But ms e1 e2) {w : IntWidth} {e : Exp w} (f : free ms e = true) :
    e.eval e1 = e.eval e2 :=
  eval_uses e fun x hx => h x (of_decide_eq_true (List.all_eq_true.1 f x hx))

theorem But.mono {ms ns : List Word} {e1 e2 : Env} (h : But ms e1 e2) (s : ∀ x ∈ ms, x ∈ ns) : But ns e1 e2 :=
  fun x hx => h x fun m => hx (s x m)

theorem But.trans {ms : List Word} {e1 e2 e3 : Env} (h : But ms e1 e2) (h' : But ms e2 e3) : But ms e1 e3 :=
  fun x hx => (h x hx).trans (h' x hx)

def Defs.Ok (D : Defs) (env : Env) : Prop := ∀ d ∈ D, env.get (.i64, d.1) = d.2.eval env

theorem Defs.Ok.kill {D : Defs} {ms : List Word} {e1 e2 : Env} (h : D.Ok e1) (o : But ms e1 e2) : (D.kill ms).Ok e2 := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  rw [← o (.i64, d.1) h2.1, ← o.eval h2.2]; exact h d h1

theorem Defs.Ok.same {D : Defs} {e1 e2 : Env} (h : D.Ok e1) (o : But [] e1 e2) : D.Ok e2 := fun d hd => by
  rw [← o (.i64, d.1) List.not_mem_nil, ← o.eval (e := d.2) (List.all_eq_true.2 fun _ _ => rfl)]; exact h d hd

theorem Defs.Ok.subst {D : Defs} {env : Env} (h : D.Ok env) : {w : IntWidth} → (e : Exp w) → (D.subst e).eval env = e.eval env
  | _, .lit _ => by simp only [Defs.subst]
  | w, .var x => by
    cases w
    case i64 =>
      simp only [Defs.subst]
      cases e : D.lookup x with
      | none => rfl
      | some v =>
        obtain ⟨y, m, hy⟩ : ∃ y, (y, v) ∈ D ∧ x = y := by
          induction D with
          | nil => cases e
          | cons d D ih =>
            rw [List.lookup_cons] at e
            split at e
            · cases e; exact ⟨_, List.mem_cons_self, beq_iff_eq.1 ‹_›⟩
            · obtain ⟨y, m, hy⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd)) e
              exact ⟨y, List.mem_cons_of_mem _ m, hy⟩
        subst hy; exact (h _ m).symm
    all_goals simp only [Defs.subst]
  | _, .bin _ a b | _, .cmp _ a b => by
    simp only [Defs.subst, Exp.eval, h.subst a, h.subst b]
    try rfl
  | _, .sel c a b => by simp only [Defs.subst, Exp.eval, h.subst a, h.subst b, h.subst c]
  | _, .conv _ _ a | _, .popcount a => by
    simp only [Defs.subst, Exp.eval, h.subst a]
    try rfl

/-! ## Places -/

theorem and_high (x m : BitVec 64) (c : Nat) (hc : c < 64) (h : m.toNat = 2 ^ 64 - 2 ^ c) :
    (x &&& m).toNat = 2 ^ c * (x.toNat / 2 ^ c) := by
  have e : m = BitVec.allOnes 64 <<< c := by
    apply BitVec.eq_of_toNat_eq
    have p : 2 ^ c * 2 ^ (64 - c) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
    have p1 := Nat.two_pow_pos c
    have p2 := Nat.two_pow_pos (64 - c)
    rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_allOnes, Nat.shiftLeft_eq,
      show (2 ^ 64 - 1) * 2 ^ c = (2 ^ 64 - 2 ^ c) + 2 ^ 64 * (2 ^ c - 1) by
        rw [Nat.sub_mul, Nat.mul_sub, Nat.one_mul, Nat.mul_one]
        have := Nat.le_mul_of_pos_right (2 ^ 64) p1
        have := Nat.pow_lt_pow_right (a := 2) (by decide) hc
        omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h2 : x &&& m = (x >>> c) <<< c := by
    subst e
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
    by_cases g : i < c
    · simp [g]
    · simp [g, hi, show c + (i - c) = i by omega, show i - c < 64 by omega]
  rw [h2, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    Nat.mul_comm (2 ^ c), Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt)]

theorem place_val (a : Nat) (e : Exp .i64) (b : Nat) (env : Env) :
    (place a e b).val env = a * BitVec.toNat (e.eval env) + b := by
  unfold place
  split
  · simp [Pt.val, Exp.eval]
  · rename_i p m
    dsimp only
    split
    · rename_i h
      have hc : (BitVec.ofNat 64 (BitVec.toNat (-m)).log2).toNat % 64 = (BitVec.toNat (-m)).log2 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := (BitVec.toNat (-m)).log2) (by omega), Nat.mod_eq_of_lt h.1]
      have l : BitVec.toNat ((Exp.bin .lshr p (.lit (BitVec.ofNat 64 (BitVec.toNat (-m)).log2)) : Exp .i64).eval env) =
          BitVec.toNat (p.eval env) / 2 ^ (BitVec.toNat (-m)).log2 := by
        have q : ∀ (y : BitVec 64) (c : Nat), (y >>> c).toNat = y.toNat / 2 ^ c := fun y c => by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        exact (congrArg (fun c => BitVec.toNat (BitVec.ushiftRight (n := 64) (p.eval env) c)) hc).trans (q _ _)
      have r : BitVec.toNat ((Exp.bin .and_ p (.lit m) : Exp .i64).eval env) = _ := and_high (p.eval env) m _ h.1 h.2
      simp only [Pt.val, l, r, Nat.mul_assoc]
      rfl
    · rfl
  · rfl

theorem Pt.add_val (p : Pt) (n : Nat) (env : Env) : (p.add n).val env = p.val env + n := (Nat.add_assoc ..).symm

theorem scale_val (p : Pt) (n : Nat) (env : Env) : Pt.val ⟨p.a * n, p.e, p.b * n⟩ env = p.val env * n := by
  simp only [Pt.val, Nat.add_mul, Nat.mul_right_comm]

theorem lin_val (env : Env) {w : IntWidth} (e : Exp w) (hw : w = .i64) : (lin e).val env % 2 ^ 64 = BitVec.toNat (e.eval env) := by
  have add : ∀ x y : BitVec 64, (x.toNat + y.toNat) % 2 ^ 64 = (x + y).toNat := fun x y => (BitVec.toNat_add x y).symm
  have mul : ∀ x y : BitVec 64, (x.toNat * y.toNat) % 2 ^ 64 = (x * y).toNat := fun x y => (BitVec.toNat_mul x y).symm
  fun_induction lin e with
  | case1 p v ih =>
    rw [Pt.add_val, Nat.add_mod, ih rfl, Nat.add_mod_mod]
    exact add _ _
  | case2 v p _ ih =>
    rw [Pt.add_val, Nat.add_mod, ih rfl, Nat.add_mod_mod, Nat.add_comm]
    exact add _ _
  | case3 p v q n ih =>
    rw [scale_val, Nat.mul_mod, ih rfl, Nat.mul_mod_mod]
    exact (BitVec.toNat_shiftLeft (x := (p.eval env : BitVec 64)) |>.trans (by rw [Nat.shiftLeft_eq]; rfl)).symm
  | case4 p v q n ih =>
    rw [scale_val, Nat.mul_mod, ih rfl, Nat.mul_mod_mod]
    exact mul _ _
  | case5 v p _ q n ih =>
    rw [scale_val, Nat.mul_mod, ih rfl, Nat.mul_mod_mod, Nat.mul_comm]
    exact mul _ _
  | case6 =>
    rw [place_val, Nat.one_mul]
    exact Nat.mod_eq_of_lt (BitVec.isLt (w := 64) _)
  | case7 => rename_i h; subst hw; exact (h _ rfl HEq.rfl).elim

theorem lin_at {e : Exp .i64} {env : Env} {j : Nat} (hj : j < 2 ^ 64) (h : (lin e).val env ≤ j) :
    (lin e).val env = BitVec.toNat (e.eval env) := by
  rw [← lin_val env e rfl, Nat.mod_eq_of_lt (by omega)]

theorem Pt.le_val {p q : Pt} (h : p.le q = true) (env : Env) : p.val env ≤ q.val env := by
  simp only [Pt.le, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨h1, h2 | ⟨h2, h3⟩⟩ := h
  · simp only [Pt.val, h2]; omega
  · simp only [Pt.val, h2, h3]; omega

theorem Pt.free_val {ms : List Word} {e1 e2 : Env} (o : But ms e1 e2) {p : Pt} (h : free ms p.e = true) : p.val e1 = p.val e2 := by
  simp only [Pt.val, o.eval h]

/-- `P` holds from the first place of each fact to the second. -/
def Known (F : List Fact) (env : Env) (P : Nat → Prop) : Prop :=
  ∀ f ∈ F, ∀ j < 2 ^ 64, f.1.val env ≤ j → j < f.2.val env → P j

theorem tiles_known {F : List Fact} {env : Env} {P : Nat → Prop} (h : Known F env P) {q : Pt} : ∀ (n : Nat) (p : Pt),
    tiles F q n p = true → ∀ j < 2 ^ 64, p.val env ≤ j → j < q.val env → P j := by
  intro n
  induction n with
  | zero => intro p t j _ h1 h2; have := Pt.le_val t env; omega
  | succ n ih =>
    intro p t j hj h1 h2
    simp only [tiles, Bool.or_eq_true] at t
    rcases t with t | t
    · have := Pt.le_val t env; omega
    · split at t
      · rename_i f hf
        have hm := List.mem_of_find?_eq_some hf
        have hl := List.find?_some hf
        simp only [Bool.and_eq_true] at hl
        by_cases g : j < f.2.val env
        · exact h f hm j hj (Nat.le_trans (Pt.le_val hl.1 env) h1) g
        · exact ih f.2 t j hj (by omega) h2
      · cases t

theorem Known.covers {F : List Fact} {env : Env} {P : Nat → Prop} (h : Known F env P) {f : Fact} (c : covers F f = true) :
    ∀ j < 2 ^ 64, f.1.val env ≤ j → j < f.2.val env → P j := tiles_known h _ _ c

theorem Known.imp {F : List Fact} {env : Env} {P Q : Nat → Prop} (h : Known F env P) (i : ∀ j, P j → Q j) : Known F env Q :=
  fun f hf j hj a b => i j (h f hf j hj a b)

/-! ## Two runs from different contents -/

/-- The two states differ at most in what the buffers hold. -/
structure Same (s t : St) : Prop where
  vars : s.vars = t.vars
  ok : s.ok = t.ok
  size : ∀ b, (s.bufs.get b).size = (t.bufs.get b).size

/-- Byte `j` of buffer 0 is the same. -/
def Agree0 (s t : St) (j : Nat) : Prop := getB (s.bufs.get 0) j = getB (t.bufs.get 0) j

theorem writeLE_same {j : Nat} : ∀ (n : Nat) (a b : ByteArray) (o v : Nat), a.size = b.size → o + n ≤ a.size →
    (getB a j = getB b j ∨ o ≤ j ∧ j < o + n) → getB (writeLE a o n v) j = getB (writeLE b o n v) j
  | 0, _, _, _, _, _, _, h => h.elim id fun h => by omega
  | n + 1, a, b, o, v, z, f, h => by
    refine writeLE_same n _ _ _ _ (by rw [size_setB, size_setB, z]) (by rw [size_setB]; omega) ?_
    rw [getB_setB _ _ _ _ (by omega), getB_setB _ _ _ _ (by omega)]
    by_cases e : j = o
    · exact .inl (by rw [ite_eq_left e, ite_eq_left e])
    · rw [ite_eq_right e, ite_eq_right e]
      exact h.imp id fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩

theorem writeWords_same {j n : Nat} : ∀ (l : List Nat) (a b : ByteArray) (o : Nat), a.size = b.size → o + l.length * n ≤ a.size →
    (getB a j = getB b j ∨ o ≤ j ∧ j < o + l.length * n) → getB (writeWords a o n l) j = getB (writeWords b o n l) j
  | [], _, _, _, _, _, h => h.elim id fun h => by simp at h; omega
  | v :: l, a, b, o, z, f, h => by
    rw [List.length_cons, Nat.add_mul, Nat.one_mul] at f h
    refine writeWords_same l _ _ _ (by rw [size_writeLE, size_writeLE, z]) (by rw [size_writeLE]; omega) ?_
    by_cases g : getB a j = getB b j ∨ o ≤ j ∧ j < o + n
    · exact .inl (writeLE_same n a b o v z (by omega) g)
    · have g' : ¬ (o ≤ j ∧ j < o + n) := fun q => g (.inr q)
      have h' := h.resolve_left fun q => g (.inl q)
      exact .inr ⟨by omega, by omega⟩

/-- From two states to two later ones: still the same, and no byte of buffer 0 that agreed has parted. -/
def Keeps (a b a' b' : St) : Prop := Same a' b' ∧ ∀ j, Agree0 a b j → Agree0 a' b' j

theorem Keeps.trans {a b a' b' a2 b2 : St} (h : Keeps a b a' b') (h' : Keeps a' b' a2 b2) : Keeps a b a2 b2 :=
  ⟨h'.1, fun j g => h'.2 j (h.2 j g)⟩

variable {inp : Nat → ByteArray} {a b : St}

theorem Same.need (h : Same a b) (p : Bool) : Keeps a b (a.need p) (b.need p) :=
  ⟨⟨h.vars, congrArg (· && p) h.ok, h.size⟩, fun _ g => g⟩

theorem Same.setVar (h : Same a b) (v : Var) (x : v.1.Val) : Keeps a b (a.setVar v x) (b.setVar v x) :=
  ⟨⟨congrArg (·.set v x) h.vars, h.ok, h.size⟩, fun _ g => g⟩

/-- The same bytes go into both buffers. -/
theorem Same.write (h : Same a b) {f : ByteArray → ByteArray} {o n : Nat} (hf : ∀ c, (f c).size = c.size)
    (he : ∀ c d : ByteArray, c.size = d.size → o + n ≤ c.size → ∀ j, (getB c j = getB d j ∨ o ≤ j ∧ j < o + n) →
      getB (f c) j = getB (f d) j) (fits : o + n ≤ (a.bufs.get 0).size) :
    Keeps a b { a with bufs := a.bufs.modify 0 f } { b with bufs := b.bufs.modify 0 f } ∧
      ∀ j, o ≤ j → j < o + n → Agree0 { a with bufs := a.bufs.modify 0 f } { b with bufs := b.bufs.modify 0 f } j := by
  have key : ∀ j, (Agree0 a b j ∨ o ≤ j ∧ j < o + n) →
      Agree0 { a with bufs := a.bufs.modify 0 f } { b with bufs := b.bufs.modify 0 f } j := by
    intro j g
    unfold Agree0
    by_cases z : 0 < (a.bufs.get 0).size
    · have z' := h.size 0 ▸ z
      show getB (Bufs.get (a.bufs.modify 0 f) 0) j = getB (Bufs.get (b.bufs.modify 0 f) 0) j
      rw [get_modify _ _ _ _ (lt_of_get_size z), get_modify _ _ _ _ (lt_of_get_size z'), ite_eq_left rfl, ite_eq_left rfl]
      exact he _ _ (h.size 0) fits j g
    · have e : ∀ c : ByteArray, c.size = 0 → getB c j = 0 := fun c hc => dite_eq_right (by omega)
      show getB (Bufs.get (a.bufs.modify 0 f) 0) j = getB (Bufs.get (b.bufs.modify 0 f) 0) j
      have := h.size 0
      rw [e _ (by rw [size_modify _ _ _ _ hf]; omega), e _ (by rw [size_modify _ _ _ _ hf]; omega)]
  exact ⟨⟨⟨h.vars, h.ok, fun c => by
    show (Bufs.get (a.bufs.modify 0 f) c).size = (Bufs.get (b.bufs.modify 0 f) c).size
    rw [size_modify _ _ _ _ hf, size_modify _ _ _ _ hf]; exact h.size c⟩, fun j g => key j (.inl g)⟩,
    fun j h1 h2 => key j (.inr ⟨h1, h2⟩)⟩

theorem store_same (h : Same a b) (w : IntWidth) (o : Exp .i64) (e : Exp w) :
    Keeps a b ((Stmt.store w 0 o e).exec inp a) ((Stmt.store w 0 o e).exec inp b) ∧
      (((Stmt.store w 0 o e).exec inp a).ok = true → ∀ j, BitVec.toNat (o.eval a.vars) ≤ j →
        j < BitVec.toNat (o.eval a.vars) + w.byteSize →
          Agree0 ((Stmt.store w 0 o e).exec inp a) ((Stmt.store w 0 o e).exec inp b) j) := by
  simp only [Stmt.exec, ← h.vars, ← h.size 0]
  split
  · obtain ⟨h1, h2⟩ := h.write (o := (o.eval a.vars).toNat) (n := w.byteSize)
      (f := fun c => writeLE c (o.eval a.vars).toNat w.byteSize (e.eval a.vars).toNat)
      (fun _ => size_writeLE ..) (fun c d z f j g => writeLE_same _ c d _ _ z f g) ‹_›
    simp only [← h.vars] at h1 h2
    exact ⟨h1, fun _ => h2⟩
  · exact ⟨h.need false, fun o => by simp [St.need] at o⟩

theorem vstore_same (h : Same a b) (n : Nat) (w : IntWidth) (o : Exp .i64) (e : VExp n w) :
    Keeps a b ((Stmt.vstore n w 0 o e).exec inp a) ((Stmt.vstore n w 0 o e).exec inp b) ∧
      (((Stmt.vstore n w 0 o e).exec inp a).ok = true → ∀ j, BitVec.toNat (o.eval a.vars) ≤ j →
        j < BitVec.toNat (o.eval a.vars) + n * w.byteSize →
          Agree0 ((Stmt.vstore n w 0 o e).exec inp a) ((Stmt.vstore n w 0 o e).exec inp b) j) := by
  simp only [Stmt.exec, ← h.vars, ← h.size 0]
  have l : ((e.eval a.vars).toList.map BitVec.toNat).length = n := by simp
  split
  · rename_i g
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g
    obtain ⟨h1, h2⟩ := h.write (o := (o.eval a.vars).toNat) (n := n * w.byteSize)
      (f := fun c => writeWords c (o.eval a.vars).toNat w.byteSize ((e.eval a.vars).toList.map BitVec.toNat))
      (fun _ => size_writeWords ..) (fun c d z f j g => writeWords_same _ c d _ z (by rw [l]; exact f) (by rw [l]; exact g)) g.1
    simp only [← h.vars] at h1 h2
    exact ⟨h1, fun _ => h2⟩
  · exact ⟨h.need false, fun o => by simp [St.need] at o⟩

theorem loop_same {f : Nat → St → St} (hf : ∀ i a b, Same a b → Keeps a b (f i a) (f i b)) (d : Nat) :
    ∀ (n i : Nat) {a b : St}, Same a b → Keeps a b (loop f d n i a) (loop f d n i b)
  | 0, _, _, _, h => ⟨h, fun _ g => g⟩
  | n + 1, i, _, _, h => (hf i _ _ h).trans (loop_same hf d n _ (hf i _ _ h).1)

theorem while_same {c : St → Bool} {f : St → St} (hc : ∀ a b, Same a b → c a = c b)
    (hf : ∀ a b, Same a b → Keeps a b (f a) (f b)) :
    ∀ (n : Nat) {a b : St}, Same a b → Keeps a b (whileLoop c f n a) (whileLoop c f n b)
  | 0, a, b, h => by rw [whileLoop, whileLoop, hc a b h]; exact h.need _
  | n + 1, a, b, h => by
    rw [whileLoop, whileLoop, hc a b h]
    split
    · exact (hf a b h).trans (while_same hc hf n (hf a b h).1)
    · exact ⟨h, fun _ g => g⟩

/-- One round of a loop. -/
abbrev round (inp : Nat → ByteArray) (x : Nat) (s : Stmt) (i : Nat) (t : St) : St :=
  s.exec inp (t.setVar (.i64, x) (BitVec.ofNat 64 i))

/-- What `scan` accepts takes no notice of the contents. -/
theorem scan_same (s : Stmt) : ∀ {D : Defs} {r}, scan D s = some r → ∀ {a b : St}, Same a b →
    Keeps a b (s.exec inp a) (s.exec inp b) := by
  induction s with
  | skip => exact fun _ _ _ h => ⟨h, fun _ g => g⟩
  | set w x e => intro _ _ _ a b h; simp only [Stmt.exec, ← h.vars]; exact h.setVar _ _
  | vset n w x e => intro _ _ _ a b h; simp only [Stmt.exec, ← h.vars]; exact h.setVar _ _
  | lane n w x e i => intro _ _ _ a b h; simp only [Stmt.exec, ← h.vars]; exact h.setVar _ _
  | count n w x e => intro _ _ _ a b h; simp only [Stmt.exec, ← h.vars]; exact h.setVar _ _
  | load w x src o =>
    intro _ _ q a b h
    cases src with
    | priv => simp only [scan] at q; cases q
    | inp j => simp only [Stmt.exec, ← h.vars]; exact (h.need _).trans ((h.need _).1.setVar _ _)
  | vload n w x src o =>
    intro _ _ q a b h
    cases src with
    | priv => simp only [scan] at q; cases q
    | inp j => simp only [Stmt.exec, ← h.vars]; exact (h.need _).trans ((h.need _).1.setVar _ _)
  | store w c o e =>
    intro _ _ q a b h
    cases c with
    | zero => exact (store_same h w o e).1
    | succ => simp only [scan] at q; cases q
  | vstore n w c o e =>
    intro _ _ q a b h
    cases c with
    | zero => exact (vstore_same h n w o e).1
    | succ => simp only [scan] at q; cases q
  | alloc => intro _ _ q; simp only [scan] at q; cases q
  | seq s t ihs iht =>
    intro _ _ q a b h
    simp only [scan, Option.bind_eq_bind, Option.bind_eq_some_iff] at q
    obtain ⟨_, q1, _, q2, -⟩ := q
    exact (ihs q1 h).trans (iht q2 (ihs q1 h).1)
  | ite c s t ihs iht =>
    intro _ _ q a b h
    simp only [scan, Option.bind_eq_bind, Option.bind_eq_some_iff] at q
    obtain ⟨_, q1, _, q2, -⟩ := q
    simp only [Stmt.exec, ← h.vars]
    split
    · exact ihs q1 h
    · exact iht q2 h
  | for_ x lo hi d s ih =>
    intro _ _ q a b h
    simp only [scan, Option.bind_eq_bind, Option.bind_eq_some_iff] at q
    obtain ⟨_, q1, -⟩ := q
    simp only [Stmt.exec, ← h.vars]
    have r := (h.need (decide ((d.eval a.vars).toNat ≠ 0 ∧ (hi.eval a.vars).toNat + (d.eval a.vars).toNat ≤ 2 ^ 64))).trans
      (loop_same (f := round inp x s) (fun i a b h => (h.setVar _ _).trans (ih q1 (h.setVar _ _).1)) (d.eval a.vars).toNat
        (trip (lo.eval a.vars).toNat (hi.eval a.vars).toNat (d.eval a.vars).toNat) (lo.eval a.vars).toNat (h.need _).1)
    exact r.trans (r.1.setVar _ _)
  | while_ n c s ih =>
    intro _ _ q a b h
    simp only [scan, Option.bind_eq_bind, Option.bind_eq_some_iff] at q
    obtain ⟨_, q1, -⟩ := q
    simp only [Stmt.exec, ← h.vars]
    exact while_same (fun a b h => by simp only [h.vars]) (fun a b h => ih q1 h) _ h

/-! ## Variables that stay -/

theorem but_set (ms : List Word) (s : St) (w : IntWidth) (x : Nat) (v : BitVec w.bits) (h : (w, x) ∈ ms) :
    But ms s.vars (s.setVar (.int w, x) v).vars := fun y hy =>
  (setVar_ne s (v := (.int w, x)) v fun e => hy (by cases e; exact h)).symm

theorem but_vset (ms : List Word) (s : St) (n : Nat) (w : IntWidth) (x : Nat) (v : (Ty.vec n w).Val) :
    But ms s.vars (s.setVar (.vec n w, x) v).vars := fun _ _ => (setVar_ne s (v := (.vec n w, x)) v (by simp)).symm

theorem loop_stays {v : Var} {f : Nat → St → St} (hf : ∀ i t, (f i t).vars.get v = t.vars.get v) (d : Nat) :
    ∀ (n i : Nat) (t : St), (loop f d n i t).vars.get v = t.vars.get v
  | 0, _, _ => rfl
  | n + 1, i, t => (loop_stays hf d n _ _).trans (hf i t)

theorem while_stays {v : Var} {c : St → Bool} {f : St → St} (hf : ∀ t, (f t).vars.get v = t.vars.get v) :
    ∀ (n : Nat) (t : St), (whileLoop c f n t).vars.get v = t.vars.get v
  | 0, _ => rfl
  | n + 1, t => by
    rw [whileLoop]; split
    · exact (while_stays hf n _).trans (hf t)
    · rfl

theorem but_mods (s : Stmt) : ∀ t : St, But (mods s) t.vars (s.exec inp t).vars := by
  induction s with
  | skip => exact fun _ _ _ => rfl
  | set w x e => exact fun t => but_set _ t w x _ List.mem_cons_self
  | load w x src o => exact fun t => but_set _ (t.need _) w x _ List.mem_cons_self
  | lane n w x e i => exact fun t => but_set _ t w x _ List.mem_cons_self
  | count n w x e => exact fun t => but_set _ t .i64 x _ List.mem_cons_self
  | vset n w x e => exact fun t => but_vset _ t n w x _
  | vload n w x src o => exact fun t => but_vset _ (t.need _) n w x _
  | store w b o e | vstore n w b o e => intro t; simp only [Stmt.exec]; split <;> exact fun _ _ => rfl
  | alloc b n s ih => intro t; exact ih (t.push b (n.eval t.vars).toNat)
  | seq s t ihs iht =>
    exact fun a => ((ihs a).mono fun _ => List.mem_append_left _).trans ((iht _).mono fun _ => List.mem_append_right _)
  | ite c s t ihs iht =>
    intro a
    simp only [Stmt.exec]; split
    · exact (ihs a).mono fun _ => List.mem_append_left _
    · exact (iht a).mono fun _ => List.mem_append_right _
  | for_ x lo hi d s ih =>
    intro t y hy
    by_cases e : ((.int y.1, y.2) : Var) = (.i64, x)
    · rw [e]; exact (setVar_same _ _ _).symm
    · exact ((setVar_ne _ (v := (.i64, x)) _ e).trans (loop_stays (f := round inp x s)
        (fun i t => (ih _ y hy).symm.trans (setVar_ne _ (v := (.i64, x)) _ e)) _ _ _ (t.need _))).symm
  | while_ n c s ih => exact fun t y hy => (while_stays (fun t => (ih t y hy).symm) _ t).symm

/-! ## The bytes that are written -/

theorem Known.nil {env : Env} {P : Nat → Prop} : Known [] env P := fun _ h => nomatch h

/-- The rounds of a loop, each of which writes `[a * i + b, a * i + b + a * d)`. -/
theorem loop_known {f : Nat → St → St} {I : St → Prop} {d H p q : Nat} (hd : d ≠ 0) (later : ∀ i t, Later t (f i t))
    (keep : ∀ i a b, Same a b → Keeps a b (f i a) (f i b)) (inv : ∀ i t, I t → I (f i t))
    (hf : ∀ i a b, i < H → Same a b → I a → (f i a).ok = true → ∀ j < 2 ^ 64, p * i + q ≤ j → j < p * i + q + p * d →
      Agree0 (f i a) (f i b) j) :
    ∀ (n i : Nat) (a b : St), trip i H d = n → Same a b → I a → (loop f d n i a).ok = true →
      ∀ j < 2 ^ 64, p * i + q ≤ j → j < p * H + q → Agree0 (loop f d n i a) (loop f d n i b) j := by
  intro n
  induction n with
  | zero =>
    intro i a b hn _ _ _ j _ h1 h2
    by_cases h : i < H
    · rw [trip_lt hd h] at hn; cases hn
    · have := Nat.mul_le_mul_left p (Nat.le_of_not_lt h); omega
  | succ n ih =>
    intro i a b hn hs hi ho j hj h1 h2
    have h : i < H := Nat.lt_of_not_le fun h => by rw [trip_ge h] at hn; cases hn
    have k := keep i a b hs
    by_cases g : j < p * i + q + p * d
    · exact (loop_same keep d n _ k.1).2 j (hf i a b h hs hi ((loop_later later d n _ _).1 ho) j hj h1 g)
    · refine ih (i + d) _ _ (Nat.succ.inj ((trip_lt hd h).symm.trans hn)) k.1 (inv i a hi) ho j hj ?_ h2
      rw [Nat.mul_add]; omega

theorem scan_known (s : Stmt) : ∀ {D : Defs} {r}, scan D s = some r → ∀ {a b : St}, Same a b → D.Ok a.vars →
    (s.exec inp a).ok = true → r.1.Ok (s.exec inp a).vars ∧
      Known r.2 (s.exec inp a).vars (Agree0 (s.exec inp a) (s.exec inp b)) := by
  induction s with
  | skip => intro _ _ q a b _ hD _; simp only [scan, Option.some.injEq] at q; subst q; exact ⟨hD, .nil⟩
  | set w x e =>
    intro D _ q a b _ hD _
    have k := hD.kill (but_mods (inp := inp) (.set w x e) a)
    simp only [scan] at q
    split at q
    · rename_i e' he
      cases q
      refine ⟨?_, .nil⟩
      split
      · rename_i f
        intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · rw [← (but_mods (inp := inp) (.set .i64 x _) a).eval f, hD.subst]
          exact setVar_same _ _ _
        · exact k d hd
      · exact k
    · cases q; exact ⟨k, .nil⟩
  | vset n w x e =>
    intro D _ q a b _ hD _; simp only [scan, Option.some.injEq] at q; subst q
    exact ⟨hD.same (but_mods (inp := inp) (.vset n w x e) a), .nil⟩
  | lane n w x e i =>
    intro D _ q a b _ hD _; simp only [scan, Option.some.injEq] at q; subst q
    exact ⟨hD.kill (but_mods (inp := inp) (.lane n w x e i) a), .nil⟩
  | count n w x e =>
    intro D _ q a b _ hD _; simp only [scan, Option.some.injEq] at q; subst q
    exact ⟨hD.kill (but_mods (inp := inp) (.count n w x e) a), .nil⟩
  | load w x src o =>
    intro D _ q a b _ hD _
    cases src with
    | priv => simp only [scan] at q; cases q
    | inp j => simp only [scan, Option.some.injEq] at q; subst q; exact ⟨hD.kill (but_mods (inp := inp) (.load w x (.inp j) o) a), .nil⟩
  | vload n w x src o =>
    intro D _ q a b _ hD _
    cases src with
    | priv => simp only [scan] at q; cases q
    | inp j =>
      simp only [scan, Option.some.injEq] at q; subst q
      exact ⟨hD.same (but_mods (inp := inp) (.vload n w x (.inp j) o) a), .nil⟩
  | store w c o e =>
    intro D _ q a b h hD ho
    cases c with
    | succ => simp only [scan] at q; cases q
    | zero =>
      simp only [scan, Option.some.injEq] at q; subst q
      have v : ((Stmt.store w 0 o e).exec inp a).vars = a.vars := by simp only [Stmt.exec]; split <;> rfl
      refine ⟨v ▸ hD, fun f hf j hj h1 h2 => ?_⟩
      cases List.mem_singleton.1 hf
      rw [v] at h1 h2
      rw [Pt.add_val] at h2
      have l := (lin_at hj h1).trans (congrArg BitVec.toNat (hD.subst o))
      rw [l] at h1 h2
      exact (store_same h w o e).2 ho j h1 h2
  | vstore n w c o e =>
    intro D _ q a b h hD ho
    cases c with
    | succ => simp only [scan] at q; cases q
    | zero =>
      simp only [scan, Option.some.injEq] at q; subst q
      have v : ((Stmt.vstore n w 0 o e).exec inp a).vars = a.vars := by simp only [Stmt.exec]; split <;> rfl
      refine ⟨v ▸ hD, fun f hf j hj h1 h2 => ?_⟩
      cases List.mem_singleton.1 hf
      rw [v] at h1 h2
      rw [Pt.add_val] at h2
      have l := (lin_at hj h1).trans (congrArg BitVec.toNat (hD.subst o))
      rw [l] at h1 h2
      exact (vstore_same h n w o e).2 ho j h1 h2
  | alloc => intro _ _ q; simp only [scan] at q; cases q
  | seq s t ihs iht =>
    intro _ _ q a b h hD ho
    simp only [scan, Option.bind_eq_bind, Option.bind_eq_some_iff] at q
    obtain ⟨⟨D1, F⟩, q1, ⟨D2, G⟩, q2, q⟩ := q
    cases q
    have o1 := (exec_later inp t _).1 ho
    obtain ⟨k1, f1⟩ := ihs q1 h hD o1
    have h1 := scan_same (inp := inp) s q1 h
    obtain ⟨k2, f2⟩ := iht q2 h1.1 k1 ho
    refine ⟨k2, fun f hf => ?_⟩
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨hf, c⟩ := List.mem_filter.1 hf
      simp only [Bool.and_eq_true] at c
      intro j hj j1 j2
      have m := but_mods (inp := inp) t (s.exec inp a)
      exact (scan_same t q2 h1.1).2 j (f1 f hf j hj (by rw [Pt.free_val m c.1]; exact j1) (by rw [Pt.free_val m c.2]; exact j2))
    · exact f2 f hf
  | ite c s t ihs iht =>
    intro _ _ q a b h hD ho
    simp only [scan, Option.bind_eq_bind, Option.bind_eq_some_iff] at q
    obtain ⟨⟨D1, F⟩, q1, ⟨D2, G⟩, q2, q⟩ := q
    cases q
    refine ⟨hD.kill (but_mods (inp := inp) (.ite c s t) a), ?_⟩
    simp only [Stmt.exec, ← h.vars] at ho ⊢
    split at ho <;> rename_i g <;> simp only [g, ite_true, ite_false, Bool.false_eq_true] <;> intro f hf <;>
      rcases List.mem_append.1 hf with hf | hf <;> obtain ⟨hf, c⟩ := List.mem_filter.1 hf
    · exact (ihs q1 h hD ho).2 f hf
    · exact (ihs q1 h hD ho).2.covers c
    · exact (iht q2 h hD ho).2.covers c
    · exact (iht q2 h hD ho).2 f hf
  | for_ x lo hi d s ih =>
    intro D _ q a b h hD ho
    simp only [scan, Option.bind_eq_bind, Option.bind_eq_some_iff] at q
    obtain ⟨⟨D1, F⟩, q1, q⟩ := q
    cases q
    have m := but_mods (inp := inp) (.for_ x lo hi d s) a
    refine ⟨hD.kill m, ?_⟩
    dsimp only
    split
    · exact .nil
    rename_i hx
    intro f hf
    obtain ⟨g, hg, r⟩ := List.mem_filterMap.1 hf
    split at r <;> try cases r
    rename_i n hn
    split at r <;> cases r
    rename_i c
    obtain ⟨c1, c2, c3, c4⟩ := c
    have dn : (d.eval a.vars).toNat = n.toNat := by rw [← hD.subst d, hn]; rfl
    intro j hj j1 j2
    rw [← Pt.free_val m c3, place_val, hD.subst] at j1
    rw [← Pt.free_val m c4, place_val, hD.subst] at j2
    simp only [Stmt.exec, ← h.vars] at ho ⊢
    generalize hp : decide ((d.eval a.vars).toNat ≠ 0 ∧ (hi.eval a.vars).toNat + (d.eval a.vars).toNat ≤ 2 ^ 64) = p at ho ⊢
    have o' : (a.need p).ok = true := (loop_later (fun i t => (exec_later inp s _ : Later (t.setVar _ _) _)) _ _ _ _).1 ho
    have hp' : p = true := (Bool.and_eq_true_iff.1 o').2
    rw [hp', decide_eq_true_eq] at hp
    refine loop_known (f := round inp x s) (I := fun t => But ((.i64, x) :: mods s) a.vars t.vars) hp.1
      (fun i t => (exec_later inp s _ : Later (t.setVar _ _) _)) (fun i a b h => (h.setVar _ _).trans (scan_same s q1 (h.setVar _ _).1))
      (fun i t k => k.trans (((but_set _ t .i64 x _ List.mem_cons_self)).trans
        ((but_mods (inp := inp) s _).mono fun _ => List.mem_cons_of_mem _)))
      ?_ _ _ _ _ rfl (h.need p).1 (fun _ _ => rfl) ho j hj j1 j2
    intro i u v hi' huv hu ho' j hj j1 j2
    have := (ih q1 (huv.setVar (.i64, x) (BitVec.ofNat 64 i)).1 (hD.kill (hu.trans (but_set _ u .i64 x _ List.mem_cons_self))) ho').2.covers c2
      j hj
    have hv : g.1.e.eval (round inp x s i u).vars = BitVec.ofNat 64 i := by
      rw [c1]
      exact (but_mods (inp := inp) s _ (.i64, x) hx).symm.trans (setVar_same _ _ _)
    have hi2 : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 from Nat.lt_trans hi' (BitVec.isLt _))]
    rw [Pt.add_val] at this
    have e : g.1.val (round inp x s i u).vars = g.1.a * i + g.1.b := by rw [Pt.val, hv]; exact congrArg (g.1.a * · + g.1.b) hi2
    rw [e, ← dn] at this
    exact this j1 j2
  | while_ n c s ih =>
    intro D _ q a b _ hD _
    simp only [scan, Option.bind_eq_bind, Option.bind_eq_some_iff] at q
    obtain ⟨_, _, q⟩ := q
    cases q
    exact ⟨hD.kill (but_mods (inp := inp) (.while_ n c s) a), .nil⟩

/-! ## Programs -/

theorem ext_getB {a b : ByteArray} (z : a.size = b.size) (h : ∀ j < a.size, getB a j = getB b j) : a = b := by
  refine ByteArray.ext (Array.ext z fun i h1 h2 => ?_)
  have := h i h1
  simp only [getB] at this
  rw [dite_eq_left (show i < a.size from h1), dite_eq_left (show i < b.size from h2)] at this
  exact this

end Full

open Full in
/-- **What `fills` accepts does not depend on the start content of the caller's buffer.** -/
theorem fills_sound {k : K} (h : fills k = true) {xs : List Arg} (hb : k.inBounds xs = true) : AnyStart k xs := by
  intro B hB
  unfold fills at h
  split at h
  case h_2 => cases h
  rename_i size hout
  split at h
  case h_2 => cases h
  rename_i D F hF
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  have hst : k.start xs = St.lend
      { vars := (initVars 0 k.params xs []).1
        ok := (initVars 0 k.params xs []).2 } 0 (size.eval (initVars 0 k.params xs []).1).toNat := by
    simp only [K.start, hout]
  have z : ((k.start xs).bufs.get 0) = zeros (size.eval (k.start xs).vars).toNat := by
    rw [hst]; exact Bufs.get_put_same _ _ _
  have same : Same (k.start xs) { k.start xs with bufs := Bufs.put #[] 0 B } := ⟨rfl, rfl, fun b => by
    by_cases e : b = 0
    · subst e; rw [← hB]; exact congrArg _ (Bufs.get_put_same _ _ _).symm
    · rw [hst]; exact congrArg _ ((Bufs.get_put_ne _ _ e).trans (Bufs.get_put_ne _ _ e).symm)⟩
  have hs := scan_same (inp := inputBuf xs) k.body hF same
  have kn := (scan_known (inp := inputBuf xs) k.body hF same (fun _ h => nomatch h) hb).2
  have m := but_mods (inp := inputBuf xs) k.body (k.start xs)
  refine ⟨hs.1.ok ▸ hb, (ext_getB (hs.1.size 0) fun j hj => ?_).symm⟩
  have sz : ((k.body.exec (inputBuf xs) (k.start xs)).bufs.get 0).size = (size.eval (k.start xs).vars).toNat := by
    rw [exec_size, z, size_zeros]
  rw [sz] at hj
  have hj' : j < 2 ^ 64 := Nat.lt_trans hj (BitVec.isLt _)
  have zero : ∀ env, Pt.val ⟨0, .lit 0, 0⟩ env = 0 := fun env => by simp only [Pt.val, Nat.zero_mul]
  rw [m.eval h.1] at hj
  rcases h.2 with c | c
  · refine kn.covers c j hj' (by rw [zero]; exact Nat.zero_le _) ?_
    rw [Pt.val, Nat.one_mul]; exact hj
  · refine kn.covers c j hj' (by rw [zero]; exact Nat.zero_le _) (Nat.lt_of_lt_of_le hj ?_)
    rw [← lin_val _ size rfl]; exact Nat.mod_le _ _

end LeanNative.Loop.Mach
