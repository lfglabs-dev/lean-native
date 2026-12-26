import LeanNative.Roadmap.Loop.Into
import LeanNative.Roadmap.Loop.Static

/-!
# Reasoning about loop programs

Rules for the state after a load, a store and a loop. `EvN env e n`: the 64-bit expression `e` has the value `n`,
without wrap-around. `rd w b i` is word `i` of buffer `b`. `for_rule` is the invariant rule of `for`.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR

def EvN (env : Env) (e : Exp .i64) (n : Nat) : Prop := (e.eval env).toNat = n

namespace EvN

variable {env : Env} {a b : Exp .i64} {x y : Nat}

theorem lit (n : Nat) (h : n < 2 ^ 64) : EvN env (.lit (BitVec.ofNat 64 n)) n := by
  show (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem add (ha : EvN env a x) (hb : EvN env b y) (h : x + y < 2 ^ 64) :
    EvN env (.bin .add a b) (x + y) := by
  show (a.eval env + b.eval env).toNat = _
  unfold EvN at ha hb
  rw [BitVec.toNat_add, ha, hb]; exact Nat.mod_eq_of_lt h

theorem mul (ha : EvN env a x) (hb : EvN env b y) (h : x * y < 2 ^ 64) :
    EvN env (.bin .mul a b) (x * y) := by
  show (a.eval env * b.eval env).toNat = _
  unfold EvN at ha hb
  rw [BitVec.toNat_mul, ha, hb]; exact Nat.mod_eq_of_lt h

theorem to {n : Nat} (h : EvN env a x) (e : x = n) : EvN env a n := e ▸ h

theorem sub (ha : EvN env a x) (hb : EvN env b y) (h : y ≤ x) :
    EvN env (.bin .sub a b) (x - y) := by
  show (a.eval env - b.eval env).toNat = _
  unfold EvN at ha hb
  have hx := (a.eval env).isLt
  have : b.eval env ≤ a.eval env := by rw [BitVec.le_def, ha, hb]; exact h
  rw [BitVec.toNat_sub_of_le this, ha, hb]

end EvN

theorem readLE_lt (b : ByteArray) (off n : Nat) : readLE b off n < 256 ^ n := by
  induction n generalizing off with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have := ih (off + 1)
    have := (getB b off).toNat_lt
    rw [readLE, Nat.pow_succ]; omega

theorem readLE_congr {b c : ByteArray} {off n : Nat} (h : ∀ k, k < n → getB b (off + k) = getB c (off + k)) :
    readLE b off n = readLE c off n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun k hk => by
      have := h (k + 1) (by omega)
      rwa [show off + (k + 1) = off + 1 + k by omega] at this)]
    have := h 0 (by omega)
    rw [Nat.add_zero] at this; rw [this]

theorem getB_writeLE_out (b : ByteArray) (off n v j : Nat) (hs : off + n ≤ b.size)
    (h : j < off ∨ off + n ≤ j) : getB (writeLE b off n v) j = getB b j := by
  induction n generalizing b off v with
  | zero => rfl
  | succ n ih =>
    rw [writeLE, ih _ _ _ (by rw [size_setB]; omega) (by omega), getB_setB _ _ _ _ (by omega),
      ite_eq_right (by omega)]

theorem readLE_writeLE_out (b : ByteArray) (off n v off' n' : Nat) (hs : off + n ≤ b.size)
    (h : off' + n' ≤ off ∨ off + n ≤ off') :
    readLE (writeLE b off n v) off' n' = readLE b off' n' :=
  readLE_congr fun k hk => getB_writeLE_out b off n v _ hs (by omega)

theorem readLE_writeLE (b : ByteArray) (off n v : Nat) (hs : off + n ≤ b.size) :
    readLE (writeLE b off n v) off n = v % 256 ^ n := by
  induction n generalizing b off v with
  | zero => rw [Nat.pow_zero, Nat.mod_one]; rfl
  | succ n ih =>
    rw [writeLE, readLE, ih _ _ _ (by rw [size_setB]; omega),
      getB_writeLE_out _ _ _ _ _ (by rw [size_setB]; omega) (by omega),
      getB_setB _ _ _ _ (by omega), ite_eq_left rfl, Nat.pow_succ, Nat.mul_comm (256 ^ n),
      Nat.mod_mul]
    show (v % 256) % 256 + _ = _
    rw [Nat.mod_mod]

theorem pow_bytes {w : IntWidth} (hw : w ≠ .i1) : 256 ^ w.byteSize = 2 ^ w.bits := by
  have h : w.bits = 8 * w.byteSize := by cases w <;> first | exact absurd rfl hw | rfl
  rw [h, Nat.pow_mul]

/-- Word `i` of `b`, a sequence of words of width `w`. -/
def rd (w : IntWidth) (b : ByteArray) (i : Nat) : BitVec w.bits :=
  BitVec.ofNat w.bits (readLE b (i * w.byteSize) w.byteSize)

theorem rd_toNat {w : IntWidth} (hw : w ≠ .i1) (b : ByteArray) (i : Nat) :
    (rd w b i).toNat = readLE b (i * w.byteSize) w.byteSize := by
  rw [rd, BitVec.toNat_ofNat, ← pow_bytes hw]
  exact Nat.mod_eq_of_lt (readLE_lt _ _ _)

theorem word_le {i n sz : Nat} (h : i < n) : i * sz + sz ≤ n * sz := by
  have := Nat.mul_le_mul_right sz (show i + 1 ≤ n from h)
  rwa [Nat.succ_mul] at this

theorem word_apart {i j sz : Nat} (h : j ≠ i) : j * sz + sz ≤ i * sz ∨ i * sz + sz ≤ j * sz := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact Or.inl (word_le h)
  · exact Or.inr (word_le h)

/-- **Load after store.** -/
theorem rd_write {w : IntWidth} (hw : w ≠ .i1) (b : ByteArray) (i j : Nat) (v : BitVec w.bits)
    (hs : i * w.byteSize + w.byteSize ≤ b.size) :
    rd w (writeLE b (i * w.byteSize) w.byteSize v.toNat) j = if j = i then v else rd w b j := by
  unfold rd
  split
  · rename_i e; subst e
    rw [readLE_writeLE _ _ _ _ hs, pow_bytes hw, Nat.mod_eq_of_lt v.isLt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  · rename_i e
    rw [readLE_writeLE_out _ _ _ _ _ _ hs (word_apart e)]

/-- The slot of a small scalar `v` in a Lean object array: `2 * v + 1`. -/
def box32 (v : BitVec 32) : BitVec 64 := BitVec.ofNat 64 (2 * v.toNat + 1)

/-- `(zext v << 1) + 1` is the slot of `v`. -/
theorem box32_eq (v : BitVec 32) : (v.setWidth 64 <<< 1) + 1#64 = box32 v := by
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  rw [box32, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

/-- Word `i` of private buffer `b` becomes `v`. -/
def St.put (s : St) (w : IntWidth) (b i : Nat) (v : BitVec w.bits) : St :=
  { s with bufs := s.bufs.modify b fun a => writeLE a (i * w.byteSize) w.byteSize v.toNat }

theorem put_get_ne (s : St) (w : IntWidth) {b c : Nat} (i : Nat) (v : BitVec w.bits) (h : c ≠ b) :
    (s.put w b i v).bufs.get c = s.bufs.get c := by
  simp only [St.put, Bufs.get, Array.getD_eq_getD_getElem?, Array.getElem?_modify,
    ite_eq_right (Ne.symm h)]

theorem put_get {s : St} {w : IntWidth} {b i : Nat} (v : BitVec w.bits)
    (hs : i * w.byteSize + w.byteSize ≤ (s.bufs.get b).size) :
    (s.put w b i v).bufs.get b = writeLE (s.bufs.get b) (i * w.byteSize) w.byteSize v.toNat := by
  have := byteSize_pos w
  rw [St.put, get_modify _ _ _ _ (lt_of_get_size (by omega)), ite_eq_left rfl]

theorem put_size {s : St} {w : IntWidth} {b i : Nat} (v : BitVec w.bits) (c : Nat)
    (hs : i * w.byteSize + w.byteSize ≤ (s.bufs.get b).size) :
    ((s.put w b i v).bufs.get c).size = (s.bufs.get c).size := by
  by_cases e : c = b
  · subst e; rw [put_get v hs, size_writeLE]
  · rw [put_get_ne _ _ _ _ e]

/-- **Load after store**, for states. -/
theorem put_rd {s : St} {w : IntWidth} (hw : w ≠ .i1) {b i : Nat} (v : BitVec w.bits) (j : Nat)
    (hs : i * w.byteSize + w.byteSize ≤ (s.bufs.get b).size) :
    rd w ((s.put w b i v).bufs.get b) j = if j = i then v else rd w (s.bufs.get b) j := by
  rw [put_get v hs, rd_write hw _ _ _ _ hs]

theorem need_true (s : St) {p : Bool} (h : p = true) : s.need p = s := by
  subst h; cases s; simp [St.need]

theorem exec_load {inp : Nat → ByteArray} {s : St} {w : IntWidth} {x : Nat} {src : Src}
    {off : Exp .i64} {i : Nat} (ho : EvN s.vars off (i * w.byteSize))
    (hs : i * w.byteSize + w.byteSize ≤ (src.get inp s).size) :
    (Stmt.load w x src off).exec inp s = s.setVar (.int w, x) (rd w (src.get inp s) i) := by
  unfold EvN at ho
  simp only [Stmt.exec, ho]
  rw [need_true _ (decide_eq_true hs)]; rfl

theorem exec_store {inp : Nat → ByteArray} {s : St} {w : IntWidth} {b : Nat}
    {off : Exp .i64} {e : Exp w} {i : Nat} (ho : EvN s.vars off (i * w.byteSize))
    (hs : i * w.byteSize + w.byteSize ≤ (s.bufs.get b).size) :
    (Stmt.store w b off e).exec inp s = s.put w b i (e.eval s.vars) := by
  unfold EvN at ho
  simp only [Stmt.exec, ho]
  rw [ite_eq_left hs]; rfl

/-- Private buffers that a statement may change. -/
def Stmt.writes : Stmt → List Nat
  | .store _ b _ _ | .vstore _ _ b _ _ => [b]
  | .seq a b | .ite _ a b => a.writes ++ b.writes
  | .for_ _ _ _ _ body | .while_ _ _ body => body.writes
  | .alloc b _ body => body.writes.filter (· ≠ b)
  | _ => []

theorem loop_ind {f : Nat → St → St} {R : St → Prop} (hf : ∀ i s, R s → R (f i s)) (d n i : Nat)
    (s : St) (h : R s) : R (loop f d n i s) := by
  induction n generalizing i s with
  | zero => exact h
  | succ n ih => exact ih _ _ (hf _ _ h)

theorem while_ind {c : St → Bool} {f : St → St} {R : St → Prop} (hf : ∀ s, R s → R (f s))
    (hn : ∀ s p, R s → R (s.need p)) (n : Nat) (s : St) (h : R s) : R (whileLoop c f n s) := by
  induction n generalizing s with
  | zero => exact hn _ _ h
  | succ n ih =>
    rw [whileLoop]; split
    · exact ih _ (hf _ h)
    · exact h

theorem exec_vars (inp : Nat → ByteArray) (c : Stmt) {v : Var} (hv : v ∉ c.assigned) (s : St) :
    (c.exec inp s).vars.get v = s.vars.get v := by
  induction c generalizing s with
  | skip => rfl
  | seq a b iha ihb =>
    simp only [Stmt.assigned, List.mem_append, not_or] at hv
    exact (ihb hv.2 _).trans (iha hv.1 _)
  | set w x e =>
    exact setVar_ne _ _ (fun e => hv (by simp [Stmt.assigned, e]))
  | load w x src off =>
    exact Env.get_set_ne _ _ (fun e => hv (by simp [Stmt.assigned, e]))
  | store w b off e => simp only [Stmt.exec]; split <;> rfl
  | ite c a b iha ihb =>
    simp only [Stmt.assigned, List.mem_append, not_or] at hv
    simp only [Stmt.exec]; split
    · exact iha hv.1 _
    · exact ihb hv.2 _
  | for_ x lo hi step body ih =>
    simp only [Stmt.exec]
    by_cases e : v = (.i64, x)
    · subst e; exact setVar_same _ _ _
    · rw [setVar_ne _ _ e]
      have hv' : v ∉ body.assigned := fun h => hv (by simp [Stmt.assigned, h, e])
      exact loop_ind (R := fun t => t.vars.get v = s.vars.get v)
        (fun i t ht => (ih hv' _).trans ((setVar_ne _ _ e).trans ht)) _ _ _ _ rfl
  | alloc b size body ih => exact ih hv _
  | while_ n c body ih =>
    exact while_ind (R := fun t => t.vars.get v = s.vars.get v)
      (fun t ht => (ih hv _).trans ht) (fun _ _ h => h) _ _ rfl
  | vset | vload | lane => exact Env.get_set_ne _ _ (fun e => hv (by simp [Stmt.assigned, e]))
  | vstore => simp only [Stmt.exec]; split <;> rfl

theorem exec_bufs (inp : Nat → ByteArray) (c : Stmt) {b : Nat} (hb : b ∉ c.writes) (s : St) :
    (c.exec inp s).bufs.get b = s.bufs.get b := by
  induction c generalizing s with
  | skip | set | load | vset | vload | lane => rfl
  | seq _ _ iha ihb =>
    simp only [Stmt.writes, List.mem_append, not_or] at hb
    exact (ihb hb.2 _).trans (iha hb.1 _)
  | store w b' off e =>
    have hne : b ≠ b' := fun e => hb (by simp [Stmt.writes, e])
    simp only [Stmt.exec]; split
    · simp only [Bufs.get, Array.getD_eq_getD_getElem?, Array.getElem?_modify,
        ite_eq_right (Ne.symm hne)]
    · rfl
  | ite c _ _ iha ihb =>
    simp only [Stmt.writes, List.mem_append, not_or] at hb
    simp only [Stmt.exec]; split
    · exact iha hb.1 _
    · exact ihb hb.2 _
  | for_ x lo hi step body ih =>
    exact loop_ind (f := fun i t => body.exec inp (t.setVar (.i64, x) (BitVec.ofNat 64 i)))
      (R := fun t => t.bufs.get b = s.bufs.get b)
      (fun i t ht => (ih hb _).trans ht) _ _ _ _ rfl
  | alloc b' size body ih =>
    simp only [Stmt.exec]
    by_cases e : b = b'
    · subst e; rw [Bufs.get_put_same]
    · rw [Bufs.get_put_ne _ _ e, ih (fun h => hb (by simp [Stmt.writes, h, e]))]
      exact Bufs.get_put_ne _ _ e
  | while_ n c body ih =>
    exact while_ind (R := fun t => t.bufs.get b = s.bufs.get b)
      (fun t ht => (ih hb _).trans ht) (fun _ _ h => h) _ _ rfl
  | vstore n w b' off e =>
    have hne : b ≠ b' := fun e => hb (by simp [Stmt.writes, e])
    simp only [Stmt.exec]; split
    · simp only [Bufs.get, Array.getD_eq_getD_getElem?, Array.getElem?_modify,
        ite_eq_right (Ne.symm hne)]
    · rfl

/-- `t` agrees with `s` on everything that the body `c` of a loop over `x` cannot change. -/
structure Around (c : Stmt) (x : Nat) (s t : St) : Prop where
  vars : ∀ v, v ≠ (.i64, x) → v ∉ c.assigned → t.vars.get v = s.vars.get v
  bufs : ∀ b, b ∉ c.writes → t.bufs.get b = s.bufs.get b
  size : ∀ b, (t.bufs.get b).size = (s.bufs.get b).size

theorem loop_inv {f : Nat → St → St} {d : Nat} (P : Nat → St → Prop) (n l : Nat) (s : St)
    (h0 : P 0 s) (hs : ∀ k t, k < n → P k t → P (k + 1) (f (l + k * d) t)) :
    P n (loop f d n l s) := by
  induction n generalizing l s P with
  | zero => exact h0
  | succ n ih =>
    refine ih (fun k t => P (k + 1) t) (l + d) (f l s) ?_ fun k t hk ht => ?_
    · have := hs 0 s (by omega) h0
      rwa [Nat.zero_mul, Nat.add_zero] at this
    · have := hs (k + 1) t (by omega) ht
      rwa [Nat.succ_mul, Nat.add_comm (k * d), ← Nat.add_assoc] at this

/-- **Invariant rule.** `P k t`: `k` rounds are done in state `t`. The invariant may not depend on
the counter `x` (`hx`). In round `k` the body starts in a state `t` where `x` is `l + k * d` and
everything that the body does not assign is as before the loop; `ok` is handled by the rule. -/
theorem for_rule {inp : Nat → ByteArray} {x : Nat} {lo hi step : Exp .i64} {body : Stmt} {s : St}
    (P : Nat → St → Prop) {l h d : Nat} (hl : EvN s.vars lo l) (hh : EvN s.vars hi h)
    (hd : EvN s.vars step d) (hd0 : 0 < d) (hw : h + d ≤ 2 ^ 64) (hok : s.ok = true)
    (hx : ∀ k t a, P k t → P k (t.setVar (.i64, x) a)) (h0 : P 0 s)
    (hs : ∀ k t, l + k * d < h → P k t → t.ok = true → Around body x s t →
      (t.vars.get (.i64, x)).toNat = l + k * d →
      (body.exec inp t).ok = true ∧ P (k + 1) (body.exec inp t)) :
    ((Stmt.for_ x lo hi step body).exec inp s).ok = true ∧
      P (trip l h d) ((Stmt.for_ x lo hi step body).exec inp s) := by
  unfold EvN at hl hh hd
  simp only [Stmt.exec, hl, hh, hd]
  rw [need_true _ (decide_eq_true ⟨by omega, hw⟩)]
  have key := loop_inv (f := fun i t => body.exec inp (t.setVar (.i64, x) (BitVec.ofNat 64 i)))
    (d := d) (fun k t => t.ok = true ∧ P k t ∧ Around body x s t) (trip l h d) l s
    ⟨hok, h0, ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩⟩ (fun k t hk ⟨h1, h2, h3⟩ => by
      have hlt : l + k * d < h := by
        unfold trip at hk
        rw [ite_eq_right (by omega), Nat.lt_div_iff_mul_lt hd0] at hk
        omega
      have ha : Around body x s (t.setVar (.i64, x) (BitVec.ofNat 64 (l + k * d))) :=
        ⟨fun v e hv => (setVar_ne _ _ e).trans (h3.vars v e hv), h3.bufs, h3.size⟩
      have r := hs k _ hlt (hx _ _ _ h2) h1 ha ((congrArg BitVec.toNat
        (setVar_same t (.i64, x) (BitVec.ofNat 64 (l + k * d)))).trans
          ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (show l + k * d < 2 ^ 64 by omega))))
      exact ⟨r.1, r.2, fun v e hv => (exec_vars _ _ hv _).trans (ha.vars v e hv),
        fun b hb => (exec_bufs _ _ hb _).trans (ha.bufs b hb),
        fun b => (exec_size _ _ _ _).trans (ha.size b)⟩)
  exact ⟨key.1, hx _ _ _ key.2.1⟩

theorem trip_mul {q d : Nat} (hd : 0 < d) : trip 0 (q * d) d = q := by
  unfold trip
  rw [ite_eq_right (by omega), Nat.sub_zero, Nat.add_sub_assoc hd, Nat.add_comm,
    Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), Nat.zero_add]

end LeanNative.Loop
