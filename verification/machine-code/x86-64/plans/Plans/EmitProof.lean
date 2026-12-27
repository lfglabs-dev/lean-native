import Plans.Emit

/-!
# What the kernels of `Emit.lean` compute

`emit_base` and `emit_fast`: for every byte array below 2^62 bytes, and all start contents of the output buffer, they stay in bounds and end as
`Written` says. One proof for all conditions, bodies, constants in registers, words computed once, and numbers of blocks in a round.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower.Programs

variable {c : Term 64 .cond} {g : Term 64 .word} {b : ByteArray} {inp : Nat → ByteArray} {s : St}

/-- The slots written for the first `i`. -/
def sent (c : Term 64 .cond) (g : Term 64 .word) (b : ByteArray) (i : Nat) : List (BitVec 64) :=
  ((slotsOf b i).filter fun x => c.den x).map fun x => (odd g).den x

theorem sent_length (b : ByteArray) (i : Nat) : (sent c g b i).length ≤ i := by
  simpa [sent, slotsOf] using List.length_filter_le (fun x => c.den x) (slotsOf b i)

theorem sent_succ (b : ByteArray) (i : Nat) :
    sent c g b (i + 1) = sent c g b i ++ if c.den (slotAt b i) then [(odd g).den (slotAt b i)] else [] := by
  rw [sent, slotsOf_succ, List.filter_append, List.filter_cons, List.filter_nil, List.map_append, sent]
  cases c.den (slotAt b i) <;> rfl

theorem sent_block (b : ByteArray) (i n : Nat) : sent c g b (i + n) = sent c g b i ++
    (((List.finRange n).map fun j : Fin n => slotAt b (i + j)).filter fun x => c.den x).map fun x => (odd g).den x := by
  have e : ((List.finRange n).map fun j : Fin n => slotAt b (i + j)) = (List.range n).map fun j => slotAt b (i + j) := by
    apply List.ext_getElem <;> simp
  rw [sent, slotsOf, List.range_add, List.map_append, List.filter_append, List.map_append, List.map_map, e]; rfl

/-- The output buffer at the end: the number of the slots written, the number of the slots of the input, the slots. -/
structure Written (l : List (BitVec 64)) (n : Nat) (B : ByteArray) : Prop where
  size : B.size = 8 * n + 16
  count : readLE B 0 8 = l.length
  room : readLE B 8 8 = n
  slots : Has B l

/-- After `i` slots. -/
structure Went (c : Term 64 .cond) (g : Term 64 .word) (b : ByteArray) (i : Nat) (s : St) : Prop where
  bufs : ∃ B, s.bufs = #[B] ∧ B.size = 8 * (b.size / 8) + 16 ∧ Has B (sent c g b i)
  v13 : s.vars.get (.i64, 13) = BitVec.ofNat 64 (16 + 8 * (sent c g b i).length)
  v0 : s.vars.get (.i64, 0) = BitVec.ofNat 64 b.size

theorem Went.still : Still (Went c g b) := fun _ _ _ h =>
  ⟨h.bufs, (get_setVar_ne _ _ (by decide)).trans h.v13, (get_setVar_ne _ _ (by decide)).trans h.v0⟩

theorem emitSlot_exec (ws : List (Term 64 .word)) (h0 : inp 0 = b) (hb : b.size < 2 ^ 62) {k : Nat} (hk : k < b.size / 8) (ok : s.ok = true)
    (h1 : s.vars.get (.i64, 1) = BitVec.ofNat 64 k) (h : Went c g b k s) :
    Same s ((emitSlot c g ws).exec inp s) ∧ Went c g b (k + 1) ((emitSlot c g ws).exec inp s) := by
  have hl := sent_length (c := c) (g := g) b k
  obtain ⟨B, hB, hz, hh⟩ := h.bufs
  let s1 := s.setVar (.i64, 4) (slotAt b k)
  have x1 : (Stmt.load .i64 4 (.inp 0) (.bin .shl (v64 1) (c64 3))).exec inp s = s1 := load_exec h0 (slot_eval h1) (by omega) (by omega) ok
  have g4 : s1.vars.get (.i64, 4) = slotAt b k := get_setVar _ _ _
  obtain ⟨a, kn⟩ := lets_exec (inp := inp) (w := .i64) (x := 4) ws 20 [] s1 (by omega) (fun _ h => nomatch h) (fun _ h => nomatch h)
  let s2 := (lets .i64 4 20 [] ws).1.exec inp s1
  have a4 : (v64 4).eval s2.vars = s1.vars.get (.i64, 4) := a.low (by omega)
  have eo : ((odd g).expIn (lets .i64 4 20 [] ws).2 (v64 4)).eval s2.vars = (odd g).den (slotAt b k) :=
    ((odd g).expIn_eval (e := v64 4) (a4.symm ▸ kn)).trans (congrArg (odd g).den (a4.trans g4))
  have ec : (c.expIn (lets .i64 4 20 [] ws).2 (v64 4)).eval s2.vars = BitVec.ofBool (c.den (slotAt b k)) :=
    (c.expIn_eval (e := v64 4) (a4.symm ▸ kn)).trans (congrArg (fun x => BitVec.ofBool (c.den x)) (a4.trans g4))
  have g13 : s2.vars.get (.i64, 13) = BitVec.ofNat 64 (16 + 8 * (sent c g b k).length) :=
    (a.low (by omega)).trans ((get_setVar_ne _ _ (by decide)).trans h.v13)
  let B' := writeLE B (16 + 8 * (sent c g b k).length) 8 ((odd g).den (slotAt b k)).toNat
  let s3 := { s2 with bufs := #[B'] }
  have x3 : (Stmt.store .i64 0 (v64 13) ((odd g).expIn (lets .i64 4 20 [] ws).2 (v64 4))).exec inp s2 = s3 := by
    rw [store_exec (w := .i64) (off := v64 13) (s := s2) (o := 16 + 8 * (sent c g b k).length) (a.bufs.trans hB) g13 (by omega)
      (by rw [hz]; show _ + 8 ≤ _; omega), eo]; rfl
  let s4 := s3.setVar (.i64, 13) (BitVec.ofNat 64 (16 + 8 * (sent c g b (k + 1)).length))
  have x4 : (set 13 (v64 13 + .sel (c.expIn (lets .i64 4 20 [] ws).2 (v64 4)) (c64 8) (c64 0))).exec inp s3 = s4 := by
    show s3.setVar (.i64, 13) (BinOp.add.eval (n := 64) (s2.vars.get (.i64, 13))
      ((Exp.sel (c.expIn (lets .i64 4 20 [] ws).2 (v64 4)) (c64 8) (c64 0)).eval s2.vars)) = s4
    rw [sel_eval ec, g13]
    refine congrArg _ ?_
    rw [sent_succ]
    cases c.den (slotAt b k)
    · rw [List.length_append]; exact (BitVec.ofNat_add _ 0).symm
    · rw [List.length_append]; exact (BitVec.ofNat_add _ 8).symm
  have : (emitSlot c g ws).exec inp s = s4 := by
    show (set 13 _).exec inp ((Stmt.store ..).exec inp ((lets .i64 4 20 [] ws).1.exec inp ((Stmt.load ..).exec inp s))) = s4
    rw [x1, x3, x4]
  rw [this]
  have same : Same s s4 := ((Same.word s _ (by decide)).trans (a.same_word (by omega))).trans ((Same.bufs s2 _).trans (Same.word s3 _ (by decide)))
  refine ⟨same, ⟨B', rfl, (size_writeLE ..).trans hz, ?_⟩, get_setVar _ _ _, (same.vars 0 (by decide)).trans h.v0⟩
  rw [sent_succ]
  cases c.den (slotAt b k)
  · exact hh.append [] [(odd g).den (slotAt b k)] (by rw [hz]; show 16 + 8 * (_ + 1) ≤ _; omega)
  · exact hh.append [(odd g).den (slotAt b k)] [] (by rw [hz]; show 16 + 8 * (_ + 1) ≤ _; omega)

/-! ## Eight slots -/

/-- The lanes of `q` that a mask keeps. -/
theorem keptLanes_map {n w : Nat} (p : BitVec w → Bool) (q : BitVec w → BitVec w) (f : Fin n → BitVec w) :
    keptLanes (Vector.ofFn fun i => BitVec.ofBool (p (f i))) (Vector.ofFn fun i => q (f i)) =
      (((List.finRange n).map f).filter p).map q := by
  have e : ∀ b, (BitVec.ofBool b == 1#1) = b := by decide
  unfold keptLanes
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.filterMap_cons, ih, List.map_cons, List.filter_cons]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, e]
    cases p (f i) <;> rfl

/-- What only the loop over blocks needs. -/
structure Fixed (cs : List Nat) (b : ByteArray) (s : St) : Prop where
  consts : ∀ f : Fin 8 → BitVec 64, VKnown (w := .i64) (hoisted 64 16 cs) f s.vars

/-- What a step does. -/
def Steps (c : Term 64 .cond) (g : Term 64 .word) (cs : List Nat) (step : Nat → Stmt) : Prop :=
  ∀ {b : ByteArray} {inp : Nat → ByteArray} {s : St}, inp 0 = b → b.size < 2 ^ 62 → ∀ {j k : Nat}, k + j < b.size / 64 → s.ok = true →
    s.vars.get (.i64, 1) = BitVec.ofNat 64 (8 * k) → Went c g b (8 * (k + j)) s ∧ Fixed cs b s →
    Same s ((step j).exec inp s) ∧ Went c g b (8 * (k + j + 1)) ((step j).exec inp s) ∧ Fixed cs b ((step j).exec inp s)

/-- The part that both steps begin with: the slots and the terms of the shape. -/
theorem open_step {cs : List Nat} {ts : List (Term 64 .word)} {l : Stmt × Table 64}
    (hl : vlets 8 .i64 0 (16 + cs.length) (hoisted 64 16 cs) ts = some l) (h0 : inp 0 = b) (hb : b.size < 2 ^ 62) {j k : Nat}
    (hk : k + j < b.size / 64) (ok : s.ok = true) (h1 : s.vars.get (.i64, 1) = BitVec.ofNat 64 (8 * k)) (h : Fixed cs b s) (s2 : St)
    (e2 : s2 = l.1.exec inp ((Stmt.vload 8 .i64 0 (.inp 0) (spot j)).exec inp s)) :
    Same s s2 ∧ s2.bufs = s.bufs ∧ (∀ i, s2.vars.get (.i64, i) = s.vars.get (.i64, i)) ∧ Fixed cs b s2 ∧
      s2.vars.get (.vec 8 .i64, 0) = Vector.ofFn (fun m : Fin 8 => slotAt b (8 * (k + j) + m)) ∧
      VKnown (w := .i64) l.2 (fun m : Fin 8 => slotAt b (8 * (k + j) + m)) s2.vars := by
  let f : Fin 8 → BitVec 64 := fun m => slotAt b (8 * (k + j) + m)
  let s1 := s.setVar (.vec 8 .i64, 0) (Vector.ofFn f)
  have x1 : (Stmt.vload 8 .i64 0 (.inp 0) (spot j)).exec inp s = s1 := vload_exec h0 (spot_eval h1) (by omega) (by omega) ok
  have low : ∀ p ∈ hoisted 64 16 cs, 16 ≤ p.2 ∧ p.2 < 16 + cs.length := fun p hp => hoisted_range hp
  have c1 : VKnown (w := .i64) (hoisted 64 16 cs) f s1.vars := (h.consts f).keep fun p hp =>
    get_setVar_ne _ _ (vec_ne (by have := low p hp; omega))
  obtain ⟨a, kn⟩ := vlets_exec (inp := inp) (w := .i64) ts _ _ s1 l hl (by omega) (fun p hp => (low p hp).2) (get_setVar _ _ _) c1
  rw [x1] at e2
  rw [← e2] at a kn
  have old : ∀ m, m < 16 + cs.length → m ≠ 0 → s2.vars.get (.vec 8 .i64, m) = s.vars.get (.vec 8 .i64, m) := fun m hm h =>
    (a.low (by omega)).trans (get_setVar_ne _ _ (vec_ne h))
  refine ⟨(Same.vec s _).trans a.same_vec, a.bufs, fun i => (a.other fun e => Ty.noConfusion e).trans (get_setVar_ne _ _ vec_word),
    ⟨fun f p hp => (old _ (low p hp).2 (by have := low p hp; omega)).trans (h.consts f p hp)⟩, (a.low (by omega)).trans (get_setVar _ _ _), kn⟩

/-- A store of eight lanes, the first of which are the next slots of the result. -/
theorem put_exec {i : Nat} (hb : b.size < 2 ^ 62) (hi : i + 8 ≤ b.size / 8) (h : Went c g b i s) {r : VExp 8 .i64} {ks : List (BitVec 64)} {z : Nat}
    (hr : (r.eval s.vars).toList = ks ++ List.replicate z 0) (hk : sent c g b (i + 8) = sent c g b i ++ ks) :
    ∃ B, (Stmt.vstore 8 .i64 0 (v64 13) r).exec inp s = { s with bufs := #[B] } ∧ B.size = 8 * (b.size / 8) + 16 ∧ Has B (sent c g b (i + 8)) := by
  have hl := sent_length (c := c) (g := g) b i
  obtain ⟨B, hB, hz, hh⟩ := h.bufs
  have hlen : (ks ++ List.replicate z 0).length = 8 := (congrArg List.length hr).symm.trans (by simp)
  refine ⟨writeWords B (16 + 8 * (sent c g b i).length) 8 ((ks ++ List.replicate z 0).map BitVec.toNat), ?_, (size_writeWords ..).trans hz, ?_⟩
  · rw [vstore_exec (off := v64 13) (o := 16 + 8 * (sent c g b i).length) hB h.v13 (by omega) (by rw [hz]; omega)]
    exact congrArg (fun l : List (BitVec 64) => { s with bufs := #[writeWords B (16 + 8 * (sent c g b i).length) 8 (l.map BitVec.toNat)] }) hr
  · rw [hk]; exact hh.append ks _ (by rw [hz, hlen]; omega)

theorem mapStep_steps {cs : List Nat} {ts : List (Term 64 .word)} {l : Stmt × Table 64} {r : VExp 8 .i64}
    (hl : vlets 8 .i64 0 (16 + cs.length) (hoisted 64 16 cs) ts = some l) (hr : (odd g).vexpIn 8 (w := .i64) l.2 (.var 0) = some r) :
    Steps (.bool true) g cs (mapStep l.1 r) := by
  intro b inp s h0 hb j k hk ok h1 ⟨h, hf⟩
  let s2 := l.1.exec inp ((Stmt.vload 8 .i64 0 (.inp 0) (spot j)).exec inp s)
  obtain ⟨a, bu, w, hf2, g0, kn⟩ := open_step hl h0 hb hk ok h1 hf s2 rfl
  let f : Fin 8 → BitVec 64 := fun m => slotAt b (8 * (k + j) + m)
  have er : r.eval s2.vars = Vector.ofFn fun m => (odd g).den (f m) := (odd g).vexpIn_eval kn (e := .var 0) g0 hr
  let ks := ((List.finRange 8).map f).map fun x => (odd g).den x
  have hks : sent (.bool true) g b (8 * (k + j) + 8) = sent (.bool true) g b (8 * (k + j)) ++ ks :=
    (sent_block b _ 8).trans (congrArg (fun l => sent (.bool true) g b (8 * (k + j)) ++ l.map fun x => (odd g).den x)
      (List.filter_eq_self.mpr fun _ _ => rfl))
  have el : (Vector.ofFn fun m => (odd g).den (f m)).toList = ks := by apply List.ext_getElem <;> simp [ks]
  have h2 : Went (.bool true) g b (8 * (k + j)) s2 := ⟨bu.symm ▸ h.bufs, (w 13).trans h.v13, (w 0).trans h.v0⟩
  obtain ⟨B, x3, hz, hh⟩ := put_exec (inp := inp) (r := r) (z := 0) (ks := ks) hb (by omega) h2
    ((congrArg Vector.toList er).trans (el.trans (List.append_nil _).symm)) hks
  let s3 := { s2 with bufs := #[B] }
  let s4 := s3.setVar (.i64, 13) (BitVec.ofNat 64 (16 + 8 * (sent (.bool true) g b (8 * (k + j) + 8)).length))
  have x4 : (set 13 (v64 13 + c64 64)).exec inp s3 = s4 := by
    refine congrArg (s3.setVar (.i64, 13)) ?_
    show (show BitVec 64 from s2.vars.get (.i64, 13)) + 64#64 = _
    rw [h2.v13, hks, List.length_append, show ks.length = 8 by simp [ks], ← BitVec.ofNat_add]
    exact congrArg _ (by omega)
  have : (mapStep l.1 r j).exec inp s = s4 := by
    show (set 13 _).exec inp ((Stmt.vstore ..).exec inp s2) = s4
    rw [x3, x4]
  rw [this]
  have same : Same s s4 := a.trans ((Same.bufs s2 _).trans (Same.word s3 _ (by decide)))
  exact ⟨same, ⟨⟨B, rfl, hz, hh⟩, get_setVar _ _ _, (same.vars 0 (by decide)).trans h.v0⟩,
    ⟨fun f p hp => (get_setVar_ne _ _ word_vec).trans (hf2.consts f p hp)⟩⟩

/-- `keepMask` changes one variable, which no term reads. -/
theorem mask_exec (keep : Bool) (m : VExp 8 .i1) (s : St) : let t := (keepMask keep m).exec inp s
    Same s t ∧ t.bufs = s.bufs ∧ (theMask keep m).eval t.vars = m.eval s.vars ∧ (∀ i, t.vars.get (.i64, i) = s.vars.get (.i64, i)) ∧
      ∀ i, t.vars.get (.vec 8 .i64, i) = s.vars.get (.vec 8 .i64, i) := by
  cases keep
  · exact ⟨.refl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨Same.vec s _, rfl, get_setVar _ _ _, fun _ => get_setVar_ne _ _ fun e => Ty.noConfusion (congrArg Prod.fst e),
      fun _ => get_setVar_ne _ _ fun e => Ty.noConfusion (congrArg Prod.fst e) fun _ e => IntWidth.noConfusion e⟩

theorem filterStep_steps {keep : Bool} {cs : List Nat} {ts : List (Term 64 .word)} {l : Stmt × Table 64} {r : VExp 8 .i64} {m : VExp 8 .i1}
    (hl : vlets 8 .i64 0 (16 + cs.length) (hoisted 64 16 cs) ts = some l) (hr : (odd g).vexpIn 8 (w := .i64) l.2 (.var 0) = some r)
    (hm : c.vexpIn 8 (w := .i64) l.2 (.var 0) = some m) : Steps c g cs (filterStep keep l.1 m r) := by
  intro b inp s h0 hb j k hk ok h1 ⟨h, hf⟩
  let s1 := l.1.exec inp ((Stmt.vload 8 .i64 0 (.inp 0) (spot j)).exec inp s)
  obtain ⟨a, bu, w, hf2, g0, kn⟩ := open_step hl h0 hb hk ok h1 hf s1 rfl
  let f : Fin 8 → BitVec 64 := fun m => slotAt b (8 * (k + j) + m)
  have em : m.eval s1.vars = Vector.ofFn fun m => BitVec.ofBool (c.den (f m)) := c.vexpIn_eval kn (e := .var 0) g0 hm
  let s2 := (keepMask keep m).exec inp s1
  obtain ⟨a', bu', em', w', v'⟩ := mask_exec (inp := inp) keep m s1
  replace em := em'.trans em
  replace a := a.trans a'
  replace bu := bu'.trans bu
  replace w := fun i => (w' i).trans (w i)
  have hf2 : Fixed cs b s2 := ⟨fun f p hp => (v' _).trans (hf2.consts f p hp)⟩
  have er : r.eval s2.vars = Vector.ofFn fun m => (odd g).den (f m) :=
    (odd g).vexpIn_eval (VKnown.keep (w := .i64) kn fun p _ => v' p.2) (e := .var 0) ((v' 0).trans g0) hr
  generalize hq : theMask keep m = q at em
  let ks := (((List.finRange 8).map f).filter fun x => c.den x).map fun x => (odd g).den x
  have hks : sent c g b (8 * (k + j) + 8) = sent c g b (8 * (k + j)) ++ ks := sent_block b _ 8
  obtain ⟨z, hz'⟩ : ∃ z, ((VExp.compress q r).eval s2.vars).toList = ks ++ List.replicate z 0 := by
    obtain ⟨z, h⟩ := pack_lanes (q.eval s2.vars) (r.eval s2.vars)
    refine ⟨z, (show _ = (pack (q.eval s2.vars) (r.eval s2.vars)).toList from rfl).trans (h.trans ?_)⟩
    have k := keptLanes_map (fun x : BitVec 64 => c.den x) (fun x : BitVec 64 => (odd g).den x) f
    exact congrArg (· ++ List.replicate z 0) ((congr (congrArg keptLanes em) er).trans k)
  have h2 : Went c g b (8 * (k + j)) s2 := ⟨bu.symm ▸ h.bufs, (w 13).trans h.v13, (w 0).trans h.v0⟩
  obtain ⟨B, x4, hz, hh⟩ := put_exec (inp := inp) (z := z) (ks := ks) hb (by omega) h2 hz' hks
  let s4 := { s2 with bufs := #[B] }
  let s5 := s4.setVar (.i64, 4) (BitVec.ofNat 64 ks.length)
  have x5 : (Stmt.count 8 4 q).exec inp s4 = s5 := by
    show s4.setVar (.i64, 4) (BitVec.ofNat 64 (lanesSet (q.eval s2.vars))) = _
    rw [em, ← keptLanes_length _ (Vector.ofFn fun m => (odd g).den (f m)),
      keptLanes_map (fun x : BitVec 64 => c.den x) (fun x : BitVec 64 => (odd g).den x) f]
  let s6 := s5.setVar (.i64, 13) (BitVec.ofNat 64 (16 + 8 * (sent c g b (8 * (k + j) + 8)).length))
  have x6 : (set 13 (v64 13 + .bin .shl (v64 4) (c64 3))).exec inp s5 = s6 := by
    refine congrArg (s5.setVar (.i64, 13)) ?_
    show (show BitVec 64 from s5.vars.get (.i64, 13)) + (show BitVec 64 from s5.vars.get (.i64, 4)) <<< 3 = _
    rw [show s5.vars.get (.i64, 13) = _ from (get_setVar_ne _ _ (by decide)).trans h2.v13,
      show s5.vars.get (.i64, 4) = _ from get_setVar _ _ _, hks, List.length_append]
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_ofNat]
    omega
  have : (filterStep keep l.1 m r j).exec inp s = s6 := by
    subst hq
    show (set 13 _).exec inp ((Stmt.count ..).exec inp ((Stmt.vstore ..).exec inp s2)) = s6
    rw [x4, x5, x6]
  rw [this]
  have same : Same s s6 := a.trans ((Same.bufs s2 _).trans
    ((Same.word s4 _ (by decide)).trans (Same.word s5 _ (by decide))))
  have keep : ∀ i, s6.vars.get (.vec 8 .i64, i) = s2.vars.get (.vec 8 .i64, i) := fun i =>
    (get_setVar_ne _ _ word_vec).trans (get_setVar_ne _ _ word_vec)
  exact ⟨same, ⟨⟨B, rfl, hz, hh⟩, get_setVar _ _ _, (same.vars 0 (by decide)).trans h.v0⟩,
    ⟨fun f p hp => (keep _).trans (hf2.consts f p hp)⟩⟩

/-- The step of `emitStep` is one of the two. -/
theorem emitStep_steps {h : Shape} {step : Nat → Stmt} (hs : emitStep c g h = some step) : Steps c g h.consts step := by
  simp only [emitStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hs
  obtain ⟨l, hl, r, hr, hs⟩ := hs
  split at hs
  · rename_i e; cases hs; subst e; exact mapStep_steps hl hr
  · obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.mp hs
    cases e; exact filterStep_steps hl hr hm

/-! ## The statements before and after the loops -/

theorem emit_finish (hb : b.size < 2 ^ 62) (ok : s.ok = true) (h : Went c g b (b.size / 8) s) :
    (finish.exec inp s).ok = true ∧ ∃ B, (finish.exec inp s).bufs = #[B] ∧ Written (sent c g b (b.size / 8)) (b.size / 8) B := by
  have hl := sent_length (c := c) (g := g) b (b.size / 8)
  obtain ⟨B, hB, hz, hh⟩ := h.bufs
  have e1 : ((lshr (v64 13 + .lit (-16#64)) 3).eval s.vars).toNat = (sent c g b (b.size / 8)).length := by
    show (((show BitVec 64 from s.vars.get (.i64, 13)) + (-16#64)) >>> 3).toNat = _
    rw [h.v13, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      show (-16#64).toNat = 2 ^ 64 - 16 from rfl]
    omega
  let B1 := writeLE B 0 8 (sent c g b (b.size / 8)).length
  let s1 := { s with bufs := #[B1] }
  have x1 : (Stmt.store .i64 0 (c64 0) (lshr (v64 13 + .lit (-16#64)) 3)).exec inp s = s1 := by
    rw [store_exec (w := .i64) (off := c64 0) (o := 0) hB rfl (by omega) (by rw [hz]; show 0 + 8 ≤ _; omega), e1]; rfl
  have e2 : ((lshr (v64 0) 3).eval s1.vars).toNat = b.size / 8 := by
    show ((show BitVec 64 from s.vars.get (.i64, 0)) >>> 3).toNat = _
    rw [h.v0, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have z1 : B1.size = B.size := size_writeLE ..
  have x2 : (Stmt.store .i64 0 (c64 8) (lshr (v64 0) 3)).exec inp s1 = { s with bufs := #[writeLE B1 8 8 (b.size / 8)] } := by
    rw [store_exec (s := s1) (w := .i64) (off := c64 8) (o := 8) rfl rfl (by omega) (by rw [z1, hz]; show 8 + 8 ≤ _; omega), e2]; rfl
  have : finish.exec inp s = _ := (congrArg (Stmt.exec inp (.store ..)) x1).trans x2
  rw [this]
  refine ⟨ok, _, rfl, (size_writeLE ..).trans (z1.trans hz), ?_, ?_, (hh.write (by omega)).write (by omega)⟩
  · rw [readLE_congr 8 fun j h1 h2 => getB_writeLE_out 8 _ _ _ j (by omega), readLE_writeLE _ _ _ _ (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [readLE_writeLE _ _ _ _ (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

/-- The loop over the slots from `k` on, and the end. -/
theorem emit_slots (ws : List (Term 64 .word)) (h0 : inp 0 = b) (hb : b.size < 2 ^ 62) {lo : Exp .i64} {k : Nat} (hk : k ≤ b.size / 8)
    (ok : s.ok = true) (h11 : s.vars.get (.i64, 11) = BitVec.ofNat 64 (b.size / 8)) (hlo : lo.eval s.vars = BitVec.ofNat 64 k) (h : Went c g b k s) :
    let t := finish.exec inp ((slotsLoop lo (emitSlot c g ws)).exec inp s)
    t.ok = true ∧ ∃ B, t.bufs = #[B] ∧ Written (sent c g b (b.size / 8)) (b.size / 8) B := by
  have := over_slots (inp := inp) (slot := emitSlot c g ws) (by omega) hk ok h11 hlo Went.still h
    fun j u hj ok h1 h => emitSlot_exec ws h0 hb hj ok h1 h
  exact emit_finish hb this.1.ok this.2

/-- In bounds, and `Written`, from a buffer with any contents. -/
def Fills (c : Term 64 .cond) (g : Term 64 .word) (k : K) (b : ByteArray) : Prop := ∀ B, B.size = 8 * (b.size / 8) + 16 →
  let t := k.body.exec (inputBuf [.bytes b]) (begin3 b B)
  t.ok = true ∧ ∃ B', t.bufs = #[B'] ∧ Written (sent c g b (b.size / 8)) (b.size / 8) B'

/-- After `ends` and the start of variable 13. -/
theorem emit_begin {e : Nat} (he : 2 ^ e ≤ 8) (hb : b.size < 2 ^ 62) {B : ByteArray} (hB : B.size = 8 * (b.size / 8) + 16) (t : St)
    (ht : t = (set 13 (c64 16)).exec inp ((ends e).exec inp (begin3 b B))) : Marks b e t ∧ Went c g b 0 t := by
  obtain ⟨a, _, bu⟩ := ends_exec (inp := inp) (s := begin3 b B) he (by omega) rfl rfl
  have a' := a.same (Same.word _ (16#64) (i := 13) (by decide))
  rw [ht]
  exact ⟨a', ⟨B, bu, hB, fun _ h => absurd h (Nat.not_lt_zero _)⟩, get_setVar _ _ _, a'.v0⟩

theorem emitK_exec {name : String} (ws : List (Term 64 .word)) (s : St) : (emitK name c g ws).body.exec inp s = finish.exec inp
    ((slotsLoop (c64 0) (emitSlot c g ws)).exec inp ((set 13 (c64 16)).exec inp ((ends 0).exec inp s))) := rfl

theorem emit_base {name : String} (ws : List (Term 64 .word)) (hb : b.size < 2 ^ 62) : Fills c g (emitK name c g ws) b := by
  intro B hB t
  have e : t = _ := emitK_exec ws _
  generalize h0 : inputBuf [.bytes b] = inp at e
  have h0 : inp 0 = b := h0 ▸ rfl
  generalize ht : (set 13 (c64 16)).exec inp ((ends 0).exec inp (begin3 b B)) = u at e
  obtain ⟨a, w⟩ := emit_begin (inp := inp) (e := 0) (c := c) (g := g) (by decide) hb hB u ht.symm
  rw [e]
  exact emit_slots (b := b) ws (lo := c64 0) (k := 0) h0 hb (Nat.zero_le _) a.ok a.v11 rfl w

theorem Went.keep {i : Nat} {t : St} (h : Went c g b i s) (hB : t.bufs = s.bufs) (hv : ∀ i, t.vars.get (.i64, i) = s.vars.get (.i64, i)) :
    Went c g b i t := ⟨hB.symm ▸ h.bufs, (hv 13).trans h.v13, (hv 0).trans h.v0⟩

theorem Fixed.still {cs : List Nat} (a : BitVec 64) (h : Fixed cs b s) : Fixed cs b (s.setVar (.i64, 1) a) :=
  ⟨fun f p hp => (get_setVar_ne _ _ word_vec).trans (h.consts f p hp)⟩

theorem emit_blocks {e : Nat} (he : 2 ^ e ≤ 8) {cs : List Nat} {step : Nat → Stmt} (hs : Steps c g cs step) (h0 : inp 0 = b) (hb : b.size < 2 ^ 62)
    (a : Marks b e s) (h : Went c g b 0 s) (t : St)
    (ht : t = (blocksLoop e step).exec inp ((hoist 8 .i64 16 cs).exec inp s)) :
    t.ok = true ∧ (∀ j, 9 ≤ j → j ≤ 11 → t.vars.get (.i64, j) = s.vars.get (.i64, j)) ∧ Went c g b (8 * (b.size / 64)) t := by
  obtain ⟨h1, c1⟩ := hoist_above (inp := inp) (n := 8) (w := .i64) cs 16 s
  let s1 := (hoist 8 .i64 16 cs).exec inp s
  have same : Same s s1 := h1.same_vec
  have f2 : Fixed cs b s1 := ⟨c1⟩
  have g2 : Went c g b 0 s1 := h.keep h1.bufs fun i => h1.other fun e => Ty.noConfusion e
  have a2 := a.same same
  have := over_blocks (inp := inp) (step := step) (P := fun k t => Went c g b (8 * k) t ∧ Fixed cs b t) he (by omega) a2.ok a2.v9 a2.v10
    (fun k t a h => ⟨Went.still _ _ _ h.1, h.2.still a⟩) ⟨g2, f2⟩ fun j k t _ hk ok h1 h => hs h0 hb hk ok h1 h
  rw [ht]
  exact ⟨this.1.ok, fun j h h' => (this.1.vars j h h').trans (same.vars j (.inr ⟨h, h'⟩)), this.2.1⟩

/-- The body of `emitFast`. -/
def emitBody (c : Term 64 .cond) (g : Term 64 .word) (h : Shape) (step : Nat → Stmt) : Stmt :=
  block [ends h.e, set 13 (c64 16), hoist 8 .i64 16 h.consts, blocksLoop h.e step, slotsLoop (v64 10) (emitSlot c g h.words), finish]

theorem emitBody_exec (h : Shape) (step : Nat → Stmt) (s : St) : (emitBody c g h step).exec inp s = finish.exec inp
    ((slotsLoop (v64 10) (emitSlot c g h.words)).exec inp ((blocksLoop h.e step).exec inp ((hoist 8 .i64 16 h.consts).exec inp
      ((set 13 (c64 16)).exec inp ((ends h.e).exec inp s))))) := rfl

theorem emitBody_fills {h : Shape} {step : Nat → Stmt} (he : 2 ^ h.e ≤ 8) (hs : Steps c g h.consts step) (hb : b.size < 2 ^ 62) (h0 : inp 0 = b)
    {B : ByteArray} (hB : B.size = 8 * (b.size / 8) + 16) (t : St) (e : t = (emitBody c g h step).exec inp (begin3 b B)) :
    t.ok = true ∧ ∃ B', t.bufs = #[B'] ∧ Written (sent c g b (b.size / 8)) (b.size / 8) B' := by
  rw [emitBody_exec] at e
  generalize ht : (set 13 (c64 16)).exec inp ((ends h.e).exec inp (begin3 b B)) = u at e
  obtain ⟨a, w⟩ := emit_begin (inp := inp) (e := h.e) (c := c) (g := g) he hb hB u ht.symm
  generalize hu : (blocksLoop h.e step).exec inp ((hoist 8 .i64 16 h.consts).exec inp u) = u' at e
  obtain ⟨ok, vars, w2⟩ := emit_blocks (b := b) (inp := inp) he hs h0 hb a w u' hu.symm
  rw [e]
  exact emit_slots (b := b) h.words (lo := v64 10) (k := 8 * (b.size / 64)) h0 hb (by omega) ok
    ((vars 11 (by omega) (by omega)).trans a.v11) ((vars 10 (by omega) (by omega)).trans a.v10) w2

theorem emit_fast {name : String} {h : Shape} {k : K} (hk : emitFast name c g h = some k) :
    k.params = [.bytes] ∧ k.out = .into (bytesOfSlots + c64 16) ∧ ∀ {b : ByteArray}, b.size < 2 ^ 62 → Fills c g k b := by
  unfold emitFast at hk
  split at hk
  case isFalse => cases hk
  rename_i he
  obtain ⟨step, hs, e⟩ := Option.map_eq_some_iff.mp hk
  have hp : k.params = [.bytes] := e ▸ rfl
  have ho : k.out = .into (bytesOfSlots + c64 16) := e ▸ rfl
  have hbd : k.body = emitBody c g h step := e ▸ rfl
  refine ⟨hp, ho, fun {b} hb B hB => ?_⟩
  exact emitBody_fills he (emitStep_steps hs) hb rfl hB _ (by rw [hbd])

/-! ## The plan and its rule -/

/-- The condition as the kernel has it: of the slot, for elements of `n` bits, with divisions by constants as products. -/
def slotCond (n : Nat) (c : Term 64 .cond) : Term 64 .cond := (c.simp.thin (2 ^ n - 1)).after unslot

/-- The slot of the result: of the element `v` it is `2 v + 1`, and the last bit comes with `odd`. The slot of the element itself is there. -/
def slotWord (n : Nat) (g : Term 64 .word) : Term 64 .word :=
  match g.simp.thin (2 ^ n - 1) with
  | .x => .x
  | t => .bin .shl (t.after unslot) (.lit 1)

/-- Whether the version for one slot at a time may be worth it: maps with a short body. Measured (`test/time/time.py`): the ordinary code of
the others jumps over what it does not need. -/
def oneByOne (c : Term 64 .cond) (g : Term 64 .word) : Bool := c == .bool true && g.ops ≤ 8

/-- The plan for `emit c g` over elements of 32 bits, with the choices of `h`. -/
def emitPlan (name : String) (c : Term 64 .cond) (g : Term 64 .word) (h : Shape) : Plan where
  name := name
  guard := [⟨0, .ult, 0x4000000000000000⟩]
  base := emitK name (slotCond 32 c) (slotWord 32 g) h.words
  needs := if oneByOne (slotCond 32 c) (slotWord 32 g) then [.sse2, .cmov] else [.sse2, .cmov, .popcnt, .avx512f, .avx512dq]
  fast := (emitFast name (slotCond 32 c) (slotWord 32 g) h).map fun k => (k, [.sse2, .cmov, .popcnt, .avx512f, .avx512dq])
  anyStart := true
  moves := [(0, 24), (2, 8)]

/-- The result of the kernels: the buffer, `Written`. -/
def Wrote (c : Term 64 .cond) (g : Term 64 .word) (xs : List Arg) (r : Res) : Prop :=
  ∃ b B, xs = [.bytes b] ∧ r = .buf B ∧ Written (sent c g b (b.size / 8)) (b.size / 8) B

theorem Fills.meets {k : K} {e : Exp .i64} (f : Fills c g k b) (hb : b.size < 2 ^ 62) (hs : k.start [.bytes b] = filterBase.start [.bytes b])
    (ho : k.out = .into e) : Meets true k [.bytes b] (Wrote c g [.bytes b]) := by
  rw [start_eq hb] at hs
  obtain ⟨o, B, h, w⟩ := f _ (size_zeros _)
  have r : k.run [.bytes b] = k.body.exec (inputBuf [.bytes b]) (begin3 b (zeros (8 * (b.size / 8) + 16))) := by rw [K.run, hs]
  refine ⟨(congrArg St.ok r).trans o, ?_, fun _ B hB => ?_⟩
  · rw [K.denote, ho, r, h]; exact ⟨b, B, rfl, rfl, w⟩
  · rw [hs] at hB ⊢
    obtain ⟨o, B', h, w⟩ := f B (hB.trans (size_zeros _))
    exact ⟨o, b, B', rfl, congrArg (fun a : Bufs => Res.buf (a.get 0)) h, w⟩

def emitRule (name : String) (c : Term 64 .cond) (g : Term 64 .word) (h : Shape) : Rule where
  toPlan := emitPlan name c g h
  post := Wrote (slotCond 32 c) (slotWord 32 g)
  meets ht hg := by
    obtain ⟨b, rfl, hb⟩ := one_array ht hg
    exact (emit_base _ hb).meets hb rfl rfl
  same k fs hk := by
    obtain ⟨k', hk', e⟩ := Option.map_eq_some_iff.mp hk
    cases e
    obtain ⟨hp, ho, hf⟩ := emit_fast hk'
    refine ⟨hp, ho, fun ht hg => ?_⟩
    obtain ⟨b, rfl, hb⟩ := one_array ht hg
    exact (hf hb).meets hb (by unfold K.start; rw [hp, ho]; rfl) ho

end Entry
