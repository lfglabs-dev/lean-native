import Entry.Slots

/-!
# What the two kernels for `x % 3 == 0` compute

`base_any` and `fast_any`: for every byte array below 2^62 bytes, and all start contents of the output buffer, they stay in
bounds and end as `Filtered` says.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower.Programs

/-! ## What they compute -/

/-- The slots kept of the first `i`. -/
def kept (b : ByteArray) (i : Nat) : List (BitVec 64) := (slotsOf b i).filter test3

theorem kept_length (b : ByteArray) (i : Nat) : (kept b i).length ≤ i := by
  simpa [kept, slotsOf] using List.length_filter_le test3 (slotsOf b i)

theorem kept_succ (b : ByteArray) (i : Nat) :
    kept b (i + 1) = kept b i ++ if test3 (slotAt b i) then [slotAt b i] else [] := by
  rw [kept, slotsOf_succ, List.filter_append, List.filter_cons, List.filter_nil]; rfl

/-- The output buffer at the end: the number of the slots kept, the number of the slots of the input, the slots kept. -/
structure Filtered (b B : ByteArray) : Prop where
  size : B.size = 8 * (b.size / 8) + 16
  count : readLE B 0 8 = (kept b (b.size / 8)).length
  room : readLE B 8 8 = b.size / 8
  slots : Has B (kept b (b.size / 8))

variable {b : ByteArray} {inp : Nat → ByteArray} {s : St}

theorem get_setVar_ne (s : St) {v u : Var} (a : v.1.Val) (h : u ≠ v) : (s.setVar v a).vars.get u = s.vars.get u :=
  Env.get_set_ne _ _ h

theorem get_setVar (s : St) (v : Var) (a : v.1.Val) : (s.setVar v a).vars.get v = a := Env.get_set_same _ _ _

/-! ### Statements -/

theorem small {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem at_ {e : Exp .i64} {n : Nat} (h : e.eval s.vars = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (e.eval s.vars).toNat = n := (congrArg BitVec.toNat h).trans (small hn)

theorem load_exec {x j o : Nat} {off : Exp .i64} (h0 : inp j = b) (ho : off.eval s.vars = BitVec.ofNat 64 (8 * o))
    (hs : 8 * o + 8 ≤ b.size) (hl : 8 * o < 2 ^ 64) (hk : s.ok = true) :
    (Stmt.load .i64 x (.inp j) off).exec inp s = s.setVar (.int .i64, x) (slotAt b o) := by
  have : s.need (decide ((off.eval s.vars).toNat + 8 ≤ b.size)) = s := by
    rw [at_ ho hl, decide_eq_true hs]
    cases s; simp only [St.need, Bool.and_true]
  show (s.need (decide ((off.eval s.vars).toNat + 8 ≤ (inp j).size))).setVar (.int .i64, x)
    (BitVec.ofNat 64 (readLE (inp j) (off.eval s.vars).toNat 8)) = _
  rw [h0, this, at_ ho hl]; rfl

theorem store_exec {w : IntWidth} {off : Exp .i64} {e : Exp w} {B : ByteArray} {o : Nat} (hB : s.bufs = #[B])
    (ho : off.eval s.vars = BitVec.ofNat 64 o) (hl : o < 2 ^ 64) (hs : o + w.byteSize ≤ B.size) :
    (Stmt.store w 0 off e).exec inp s = { s with bufs := #[writeLE B o w.byteSize (e.eval s.vars).toNat] } := by
  simp only [Stmt.exec, at_ ho hl, hB, show Bufs.get #[B] 0 = B from rfl, hs, ite_true]
  rfl

/-- The eight slots from slot `o` on. -/
def lanes (b : ByteArray) (o : Nat) : Vector (BitVec 64) 8 := Vector.ofFn fun i => slotAt b (o + i)

theorem vload_exec {x j o : Nat} {off : Exp .i64} (h0 : inp j = b) (ho : off.eval s.vars = BitVec.ofNat 64 (8 * o))
    (hs : 8 * o + 64 ≤ b.size) (hl : 8 * o < 2 ^ 64) (hk : s.ok = true) :
    (Stmt.vload 8 .i64 x (.inp j) off).exec inp s = s.setVar (.vec 8 .i64, x) (lanes b o) := by
  have : s.need (decide ((off.eval s.vars).toNat + 8 * 8 ≤ b.size) && laneOk 8 .i64) = s := by
    rw [at_ ho hl, decide_eq_true hs, show laneOk 8 .i64 = true from by decide]
    cases s; simp only [St.need, Bool.and_true]
  show (s.need (decide ((off.eval s.vars).toNat + 8 * 8 ≤ (inp j).size) && laneOk 8 .i64)).setVar (.vec 8 .i64, x)
    (Vector.ofFn fun i : Fin 8 => BitVec.ofNat 64 (readLE (inp j) ((off.eval s.vars).toNat + i * 8) 8)) = _
  rw [h0, this, at_ ho hl]
  refine congrArg (s.setVar (.vec 8 .i64, x)) (congrArg Vector.ofFn (funext fun i => ?_))
  rw [slotAt, Nat.mul_add, Nat.mul_comm i.val 8]

theorem vstore_exec {off : Exp .i64} {e : VExp 8 .i64} {B : ByteArray} {o : Nat} (hB : s.bufs = #[B])
    (ho : off.eval s.vars = BitVec.ofNat 64 o) (hl : o < 2 ^ 64) (hs : o + 64 ≤ B.size) :
    (Stmt.vstore 8 .i64 0 off e).exec inp s =
      { s with bufs := #[writeWords B o 8 ((e.eval s.vars).toList.map BitVec.toNat)] } := by
  have : (decide (o + 8 * IntWidth.i64.byteSize ≤ B.size) && laneOk 8 .i64) = true := by
    rw [show laneOk 8 .i64 = true from by decide, Bool.and_true]; exact decide_eq_true hs
  simp only [Stmt.exec, at_ ho hl, hB, show Bufs.get #[B] 0 = B from rfl, this, ite_true]
  rfl

/-- A loop from `lo` for `n` rounds. -/
theorem for_exec {x : Nat} {lo hi step : Exp .i64} {body : Stmt} {l n d : Nat} (hlo : lo.eval s.vars = BitVec.ofNat 64 l)
    (hhi : hi.eval s.vars = BitVec.ofNat 64 (l + n * d)) (hst : step.eval s.vars = BitVec.ofNat 64 d) (hd : 0 < d)
    (hb : l + n * d + d < 2 ^ 64) (hk : s.ok = true) :
    (Stmt.for_ x lo hi step body).exec inp s =
      (loop (fun i t => body.exec inp (t.setVar (.i64, x) (BitVec.ofNat 64 i))) d n l s).setVar (.i64, x)
        (s.vars.get (.i64, x)) := by
  have : s.need (decide (d ≠ 0 ∧ l + n * d + d ≤ 2 ^ 64)) = s := by
    rw [decide_eq_true ⟨by omega, by omega⟩]
    cases s; simp only [St.need, Bool.and_true]
  simp only [Stmt.exec, at_ hlo (by omega), at_ hhi (by omega), at_ hst (by omega), trip_mul hd l n, this]

/-! ### One slot -/

/-- After `i` slots. Variable 12 is free. -/
structure Inv (b : ByteArray) (i : Nat) (s : St) : Prop where
  ok : s.ok = true
  bufs : ∃ B, s.bufs = #[B] ∧ B.size = 8 * (b.size / 8) + 16 ∧ Has B (kept b i)
  v13 : s.vars.get (.i64, 13) = BitVec.ofNat 64 (16 + 8 * (kept b i).length)
  v11 : s.vars.get (.i64, 11) = BitVec.ofNat 64 (8 * (b.size / 8))
  v0 : s.vars.get (.i64, 0) = BitVec.ofNat 64 b.size

/-- What only the loop over blocks needs. -/
structure Consts (b : ByteArray) (s : St) : Prop where
  v10 : s.vars.get (.i64, 10) = BitVec.ofNat 64 (64 * (b.size / 64))
  m1 : s.vars.get (.vec 8 .i64, 1) = Vector.replicate 8 inv3
  m2 : s.vars.get (.vec 8 .i64, 2) = Vector.replicate 8 max3

/-- Variables that the invariant does not name. -/
theorem Inv.keep {i : Nat} (h : Inv b i s) (v : Var) (a : v.1.Val) (h13 : (.i64, 13) ≠ v) (h11 : (.i64, 11) ≠ v)
    (h0 : (.i64, 0) ≠ v) : Inv b i (s.setVar v a) :=
  ⟨h.ok, h.bufs, (get_setVar_ne _ _ h13).trans h.v13, (get_setVar_ne _ _ h11).trans h.v11, (get_setVar_ne _ _ h0).trans h.v0⟩

theorem Inv.set12 {i : Nat} (h : Inv b i s) (a : BitVec 64) : Inv b i (s.setVar (.i64, 12) a) :=
  h.keep _ _ (by decide) (by decide) (by decide)

theorem Consts.set12 (h : Consts b s) (a : BitVec 64) : Consts b (s.setVar (.i64, 12) a) :=
  ⟨(get_setVar_ne _ _ (by decide)).trans h.v10, (get_setVar_ne _ _ (by decide)).trans h.m1,
    (get_setVar_ne _ _ (by decide)).trans h.m2⟩

theorem sel_eval {env : Env} {w : IntWidth} {c : Exp .i1} {x y : Exp w} {t : Bool} (h : c.eval env = BitVec.ofBool t) :
    (Exp.sel c x y).eval env = if t then x.eval env else y.eval env := by
  simp only [Exp.eval, h]; cases t <;> rfl

theorem slotStep_inv (h0 : inp 0 = b) (hb : b.size < 2 ^ 62) {i : Nat} (hi : i < b.size / 8) (h : Inv b i s)
    (h12 : s.vars.get (.i64, 12) = BitVec.ofNat 64 (8 * i)) : Inv b (i + 1) (slotStep.exec inp s) := by
  have hl := kept_length b i
  obtain ⟨B, hB, hz, hh⟩ := h.bufs
  let s1 := s.setVar (.int .i64, 20) (slotAt b i)
  have x1 : (Stmt.load .i64 20 (.inp 0) (v64 12)).exec inp s = s1 := load_exec h0 h12 (by omega) (by omega) h.ok
  have g20 : s1.vars.get (.int .i64, 20) = slotAt b i := get_setVar _ _ _
  have g13 : s1.vars.get (.i64, 13) = BitVec.ofNat 64 (16 + 8 * (kept b i).length) :=
    (get_setVar_ne _ _ (by decide)).trans h.v13
  have hc : testExp.eval s1.vars = BitVec.ofBool (test3 (slotAt b i)) := by rw [← g20]; rfl
  let B' := writeLE B (16 + 8 * (kept b i).length) 8 (slotAt b i).toNat
  let s2 := { s1 with bufs := #[B'] }
  have x2 : (Stmt.store .i64 0 (v64 13) (v64 20)).exec inp s1 = s2 := by
    rw [store_exec (w := .i64) (off := v64 13) (s := s1) (o := 16 + 8 * (kept b i).length) hB g13 (by omega)
      (by rw [hz]; show _ + 8 ≤ _; omega)]
    rw [show (v64 20).eval s1.vars = slotAt b i from g20]; rfl
  let s3 := s2.setVar (.i64, 13) (BitVec.ofNat 64 (16 + 8 * (kept b (i + 1)).length))
  have x3 : (set 13 (v64 13 + .sel testExp (c64 8) (c64 0))).exec inp s2 = s3 := by
    show s2.setVar (.i64, 13) (BinOp.add.eval (n := 64) (s1.vars.get (.i64, 13)) ((Exp.sel testExp (c64 8) (c64 0)).eval s1.vars)) = s3
    rw [sel_eval hc, g13]
    refine congrArg _ ?_
    rw [kept_succ]
    cases test3 (slotAt b i)
    · rw [List.length_append]; exact (BitVec.ofNat_add _ 0).symm
    · rw [List.length_append]; exact (BitVec.ofNat_add _ 8).symm
  have : slotStep.exec inp s = s3 := by
    show Stmt.exec inp (set 13 _) (Stmt.exec inp (.store ..) (Stmt.exec inp (.load ..) s)) = s3
    rw [x1, x2, x3]
  rw [this]
  refine ⟨h.ok, ⟨B', rfl, (size_writeLE ..).trans hz, ?_⟩, get_setVar _ _ _,
    (get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans h.v11),
    (get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans h.v0)⟩
  rw [kept_succ]
  cases test3 (slotAt b i)
  · exact hh.append [] [slotAt b i] (by rw [hz]; show 16 + 8 * (_ + 1) ≤ _; omega)
  · exact hh.append [slotAt b i] [] (by rw [hz]; show 16 + 8 * (_ + 1) ≤ _; omega)

/-! ### Eight slots -/

theorem kept_block (b : ByteArray) (i n : Nat) : kept b (i + n) =
    kept b i ++ ((List.finRange n).map fun j : Fin n => slotAt b (i + j)).filter test3 := by
  have e : ((List.finRange n).map fun j : Fin n => slotAt b (i + j)) = (List.range n).map fun j => slotAt b (i + j) := by
    apply List.ext_getElem <;> simp
  rw [kept, slotsOf, List.range_add, List.map_append, List.filter_append, List.map_map, e]; rfl

/-- 1 in the lanes of the mask, else 0. -/
def ones (m : Vector (BitVec 1) 8) : Vector (BitVec 64) 8 :=
  Vector.ofFn fun i => if CmpOp.ne.eval m[i] (Vector.replicate 8 0#1)[i] then (Vector.replicate 8 1#64)[i]
    else (Vector.replicate 8 0#64)[i]

/-- What `turn d` does. -/
def turned (d : Nat) (c : Vector (BitVec 64) 8) : Vector (BitVec 64) 8 :=
  Vector.zipWith (VBin.eval .add) c
    (Vector.ofFn fun i => (c ++ c).toArray.getD (maskAt ((List.range 8).map fun i => (i + d) % 8) 8 i) 0)

theorem turned_get (d : Nat) (c : Vector (BitVec 64) 8) (i : Nat) (hi : i < 8) :
    (turned d c)[i] = c[i] + c[(i + d) % 8]'(Nat.mod_lt _ (by decide)) := by
  have hm : maskAt ((List.range 8).map fun i => (i + d) % 8) 8 i = (i + d) % 8 := by
    rw [maskAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    exact Nat.mod_eq_of_lt (by show (i + d) % 8 < 16; omega)
  have hl : (i + d) % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [turned, Vector.getElem_zipWith, Vector.getElem_ofFn, hm]
  refine congrArg (c[i] + ·) ?_
  rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_append_left hl, Vector.getElem?_eq_getElem hl]; rfl

theorem ones_get (p : Fin 8 → Bool) (i : Nat) (hi : i < 8) :
    (ones (Vector.ofFn fun i => BitVec.ofBool (p i)))[i] = BitVec.ofNat 64 (p ⟨i, hi⟩).toNat := by
  simp only [ones, Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_replicate]
  cases p ⟨i, hi⟩ <;> rfl

theorem filter_cons_length {α : Type} (p : α → Bool) (x : α) (l : List α) :
    ((x :: l).filter p).length = (p x).toNat + (l.filter p).length := by
  rw [List.filter_cons]
  cases p x
  · exact (Nat.zero_add _).symm
  · exact Nat.add_comm _ _

/-- After the turns by 4, 2 and 1, lane 0 is the sum of all lanes. -/
theorem count_lanes (p : BitVec 64 → Bool) (f : Fin 8 → BitVec 64) :
    (turned 1 (turned 2 (turned 4 (ones (Vector.ofFn fun i => BitVec.ofBool (p (f i))))))).toArray.getD 0 0 =
      BitVec.ofNat 64 (((List.finRange 8).map f).filter p).length := by
  have e : (List.finRange 8).map f = [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] := rfl
  have g : ∀ v : Vector (BitVec 64) 8, v.toArray.getD 0 0 = v[0] := fun v => by
    rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_eq_getElem (by decide)]; rfl
  rw [g, e]
  simp only [filter_cons_length, List.filter_nil, List.length_nil, turned_get, ones_get, Nat.reduceAdd, Nat.reduceMod,
    ← BitVec.ofNat_add]
  refine congrArg _ ?_
  show _ = (p (f ⟨0, _⟩)).toNat + ((p (f ⟨1, _⟩)).toNat + ((p (f ⟨2, _⟩)).toNat + ((p (f ⟨3, _⟩)).toNat +
    ((p (f ⟨4, _⟩)).toNat + ((p (f ⟨5, _⟩)).toNat + ((p (f ⟨6, _⟩)).toNat + ((p (f ⟨7, _⟩)).toNat + 0)))))))
  omega

/-! The expressions of a block, for any variables. -/

theorem mask_eval {env : Env} {f : Fin 8 → BitVec 64} (g0 : env.get (.vec 8 .i64, 0) = Vector.ofFn f)
    (g1 : env.get (.vec 8 .i64, 1) = Vector.replicate 8 inv3) (g2 : env.get (.vec 8 .i64, 2) = Vector.replicate 8 max3) :
    maskExp.eval env = Vector.ofFn fun i => BitVec.ofBool (test3 (f i)) := by
  have e : ∀ x : BitVec 64, (if test3 x then 1#1 else 0#1) = BitVec.ofBool (test3 x) := fun x => by cases test3 x <;> rfl
  have : maskExp.eval env = Vector.ofFn fun i : Fin 8 =>
        if CmpOp.ule.eval (Vector.zipWith (VBin.eval .mul) (Vector.zipWith (VBin.eval .lshr) (Vector.ofFn f)
          (Vector.replicate 8 1#64)) (Vector.replicate 8 inv3))[i]
          (Vector.replicate 8 max3)[i] then (Vector.replicate 8 1#1)[i] else (Vector.replicate 8 0#1)[i] := by
    rw [← g0, ← g1, ← g2]; rfl
  rw [this]
  refine congrArg Vector.ofFn (funext fun i => ?_)
  simp only [Fin.getElem_fin, Vector.getElem_zipWith, Vector.getElem_replicate, Vector.getElem_ofFn]
  exact e _

theorem compress_eval {env : Env} {w : Vector (BitVec 64) 8} {m : Vector (BitVec 1) 8}
    (g0 : env.get (.vec 8 .i64, 0) = w) (gm : env.get (.vec 8 .i1, 0) = m) :
    (VExp.compress (.var 0) (.var 0) : VExp 8 .i64).eval env = pack m w := by
  rw [← g0, ← gm]; rfl

theorem next_eval {env : Env} {a n : BitVec 64} (g13 : env.get (.i64, 13) = a) (g20 : env.get (.i64, 20) = n) :
    (v64 13 + .bin .shl (v64 20) (c64 3) : Exp .i64).eval env = a + n <<< 3 := by
  rw [← g13, ← g20]; rfl

theorem next_free {k n : Nat} :
    BitVec.ofNat 64 (16 + 8 * k) + BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (16 + 8 * (k + n)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem turn_exec {d : Nat} {c : Vector (BitVec 64) 8} (h : s.vars.get (.vec 8 .i64, 3) = c) :
    (turn d).exec inp s = s.setVar (.vec 8 .i64, 3) (turned d c) := by
  rw [← h]; rfl

theorem blockStep_inv (h0 : inp 0 = b) (hb : b.size < 2 ^ 62) {i : Nat} (hi : i + 8 ≤ b.size / 8) (h : Inv b i s)
    (hc : Consts b s) (h12 : s.vars.get (.i64, 12) = BitVec.ofNat 64 (8 * i)) :
    Inv b (i + 8) (blockStep.exec inp s) ∧ Consts b (blockStep.exec inp s) := by
  have hl := kept_length b i
  obtain ⟨B, hB, hz, hh⟩ := h.bufs
  let f : Fin 8 → BitVec 64 := fun j => slotAt b (i + j)
  let w : Vector (BitVec 64) 8 := Vector.ofFn f
  let m : Vector (BitVec 1) 8 := Vector.ofFn fun j => BitVec.ofBool (test3 (f j))
  let ks := ((List.finRange 8).map f).filter test3
  have hkl : ks.length ≤ 8 := List.length_filter_le _ _
  have hkb : kept b (i + 8) = kept b i ++ ks := kept_block b i 8
  let s1 := s.setVar (.vec 8 .i64, 0) w
  have x1 : (Stmt.vload 8 .i64 0 (.inp 0) (v64 12)).exec inp s = s1 := vload_exec h0 h12 (by omega) (by omega) h.ok
  let s2 := s1.setVar (.vec 8 .i1, 0) m
  have x2 : (Stmt.vset 8 .i1 0 maskExp).exec inp s1 = s2 := by
    have g0 : s1.vars.get (.vec 8 .i64, 0) = w := get_setVar _ _ _
    have g1 : s1.vars.get (.vec 8 .i64, 1) = Vector.replicate 8 inv3 := (get_setVar_ne _ _ (by decide)).trans hc.m1
    have g2 : s1.vars.get (.vec 8 .i64, 2) = Vector.replicate 8 max3 := (get_setVar_ne _ _ (by decide)).trans hc.m2
    exact congrArg (s1.setVar (.vec 8 .i1, 0)) (mask_eval g0 g1 g2)
  have g0 : s2.vars.get (.vec 8 .i64, 0) = w := (get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _)
  have gm : s2.vars.get (.vec 8 .i1, 0) = m := get_setVar _ _ _
  have g13 : s2.vars.get (.i64, 13) = BitVec.ofNat 64 (16 + 8 * (kept b i).length) :=
    (get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans h.v13)
  obtain ⟨z, hz'⟩ := pack_lanes m w
  rw [show keptLanes m w = ks from keptLanes_filter test3 f] at hz'
  have hlen : (ks ++ List.replicate z 0).length = 8 := by rw [← hz']; simp
  let B' := writeWords B (16 + 8 * (kept b i).length) 8 ((ks ++ List.replicate z 0).map BitVec.toNat)
  let s3 := { s2 with bufs := #[B'] }
  have x3 : (Stmt.vstore 8 .i64 0 (v64 13) (.compress (.var 0) (.var 0))).exec inp s2 = s3 := by
    rw [vstore_exec (off := v64 13) (s := s2) (o := 16 + 8 * (kept b i).length) hB g13 (by omega) (by rw [hz]; omega)]
    have : ((VExp.compress (.var 0) (.var 0) : VExp 8 .i64).eval s2.vars).toList.map BitVec.toNat =
        (ks ++ List.replicate z 0).map BitVec.toNat := by
      rw [← hz', compress_eval g0 gm]; rfl
    exact congrArg (fun B => { s2 with bufs := #[B] }) (congrArg (writeWords _ _ 8) this)
  let s4 := s3.setVar (.vec 8 .i64, 3) (ones m)
  have x4 : (Stmt.vset 8 .i64 3 (.sel .ne (.var 0 : VExp 8 .i1) (.splat (.lit 0#1)) (.splat (.lit 1#64))
      (.splat (.lit 0#64)))).exec inp s3 = s4 := by
    show s3.setVar (.vec 8 .i64, 3) (ones (s2.vars.get (.vec 8 .i1, 0))) = _
    rw [gm]
  let c5 := turned 4 (ones m)
  let c6 := turned 2 c5
  let s5 := s4.setVar (.vec 8 .i64, 3) c5
  have x5 : (turn 4).exec inp s4 = s5 := turn_exec (get_setVar _ _ _)
  let s6 := s5.setVar (.vec 8 .i64, 3) c6
  have x6 : (turn 2).exec inp s5 = s6 := turn_exec (get_setVar _ _ _)
  let s8 := s6.setVar (.vec 8 .i64, 3) (turned 1 c6)
  have x8 : (turn 1).exec inp s6 = s8 := turn_exec (get_setVar _ _ _)
  let s9 := s8.setVar (.int .i64, 20) (BitVec.ofNat 64 ks.length)
  have x9 : (Stmt.lane 8 .i64 20 (.var 3) 0).exec inp s8 = s9 := by
    show s8.setVar (.int .i64, 20) ((show Vector (BitVec 64) 8 from s8.vars.get (.vec 8 .i64, 3)).toArray.getD 0 0) = _
    rw [show s8.vars.get (.vec 8 .i64, 3) = turned 1 c6 from get_setVar _ _ _]
    exact congrArg (s8.setVar (.int .i64, 20)) (count_lanes test3 f)
  have keep : ∀ v : Var, v ≠ (.int .i64, 20) → v ≠ (.vec 8 .i64, 3) → v ≠ (.vec 8 .i1, 0) → v ≠ (.vec 8 .i64, 0) →
      s9.vars.get v = s.vars.get v := fun v h1 h2 h3 h4 =>
    (get_setVar_ne _ _ h1).trans ((get_setVar_ne _ _ h2).trans ((get_setVar_ne _ _ h2).trans ((get_setVar_ne _ _ h2).trans
      ((get_setVar_ne _ _ h2).trans ((get_setVar_ne _ _ h3).trans (get_setVar_ne _ _ h4))))))
  let u := s9.setVar (.i64, 13) (BitVec.ofNat 64 (16 + 8 * (kept b (i + 8)).length))
  have x10 : (set 13 (v64 13 + .bin .shl (v64 20) (c64 3))).exec inp s9 = u := by
    have g : s9.vars.get (.i64, 13) = BitVec.ofNat 64 (16 + 8 * (kept b i).length) :=
      (keep _ (by decide) (by decide) (by decide) (by decide)).trans h.v13
    have g' : s9.vars.get (.i64, 20) = BitVec.ofNat 64 ks.length := get_setVar _ _ _
    exact congrArg (s9.setVar (.i64, 13)) ((next_eval g g').trans (next_free.trans
      (by rw [hkb, List.length_append])))
  have : blockStep.exec inp s = u := by
    show Stmt.exec inp (set 13 _) (Stmt.exec inp (.lane ..) (Stmt.exec inp (turn 1) (Stmt.exec inp (turn 2)
      (Stmt.exec inp (turn 4) (Stmt.exec inp (.vset ..) (Stmt.exec inp (.vstore ..)
        (Stmt.exec inp (.vset ..) (Stmt.exec inp (.vload ..) s)))))))) = u
    rw [x1, x2, x3, x4, x5, x6, x8, x9, x10]
  rw [this]
  have keep' : ∀ v : Var, v ≠ (.i64, 13) → v ≠ (.int .i64, 20) → v ≠ (.vec 8 .i64, 3) → v ≠ (.vec 8 .i1, 0) →
      v ≠ (.vec 8 .i64, 0) → u.vars.get v = s.vars.get v := fun v h1 h2 h3 h4 h5 =>
    (get_setVar_ne _ _ h1).trans (keep v h2 h3 h4 h5)
  refine ⟨⟨h.ok, ⟨B', rfl, (size_writeWords ..).trans hz, ?_⟩, get_setVar _ _ _,
      (keep' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.v11,
      (keep' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.v0⟩,
    (keep' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.v10,
    (keep' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.m1,
    (keep' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.m2⟩
  rw [hkb]
  exact hh.append ks _ (by rw [hz, hlen]; omega)

/-! ### The programs -/

/-- The loop over the slots from slot `k` on. -/
theorem slots_loop (h0 : inp 0 = b) (hb : b.size < 2 ^ 62) {lo : Exp .i64} {k : Nat} (hk : k ≤ b.size / 8)
    (hlo : lo.eval s.vars = BitVec.ofNat 64 (8 * k)) (h : Inv b k s) :
    Inv b (b.size / 8) ((Stmt.for_ 12 lo (v64 11) (c64 8) slotStep).exec inp s) := by
  rw [for_exec (hi := v64 11) (l := 8 * k) (n := b.size / 8 - k) (d := 8) hlo
    (h.v11.trans (by congr 1; omega)) rfl (by omega) (by omega) h.ok]
  refine Inv.set12 ?_ _
  have := loop_inv (f := fun i t => slotStep.exec inp (t.setVar (.i64, 12) (BitVec.ofNat 64 i))) (d := 8) (Inv b)
    (b.size / 8 - k) (8 * k) s k h fun j t hj ht =>
      slotStep_inv h0 hb (by omega) (ht.set12 _) ((get_setVar _ _ _).trans (by congr 1; omega))
  rwa [show k + (b.size / 8 - k) = b.size / 8 by omega] at this

/-- The loop over blocks of eight slots. -/
theorem blocks_loop (h0 : inp 0 = b) (hb : b.size < 2 ^ 62) (h : Inv b 0 s) (hc : Consts b s) :
    let u := (Stmt.for_ 12 (c64 0) (v64 10) (c64 64) blockStep).exec inp s
    Inv b (8 * (b.size / 64)) u ∧ Consts b u := by
  intro u
  have hu : u = _ := for_exec (hi := v64 10) (l := 0) (n := b.size / 64) (d := 64) rfl
    (hc.v10.trans (by congr 1; omega)) rfl (by omega) (by omega) h.ok
  rw [hu]
  have := loop_inv (f := fun i t => blockStep.exec inp (t.setVar (.i64, 12) (BitVec.ofNat 64 i))) (d := 64)
    (fun j t => Inv b (8 * j) t ∧ Consts b t) (b.size / 64) 0 s 0 ⟨h, hc⟩ fun j t hj ht =>
      blockStep_inv (i := 8 * (0 + j)) h0 hb (by omega) (ht.1.set12 _) (ht.2.set12 _)
        ((get_setVar _ _ _).trans (by congr 1; omega))
  rw [Nat.zero_add] at this
  exact ⟨this.1.set12 _, this.2.set12 _⟩

theorem finish_run (hb : b.size < 2 ^ 62) (h : Inv b (b.size / 8) s) :
    (finish.exec inp s).ok = true ∧ ∃ B, (finish.exec inp s).bufs = #[B] ∧ Filtered b B := by
  have hl := kept_length b (b.size / 8)
  obtain ⟨B, hB, hz, hh⟩ := h.bufs
  have e1 : ((lshr (v64 13 + .lit (-16#64)) 3).eval s.vars).toNat = (kept b (b.size / 8)).length := by
    show (((show BitVec 64 from s.vars.get (.i64, 13)) + (-16#64)) >>> 3).toNat = _
    rw [h.v13, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      show (-16#64).toNat = 2 ^ 64 - 16 from rfl]
    omega
  let B1 := writeLE B 0 8 (kept b (b.size / 8)).length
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
  refine ⟨h.ok, _, rfl, (size_writeLE ..).trans (z1.trans hz), ?_, ?_, (hh.write (by omega)).write (by omega)⟩
  · rw [readLE_congr 8 fun j h1 h2 => getB_writeLE_out 8 _ _ _ j (by omega), readLE_writeLE _ _ _ _ (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [readLE_writeLE _ _ _ _ (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

theorem size_slots (hb : b.size < 2 ^ 62) : (BitVec.ofNat 64 b.size >>> 3) <<< 3 = BitVec.ofNat 64 (8 * (b.size / 8)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem size_blocks (hb : b.size < 2 ^ 62) : (BitVec.ofNat 64 b.size >>> 6) <<< 6 = BitVec.ofNat 64 (64 * (b.size / 64)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- The state before the body, for both programs, with the buffer `B`. -/
def begin3 (b B : ByteArray) : St := { vars := [⟨(.i64, 0), BitVec.ofNat 64 b.size⟩], bufs := #[B] }

theorem start_eq (hb : b.size < 2 ^ 62) : filterBase.start [.bytes b] = begin3 b (zeros (8 * (b.size / 8) + 16)) := by
  have : filterBase.start [.bytes b] = St.lend { vars := [⟨(.i64, 0), BitVec.ofNat 64 b.size⟩] } 0 (8 * (b.size / 8) + 16) := by
    show St.lend _ 0 ((BitVec.ofNat 64 b.size >>> 3) <<< 3 + 16#64).toNat = _
    rw [size_slots hb, ← BitVec.ofNat_add, small (by omega)]; rfl
  rw [this, St.lend, decide_eq_true (show 8 * (b.size / 8) + 16 < 2 ^ 63 by omega)]; rfl

/-- After the first two statements. -/
theorem start_inv (hb : b.size < 2 ^ 62) {B : ByteArray} (hB : B.size = 8 * (b.size / 8) + 16) :
    Inv b 0 ((set 13 (c64 16)).exec inp ((set 11 bytesOfSlots).exec inp (begin3 b B))) :=
  ⟨rfl, ⟨B, rfl, hB, fun _ h => absurd h (Nat.not_lt_zero _)⟩, get_setVar _ _ _,
    (get_setVar_ne _ _ (by decide)).trans ((get_setVar _ _ _).trans (size_slots hb)),
    (get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans rfl)⟩

/-- In bounds, and `Filtered`, from a buffer with any contents. -/
def Good (k : K) (b : ByteArray) : Prop := ∀ B, B.size = 8 * (b.size / 8) + 16 →
  let t := k.body.exec (inputBuf [.bytes b]) (begin3 b B)
  t.ok = true ∧ ∃ B', t.bufs = #[B'] ∧ Filtered b B'

theorem base_any (hb : b.size < 2 ^ 62) : Good filterBase b := fun _ hB =>
  finish_run hb (slots_loop (inp := inputBuf [.bytes b]) (lo := c64 0) (k := 0) rfl hb (Nat.zero_le _) rfl (start_inv hb hB))

theorem fast_any (hb : b.size < 2 ^ 62) : Good filterFast b := by
  intro B hB
  have h0 : inputBuf [.bytes b] 0 = b := rfl
  let s1 := (set 13 (c64 16)).exec (inputBuf [.bytes b]) ((set 11 bytesOfSlots).exec (inputBuf [.bytes b]) (begin3 b B))
  have i1 : Inv b 0 s1 := start_inv hb hB
  let s2 := s1.setVar (.i64, 10) (BitVec.ofNat 64 (64 * (b.size / 64)))
  have x2 : (set 10 (.bin .shl (lshr (v64 0) 6) (c64 6))).exec (inputBuf [.bytes b]) s1 = s2 := by
    show s1.setVar (.i64, 10) (((show BitVec 64 from s1.vars.get (.i64, 0)) >>> 6) <<< 6) = _
    rw [i1.v0, size_blocks hb]
  let s3 := s2.setVar (.vec 8 .i64, 1) (Vector.replicate 8 inv3)
  let s4 := s3.setVar (.vec 8 .i64, 2) (Vector.replicate 8 max3)
  have i4 : Inv b 0 s4 := ((i1.keep _ _ (by decide) (by decide) (by decide)).keep _ _ (by decide) (by decide) (by decide)).keep _ _
    (by decide) (by decide) (by decide)
  have c4 : Consts b s4 := ⟨(get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _)),
    (get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _), get_setVar _ _ _⟩
  have h := blocks_loop (inp := inputBuf [.bytes b]) h0 hb i4 c4
  have h := finish_run (inp := inputBuf [.bytes b]) hb
    (slots_loop (lo := v64 10) (k := 8 * (b.size / 64)) h0 hb (by omega) (h.2.v10.trans (by congr 1; omega)) h.1)
  have e : filterFast.body.exec (inputBuf [.bytes b]) (begin3 b B) = finish.exec (inputBuf [.bytes b])
      ((Stmt.for_ 12 (v64 10) (v64 11) (c64 8) slotStep).exec (inputBuf [.bytes b])
        ((Stmt.for_ 12 (c64 0) (v64 10) (c64 64) blockStep).exec (inputBuf [.bytes b]) s4)) := by
    show finish.exec (inputBuf [.bytes b]) (Stmt.exec (inputBuf [.bytes b]) (.for_ 12 (v64 10) (v64 11) (c64 8) slotStep)
      (Stmt.exec (inputBuf [.bytes b]) (.for_ 12 (c64 0) (v64 10)
      (c64 64) blockStep) (Stmt.exec (inputBuf [.bytes b]) (.vset 8 .i64 2 (.splat (.lit max3)))
        (Stmt.exec (inputBuf [.bytes b]) (.vset 8 .i64 1 (.splat (.lit inv3)))
          (Stmt.exec (inputBuf [.bytes b]) (set 10 (.bin .shl (lshr (v64 0) 6) (c64 6))) s1))))) = _
    rw [x2]; rfl
  rw [e]; exact h

/-! ### The rule -/

/-- The result of the kernels: the buffer, `Filtered`. -/
def Kept (xs : List Arg) (r : Res) : Prop := ∃ b B, xs = [.bytes b] ∧ r = .buf B ∧ Filtered b B

theorem Good.meets {k : K} {e : Exp .i64} (g : Good k b) (hb : b.size < 2 ^ 62) (hs : k.start [.bytes b] = filterBase.start [.bytes b])
    (ho : k.out = .into e) : Meets true k [.bytes b] (Kept [.bytes b]) := by
  rw [start_eq hb] at hs
  obtain ⟨o, B, h, f⟩ := g _ (size_zeros _)
  have r : k.run [.bytes b] = k.body.exec (inputBuf [.bytes b]) (begin3 b (zeros (8 * (b.size / 8) + 16))) := by rw [K.run, hs]
  refine ⟨(congrArg St.ok r).trans o, ?_, fun _ B hB => ?_⟩
  · rw [K.denote, ho, r, h]; exact ⟨b, B, rfl, rfl, f⟩
  · rw [hs] at hB ⊢
    obtain ⟨o, B', h, f⟩ := g B (hB.trans (size_zeros _))
    exact ⟨o, b, B', rfl, congrArg (fun a : Bufs => Res.buf (a.get 0)) h, f⟩

theorem below {n : Nat} (h : n < 2 ^ 64) (hg : (BitVec.ofNat 64 n).ult 0x4000000000000000#64 = true) : n < 2 ^ 62 := by
  rw [BitVec.ult, decide_eq_true_eq, small h] at hg
  exact hg

theorem typed_bytes {xs : List Arg} (h : Typed [.bytes] xs) : ∃ b, xs = [.bytes b] ∧ b.size < 2 ^ 64 := by
  cases xs with
  | nil => exact h.elim
  | cons x xs =>
    cases x with
    | word => exact h.elim
    | bytes b =>
      cases xs with
      | nil => exact ⟨b, rfl, h.1⟩
      | cons => exact h.2.elim

theorem one_array {xs : List Arg} (h : Typed [.bytes] xs) (hg : filterPlan.guard.holds xs = true) :
    ∃ b, xs = [.bytes b] ∧ b.size < 2 ^ 62 := by
  obtain ⟨b, rfl, hb⟩ := typed_bytes h
  exact ⟨b, rfl, below hb (Bool.and_eq_true_iff.mp hg).1⟩

/-- `filterPlan` with its proofs. -/
def filterRule : Rule where
  toPlan := filterPlan
  post := Kept
  meets h hg := by
    obtain ⟨b, rfl, hb⟩ := one_array h hg
    exact (base_any hb).meets hb rfl rfl
  same k fs hk := by
    cases hk
    refine ⟨rfl, rfl, fun h hg => ?_⟩
    obtain ⟨b, rfl, hb⟩ := one_array h hg
    exact (fast_any hb).meets hb rfl rfl

end Entry
