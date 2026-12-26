import Entry.Filter

/-!
# What the two kernels for `x % 3 == 0` compute

`base_run` and `fast_run`: for every byte array below 2^62 bytes they stay in bounds and give `filtered`.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower.Programs

/-! ## What they compute -/

/-- The words kept of the first `i`. -/
def kept (b : ByteArray) (i : Nat) : List (BitVec 32) := (wordsOf b i).filter test3

theorem kept_length (b : ByteArray) (i : Nat) : (kept b i).length ≤ i := by
  simpa [kept, wordsOf] using List.length_filter_le test3 (wordsOf b i)

theorem kept_succ (b : ByteArray) (i : Nat) :
    kept b (i + 1) = kept b i ++ if test3 (wordAt b i) then [wordAt b i] else [] := by
  rw [kept, wordsOf_succ, List.filter_append, List.filter_cons, List.filter_nil]; rfl

/-- The output buffer at the end. -/
def filtered (b : ByteArray) : ByteArray :=
  writeLE (packed (4 * (b.size / 4) + 8) (kept b (b.size / 4))) (4 * (b.size / 4)) 8 (kept b (b.size / 4)).length

variable {b : ByteArray} {inp : Nat → ByteArray} {s : St}

theorem get_setVar_ne (s : St) {v u : Var} (a : v.1.Val) (h : u ≠ v) : (s.setVar v a).vars.get u = s.vars.get u :=
  Env.get_set_ne _ _ h

theorem get_setVar (s : St) (v : Var) (a : v.1.Val) : (s.setVar v a).vars.get v = a := Env.get_set_same _ _ _

/-! ### Statements -/

theorem small {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem at_ {e : Exp .i64} {n : Nat} (h : e.eval s.vars = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (e.eval s.vars).toNat = n := (congrArg BitVec.toNat h).trans (small hn)

theorem load_exec {x j o : Nat} {off : Exp .i64} (h0 : inp j = b) (ho : off.eval s.vars = BitVec.ofNat 64 (4 * o))
    (hs : 4 * o + 4 ≤ b.size) (hl : 4 * o < 2 ^ 64) (hk : s.ok = true) :
    (Stmt.load .i32 x (.inp j) off).exec inp s = s.setVar (.int .i32, x) (wordAt b o) := by
  have : s.need (decide ((off.eval s.vars).toNat + 4 ≤ b.size)) = s := by
    rw [at_ ho hl, decide_eq_true hs]
    cases s; simp only [St.need, Bool.and_true]
  show (s.need (decide ((off.eval s.vars).toNat + 4 ≤ (inp j).size))).setVar (.int .i32, x)
    (BitVec.ofNat 32 (readLE (inp j) (off.eval s.vars).toNat 4)) = _
  rw [h0, this, at_ ho hl]; rfl

theorem store_exec {w : IntWidth} {off : Exp .i64} {e : Exp w} {B : ByteArray} {o : Nat} (hB : s.bufs = #[B])
    (ho : off.eval s.vars = BitVec.ofNat 64 o) (hl : o < 2 ^ 64) (hs : o + w.byteSize ≤ B.size) :
    (Stmt.store w 0 off e).exec inp s = { s with bufs := #[writeLE B o w.byteSize (e.eval s.vars).toNat] } := by
  simp only [Stmt.exec, at_ ho hl, hB, show Bufs.get #[B] 0 = B from rfl, hs, ite_true]
  rfl

/-- The sixteen words from word `o` on. -/
def lanes (b : ByteArray) (o : Nat) : Vector (BitVec 32) 16 := Vector.ofFn fun i => wordAt b (o + i)

theorem vload_exec {x j o : Nat} {off : Exp .i64} (h0 : inp j = b) (ho : off.eval s.vars = BitVec.ofNat 64 (4 * o))
    (hs : 4 * o + 64 ≤ b.size) (hl : 4 * o < 2 ^ 64) (hk : s.ok = true) :
    (Stmt.vload 16 .i32 x (.inp j) off).exec inp s = s.setVar (.vec 16 .i32, x) (lanes b o) := by
  have : s.need (decide ((off.eval s.vars).toNat + 16 * 4 ≤ b.size) && laneOk 16 .i32) = s := by
    rw [at_ ho hl, decide_eq_true hs, show laneOk 16 .i32 = true from by decide]
    cases s; simp only [St.need, Bool.and_true]
  show (s.need (decide ((off.eval s.vars).toNat + 16 * 4 ≤ (inp j).size) && laneOk 16 .i32)).setVar (.vec 16 .i32, x)
    (Vector.ofFn fun i : Fin 16 => BitVec.ofNat 32 (readLE (inp j) ((off.eval s.vars).toNat + i * 4) 4)) = _
  rw [h0, this, at_ ho hl]
  refine congrArg (s.setVar (.vec 16 .i32, x)) (congrArg Vector.ofFn (funext fun i => ?_))
  rw [wordAt, Nat.mul_add, Nat.mul_comm i.val 4]

theorem vstore_exec {off : Exp .i64} {e : VExp 16 .i32} {B : ByteArray} {o : Nat} (hB : s.bufs = #[B])
    (ho : off.eval s.vars = BitVec.ofNat 64 o) (hl : o < 2 ^ 64) (hs : o + 64 ≤ B.size) :
    (Stmt.vstore 16 .i32 0 off e).exec inp s =
      { s with bufs := #[writeWords B o 4 ((e.eval s.vars).toList.map BitVec.toNat)] } := by
  have : (decide (o + 16 * IntWidth.i32.byteSize ≤ B.size) && laneOk 16 .i32) = true := by
    rw [show laneOk 16 .i32 = true from by decide, Bool.and_true]; exact decide_eq_true hs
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
  simp only [Stmt.exec, at_ hlo (by omega), at_ hhi (by omega), at_ hst (by omega), trip_mul l n hd, this]

/-! ### One word -/

/-- After `i` words. Variable 12 is free. -/
structure Inv (b : ByteArray) (i : Nat) (s : St) : Prop where
  ok : s.ok = true
  bufs : s.bufs = #[packed (4 * (b.size / 4) + 8) (kept b i)]
  v13 : s.vars.get (.i64, 13) = BitVec.ofNat 64 (4 * (kept b i).length)
  v11 : s.vars.get (.i64, 11) = BitVec.ofNat 64 (4 * (b.size / 4))

/-- What only the loop over blocks needs. -/
structure Consts (b : ByteArray) (s : St) : Prop where
  v10 : s.vars.get (.i64, 10) = BitVec.ofNat 64 (64 * (b.size / 64))
  m1 : s.vars.get (.vec 16 .i32, 1) = Vector.replicate 16 inv3
  m2 : s.vars.get (.vec 16 .i32, 2) = Vector.replicate 16 max3

theorem Inv.set12 {i : Nat} (h : Inv b i s) (a : BitVec 64) : Inv b i (s.setVar (.i64, 12) a) :=
  ⟨h.ok, h.bufs, (get_setVar_ne _ _ (by decide)).trans h.v13, (get_setVar_ne _ _ (by decide)).trans h.v11⟩

/-- Variables that the invariant does not name. -/
theorem Inv.keep {i : Nat} (h : Inv b i s) (v : Var) (a : v.1.Val) (h13 : (.i64, 13) ≠ v) (h11 : (.i64, 11) ≠ v) :
    Inv b i (s.setVar v a) :=
  ⟨h.ok, h.bufs, (get_setVar_ne _ _ h13).trans h.v13, (get_setVar_ne _ _ h11).trans h.v11⟩

theorem Consts.set12 (h : Consts b s) (a : BitVec 64) : Consts b (s.setVar (.i64, 12) a) :=
  ⟨(get_setVar_ne _ _ (by decide)).trans h.v10, (get_setVar_ne _ _ (by decide)).trans h.m1,
    (get_setVar_ne _ _ (by decide)).trans h.m2⟩

theorem sel_eval {env : Env} {w : IntWidth} {c : Exp .i1} {x y : Exp w} {t : Bool} (h : c.eval env = BitVec.ofBool t) :
    (Exp.sel c x y).eval env = if t then x.eval env else y.eval env := by
  simp only [Exp.eval, h]; cases t <;> rfl

theorem wordStep_inv (h0 : inp 0 = b) (hb : b.size < 2 ^ 62) {i : Nat} (hi : i < b.size / 4) (h : Inv b i s)
    (h12 : s.vars.get (.i64, 12) = BitVec.ofNat 64 (4 * i)) : Inv b (i + 1) (wordStep.exec inp s) := by
  have hl := kept_length b i
  let s1 := s.setVar (.int .i32, 20) (wordAt b i)
  have x1 : (Stmt.load .i32 20 (.inp 0) (v64 12)).exec inp s = s1 := load_exec h0 h12 (by omega) (by omega) h.ok
  have g20 : s1.vars.get (.int .i32, 20) = wordAt b i := get_setVar _ _ _
  have g13 : s1.vars.get (.i64, 13) = BitVec.ofNat 64 (4 * (kept b i).length) :=
    (get_setVar_ne _ _ (by decide)).trans h.v13
  have hc : (Exp.cmp .ule (.bin .mul (.var (w := .i32) 20) (.lit inv3)) (.lit max3)).eval s1.vars =
      BitVec.ofBool (test3 (wordAt b i)) := by rw [← g20]; rfl
  let s2 := { s1 with bufs := #[packed (4 * (b.size / 4) + 8) (kept b (i + 1))] }
  have x2 : (Stmt.store .i32 0 (v64 13) (.sel (.cmp .ule (.bin .mul (.var (w := .i32) 20) (.lit inv3)) (.lit max3))
      (.var 20) (.lit 0))).exec inp s1 = s2 := by
    rw [store_exec (w := .i32) (off := v64 13) (s := s1) (o := 4 * (kept b i).length) h.bufs g13 (by omega) (by rw [size_packed]; show 4 * (kept b i).length + 4 ≤ _; omega)]
    rw [sel_eval hc]
    have := packed_append (4 * (b.size / 4) + 8) (kept b i) (if test3 (wordAt b i) then [wordAt b i] else [])
      (if test3 (wordAt b i) then 0 else 1)
    rw [← kept_succ] at this
    show _ = { s1 with bufs := #[packed (4 * (b.size / 4) + 8) (kept b (i + 1))] }
    rw [← this, show (Exp.var (w := .i32) 20).eval s1.vars = wordAt b i from g20]
    cases test3 (wordAt b i) <;> rfl
  let s3 := s2.setVar (.i64, 13) (BitVec.ofNat 64 (4 * (kept b (i + 1)).length))
  have x3 : (set 13 (v64 13 + .sel (.cmp .ule (.bin .mul (.var (w := .i32) 20) (.lit inv3)) (.lit max3)) (c64 4) (c64 0))).exec
      inp s2 = s3 := by
    show s2.setVar (.i64, 13) (BinOp.add.eval (n := 64) (s1.vars.get (.i64, 13)) ((Exp.sel (.cmp .ule
      (.bin .mul (.var (w := .i32) 20) (.lit inv3)) (.lit max3)) (c64 4) (c64 0)).eval s1.vars)) = s3
    rw [sel_eval hc, g13]
    refine congrArg _ ?_
    rw [kept_succ]
    cases test3 (wordAt b i)
    · rw [List.length_append]; exact (BitVec.ofNat_add _ 0).symm
    · rw [List.length_append]; exact (BitVec.ofNat_add _ 4).symm
  have : wordStep.exec inp s = s3 := by
    show Stmt.exec inp (set 13 _) (Stmt.exec inp (.store ..) (Stmt.exec inp (.load ..) s)) = s3
    rw [x1, x2, x3]
  rw [this]
  exact ⟨h.ok, rfl, get_setVar _ _ _,
    (get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans h.v11)⟩

/-! ### Sixteen words -/

theorem kept_block (b : ByteArray) (i n : Nat) : kept b (i + n) =
    kept b i ++ ((List.finRange n).map fun j : Fin n => wordAt b (i + j)).filter test3 := by
  have e : ((List.finRange n).map fun j : Fin n => wordAt b (i + j)) = (List.range n).map fun j => wordAt b (i + j) := by
    apply List.ext_getElem <;> simp
  rw [kept, wordsOf, List.range_add, List.map_append, List.filter_append, List.map_map, e]; rfl

/-- 1 in the lanes of the mask, else 0. -/
def ones (m : Vector (BitVec 1) 16) : Vector (BitVec 32) 16 :=
  Vector.ofFn fun i => if CmpOp.ne.eval m[i] (Vector.replicate 16 0#1)[i] then (Vector.replicate 16 1#32)[i]
    else (Vector.replicate 16 0#32)[i]

/-- What `turn d` does. -/
def turned (d : Nat) (c : Vector (BitVec 32) 16) : Vector (BitVec 32) 16 :=
  Vector.zipWith (VBin.eval .add) c
    (Vector.ofFn fun i => (c ++ c).toArray.getD (maskAt ((List.range 16).map fun i => (i + d) % 16) 16 i) 0)

theorem turned_get (d : Nat) (c : Vector (BitVec 32) 16) (i : Nat) (hi : i < 16) :
    (turned d c)[i] = c[i] + c[(i + d) % 16]'(Nat.mod_lt _ (by decide)) := by
  have hm : maskAt ((List.range 16).map fun i => (i + d) % 16) 16 i = (i + d) % 16 := by
    rw [maskAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    exact Nat.mod_eq_of_lt (by show (i + d) % 16 < 32; omega)
  have hl : (i + d) % 16 < 16 := Nat.mod_lt _ (by decide)
  simp only [turned, Vector.getElem_zipWith, Vector.getElem_ofFn, hm]
  refine congrArg (c[i] + ·) ?_
  rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_append_left hl, Vector.getElem?_eq_getElem hl]; rfl

theorem ones_get (p : Fin 16 → Bool) (i : Nat) (hi : i < 16) :
    (ones (Vector.ofFn fun i => BitVec.ofBool (p i)))[i] = BitVec.ofNat 32 (p ⟨i, hi⟩).toNat := by
  simp only [ones, Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_replicate]
  cases p ⟨i, hi⟩ <;> rfl

theorem filter_cons_length {α : Type} (p : α → Bool) (x : α) (l : List α) :
    ((x :: l).filter p).length = (p x).toNat + (l.filter p).length := by
  rw [List.filter_cons]
  cases p x
  · exact (Nat.zero_add _).symm
  · exact Nat.add_comm _ _

/-- After the turns by 8, 4, 2 and 1, lane 0 is the sum of all lanes. -/
theorem count_lanes (p : BitVec 32 → Bool) (f : Fin 16 → BitVec 32) :
    (turned 1 (turned 2 (turned 4 (turned 8 (ones (Vector.ofFn fun i => BitVec.ofBool (p (f i)))))))).toArray.getD 0 0 =
      BitVec.ofNat 32 (((List.finRange 16).map f).filter p).length := by
  have e : (List.finRange 16).map f = [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15] := rfl
  have g : ∀ v : Vector (BitVec 32) 16, v.toArray.getD 0 0 = v[0] := fun v => by
    rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_eq_getElem (by decide)]; rfl
  rw [g, e]
  simp only [filter_cons_length, List.filter_nil, List.length_nil, turned_get, ones_get, Nat.reduceAdd, Nat.reduceMod,
    ← BitVec.ofNat_add]
  refine congrArg _ ?_
  show _ = (p (f ⟨0, _⟩)).toNat + ((p (f ⟨1, _⟩)).toNat + ((p (f ⟨2, _⟩)).toNat + ((p (f ⟨3, _⟩)).toNat +
    ((p (f ⟨4, _⟩)).toNat + ((p (f ⟨5, _⟩)).toNat + ((p (f ⟨6, _⟩)).toNat + ((p (f ⟨7, _⟩)).toNat +
    ((p (f ⟨8, _⟩)).toNat + ((p (f ⟨9, _⟩)).toNat + ((p (f ⟨10, _⟩)).toNat + ((p (f ⟨11, _⟩)).toNat +
    ((p (f ⟨12, _⟩)).toNat + ((p (f ⟨13, _⟩)).toNat + ((p (f ⟨14, _⟩)).toNat + ((p (f ⟨15, _⟩)).toNat + 0)))))))))))))))
  omega

/-! The expressions of a block, for any variables. -/

theorem mask_eval {env : Env} {f : Fin 16 → BitVec 32} (g0 : env.get (.vec 16 .i32, 0) = Vector.ofFn f)
    (g1 : env.get (.vec 16 .i32, 1) = Vector.replicate 16 inv3) (g2 : env.get (.vec 16 .i32, 2) = Vector.replicate 16 max3) :
    (VExp.sel .ule (.bin .mul (.var 0) (.var 1) : VExp 16 .i32) (.var 2) (.splat (.lit 1#1)) (.splat (.lit 0#1)) :
      VExp 16 .i1).eval env = Vector.ofFn fun i => BitVec.ofBool (test3 (f i)) := by
  have e : ∀ x : BitVec 32, (if test3 x then 1#1 else 0#1) = BitVec.ofBool (test3 x) := fun x => by cases test3 x <;> rfl
  have : (VExp.sel .ule (.bin .mul (.var 0) (.var 1) : VExp 16 .i32) (.var 2) (.splat (.lit 1#1)) (.splat (.lit 0#1)) :
      VExp 16 .i1).eval env = Vector.ofFn fun i : Fin 16 =>
        if CmpOp.ule.eval (Vector.zipWith (VBin.eval .mul) (Vector.ofFn f) (Vector.replicate 16 inv3))[i]
          (Vector.replicate 16 max3)[i] then (Vector.replicate 16 1#1)[i] else (Vector.replicate 16 0#1)[i] := by
    rw [← g0, ← g1, ← g2]; rfl
  rw [this]
  refine congrArg Vector.ofFn (funext fun i => ?_)
  simp only [Fin.getElem_fin, Vector.getElem_zipWith, Vector.getElem_replicate, Vector.getElem_ofFn]
  exact e _

theorem compress_eval {env : Env} {w : Vector (BitVec 32) 16} {m : Vector (BitVec 1) 16}
    (g0 : env.get (.vec 16 .i32, 0) = w) (gm : env.get (.vec 16 .i1, 0) = m) :
    (VExp.compress (.var 0) (.var 0) : VExp 16 .i32).eval env = pack m w := by
  rw [← g0, ← gm]; rfl

theorem next_eval {env : Env} {a : BitVec 64} {n : BitVec 32} (g13 : env.get (.i64, 13) = a)
    (g20 : env.get (.int .i32, 20) = n) :
    (v64 13 + .bin .shl (.conv false .i64 (.var (w := .i32) 20)) (c64 2) : Exp .i64).eval env =
      a + n.setWidth 64 <<< 2 := by
  rw [← g13, ← g20]; rfl

theorem next_free {k n : Nat} (hk : k < 2 ^ 61) (hn : n ≤ 16) :
    BitVec.ofNat 64 (4 * k) + (BitVec.ofNat 32 n).setWidth 64 <<< 2 = BitVec.ofNat 64 (4 * (k + n)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem turn_exec {d : Nat} {c : Vector (BitVec 32) 16} (h : s.vars.get (.vec 16 .i32, 3) = c) :
    (turn d).exec inp s = s.setVar (.vec 16 .i32, 3) (turned d c) := by
  rw [← h]; rfl

theorem blockStep_inv (h0 : inp 0 = b) (hb : b.size < 2 ^ 62) {i : Nat} (hi : i + 16 ≤ b.size / 4) (h : Inv b i s)
    (hc : Consts b s) (h12 : s.vars.get (.i64, 12) = BitVec.ofNat 64 (4 * i)) :
    Inv b (i + 16) (blockStep.exec inp s) ∧ Consts b (blockStep.exec inp s) := by
  have hl := kept_length b i
  let f : Fin 16 → BitVec 32 := fun j => wordAt b (i + j)
  let w : Vector (BitVec 32) 16 := Vector.ofFn f
  let m : Vector (BitVec 1) 16 := Vector.ofFn fun j => BitVec.ofBool (test3 (f j))
  let ks := ((List.finRange 16).map f).filter test3
  have hkl : ks.length ≤ 16 := List.length_filter_le _ _
  have hkb : kept b (i + 16) = kept b i ++ ks := kept_block b i 16
  let s1 := s.setVar (.vec 16 .i32, 0) w
  have x1 : (Stmt.vload 16 .i32 0 (.inp 0) (v64 12)).exec inp s = s1 := vload_exec h0 h12 (by omega) (by omega) h.ok
  let s2 := s1.setVar (.vec 16 .i1, 0) m
  have x2 : (Stmt.vset 16 .i1 0 (.sel .ule (.bin .mul (.var 0) (.var 1) : VExp 16 .i32) (.var 2) (.splat (.lit 1#1))
      (.splat (.lit 0#1)))).exec inp s1 = s2 := by
    have g0 : s1.vars.get (.vec 16 .i32, 0) = w := get_setVar _ _ _
    have g1 : s1.vars.get (.vec 16 .i32, 1) = Vector.replicate 16 inv3 := (get_setVar_ne _ _ (by decide)).trans hc.m1
    have g2 : s1.vars.get (.vec 16 .i32, 2) = Vector.replicate 16 max3 := (get_setVar_ne _ _ (by decide)).trans hc.m2
    exact congrArg (s1.setVar (.vec 16 .i1, 0)) (mask_eval g0 g1 g2)
  have g0 : s2.vars.get (.vec 16 .i32, 0) = w := (get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _)
  have gm : s2.vars.get (.vec 16 .i1, 0) = m := get_setVar _ _ _
  have g13 : s2.vars.get (.i64, 13) = BitVec.ofNat 64 (4 * (kept b i).length) :=
    (get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans h.v13)
  let s3 := { s2 with bufs := #[packed (4 * (b.size / 4) + 8) (kept b (i + 16))] }
  have x3 : (Stmt.vstore 16 .i32 0 (v64 13) (.compress (.var 0) (.var 0))).exec inp s2 = s3 := by
    rw [vstore_exec (off := v64 13) (s := s2) (o := 4 * (kept b i).length) h.bufs g13 (by omega) (by rw [size_packed]; omega)]
    obtain ⟨z, hz⟩ := pack_lanes m w
    have hk : keptLanes m w = ks := keptLanes_filter test3 f
    have : ((VExp.compress (.var 0) (.var 0) : VExp 16 .i32).eval s2.vars).toList.map BitVec.toNat =
        (ks ++ List.replicate z 0).map BitVec.toNat := by
      rw [← hk, ← hz, compress_eval g0 gm]; rfl
    have hp : writeWords (packed (4 * (b.size / 4) + 8) (kept b i)) (4 * (kept b i).length) 4
        ((ks ++ List.replicate z 0).map BitVec.toNat) = _ := packed_append _ _ _ _
    rw [← hkb] at hp
    exact congrArg (fun B => { s2 with bufs := #[B] }) ((congrArg (writeWords _ _ 4) this).trans hp)
  let s4 := s3.setVar (.vec 16 .i32, 3) (ones m)
  have x4 : (Stmt.vset 16 .i32 3 (.sel .ne (.var 0 : VExp 16 .i1) (.splat (.lit 0#1)) (.splat (.lit 1#32))
      (.splat (.lit 0#32)))).exec inp s3 = s4 := by
    show s3.setVar (.vec 16 .i32, 3) (ones (s2.vars.get (.vec 16 .i1, 0))) = _
    rw [gm]
  let c5 := turned 8 (ones m)
  let c6 := turned 4 c5
  let c7 := turned 2 c6
  let s5 := s4.setVar (.vec 16 .i32, 3) c5
  have x5 : (turn 8).exec inp s4 = s5 := turn_exec (get_setVar _ _ _)
  let s6 := s5.setVar (.vec 16 .i32, 3) c6
  have x6 : (turn 4).exec inp s5 = s6 := turn_exec (get_setVar _ _ _)
  let s7 := s6.setVar (.vec 16 .i32, 3) c7
  have x7 : (turn 2).exec inp s6 = s7 := turn_exec (get_setVar _ _ _)
  let s8 := s7.setVar (.vec 16 .i32, 3) (turned 1 c7)
  have x8 : (turn 1).exec inp s7 = s8 := turn_exec (get_setVar _ _ _)
  let s9 := s8.setVar (.int .i32, 20) (BitVec.ofNat 32 ks.length)
  have x9 : (Stmt.lane 16 .i32 20 (.var 3) 0).exec inp s8 = s9 := by
    show s8.setVar (.int .i32, 20) ((show Vector (BitVec 32) 16 from s8.vars.get (.vec 16 .i32, 3)).toArray.getD 0 0) = _
    rw [show s8.vars.get (.vec 16 .i32, 3) = turned 1 c7 from get_setVar _ _ _]
    exact congrArg (s8.setVar (.int .i32, 20)) (count_lanes test3 f)
  have keep : ∀ v : Var, v ≠ (.int .i32, 20) → v ≠ (.vec 16 .i32, 3) → v ≠ (.vec 16 .i1, 0) → v ≠ (.vec 16 .i32, 0) →
      s9.vars.get v = s.vars.get v := fun v h1 h2 h3 h4 =>
    (get_setVar_ne _ _ h1).trans ((get_setVar_ne _ _ h2).trans ((get_setVar_ne _ _ h2).trans ((get_setVar_ne _ _ h2).trans
      ((get_setVar_ne _ _ h2).trans ((get_setVar_ne _ _ h2).trans ((get_setVar_ne _ _ h3).trans (get_setVar_ne _ _ h4)))))))
  let u := s9.setVar (.i64, 13) (BitVec.ofNat 64 (4 * (kept b (i + 16)).length))
  have x10 : (set 13 (v64 13 + .bin .shl (.conv false .i64 (.var (w := .i32) 20)) (c64 2))).exec inp s9 = u := by
    have g : s9.vars.get (.i64, 13) = BitVec.ofNat 64 (4 * (kept b i).length) :=
      (keep _ (by decide) (by decide) (by decide) (by decide)).trans h.v13
    have g' : s9.vars.get (.int .i32, 20) = BitVec.ofNat 32 ks.length := get_setVar _ _ _
    exact congrArg (s9.setVar (.i64, 13)) ((next_eval g g').trans ((next_free (by omega) hkl).trans
      (by rw [hkb, List.length_append])))
  have : blockStep.exec inp s = u := by
    show Stmt.exec inp (set 13 _) (Stmt.exec inp (.lane ..) (Stmt.exec inp (turn 1) (Stmt.exec inp (turn 2)
      (Stmt.exec inp (turn 4) (Stmt.exec inp (turn 8) (Stmt.exec inp (.vset ..) (Stmt.exec inp (.vstore ..)
        (Stmt.exec inp (.vset ..) (Stmt.exec inp (.vload ..) s))))))))) = u
    rw [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10]
  rw [this]
  have keep' : ∀ v : Var, v ≠ (.i64, 13) → v ≠ (.int .i32, 20) → v ≠ (.vec 16 .i32, 3) → v ≠ (.vec 16 .i1, 0) →
      v ≠ (.vec 16 .i32, 0) → u.vars.get v = s.vars.get v := fun v h1 h2 h3 h4 h5 =>
    (get_setVar_ne _ _ h1).trans (keep v h2 h3 h4 h5)
  exact ⟨⟨h.ok, rfl, get_setVar _ _ _, (keep' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.v11⟩,
    (keep' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.v10,
    (keep' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.m1,
    (keep' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.m2⟩

/-! ### The programs -/

/-- The loop over the words from word `k` on. -/
theorem words_loop (h0 : inp 0 = b) (hb : b.size < 2 ^ 62) {lo : Exp .i64} {k : Nat} (hk : k ≤ b.size / 4)
    (hlo : lo.eval s.vars = BitVec.ofNat 64 (4 * k)) (h : Inv b k s) :
    Inv b (b.size / 4) ((Stmt.for_ 12 lo (v64 11) (c64 4) wordStep).exec inp s) := by
  rw [for_exec (hi := v64 11) (l := 4 * k) (n := b.size / 4 - k) (d := 4) hlo
    (h.v11.trans (by congr 1; omega)) rfl (by omega) (by omega) h.ok]
  refine Inv.set12 ?_ _
  have := loop_inv (f := fun i t => wordStep.exec inp (t.setVar (.i64, 12) (BitVec.ofNat 64 i))) (d := 4) (Inv b)
    (b.size / 4 - k) (4 * k) s k h fun j t hj ht =>
      wordStep_inv h0 hb (by omega) (ht.set12 _) ((get_setVar _ _ _).trans (by congr 1; omega))
  rwa [show k + (b.size / 4 - k) = b.size / 4 by omega] at this

/-- The loop over blocks of sixteen words. -/
theorem blocks_loop (h0 : inp 0 = b) (hb : b.size < 2 ^ 62) (h : Inv b 0 s) (hc : Consts b s) :
    let u := (Stmt.for_ 12 (c64 0) (v64 10) (c64 64) blockStep).exec inp s
    Inv b (16 * (b.size / 64)) u ∧ Consts b u := by
  intro u
  have hu : u = _ := for_exec (hi := v64 10) (l := 0) (n := b.size / 64) (d := 64) rfl
    (hc.v10.trans (by congr 1; omega)) rfl (by omega) (by omega) h.ok
  rw [hu]
  have := loop_inv (f := fun i t => blockStep.exec inp (t.setVar (.i64, 12) (BitVec.ofNat 64 i))) (d := 64)
    (fun j t => Inv b (16 * j) t ∧ Consts b t) (b.size / 64) 0 s 0 ⟨h, hc⟩ fun j t hj ht =>
      blockStep_inv (i := 16 * (0 + j)) h0 hb (by omega) (ht.1.set12 _) (ht.2.set12 _)
        ((get_setVar _ _ _).trans (by congr 1; omega))
  rw [Nat.zero_add] at this
  exact ⟨this.1.set12 _, this.2.set12 _⟩

theorem finish_run (hb : b.size < 2 ^ 62) (h : Inv b (b.size / 4) s) :
    (finish.exec inp s).ok = true ∧ (finish.exec inp s).bufs = #[filtered b] := by
  have hl := kept_length b (b.size / 4)
  have : finish.exec inp s = _ := store_exec (s := s) (o := 4 * (b.size / 4)) h.bufs h.v11 (by omega)
    (by rw [size_packed]; exact Nat.le_refl _)
  rw [this]
  refine ⟨h.ok, ?_⟩
  have e : ((lshr (v64 13) 2).eval s.vars).toNat = (kept b (b.size / 4)).length := by
    show ((show BitVec 64 from s.vars.get (.i64, 13)) >>> 2).toNat = _
    rw [h.v13, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [e]; rfl

theorem size_words (hb : b.size < 2 ^ 62) : (BitVec.ofNat 64 b.size >>> 2) <<< 2 = BitVec.ofNat 64 (4 * (b.size / 4)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem size_blocks (hb : b.size < 2 ^ 62) : (BitVec.ofNat 64 b.size >>> 6) <<< 6 = BitVec.ofNat 64 (64 * (b.size / 64)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- The state before the body, for both programs. -/
def begin3 (b : ByteArray) : St :=
  St.lend { vars := [⟨(.i64, 0), BitVec.ofNat 64 b.size⟩] } 0 (4 * (b.size / 4) + 8)

theorem start_eq (hb : b.size < 2 ^ 62) : filterBase.start [.bytes b] = begin3 b := by
  show St.lend _ 0 ((BitVec.ofNat 64 b.size >>> 2) <<< 2 + 8#64).toNat = _
  rw [size_words hb, ← BitVec.ofNat_add, small (by omega)]; rfl

theorem start_inv (hb : b.size < 2 ^ 62) : Inv b 0 ((set 11 bytesOfWords).exec inp (begin3 b)) := by
  have ok : (begin3 b).ok = true := by
    show (true && decide (4 * (b.size / 4) + 8 < 2 ^ 63)) = true
    rw [decide_eq_true (by omega)]; rfl
  exact ⟨ok, rfl, rfl, (get_setVar _ _ _).trans (size_words hb)⟩

theorem run_into {k : K} {e : Exp .i64} {xs : List Arg} {u : St} {r : ByteArray} (ho : k.out = .into e)
    (hr : k.run xs = u) (hu : u.ok = true ∧ u.bufs = #[r]) : k.inBounds xs = true ∧ k.denote xs = .buf r := by
  refine ⟨(congrArg St.ok hr).trans hu.1, ?_⟩
  rw [K.denote, ho, hr, hu.2]; rfl

theorem base_run (hb : b.size < 2 ^ 62) :
    filterBase.inBounds [.bytes b] = true ∧ filterBase.denote [.bytes b] = .buf (filtered b) := by
  have e : filterBase.run [.bytes b] = finish.exec (inputBuf [.bytes b])
      ((Stmt.for_ 12 (c64 0) (v64 11) (c64 4) wordStep).exec (inputBuf [.bytes b])
        ((set 11 bytesOfWords).exec (inputBuf [.bytes b]) (begin3 b))) :=
    congrArg (filterBase.body.exec (inputBuf [.bytes b])) (start_eq hb)
  exact run_into rfl e (finish_run hb (words_loop (inp := inputBuf [.bytes b]) (lo := c64 0) (k := 0) rfl hb (Nat.zero_le _) rfl (start_inv hb)))

theorem fast_run (hb : b.size < 2 ^ 62) :
    filterFast.inBounds [.bytes b] = true ∧ filterFast.denote [.bytes b] = .buf (filtered b) := by
  have h0 : inputBuf [.bytes b] 0 = b := rfl
  let s1 := (set 11 bytesOfWords).exec (inputBuf [.bytes b]) (begin3 b)
  have i1 : Inv b 0 s1 := start_inv hb
  have g0 : s1.vars.get (.i64, 0) = BitVec.ofNat 64 b.size := (get_setVar_ne _ _ (by decide)).trans rfl
  let s2 := s1.setVar (.i64, 10) (BitVec.ofNat 64 (64 * (b.size / 64)))
  have x2 : (set 10 (.bin .shl (lshr (v64 0) 6) (c64 6))).exec (inputBuf [.bytes b]) s1 = s2 := by
    show s1.setVar (.i64, 10) (((show BitVec 64 from s1.vars.get (.i64, 0)) >>> 6) <<< 6) = _
    rw [g0, size_blocks hb]
  let s3 := s2.setVar (.vec 16 .i32, 1) (Vector.replicate 16 inv3)
  let s4 := s3.setVar (.vec 16 .i32, 2) (Vector.replicate 16 max3)
  have i4 : Inv b 0 s4 := ((i1.keep _ _ (by decide) (by decide)).keep _ _ (by decide) (by decide)).keep _ _ (by decide) (by decide)
  have c4 : Consts b s4 := ⟨(get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _)),
    (get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _), get_setVar _ _ _⟩
  have h := blocks_loop (inp := inputBuf [.bytes b]) h0 hb i4 c4
  have h := finish_run (inp := inputBuf [.bytes b]) hb
    (words_loop (lo := v64 10) (k := 16 * (b.size / 64)) h0 hb (by omega) (h.2.v10.trans (by congr 1; omega)) h.1)
  have e : filterFast.run [.bytes b] = finish.exec (inputBuf [.bytes b])
      ((Stmt.for_ 12 (v64 10) (v64 11) (c64 4) wordStep).exec (inputBuf [.bytes b])
        ((Stmt.for_ 12 (c64 0) (v64 10) (c64 64) blockStep).exec (inputBuf [.bytes b]) s4)) := by
    refine (congrArg (filterFast.body.exec (inputBuf [.bytes b])) (start_eq hb)).trans ?_
    show finish.exec (inputBuf [.bytes b]) (Stmt.exec (inputBuf [.bytes b]) (.for_ 12 (v64 10) (v64 11) (c64 4) wordStep)
      (Stmt.exec (inputBuf [.bytes b]) (.for_ 12 (c64 0) (v64 10)
      (c64 64) blockStep) (Stmt.exec (inputBuf [.bytes b]) (.vset 16 .i32 2 (.splat (.lit max3)))
        (Stmt.exec (inputBuf [.bytes b]) (.vset 16 .i32 1 (.splat (.lit inv3)))
          (Stmt.exec (inputBuf [.bytes b]) (set 10 (.bin .shl (lshr (v64 0) 6) (c64 6))) s1))))) = _
    rw [x2]; rfl
  exact run_into rfl e h

/-! ### The rule -/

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
  bounds h hg := by
    obtain ⟨b, rfl, hb⟩ := one_array h hg
    exact (base_run hb).1
  same k fs hk := by
    cases hk
    refine ⟨rfl, rfl, fun h hg => ?_⟩
    obtain ⟨b, rfl, hb⟩ := one_array h hg
    exact ⟨(fast_run hb).1, (fast_run hb).2.trans (base_run hb).2.symm⟩

end Entry
