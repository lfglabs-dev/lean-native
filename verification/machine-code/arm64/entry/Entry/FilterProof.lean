import Entry.Filter

/-!
# What the two kernels for `x % 3 == 0` compute

`base_run` and `sve_run`: for every byte array below 2^62 bytes they stay in bounds and give `filtered`.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop ArmLower.Programs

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

theorem vload_exec {x j o : Nat} {off : Exp .i64} (h0 : inp j = b) (ho : off.eval s.vars = BitVec.ofNat 64 (4 * o))
    (hs : 4 * o + 16 ≤ b.size) (hl : 4 * o < 2 ^ 64) (hk : s.ok = true) :
    (Stmt.vload 4 .i32 x (.inp j) off).exec inp s =
      s.setVar (.vec 4 .i32, x) #v[wordAt b o, wordAt b (o + 1), wordAt b (o + 2), wordAt b (o + 3)] := by
  have : s.need (decide ((off.eval s.vars).toNat + 4 * 4 ≤ b.size) && laneOk 4 .i32) = s := by
    rw [at_ ho hl, decide_eq_true hs, show laneOk 4 .i32 = true from by decide]
    cases s; simp only [St.need, Bool.and_true]
  show (s.need (decide ((off.eval s.vars).toNat + 4 * 4 ≤ (inp j).size) && laneOk 4 .i32)).setVar (.vec 4 .i32, x)
    (Vector.ofFn fun i : Fin 4 => BitVec.ofNat 32 (readLE (inp j) ((off.eval s.vars).toNat + i * 4) 4)) = _
  rw [h0, this, at_ ho hl]
  congr 1

theorem vstore_exec {off : Exp .i64} {e : VExp 4 .i32} {B : ByteArray} {o : Nat} (hB : s.bufs = #[B])
    (ho : off.eval s.vars = BitVec.ofNat 64 o) (hl : o < 2 ^ 64) (hs : o + 16 ≤ B.size) :
    (Stmt.vstore 4 .i32 0 off e).exec inp s =
      { s with bufs := #[writeWords B o 4 ((e.eval s.vars).toList.map BitVec.toNat)] } := by
  have : (decide (o + 4 * IntWidth.i32.byteSize ≤ B.size) && laneOk 4 .i32) = true := by
    rw [show laneOk 4 .i32 = true from by decide, Bool.and_true]; exact decide_eq_true hs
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
  v10 : s.vars.get (.i64, 10) = BitVec.ofNat 64 (16 * (b.size / 16))
  m1 : s.vars.get (.vec 4 .i32, 1) = Vector.replicate 4 inv3
  m2 : s.vars.get (.vec 4 .i32, 2) = Vector.replicate 4 max3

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

/-! ### Four words with SVE -/

theorem kept_block (b : ByteArray) (i : Nat) : kept b (i + 4) =
    kept b i ++ [wordAt b i, wordAt b (i + 1), wordAt b (i + 2), wordAt b (i + 3)].filter test3 := by
  rw [kept, wordsOf_succ, wordsOf_succ, wordsOf_succ, wordsOf_succ, List.append_assoc, List.append_assoc, List.append_assoc,
    List.filter_append]; rfl

def ones4 (m : Vector (BitVec 1) 4) : Vector (BitVec 32) 4 :=
  Vector.ofFn fun i => if CmpOp.ne.eval m[i] (Vector.replicate 4 0#1)[i] then (Vector.replicate 4 1#32)[i]
    else (Vector.replicate 4 0#32)[i]

def turn4 (mask : List Nat) (c : Vector (BitVec 32) 4) : Vector (BitVec 32) 4 :=
  Vector.zipWith (VBin.eval .add) c (Vector.ofFn fun i => (c ++ c).toArray.getD (maskAt mask 4 i) 0)

theorem count_four : ∀ p q r s : Bool, (turn4 [1, 2, 3, 0] (turn4 [2, 3, 0, 1] (ones4
    #v[BitVec.ofBool p, BitVec.ofBool q, BitVec.ofBool r, BitVec.ofBool s]))).toArray.getD 0 0 =
      BitVec.ofNat 32 (p.toNat + q.toNat + r.toNat + s.toNat) := by decide +kernel

theorem filter_four (p : BitVec 32 → Bool) (w x y z : BitVec 32) :
    ([w, x, y, z].filter p).length = (p w).toNat + (p x).toNat + (p y).toNat + (p z).toNat := by
  simp only [List.filter_cons, List.filter_nil]
  cases p w <;> cases p x <;> cases p y <;> cases p z <;> rfl

theorem ofFn_four {α : Type} (f : Fin 4 → α) : Vector.ofFn f = #v[f 0, f 1, f 2, f 3] := rfl

theorem mask_four (w : Vector (BitVec 32) 4) :
    (Vector.ofFn fun i : Fin 4 => if CmpOp.ule.eval (Vector.zipWith (VBin.eval .mul) w (Vector.replicate 4 inv3))[i]
      (Vector.replicate 4 max3)[i] then (Vector.replicate 4 1#1)[i] else (Vector.replicate 4 0#1)[i]) =
    #v[BitVec.ofBool (test3 w[0]), BitVec.ofBool (test3 w[1]), BitVec.ofBool (test3 w[2]), BitVec.ofBool (test3 w[3])] := by
  have e : ∀ x : BitVec 32, (if test3 x then 1#1 else 0#1) = BitVec.ofBool (test3 x) := fun x => by cases test3 x <;> rfl
  refine (congrArg Vector.ofFn (funext fun i => ?_)).trans (ofFn_four fun i => BitVec.ofBool (test3 w[i]))
  simp only [Fin.getElem_fin, Vector.getElem_zipWith, Vector.getElem_replicate]
  exact e _

/-! The expressions of a block, for any variables. -/

theorem at_four {α : Type} (p : BitVec 32 → α) (x y z t : BitVec 32) :
    #v[p #v[x, y, z, t][0], p #v[x, y, z, t][1], p #v[x, y, z, t][2], p #v[x, y, z, t][3]] = #v[p x, p y, p z, p t] := rfl

theorem mask_eval {env : Env} {x y z t : BitVec 32} (g0 : env.get (.vec 4 .i32, 0) = #v[x, y, z, t])
    (g1 : env.get (.vec 4 .i32, 1) = Vector.replicate 4 inv3) (g2 : env.get (.vec 4 .i32, 2) = Vector.replicate 4 max3) :
    (VExp.sel .ule (.bin .mul (.var 0) (.var 1) : VExp 4 .i32) (.var 2) (.splat (.lit 1#1)) (.splat (.lit 0#1)) :
      VExp 4 .i1).eval env =
    #v[BitVec.ofBool (test3 x), BitVec.ofBool (test3 y), BitVec.ofBool (test3 z), BitVec.ofBool (test3 t)] := by
  refine Eq.trans ?_ ((mask_four _).trans (at_four (fun x => BitVec.ofBool (test3 x)) x y z t))
  rw [← g0, ← g1, ← g2]; rfl

theorem compress_eval {env : Env} {w : Vector (BitVec 32) 4} {m : Vector (BitVec 1) 4}
    (g0 : env.get (.vec 4 .i32, 0) = w) (gm : env.get (.vec 4 .i1, 0) = m) :
    (VExp.compress (.var 0) (.var 0) : VExp 4 .i32).eval env = pack m w := by
  rw [← g0, ← gm]; rfl

theorem next_eval {env : Env} {a : BitVec 64} {n : BitVec 32} (g13 : env.get (.i64, 13) = a)
    (g20 : env.get (.int .i32, 20) = n) :
    (v64 13 + .bin .shl (.conv false .i64 (.var (w := .i32) 20)) (c64 2) : Exp .i64).eval env =
      a + n.setWidth 64 <<< 2 := by
  rw [← g13, ← g20]; rfl

theorem next_four {k n : Nat} (hk : k < 2 ^ 61) (hn : n ≤ 4) :
    BitVec.ofNat 64 (4 * k) + (BitVec.ofNat 32 n).setWidth 64 <<< 2 = BitVec.ofNat 64 (4 * (k + n)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem blockStep_inv (h0 : inp 0 = b) (hb : b.size < 2 ^ 62) {i : Nat} (hi : i + 4 ≤ b.size / 4) (h : Inv b i s)
    (hc : Consts b s) (h12 : s.vars.get (.i64, 12) = BitVec.ofNat 64 (4 * i)) :
    Inv b (i + 4) (blockStep.exec inp s) ∧ Consts b (blockStep.exec inp s) := by
  have hl := kept_length b i
  let w : Vector (BitVec 32) 4 := #v[wordAt b i, wordAt b (i + 1), wordAt b (i + 2), wordAt b (i + 3)]
  let m : Vector (BitVec 1) 4 := #v[BitVec.ofBool (test3 (wordAt b i)), BitVec.ofBool (test3 (wordAt b (i + 1))),
    BitVec.ofBool (test3 (wordAt b (i + 2))), BitVec.ofBool (test3 (wordAt b (i + 3)))]
  let ks := [wordAt b i, wordAt b (i + 1), wordAt b (i + 2), wordAt b (i + 3)].filter test3
  have hks : ks.length = _ := filter_four test3 _ _ _ _
  have hkl : ks.length ≤ 4 := List.length_filter_le _ _
  have hkb : kept b (i + 4) = kept b i ++ ks := kept_block b i
  let s1 := s.setVar (.vec 4 .i32, 0) w
  have x1 : (Stmt.vload 4 .i32 0 (.inp 0) (v64 12)).exec inp s = s1 := vload_exec h0 h12 (by omega) (by omega) h.ok
  let s2 := s1.setVar (.vec 4 .i1, 0) m
  have x2 : (Stmt.vset 4 .i1 0 (.sel .ule (.bin .mul (.var 0) (.var 1) : VExp 4 .i32) (.var 2) (.splat (.lit 1#1))
      (.splat (.lit 0#1)))).exec inp s1 = s2 := by
    have g0 : s1.vars.get (.vec 4 .i32, 0) = w := get_setVar _ _ _
    have g1 : s1.vars.get (.vec 4 .i32, 1) = Vector.replicate 4 inv3 := (get_setVar_ne _ _ (by decide)).trans hc.m1
    have g2 : s1.vars.get (.vec 4 .i32, 2) = Vector.replicate 4 max3 := (get_setVar_ne _ _ (by decide)).trans hc.m2
    exact congrArg (s1.setVar (.vec 4 .i1, 0)) (mask_eval g0 g1 g2)
  have g0 : s2.vars.get (.vec 4 .i32, 0) = w := (get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _)
  have gm : s2.vars.get (.vec 4 .i1, 0) = m := get_setVar _ _ _
  have g13 : s2.vars.get (.i64, 13) = BitVec.ofNat 64 (4 * (kept b i).length) :=
    (get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans h.v13)
  let s3 := { s2 with bufs := #[packed (4 * (b.size / 4) + 8) (kept b (i + 4))] }
  have x3 : (Stmt.vstore 4 .i32 0 (v64 13) (.compress (.var 0) (.var 0))).exec inp s2 = s3 := by
    rw [vstore_exec (off := v64 13) (s := s2) (o := 4 * (kept b i).length) h.bufs g13 (by omega) (by rw [size_packed]; omega)]
    obtain ⟨z, hz⟩ := pack_four m w
    have hk : keptLanes m w = ks := keptLanes_four test3 w m fun j hj => by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    have : ((VExp.compress (.var 0) (.var 0) : VExp 4 .i32).eval s2.vars).toList.map BitVec.toNat =
        (ks ++ List.replicate z 0).map BitVec.toNat := by
      rw [← hk, ← hz, compress_eval g0 gm]; rfl
    have hp : writeWords (packed (4 * (b.size / 4) + 8) (kept b i)) (4 * (kept b i).length) 4
        ((ks ++ List.replicate z 0).map BitVec.toNat) = _ := packed_append _ _ _ _
    rw [← hkb] at hp
    exact congrArg (fun B => { s2 with bufs := #[B] }) ((congrArg (writeWords _ _ 4) this).trans hp)
  let c1 := ones4 m
  let c2 := turn4 [2, 3, 0, 1] c1
  let c3 := turn4 [1, 2, 3, 0] c2
  let s4 := s3.setVar (.vec 4 .i32, 3) c1
  have x4 : (Stmt.vset 4 .i32 3 (.sel .ne (.var 0 : VExp 4 .i1) (.splat (.lit 0#1)) (.splat (.lit 1#32))
      (.splat (.lit 0#32)))).exec inp s3 = s4 := by
    show s3.setVar (.vec 4 .i32, 3) (ones4 (s2.vars.get (.vec 4 .i1, 0))) = _
    rw [gm]
  let s5 := s4.setVar (.vec 4 .i32, 3) c2
  have x5 : (Stmt.vset 4 .i32 3 (.bin .add (.var 3) (.shuffle [2, 3, 0, 1] (.var (n := 4) 3) (.var 3)))).exec inp s4 = s5 := by
    show s4.setVar (.vec 4 .i32, 3) (turn4 [2, 3, 0, 1] (s4.vars.get (.vec 4 .i32, 3))) = _
    rw [show s4.vars.get (.vec 4 .i32, 3) = c1 from get_setVar _ _ _]
  let s6 := s5.setVar (.vec 4 .i32, 3) c3
  have x6 : (Stmt.vset 4 .i32 3 (.bin .add (.var 3) (.shuffle [1, 2, 3, 0] (.var (n := 4) 3) (.var 3)))).exec inp s5 = s6 := by
    show s5.setVar (.vec 4 .i32, 3) (turn4 [1, 2, 3, 0] (s5.vars.get (.vec 4 .i32, 3))) = _
    rw [show s5.vars.get (.vec 4 .i32, 3) = c2 from get_setVar _ _ _]
  let s7 := s6.setVar (.int .i32, 20) (BitVec.ofNat 32 ks.length)
  have x7 : (Stmt.lane 4 .i32 20 (.var 3) 0).exec inp s6 = s7 := by
    show s6.setVar (.int .i32, 20) ((show Vector (BitVec 32) 4 from s6.vars.get (.vec 4 .i32, 3)).toArray.getD 0 0) = _
    rw [show s6.vars.get (.vec 4 .i32, 3) = c3 from get_setVar _ _ _]
    exact congrArg (s6.setVar (.int .i32, 20)) ((count_four _ _ _ _).trans (congrArg _ hks.symm))
  have keep : ∀ v : Var, v ≠ (.int .i32, 20) → v ≠ (.vec 4 .i32, 3) → v ≠ (.vec 4 .i1, 0) → v ≠ (.vec 4 .i32, 0) →
      s7.vars.get v = s.vars.get v := fun v h1 h2 h3 h4 =>
    (get_setVar_ne _ _ h1).trans ((get_setVar_ne _ _ h2).trans ((get_setVar_ne _ _ h2).trans ((get_setVar_ne _ _ h2).trans
      ((get_setVar_ne _ _ h3).trans (get_setVar_ne _ _ h4)))))
  let s8 := s7.setVar (.i64, 13) (BitVec.ofNat 64 (4 * (kept b (i + 4)).length))
  have x8 : (set 13 (v64 13 + .bin .shl (.conv false .i64 (.var (w := .i32) 20)) (c64 2))).exec inp s7 = s8 := by
    have g : s7.vars.get (.i64, 13) = BitVec.ofNat 64 (4 * (kept b i).length) :=
      (keep _ (by decide) (by decide) (by decide) (by decide)).trans h.v13
    have g' : s7.vars.get (.int .i32, 20) = BitVec.ofNat 32 ks.length := get_setVar _ _ _
    exact congrArg (s7.setVar (.i64, 13)) ((next_eval g g').trans ((next_four (by omega) hkl).trans
      (by rw [hkb, List.length_append])))
  have : blockStep.exec inp s = s8 := by
    show Stmt.exec inp (set 13 _) (Stmt.exec inp (.lane ..) (Stmt.exec inp (.vset ..) (Stmt.exec inp (.vset ..)
      (Stmt.exec inp (.vset ..) (Stmt.exec inp (.vstore ..) (Stmt.exec inp (.vset ..) (Stmt.exec inp (.vload ..) s))))))) = s8
    rw [x1, x2, x3, x4, x5, x6, x7, x8]
  rw [this]
  have keep' : ∀ v : Var, v ≠ (.i64, 13) → v ≠ (.int .i32, 20) → v ≠ (.vec 4 .i32, 3) → v ≠ (.vec 4 .i1, 0) →
      v ≠ (.vec 4 .i32, 0) → s8.vars.get v = s.vars.get v := fun v h1 h2 h3 h4 h5 =>
    (get_setVar_ne _ _ h1).trans (keep v h2 h3 h4 h5)
  exact ⟨⟨h.ok, rfl, get_setVar _ _ _, (keep' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.v11⟩,
    (keep' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.v10,
    (keep' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.m1,
    (keep' _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.m2⟩

/-! ### Four words, lane by lane -/

/-- The constants of `lanesStep`. -/
structure Lanes (b : ByteArray) (s : St) : Prop extends Consts b s where
  m5 : s.vars.get (.vec 4 .i32, 5) = Vector.replicate 4 0#32
  m6 : s.vars.get (.vec 4 .i32, 6) = Vector.replicate 4 0xffffffff#32
  m7 : s.vars.get (.vec 4 .i32, 7) = Vector.replicate 4 4#32

theorem Lanes.of_eq {t : St} (h : Lanes b s) (h10 : t.vars.get (.i64, 10) = s.vars.get (.i64, 10))
    (hv : ∀ i, i ≠ 0 → i ≠ 3 → t.vars.get (.vec 4 .i32, i) = s.vars.get (.vec 4 .i32, i)) : Lanes b t :=
  ⟨⟨h10.trans h.v10, (hv 1 (by decide) (by decide)).trans h.m1, (hv 2 (by decide) (by decide)).trans h.m2⟩,
    (hv 5 (by decide) (by decide)).trans h.m5, (hv 6 (by decide) (by decide)).trans h.m6,
    (hv 7 (by decide) (by decide)).trans h.m7⟩

/-- A kept word, else 0. -/
def wordOr0 (x : BitVec 32) : BitVec 32 := if test3 x then x else 0
def sizeOr0 (x : BitVec 32) : BitVec 32 := if test3 x then 4 else 0
def maskOf (x : BitVec 32) : BitVec 32 := if test3 x then 0xffffffff else 0

theorem and_mask (x : BitVec 32) : x &&& maskOf x = wordOr0 x := by
  rw [maskOf, wordOr0]
  split
  · exact BitVec.and_allOnes
  · exact BitVec.and_zero

theorem mask_and (x : BitVec 32) : maskOf x &&& 4#32 = sizeOr0 x := by
  rw [maskOf, sizeOr0]; split <;> rfl

theorem masks_eval {env : Env} {x y z t : BitVec 32} (g0 : env.get (.vec 4 .i32, 0) = #v[x, y, z, t])
    (g1 : env.get (.vec 4 .i32, 1) = Vector.replicate 4 inv3) (g2 : env.get (.vec 4 .i32, 2) = Vector.replicate 4 max3)
    (g5 : env.get (.vec 4 .i32, 5) = Vector.replicate 4 0#32)
    (g6 : env.get (.vec 4 .i32, 6) = Vector.replicate 4 0xffffffff#32) :
    (VExp.sel .ule (.bin .mul (.var 0) (.var 1) : VExp 4 .i32) (.var 2) (.var 6) (.var 5) : VExp 4 .i32).eval env =
      #v[maskOf x, maskOf y, maskOf z, maskOf t] := by
  have e : (VExp.sel .ule (.bin .mul (.var 0) (.var 1) : VExp 4 .i32) (.var 2) (.var 6) (.var 5) : VExp 4 .i32).eval env =
      Vector.ofFn fun i : Fin 4 => if CmpOp.ule.eval (Vector.zipWith (VBin.eval .mul) #v[x, y, z, t] (Vector.replicate 4 inv3))[i]
        (Vector.replicate 4 max3)[i] then (Vector.replicate 4 0xffffffff#32)[i] else (Vector.replicate 4 0#32)[i] := by
    rw [← g0, ← g1, ← g2, ← g5, ← g6]; rfl
  rw [e]
  refine (congrArg Vector.ofFn (funext fun i => ?_)).trans ((ofFn_four fun i => maskOf #v[x, y, z, t][i]).trans
    (at_four maskOf x y z t))
  simp only [Fin.getElem_fin, Vector.getElem_zipWith, Vector.getElem_replicate]
  rfl

theorem zip_four {α : Type} (f : α → α → α) (x y z t x' y' z' t' : α) :
    Vector.zipWith f #v[x, y, z, t] #v[x', y', z', t'] = #v[f x x', f y y', f z z', f t t'] := by
  refine Vector.ext fun i hi => ?_
  rw [Vector.getElem_zipWith]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem and_eval {env : Env} {i j : Nat} {x y z t x' y' z' t' : BitVec 32} (g : env.get (.vec 4 .i32, i) = #v[x, y, z, t])
    (g' : env.get (.vec 4 .i32, j) = #v[x', y', z', t']) :
    (.bin .and_ (.var i) (.var j) : VExp 4 .i32).eval env = #v[x &&& x', y &&& y', z &&& z', t &&& t'] := by
  show Vector.zipWith (VBin.eval .and_) (env.get (.vec 4 .i32, i)) (env.get (.vec 4 .i32, j)) = _
  rw [g, g']; exact zip_four (VBin.and_.eval (n := 32)) x y z t x' y' z' t'

/-- After `i` words, with the next free byte in variable `p`. -/
structure Upto (b : ByteArray) (i p : Nat) (s : St) : Prop where
  ok : s.ok = true
  bufs : s.bufs = #[packed (4 * (b.size / 4) + 8) (kept b i)]
  free : s.vars.get (.i64, p) = BitVec.ofNat 64 (4 * (kept b i).length)

theorem lane_exec {x i j : Nat} {v : BitVec 32}
    (h : (show Vector (BitVec 32) 4 from s.vars.get (.vec 4 .i32, j)).toArray.getD i 0 = v) :
    (Stmt.lane 4 .i32 x (.var j) i).exec inp s = s.setVar (.int .i32, x) v := congrArg (s.setVar (.int .i32, x)) h

theorem laneStep_run (hb : b.size < 2 ^ 62) {i p q l : Nat} (hi : i < b.size / 4) (h : Upto b i p s)
    (h0 : (show Vector (BitVec 32) 4 from s.vars.get (.vec 4 .i32, 0)).toArray.getD l 0 = wordOr0 (wordAt b i))
    (h3 : (show Vector (BitVec 32) 4 from s.vars.get (.vec 4 .i32, 3)).toArray.getD l 0 = sizeOr0 (wordAt b i)) :
    Upto b (i + 1) q ((laneStep p q l).exec inp s) ∧ ∀ v : Var, v ≠ (.int .i32, 20) → v ≠ (.i64, q) →
      ((laneStep p q l).exec inp s).vars.get v = s.vars.get v := by
  have hl := kept_length b i
  have hp : ((.i64, p) : Var) ≠ (.int .i32, 20) := fun h => by cases h
  let s1 := s.setVar (.int .i32, 20) (wordOr0 (wordAt b i))
  have x1 : (Stmt.lane 4 .i32 20 (.var 0) l).exec inp s = s1 := lane_exec h0
  have g20 : s1.vars.get (.int .i32, 20) = wordOr0 (wordAt b i) := get_setVar _ _ _
  have gp : s1.vars.get (.i64, p) = BitVec.ofNat 64 (4 * (kept b i).length) := (get_setVar_ne _ _ hp).trans h.free
  let s2 := { s1 with bufs := #[packed (4 * (b.size / 4) + 8) (kept b (i + 1))] }
  have x2 : (Stmt.store .i32 0 (v64 p) (.var 20)).exec inp s1 = s2 := by
    rw [store_exec (w := .i32) (off := v64 p) (s := s1) (o := 4 * (kept b i).length) h.bufs gp (by omega)
      (by rw [size_packed]; show 4 * (kept b i).length + 4 ≤ _; omega)]
    have := packed_append (4 * (b.size / 4) + 8) (kept b i) (if test3 (wordAt b i) then [wordAt b i] else [])
      (if test3 (wordAt b i) then 0 else 1)
    rw [← kept_succ] at this
    show _ = { s1 with bufs := #[packed (4 * (b.size / 4) + 8) (kept b (i + 1))] }
    rw [← this, show (Exp.var (w := .i32) 20).eval s1.vars = _ from g20, wordOr0]
    cases test3 (wordAt b i) <;> rfl
  let s3 := s2.setVar (.int .i32, 20) (sizeOr0 (wordAt b i))
  have x3 : (Stmt.lane 4 .i32 20 (.var 3) l).exec inp s2 = s3 :=
    lane_exec ((congrArg (fun v : Vector (BitVec 32) 4 => v.toArray.getD l 0) (get_setVar_ne s _ (by decide))).trans h3)
  have g20' : s3.vars.get (.int .i32, 20) = sizeOr0 (wordAt b i) := get_setVar _ _ _
  have gp' : s3.vars.get (.i64, p) = BitVec.ofNat 64 (4 * (kept b i).length) := (get_setVar_ne _ _ hp).trans gp
  let s4 := s3.setVar (.i64, q) (BitVec.ofNat 64 (4 * (kept b (i + 1)).length))
  have x4 : (set q (v64 p + .conv false .i64 (.var (w := .i32) 20))).exec inp s3 = s4 := by
    refine congrArg (s3.setVar (.i64, q)) ?_
    show (show BitVec 64 from s3.vars.get (.i64, p)) + (show BitVec 32 from s3.vars.get (.int .i32, 20)).setWidth 64 = _
    rw [g20', gp', kept_succ, sizeOr0]
    cases test3 (wordAt b i)
    · rw [List.length_append]; exact (BitVec.ofNat_add _ 0).symm
    · rw [List.length_append]; exact (BitVec.ofNat_add _ 4).symm
  have : (laneStep p q l).exec inp s = s4 := by
    show Stmt.exec inp (set q _) (Stmt.exec inp (.lane ..) (Stmt.exec inp (.store ..) (Stmt.exec inp (.lane ..) s))) = s4
    rw [x1, x2, x3, x4]
  rw [this]
  exact ⟨⟨h.ok, rfl, get_setVar _ _ _⟩, fun v h1 h2 =>
    (get_setVar_ne _ _ h2).trans ((get_setVar_ne _ _ h1).trans (get_setVar_ne _ _ h1))⟩

theorem lane_get {v : Vector (BitVec 32) 4} {x y z t : BitVec 32} (h : v = #v[x, y, z, t]) :
    v.toArray.getD 0 0 = x ∧ v.toArray.getD 1 0 = y ∧ v.toArray.getD 2 0 = z ∧ v.toArray.getD 3 0 = t := by
  subst h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- The four stores. -/
theorem four_lanes (hb : b.size < 2 ^ 62) {i : Nat} (hi : i + 4 ≤ b.size / 4) {s4 : St} (u4 : Upto b i 13 s4)
    {w0 w3 : Vector (BitVec 32) 4} (g0 : s4.vars.get (.vec 4 .i32, 0) = w0) (g3 : s4.vars.get (.vec 4 .i32, 3) = w3)
    (e0 : w0 = #v[wordOr0 (wordAt b i), wordOr0 (wordAt b (i + 1)), wordOr0 (wordAt b (i + 2)), wordOr0 (wordAt b (i + 3))])
    (e3 : w3 = #v[sizeOr0 (wordAt b i), sizeOr0 (wordAt b (i + 1)), sizeOr0 (wordAt b (i + 2)), sizeOr0 (wordAt b (i + 3))]) :
    ∃ u, (laneStep 16 13 3).exec inp ((laneStep 15 16 2).exec inp ((laneStep 14 15 1).exec inp
      ((laneStep 13 14 0).exec inp s4))) = u ∧ Upto b (i + 4) 13 u ∧ ∀ v : Var, v ≠ (.int .i32, 20) → v ≠ (.i64, 13) → v ≠ (.i64, 14) → v ≠ (.i64, 15) →
      v ≠ (.i64, 16) → u.vars.get v = s4.vars.get v := by
  replace g0 := g0.trans e0
  replace g3 := g3.trans e3
  clear e0 e3
  obtain ⟨u5, k5⟩ := laneStep_run (inp := inp) (p := 13) (q := 14) (l := 0) hb (by omega)
    u4 (lane_get g0).1 (lane_get g3).1
  generalize hs5 : (laneStep 13 14 0).exec inp s4 = s5 at u5 k5
  obtain ⟨u6, k6⟩ := laneStep_run (inp := inp) (p := 14) (q := 15) (l := 1) hb (by omega) u5
    (lane_get ((k5 _ (by decide) (by decide)).trans g0)).2.1 (lane_get ((k5 _ (by decide) (by decide)).trans g3)).2.1
  generalize hs6 : (laneStep 14 15 1).exec inp s5 = s6 at u6 k6
  obtain ⟨u7, k7⟩ := laneStep_run (inp := inp) (p := 15) (q := 16) (l := 2) hb (by omega) u6
    (lane_get ((k6 _ (by decide) (by decide)).trans ((k5 _ (by decide) (by decide)).trans g0))).2.2.1
    (lane_get ((k6 _ (by decide) (by decide)).trans ((k5 _ (by decide) (by decide)).trans g3))).2.2.1
  generalize hs7 : (laneStep 15 16 2).exec inp s6 = s7 at u7 k7
  obtain ⟨u8, k8⟩ := laneStep_run (inp := inp) (p := 16) (q := 13) (l := 3) hb (by omega) u7
    (lane_get ((k7 _ (by decide) (by decide)).trans ((k6 _ (by decide) (by decide)).trans
      ((k5 _ (by decide) (by decide)).trans g0)))).2.2.2
    (lane_get ((k7 _ (by decide) (by decide)).trans ((k6 _ (by decide) (by decide)).trans
      ((k5 _ (by decide) (by decide)).trans g3)))).2.2.2
  generalize hs8 : (laneStep 16 13 3).exec inp s7 = s8 at u8 k8
  refine ⟨s8, rfl, u8, ?_⟩
  exact fun v a c d e f => (k8 v a c).trans ((k7 v a f).trans ((k6 v a e).trans (k5 v a d)))

theorem lanesStep_inv (h0 : inp 0 = b) (hb : b.size < 2 ^ 62) {i : Nat} (hi : i + 4 ≤ b.size / 4) (h : Inv b i s)
    (hc : Lanes b s) (h12 : s.vars.get (.i64, 12) = BitVec.ofNat 64 (4 * i)) :
    Inv b (i + 4) (lanesStep.exec inp s) ∧ Lanes b (lanesStep.exec inp s) := by
  let x := wordAt b i
  let y := wordAt b (i + 1)
  let z := wordAt b (i + 2)
  let t := wordAt b (i + 3)
  let s1 := s.setVar (.vec 4 .i32, 0) #v[x, y, z, t]
  have x1 : (Stmt.vload 4 .i32 0 (.inp 0) (v64 12)).exec inp s = s1 := vload_exec h0 h12 (by omega) (by omega) h.ok
  let s2 := s1.setVar (.vec 4 .i32, 3) #v[maskOf x, maskOf y, maskOf z, maskOf t]
  have x2 : (Stmt.vset 4 .i32 3 (.sel .ule (.bin .mul (.var 0) (.var 1) : VExp 4 .i32) (.var 2) (.var 6) (.var 5))).exec inp s1 =
      s2 := congrArg (s1.setVar (.vec 4 .i32, 3)) (masks_eval (get_setVar _ _ _)
        ((get_setVar_ne _ _ (by decide)).trans hc.m1) ((get_setVar_ne _ _ (by decide)).trans hc.m2)
        ((get_setVar_ne _ _ (by decide)).trans hc.m5) ((get_setVar_ne _ _ (by decide)).trans hc.m6))
  let w0 : Vector (BitVec 32) 4 := #v[wordOr0 x, wordOr0 y, wordOr0 z, wordOr0 t]
  let w3 : Vector (BitVec 32) 4 := #v[sizeOr0 x, sizeOr0 y, sizeOr0 z, sizeOr0 t]
  let s3 := s2.setVar (.vec 4 .i32, 0) w0
  have x3 : (Stmt.vset 4 .i32 0 (.bin .and_ (.var 0) (.var 3))).exec inp s2 = s3 := by
    refine congrArg (s2.setVar (.vec 4 .i32, 0)) ((and_eval ((get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _))
      (get_setVar _ _ _)).trans ?_)
    rw [and_mask, and_mask, and_mask, and_mask]
  let s4 := s3.setVar (.vec 4 .i32, 3) w3
  have x4 : (Stmt.vset 4 .i32 3 (.bin .and_ (.var 3) (.var 7))).exec inp s3 = s4 := by
    refine congrArg (s3.setVar (.vec 4 .i32, 3)) ((and_eval (x' := 4#32) (y' := 4#32) (z' := 4#32) (t' := 4#32)
      ((get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _))
      ((get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans
        hc.m7)))).trans ?_)
    rw [mask_and, mask_and, mask_and, mask_and]
  have k4 : ∀ v : Var, v ≠ (.vec 4 .i32, 0) → v ≠ (.vec 4 .i32, 3) → s4.vars.get v = s.vars.get v := fun v a c =>
    (get_setVar_ne _ _ c).trans ((get_setVar_ne _ _ a).trans ((get_setVar_ne _ _ c).trans (get_setVar_ne _ _ a)))
  have g0 : s4.vars.get (.vec 4 .i32, 0) = w0 := (get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _)
  have g3 : s4.vars.get (.vec 4 .i32, 3) = w3 := get_setVar _ _ _
  obtain ⟨s8, hs8, u8, k8⟩ := four_lanes (inp := inp) (s4 := s4) hb hi ⟨h.ok, h.bufs, (k4 _ (by decide) (by decide)).trans h.v13⟩ g0 g3 rfl rfl
  have : lanesStep.exec inp s = s8 := by
    show Stmt.exec inp (laneStep 16 13 3) (Stmt.exec inp (laneStep 15 16 2) (Stmt.exec inp (laneStep 14 15 1)
      (Stmt.exec inp (laneStep 13 14 0) (Stmt.exec inp (.vset ..) (Stmt.exec inp (.vset ..) (Stmt.exec inp (.vset ..)
        (Stmt.exec inp (.vload ..) s))))))) = s8
    rw [x1, x2, x3, x4, hs8]
  rw [this]
  have keep : ∀ v : Var, v ≠ (.int .i32, 20) → v ≠ (.i64, 13) → v ≠ (.i64, 14) → v ≠ (.i64, 15) → v ≠ (.i64, 16) →
      v ≠ (.vec 4 .i32, 0) → v ≠ (.vec 4 .i32, 3) → s8.vars.get v = s.vars.get v := fun v a b c d e f g =>
    (k8 v a b c d e).trans (k4 v f g)
  have vec : ∀ {j : Nat} {w : Var}, w.1 = .i64 ∨ w.1 = .int .i32 → ((.vec 4 .i32, j) : Var) ≠ w := by
    rintro j w (h | h) rfl <;> cases h
  exact ⟨⟨u8.ok, u8.bufs, u8.free, (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h.v11⟩,
    hc.of_eq (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) fun j h0 h3 =>
      keep _ (vec (.inr rfl)) (vec (.inl rfl)) (vec (.inl rfl)) (vec (.inl rfl)) (vec (.inl rfl))
        (fun h => h0 (Prod.mk.inj h).2) (fun h => h3 (Prod.mk.inj h).2)⟩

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

/-- The loop over blocks of four words, for each version: `C` is what its block needs. -/
theorem blocks_loop (hb : b.size < 2 ^ 62) {step : Stmt} {C : St → Prop}
    (c10 : ∀ {t}, C t → t.vars.get (.i64, 10) = BitVec.ofNat 64 (16 * (b.size / 16)))
    (c12 : ∀ {t} a, C t → C (t.setVar (.i64, 12) a))
    (hstep : ∀ {i t}, i + 4 ≤ b.size / 4 → Inv b i t → C t → t.vars.get (.i64, 12) = BitVec.ofNat 64 (4 * i) →
      Inv b (i + 4) (step.exec inp t) ∧ C (step.exec inp t)) (h : Inv b 0 s) (hc : C s) :
    let u := (Stmt.for_ 12 (c64 0) (v64 10) (c64 16) step).exec inp s
    Inv b (4 * (b.size / 16)) u ∧ C u := by
  intro u
  have hu : u = _ := for_exec (hi := v64 10) (l := 0) (n := b.size / 16) (d := 16) rfl
    ((c10 hc).trans (by congr 1; omega)) rfl (by omega) (by omega) h.ok
  rw [hu]
  have := loop_inv (f := fun i t => step.exec inp (t.setVar (.i64, 12) (BitVec.ofNat 64 i))) (d := 16)
    (fun j t => Inv b (4 * j) t ∧ C t) (b.size / 16) 0 s 0 ⟨h, hc⟩ fun j t hj ht =>
      hstep (i := 4 * (0 + j)) (by omega) (ht.1.set12 _) (c12 _ ht.2) ((get_setVar _ _ _).trans (by congr 1; omega))
  rw [Nat.zero_add] at this
  exact ⟨this.1.set12 _, c12 _ this.2⟩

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

theorem size_blocks (hb : b.size < 2 ^ 62) : (BitVec.ofNat 64 b.size >>> 4) <<< 4 = BitVec.ofNat 64 (16 * (b.size / 16)) := by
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
  have h0 : inputBuf [.bytes b] 0 = b := rfl
  let s1 := (set 11 bytesOfWords).exec (inputBuf [.bytes b]) (begin3 b)
  have i1 : Inv b 0 s1 := start_inv hb
  have g0 : s1.vars.get (.i64, 0) = BitVec.ofNat 64 b.size := (get_setVar_ne _ _ (by decide)).trans rfl
  let s2 := s1.setVar (.i64, 10) (BitVec.ofNat 64 (16 * (b.size / 16)))
  have x2 : (set 10 (.bin .shl (lshr (v64 0) 4) (c64 4))).exec (inputBuf [.bytes b]) s1 = s2 := by
    show s1.setVar (.i64, 10) (((show BitVec 64 from s1.vars.get (.i64, 0)) >>> 4) <<< 4) = _
    rw [g0, size_blocks hb]
  let s3 := s2.setVar (.vec 4 .i32, 1) (Vector.replicate 4 inv3)
  let s4 := s3.setVar (.vec 4 .i32, 2) (Vector.replicate 4 max3)
  let s5 := s4.setVar (.vec 4 .i32, 5) (Vector.replicate 4 0#32)
  let s6 := s5.setVar (.vec 4 .i32, 6) (Vector.replicate 4 0xffffffff#32)
  let s7 := s6.setVar (.vec 4 .i32, 7) (Vector.replicate 4 4#32)
  have i7 : Inv b 0 s7 := (((((i1.keep _ _ (by decide) (by decide)).keep _ _ (by decide) (by decide)).keep _ _ (by decide)
    (by decide)).keep _ _ (by decide) (by decide)).keep _ _ (by decide) (by decide)).keep _ _ (by decide) (by decide)
  have g7 : ∀ v : Var, v ≠ (.vec 4 .i32, 5) → v ≠ (.vec 4 .i32, 6) → v ≠ (.vec 4 .i32, 7) → s7.vars.get v = s4.vars.get v :=
    fun v a c d => (get_setVar_ne _ _ d).trans ((get_setVar_ne _ _ c).trans (get_setVar_ne _ _ a))
  have c7 : Lanes b s7 := ⟨⟨(g7 _ (by decide) (by decide) (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans
      ((get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _))),
    (g7 _ (by decide) (by decide) (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _)),
    (g7 _ (by decide) (by decide) (by decide)).trans (get_setVar _ _ _)⟩,
    (get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _)),
    (get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _), get_setVar _ _ _⟩
  have h := blocks_loop (inp := inputBuf [.bytes b]) hb (fun h => h.v10) (fun a h => h.of_eq (get_setVar_ne _ _ (by decide))
    fun _ _ _ => get_setVar_ne _ _ fun h => by cases h) (lanesStep_inv h0 hb) i7 c7
  have h := finish_run (inp := inputBuf [.bytes b]) hb
    (words_loop (lo := v64 10) (k := 4 * (b.size / 16)) h0 hb (by omega) (h.2.v10.trans (by congr 1; omega)) h.1)
  have e : filterBase.run [.bytes b] = finish.exec (inputBuf [.bytes b])
      ((Stmt.for_ 12 (v64 10) (v64 11) (c64 4) wordStep).exec (inputBuf [.bytes b])
        ((Stmt.for_ 12 (c64 0) (v64 10) (c64 16) lanesStep).exec (inputBuf [.bytes b]) s7)) := by
    refine (congrArg (filterBase.body.exec (inputBuf [.bytes b])) (start_eq hb)).trans ?_
    show finish.exec (inputBuf [.bytes b]) (Stmt.exec (inputBuf [.bytes b]) (.for_ 12 (v64 10) (v64 11) (c64 4) wordStep)
      (Stmt.exec (inputBuf [.bytes b]) (.for_ 12 (c64 0) (v64 10) (c64 16) lanesStep)
        (Stmt.exec (inputBuf [.bytes b]) (.vset 4 .i32 7 (.splat (.lit 4#32)))
        (Stmt.exec (inputBuf [.bytes b]) (.vset 4 .i32 6 (.splat (.lit 0xffffffff#32)))
        (Stmt.exec (inputBuf [.bytes b]) (.vset 4 .i32 5 (.splat (.lit 0#32)))
        (Stmt.exec (inputBuf [.bytes b]) (.vset 4 .i32 2 (.splat (.lit max3)))
        (Stmt.exec (inputBuf [.bytes b]) (.vset 4 .i32 1 (.splat (.lit inv3)))
          (Stmt.exec (inputBuf [.bytes b]) (set 10 (.bin .shl (lshr (v64 0) 4) (c64 4))) s1)))))))) = _
    rw [x2]; rfl
  exact run_into rfl e h

theorem sve_run (hb : b.size < 2 ^ 62) :
    filterSve.inBounds [.bytes b] = true ∧ filterSve.denote [.bytes b] = .buf (filtered b) := by
  have h0 : inputBuf [.bytes b] 0 = b := rfl
  let s1 := (set 11 bytesOfWords).exec (inputBuf [.bytes b]) (begin3 b)
  have i1 : Inv b 0 s1 := start_inv hb
  have g0 : s1.vars.get (.i64, 0) = BitVec.ofNat 64 b.size := (get_setVar_ne _ _ (by decide)).trans rfl
  let s2 := s1.setVar (.i64, 10) (BitVec.ofNat 64 (16 * (b.size / 16)))
  have x2 : (set 10 (.bin .shl (lshr (v64 0) 4) (c64 4))).exec (inputBuf [.bytes b]) s1 = s2 := by
    show s1.setVar (.i64, 10) (((show BitVec 64 from s1.vars.get (.i64, 0)) >>> 4) <<< 4) = _
    rw [g0, size_blocks hb]
  let s3 := s2.setVar (.vec 4 .i32, 1) (Vector.replicate 4 inv3)
  let s4 := s3.setVar (.vec 4 .i32, 2) (Vector.replicate 4 max3)
  have i4 : Inv b 0 s4 := ((i1.keep _ _ (by decide) (by decide)).keep _ _ (by decide) (by decide)).keep _ _ (by decide) (by decide)
  have c4 : Consts b s4 := ⟨(get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _)),
    (get_setVar_ne _ _ (by decide)).trans (get_setVar _ _ _), get_setVar _ _ _⟩
  have h := blocks_loop (inp := inputBuf [.bytes b]) hb Consts.v10 (fun a h => h.set12 a) (blockStep_inv h0 hb) i4 c4
  have h := finish_run (inp := inputBuf [.bytes b]) hb
    (words_loop (lo := v64 10) (k := 4 * (b.size / 16)) h0 hb (by omega) (h.2.v10.trans (by congr 1; omega)) h.1)
  have e : filterSve.run [.bytes b] = finish.exec (inputBuf [.bytes b])
      ((Stmt.for_ 12 (v64 10) (v64 11) (c64 4) wordStep).exec (inputBuf [.bytes b])
        ((Stmt.for_ 12 (c64 0) (v64 10) (c64 16) blockStep).exec (inputBuf [.bytes b]) s4)) := by
    refine (congrArg (filterSve.body.exec (inputBuf [.bytes b])) (start_eq hb)).trans ?_
    show finish.exec (inputBuf [.bytes b]) (Stmt.exec (inputBuf [.bytes b]) (.for_ 12 (v64 10) (v64 11) (c64 4) wordStep)
      (Stmt.exec (inputBuf [.bytes b]) (.for_ 12 (c64 0) (v64 10)
      (c64 16) blockStep) (Stmt.exec (inputBuf [.bytes b]) (.vset 4 .i32 2 (.splat (.lit max3)))
        (Stmt.exec (inputBuf [.bytes b]) (.vset 4 .i32 1 (.splat (.lit inv3)))
          (Stmt.exec (inputBuf [.bytes b]) (set 10 (.bin .shl (lshr (v64 0) 4) (c64 4))) s1))))) = _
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
  same k hk := by
    cases hk
    refine ⟨rfl, rfl, fun h hg => ?_⟩
    obtain ⟨b, rfl, hb⟩ := one_array h hg
    exact ⟨(sve_run hb).1, (sve_run hb).2.trans (base_run hb).2.symm⟩

end Entry
