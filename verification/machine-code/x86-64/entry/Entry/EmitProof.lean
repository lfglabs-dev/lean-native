import Entry.Emit
import Entry.FilterProof

/-!
# What the kernels of `Emit.lean` compute

`emit_base` and `emit_fast`: for every byte array below 2^62 bytes, every condition, every body and every choice of the constants they stay
in bounds and give `emitted`. The steps are those of `FilterProof.lean`.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower.Programs

variable {c : Term 32 .cond} {g : Term 32 .word} {cs : List Nat} {b : ByteArray} {inp : Nat → ByteArray} {s : St}

/-! ## What they compute -/

/-- `g` of the words that count, of the first `i`. -/
def got (c : Term 32 .cond) (g : Term 32 .word) (b : ByteArray) (i : Nat) : List (BitVec 32) :=
  ((wordsOf b i).filter fun x => c.den x).map fun x => g.den x

theorem got_length (b : ByteArray) (i : Nat) : (got c g b i).length ≤ i := by
  simpa [got, wordsOf] using List.length_filter_le (fun x => c.den x) (wordsOf b i)

theorem got_succ (b : ByteArray) (i : Nat) :
    got c g b (i + 1) = got c g b i ++ if c.den (wordAt b i) then [g.den (wordAt b i)] else [] := by
  rw [got, wordsOf_succ, List.filter_append, List.map_append, List.filter_cons, List.filter_nil]
  cases c.den (wordAt b i) <;> rfl

theorem got_block (b : ByteArray) (i n : Nat) : got c g b (i + n) = got c g b i ++
    (((List.finRange n).map fun j : Fin n => wordAt b (i + j)).filter fun x => c.den x).map fun x => g.den x := by
  have e : ((List.finRange n).map fun j : Fin n => wordAt b (i + j)) = (List.range n).map fun j => wordAt b (i + j) := by
    apply List.ext_getElem <;> simp
  rw [got, wordsOf, List.range_add, List.map_append, List.filter_append, List.map_append, List.map_map, e]; rfl

/-- The output buffer at the end. -/
def emitted (c : Term 32 .cond) (g : Term 32 .word) (b : ByteArray) : ByteArray :=
  writeLE (packed (4 * (b.size / 4) + 8) (got c g b (b.size / 4))) (4 * (b.size / 4)) 8 (got c g b (b.size / 4)).length

/-- After `i` words. Variable 12 is free. -/
structure Went (c : Term 32 .cond) (g : Term 32 .word) (b : ByteArray) (i : Nat) (s : St) : Prop where
  ok : s.ok = true
  bufs : s.bufs = #[packed (4 * (b.size / 4) + 8) (got c g b i)]
  v13 : s.vars.get (.i64, 13) = BitVec.ofNat 64 (4 * (got c g b i).length)
  v11 : s.vars.get (.i64, 11) = BitVec.ofNat 64 (4 * (b.size / 4))

theorem Went.keep {i : Nat} (h : Went c g b i s) (v : Var) (a : v.1.Val) (h13 : (.i64, 13) ≠ v) (h11 : (.i64, 11) ≠ v) :
    Went c g b i (s.setVar v a) :=
  ⟨h.ok, h.bufs, (get_setVar_ne _ _ h13).trans h.v13, (get_setVar_ne _ _ h11).trans h.v11⟩

/-- What only the loop over blocks needs. -/
structure Ahead (cs : List Nat) (b : ByteArray) (s : St) : Prop where
  v10 : s.vars.get (.i64, 10) = BitVec.ofNat 64 (64 * (b.size / 64))
  consts : Hoisted 16 .i32 cs s.vars

/-- The variables that the constants do not have. -/
structure Free (v : Var) : Prop where
  v10 : v ≠ (.i64, 10)
  consts : ∀ i, v ≠ (.vec 16 .i32, first + i)

theorem Ahead.keep (h : Ahead cs b s) {v : Var} (hv : Free v) (a : v.1.Val) : Ahead cs b (s.setVar v a) :=
  ⟨(get_setVar_ne _ _ hv.v10.symm).trans h.v10, fun i u hu => (get_setVar_ne _ _ (hv.consts i).symm).trans (h.consts i u hu)⟩

theorem free_ty {t : Ty} {i : Nat} (h1 : t ≠ .i64) (h2 : t ≠ .vec 16 .i32) : Free (t, i) :=
  ⟨fun e => h1 (congrArg Prod.fst e), fun _ e => h2 (congrArg Prod.fst e)⟩
theorem free_word {i : Nat} (h : i ≠ 10) : Free (.i64, i) :=
  ⟨fun e => h (congrArg Prod.snd e), fun _ e => Ty.noConfusion (congrArg Prod.fst e)⟩
theorem free_low {i : Nat} (h : i < first) : Free (.vec 16 .i32, i) :=
  ⟨fun e => Ty.noConfusion (congrArg Prod.fst e), fun j e => by have : i = first + j := congrArg Prod.snd e; omega⟩

/-! ## One word -/

theorem emitWord_inv (h0 : inp 0 = b) (hb : b.size < 2 ^ 62) {i : Nat} (hi : i < b.size / 4) (h : Went c g b i s)
    (h12 : s.vars.get (.i64, 12) = BitVec.ofNat 64 (4 * i)) : Went c g b (i + 1) ((emitWord c g).exec inp s) := by
  have hl := got_length (c := c) (g := g) b i
  let s0 := s.setVar (.int .i32, 20) (wordAt b i)
  have x0 : (Stmt.load .i32 20 (.inp 0) (v64 12)).exec inp s = s0 := load_exec h0 h12 (by omega) (by omega) h.ok
  have g0 : (Exp.var (w := .i32) 20).eval s0.vars = wordAt b i := get_setVar _ _ _
  let s1 := s0.setVar (.int .i1, 21) (BitVec.ofBool (c.den (wordAt b i)))
  have x1 : (Stmt.set .i1 21 (c.exp (w := .i32) (.var 20))).exec inp s0 = s1 :=
    congrArg (s0.setVar (.int .i1, 21)) ((c.exp_eval (w := .i32) s0.vars (.var 20)).trans (by rw [g0]; rfl))
  have g20 : (Exp.var (w := .i32) 20).eval s1.vars = wordAt b i := (get_setVar_ne _ _ (by decide)).trans g0
  have hc : (Exp.var (w := .i1) 21).eval s1.vars = BitVec.ofBool (c.den (wordAt b i)) := get_setVar _ _ _
  have hg : (g.exp (w := .i32) (.var 20)).eval s1.vars = g.den (wordAt b i) :=
    (g.exp_eval (w := .i32) s1.vars (.var 20)).trans (by rw [g20]; rfl)
  have g13 : s1.vars.get (.i64, 13) = BitVec.ofNat 64 (4 * (got c g b i).length) :=
    (get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans h.v13)
  let s2 := { s1 with bufs := #[packed (4 * (b.size / 4) + 8) (got c g b (i + 1))] }
  have x2 : (Stmt.store .i32 0 (v64 13) (.sel (.var 21) (g.exp (w := .i32) (.var 20)) (.lit 0))).exec inp s1 = s2 := by
    rw [store_exec (w := .i32) (off := v64 13) (s := s1) (o := 4 * (got c g b i).length) h.bufs g13 (by omega)
      (by rw [size_packed]; show 4 * (got c g b i).length + 4 ≤ _; omega)]
    rw [sel_eval hc, hg]
    have := packed_append (4 * (b.size / 4) + 8) (got c g b i) (if c.den (wordAt b i) then [g.den (wordAt b i)] else [])
      (if c.den (wordAt b i) then 0 else 1)
    rw [← got_succ] at this
    show _ = { s1 with bufs := #[packed (4 * (b.size / 4) + 8) (got c g b (i + 1))] }
    rw [← this]
    cases c.den (wordAt b i) <;> rfl
  let s3 := s2.setVar (.i64, 13) (BitVec.ofNat 64 (4 * (got c g b (i + 1)).length))
  have x3 : (set 13 (v64 13 + .sel (.var 21) (c64 4) (c64 0))).exec inp s2 = s3 := by
    show s2.setVar (.i64, 13) (BinOp.add.eval (n := 64) (s1.vars.get (.i64, 13)) ((Exp.sel (.var 21) (c64 4) (c64 0)).eval s1.vars)) = s3
    rw [sel_eval hc, g13]
    refine congrArg _ ?_
    rw [got_succ]
    cases c.den (wordAt b i)
    · rw [List.length_append]; exact (BitVec.ofNat_add _ 0).symm
    · rw [List.length_append]; exact (BitVec.ofNat_add _ 4).symm
  have : (emitWord c g).exec inp s = s3 := by
    show Stmt.exec inp (set 13 _) (Stmt.exec inp (.store ..) (Stmt.exec inp (.set ..) (Stmt.exec inp (.load ..) s))) = s3
    rw [x0, x1, x2, x3]
  rw [this]
  exact ⟨h.ok, rfl, get_setVar _ _ _,
    (get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans h.v11))⟩

/-! ## Sixteen words -/

/-- The lanes of `g` that a mask keeps. -/
theorem keptLanes_map {n : Nat} (p : BitVec 32 → Bool) (q : BitVec 32 → BitVec 32) (f : Fin n → BitVec 32) :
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

/-- What a step over sixteen words has to do. -/
def Steps (c : Term 32 .cond) (g : Term 32 .word) (cs : List Nat) (step : Stmt) : Prop :=
  ∀ {b : ByteArray} {inp : Nat → ByteArray} {s : St}, inp 0 = b → b.size < 2 ^ 62 → ∀ {i : Nat}, i + 16 ≤ b.size / 4 → Went c g b i s →
    Ahead cs b s → s.vars.get (.i64, 12) = BitVec.ofNat 64 (4 * i) →
    Went c g b (i + 16) (step.exec inp s) ∧ Ahead cs b (step.exec inp s)

theorem emitBlock_inv {m : VExp 16 .i1} {r : VExp 16 .i32} (hm : c.vexp 16 cs (w := .i32) (.var 0) = some m)
    (hr : g.vexp 16 cs (w := .i32) (.var 0) = some r) : Steps c g cs (emitBlock m r) := by
  intro b inp s h0 hb i hi h hc h12
  have hl := got_length (c := c) (g := g) b i
  let f : Fin 16 → BitVec 32 := fun j => wordAt b (i + j)
  let mask : Vector (BitVec 1) 16 := Vector.ofFn fun j => BitVec.ofBool (c.den (f j))
  let ks := (((List.finRange 16).map f).filter fun x => c.den x).map fun x => g.den x
  have hkl : ks.length ≤ 16 := by
    rw [List.length_map]; exact List.length_filter_le _ _
  have hkb : got c g b (i + 16) = got c g b i ++ ks := got_block b i 16
  let s1 := s.setVar (.vec 16 .i32, 0) (Vector.ofFn f)
  have x1 : (Stmt.vload 16 .i32 0 (.inp 0) (v64 12)).exec inp s = s1 := vload_exec h0 h12 (by omega) (by omega) h.ok
  have c1 : Ahead cs b s1 := hc.keep (free_low (by decide)) _
  have g1 : (VExp.var 0 : VExp 16 .i32).eval s1.vars = Vector.ofFn f := get_setVar _ _ _
  let s2 := s1.setVar (.vec 16 .i1, 0) mask
  have x2 : (Stmt.vset 16 .i1 0 m).exec inp s1 = s2 := congrArg (s1.setVar (.vec 16 .i1, 0)) (Term.vexp_eval c1.consts g1 c hm)
  have c2 : Ahead cs b s2 := c1.keep (free_ty (by decide) (by decide)) _
  have g2 : (VExp.var 0 : VExp 16 .i32).eval s2.vars = Vector.ofFn f := (get_setVar_ne _ _ (by decide)).trans g1
  have hr2 : r.eval s2.vars = Vector.ofFn fun j => g.den (f j) := Term.vexp_eval c2.consts g2 g hr
  have gm : s2.vars.get (.vec 16 .i1, 0) = mask := get_setVar _ _ _
  have g13 : s2.vars.get (.i64, 13) = BitVec.ofNat 64 (4 * (got c g b i).length) :=
    (get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans h.v13)
  let s3 := { s2 with bufs := #[packed (4 * (b.size / 4) + 8) (got c g b (i + 16))] }
  have x3 : (Stmt.vstore 16 .i32 0 (v64 13) (.compress (.var 0) r)).exec inp s2 = s3 := by
    rw [vstore_exec (off := v64 13) (s := s2) (o := 4 * (got c g b i).length) h.bufs g13 (by omega) (by rw [size_packed]; omega)]
    obtain ⟨z, hz⟩ := pack_lanes mask (Vector.ofFn fun j => g.den (f j))
    have hk : keptLanes mask (Vector.ofFn fun j => g.den (f j)) = ks := keptLanes_map (fun x => c.den x) (fun x => g.den x) f
    have he : (VExp.compress (.var 0) r : VExp 16 .i32).eval s2.vars = pack mask (Vector.ofFn fun j => g.den (f j)) := by
      rw [← gm, ← hr2]; rfl
    have : ((VExp.compress (.var 0) r : VExp 16 .i32).eval s2.vars).toList.map BitVec.toNat =
        (ks ++ List.replicate z 0).map BitVec.toNat := by
      rw [← hk, ← hz, he]; rfl
    have hp : writeWords (packed (4 * (b.size / 4) + 8) (got c g b i)) (4 * (got c g b i).length) 4
        ((ks ++ List.replicate z 0).map BitVec.toNat) = _ := packed_append _ _ _ _
    rw [← hkb] at hp
    exact congrArg (fun B => { s2 with bufs := #[B] }) ((congrArg (writeWords _ _ 4) this).trans hp)
  let s4 := s3.setVar (.vec 16 .i32, 3) (ones mask)
  have x4 : (Stmt.vset 16 .i32 3 (.sel .ne (.var 0 : VExp 16 .i1) (.splat (.lit 0#1)) (.splat (.lit 1#32))
      (.splat (.lit 0#32)))).exec inp s3 = s4 := by
    show s3.setVar (.vec 16 .i32, 3) (ones (s2.vars.get (.vec 16 .i1, 0))) = _
    rw [gm]
  let c5 := turned 8 (ones mask)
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
    exact congrArg (s8.setVar (.int .i32, 20)) ((count_lanes (fun x => c.den x) f).trans (by rw [← List.length_map]))
  have k9 : Went c g b (i + 16) (s9.setVar (.i64, 13) (BitVec.ofNat 64 (4 * (got c g b (i + 16)).length))) := by
    refine ⟨h.ok, rfl, get_setVar _ _ _, ?_⟩
    iterate 8 refine (get_setVar_ne _ _ (by decide)).trans ?_
    exact (get_setVar_ne _ _ (by decide)).trans h.v11
  have c9 : Ahead cs b s9 := by
    have c3 : Ahead cs b s3 := ⟨c2.v10, c2.consts⟩
    have low : Free (.vec 16 .i32, 3) := free_low (by decide)
    exact ((((((c3.keep low _).keep low _).keep low _).keep low _).keep low _).keep (free_ty (by decide) (by decide)) _)
  have x10 : (set 13 (v64 13 + .bin .shl (.conv false .i64 (.var (w := .i32) 20)) (c64 2))).exec inp s9 =
      s9.setVar (.i64, 13) (BitVec.ofNat 64 (4 * (got c g b (i + 16)).length)) := by
    have a : s9.vars.get (.i64, 13) = BitVec.ofNat 64 (4 * (got c g b i).length) := by
      iterate 6 refine (get_setVar_ne _ _ (by decide)).trans ?_
      exact g13
    have a' : s9.vars.get (.int .i32, 20) = BitVec.ofNat 32 ks.length := get_setVar _ _ _
    exact congrArg (s9.setVar (.i64, 13)) ((next_eval a a').trans ((next_free (by omega) hkl).trans
      (by rw [hkb, List.length_append])))
  have : (emitBlock m r).exec inp s = s9.setVar (.i64, 13) (BitVec.ofNat 64 (4 * (got c g b (i + 16)).length)) := by
    show Stmt.exec inp (set 13 _) (Stmt.exec inp (.lane ..) (Stmt.exec inp (turn 1) (Stmt.exec inp (turn 2)
      (Stmt.exec inp (turn 4) (Stmt.exec inp (turn 8) (Stmt.exec inp (.vset ..) (Stmt.exec inp (.vstore ..)
        (Stmt.exec inp (.vset ..) (Stmt.exec inp (.vload ..) s))))))))) = _
    rw [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10]
  rw [this]
  exact ⟨k9, c9.keep (free_word (by decide)) _⟩

theorem mapBlock_inv {r : VExp 16 .i32} (hr : g.vexp 16 cs (w := .i32) (.var 0) = some r) : Steps (.bool true) g cs (mapBlock r) := by
  intro b inp s h0 hb i hi h hc h12
  let f : Fin 16 → BitVec 32 := fun j => wordAt b (i + j)
  have all : ∀ {l : List (BitVec 32)}, (l.filter fun x => (Term.bool true : Term 32 .cond).den x) = l :=
    fun {l} => List.filter_eq_self.mpr fun _ _ => rfl
  have hl : ∀ i, (got (.bool true) g b i).length = i := fun i => by rw [got, all]; simp [wordsOf]
  have hkb : got (.bool true) g b (i + 16) = got (.bool true) g b i ++ ((List.finRange 16).map f).map fun x => g.den x := by
    rw [got_block b i 16, all]
  let s1 := s.setVar (.vec 16 .i32, 0) (Vector.ofFn f)
  have x1 : (Stmt.vload 16 .i32 0 (.inp 0) (v64 12)).exec inp s = s1 := vload_exec h0 h12 (by omega) (by omega) h.ok
  have c1 : Ahead cs b s1 := hc.keep (free_low (by decide)) _
  have g1 : (VExp.var 0 : VExp 16 .i32).eval s1.vars = Vector.ofFn f := get_setVar _ _ _
  have hr1 : r.eval s1.vars = Vector.ofFn fun j => g.den (f j) := Term.vexp_eval c1.consts g1 g hr
  have g13 : s1.vars.get (.i64, 13) = BitVec.ofNat 64 (4 * (got (.bool true) g b i).length) :=
    (get_setVar_ne _ _ (by decide)).trans h.v13
  let s2 := { s1 with bufs := #[packed (4 * (b.size / 4) + 8) (got (.bool true) g b (i + 16))] }
  have x2 : (Stmt.vstore 16 .i32 0 (v64 13) r).exec inp s1 = s2 := by
    rw [vstore_exec (off := v64 13) (s := s1) (o := 4 * (got (.bool true) g b i).length) h.bufs g13 (by rw [hl]; omega)
      (by rw [size_packed, hl]; omega)]
    have : (r.eval s1.vars).toList.map BitVec.toNat = ((((List.finRange 16).map f).map fun x => g.den x) ++ List.replicate 0 0).map BitVec.toNat := by
      rw [hr1]; rfl
    have hp : writeWords (packed (4 * (b.size / 4) + 8) (got (.bool true) g b i)) (4 * (got (.bool true) g b i).length) 4
        ((((List.finRange 16).map f).map fun x => g.den x) ++ List.replicate 0 0 |>.map BitVec.toNat) = _ := packed_append _ _ _ _
    rw [← hkb] at hp
    exact congrArg (fun B => { s1 with bufs := #[B] }) ((congrArg (writeWords _ _ 4) this).trans hp)
  have x3 : (set 13 (v64 13 + c64 64)).exec inp s2 = s2.setVar (.i64, 13) (BitVec.ofNat 64 (4 * (got (.bool true) g b (i + 16)).length)) := by
    show s2.setVar (.i64, 13) (BinOp.add.eval (n := 64) (s1.vars.get (.i64, 13)) 64#64) = _
    rw [g13, hl, hl]
    exact congrArg _ (BitVec.ofNat_add (4 * i) 64).symm
  have : (mapBlock r).exec inp s = s2.setVar (.i64, 13) (BitVec.ofNat 64 (4 * (got (.bool true) g b (i + 16)).length)) := by
    show Stmt.exec inp (set 13 _) (Stmt.exec inp (.vstore ..) (Stmt.exec inp (.vload ..) s)) = _
    rw [x1, x2, x3]
  rw [this]
  exact ⟨⟨h.ok, rfl, get_setVar _ _ _, (get_setVar_ne _ _ (by decide)).trans ((get_setVar_ne _ _ (by decide)).trans h.v11)⟩,
    Ahead.keep (s := s2) ⟨c1.v10, c1.consts⟩ (free_word (by decide)) _⟩

/-! ## The programs -/

/-- The loop over the words from word `k` on. -/
theorem emit_words (h0 : inp 0 = b) (hb : b.size < 2 ^ 62) {lo : Exp .i64} {k : Nat} (hk : k ≤ b.size / 4)
    (hlo : lo.eval s.vars = BitVec.ofNat 64 (4 * k)) (h : Went c g b k s) :
    Went c g b (b.size / 4) ((Stmt.for_ 12 lo (v64 11) (c64 4) (emitWord c g)).exec inp s) := by
  rw [for_exec (hi := v64 11) (l := 4 * k) (n := b.size / 4 - k) (d := 4) hlo
    (h.v11.trans (by congr 1; omega)) rfl (by omega) (by omega) h.ok]
  refine Went.keep ?_ _ _ (by decide) (by decide)
  have := loop_inv (f := fun i t => (emitWord c g).exec inp (t.setVar (.i64, 12) (BitVec.ofNat 64 i))) (d := 4) (Went c g b)
    (b.size / 4 - k) (4 * k) s k h fun j t hj ht =>
      emitWord_inv h0 hb (by omega) (ht.keep _ _ (by decide) (by decide)) ((get_setVar _ _ _).trans (by congr 1; omega))
  rwa [show k + (b.size / 4 - k) = b.size / 4 by omega] at this

/-- The loop over blocks of sixteen words. -/
theorem emit_blocks {step : Stmt} (hs : Steps c g cs step) (h0 : inp 0 = b) (hb : b.size < 2 ^ 62) (h : Went c g b 0 s)
    (hc : Ahead cs b s) :
    let u := (Stmt.for_ 12 (c64 0) (v64 10) (c64 64) step).exec inp s
    Went c g b (16 * (b.size / 64)) u ∧ Ahead cs b u := by
  intro u
  have hu : u = _ := for_exec (hi := v64 10) (l := 0) (n := b.size / 64) (d := 64) rfl
    (hc.v10.trans (by congr 1; omega)) rfl (by omega) (by omega) h.ok
  rw [hu]
  have := loop_inv (f := fun i t => step.exec inp (t.setVar (.i64, 12) (BitVec.ofNat 64 i))) (d := 64)
    (fun j t => Went c g b (16 * j) t ∧ Ahead cs b t) (b.size / 64) 0 s 0 ⟨h, hc⟩ fun j t hj ht =>
      hs (i := 16 * (0 + j)) h0 hb (by omega) (ht.1.keep _ _ (by decide) (by decide)) (ht.2.keep (free_word (by decide)) _)
        ((get_setVar _ _ _).trans (by congr 1; omega))
  rw [Nat.zero_add] at this
  exact ⟨this.1.keep _ _ (by decide) (by decide), this.2.keep (free_word (by decide)) _⟩

theorem emit_finish (hb : b.size < 2 ^ 62) (h : Went c g b (b.size / 4) s) :
    (finish.exec inp s).ok = true ∧ (finish.exec inp s).bufs = #[emitted c g b] := by
  have hl := got_length (c := c) (g := g) b (b.size / 4)
  have : finish.exec inp s = _ := store_exec (s := s) (o := 4 * (b.size / 4)) h.bufs h.v11 (by omega)
    (by rw [size_packed]; exact Nat.le_refl _)
  rw [this]
  refine ⟨h.ok, ?_⟩
  have e : ((lshr (v64 13) 2).eval s.vars).toNat = (got c g b (b.size / 4)).length := by
    show ((show BitVec 64 from s.vars.get (.i64, 13)) >>> 2).toNat = _
    rw [h.v13, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [e]; rfl

/-- The constants are in their variables, and the other variables are as before. -/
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

theorem emit_start (hb : b.size < 2 ^ 62) : Went c g b 0 ((set 11 bytesOfWords).exec inp (begin3 b)) := by
  have ok : (begin3 b).ok = true := by
    show (true && decide (4 * (b.size / 4) + 8 < 2 ^ 63)) = true
    rw [decide_eq_true (by omega)]; rfl
  exact ⟨ok, rfl, rfl, (get_setVar _ _ _).trans (size_words hb)⟩

theorem emit_base {name : String} (hb : b.size < 2 ^ 62) :
    (emitBase name c g).inBounds [.bytes b] = true ∧ (emitBase name c g).denote [.bytes b] = .buf (emitted c g b) := by
  have e : (emitBase name c g).run [.bytes b] = finish.exec (inputBuf [.bytes b])
      ((Stmt.for_ 12 (c64 0) (v64 11) (c64 4) (emitWord c g)).exec (inputBuf [.bytes b])
        ((set 11 bytesOfWords).exec (inputBuf [.bytes b]) (begin3 b))) :=
    congrArg ((emitBase name c g).body.exec (inputBuf [.bytes b])) (start_eq hb)
  exact run_into rfl e (emit_finish hb (emit_words (inp := inputBuf [.bytes b]) (lo := c64 0) (k := 0) rfl hb (Nat.zero_le _) rfl
    (emit_start hb)))

theorem emit_fast {name : String} {k : K} (hk : emitFast name c g cs = some k) (hb : b.size < 2 ^ 62) :
    k.params = [.bytes] ∧ k.out = .into (bytesOfWords + c64 8) ∧
      k.inBounds [.bytes b] = true ∧ k.denote [.bytes b] = .buf (emitted c g b) := by
  simp only [emitFast, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hk
  obtain ⟨r, hr, step, hstep, rfl⟩ := hk
  have hs : Steps c g cs step := by
    unfold emitStep at hstep
    split at hstep
    · rename_i e; cases hstep; subst e; exact mapBlock_inv hr
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hstep
      exact emitBlock_inv hm hr
  refine ⟨rfl, rfl, ?_⟩
  have h0 : inputBuf [.bytes b] 0 = b := rfl
  let s1 := (set 11 bytesOfWords).exec (inputBuf [.bytes b]) (begin3 b)
  have i1 : Went c g b 0 s1 := emit_start hb
  have g0 : s1.vars.get (.i64, 0) = BitVec.ofNat 64 b.size := (get_setVar_ne _ _ (by decide)).trans rfl
  let s2 := s1.setVar (.i64, 10) (BitVec.ofNat 64 (64 * (b.size / 64)))
  have x2 : (set 10 (.bin .shl (lshr (v64 0) 6) (c64 6))).exec (inputBuf [.bytes b]) s1 = s2 := by
    show s1.setVar (.i64, 10) (((show BitVec 64 from s1.vars.get (.i64, 0)) >>> 6) <<< 6) = _
    rw [g0, size_blocks hb]
  have i2 : Went c g b 0 s2 := i1.keep _ _ (by decide) (by decide)
  let s4 := (hoist 16 .i32 first cs).exec (inputBuf [.bytes b]) s2
  obtain ⟨h1, h2, h3, h4⟩ := hoist_exec (inp := inputBuf [.bytes b]) cs first s2
  have word : ∀ {i : Nat} (j : Nat), ((.i64, i) : Var) ≠ (.vec 16 .i32, first + j) := fun _ e => Ty.noConfusion (congrArg Prod.fst e)
  have i4 : Went c g b 0 s4 := ⟨h1.trans i2.ok, h2.trans i2.bufs, (h3 _ word).trans i2.v13, (h3 _ word).trans i2.v11⟩
  have c4 : Ahead cs b s4 := ⟨(h3 _ word).trans (get_setVar _ _ _), h4⟩
  have h := emit_blocks (inp := inputBuf [.bytes b]) hs h0 hb i4 c4
  have h := emit_finish (inp := inputBuf [.bytes b]) hb
    (emit_words (lo := v64 10) (k := 16 * (b.size / 64)) h0 hb (by omega) (h.2.v10.trans (by congr 1; omega)) h.1)
  refine run_into rfl ((congrArg (Stmt.exec (inputBuf [.bytes b]) _) (start_eq hb)).trans ?_) h
  show finish.exec (inputBuf [.bytes b]) (Stmt.exec (inputBuf [.bytes b]) (.for_ 12 (v64 10) (v64 11) (c64 4) (emitWord c g))
    (Stmt.exec (inputBuf [.bytes b]) (.for_ 12 (c64 0) (v64 10) (c64 64) step) (Stmt.exec (inputBuf [.bytes b]) (hoist 16 .i32 first cs)
      (Stmt.exec (inputBuf [.bytes b]) (set 10 (.bin .shl (lshr (v64 0) 6) (c64 6))) s1)))) = _
  rw [x2]

/-! ## The rule -/

theorem emitted_simp (c : Term 32 .cond) (g : Term 32 .word) (b : ByteArray) : emitted c.simp g.simp b = emitted c g b := by
  have e : ∀ i, got c.simp g.simp b i = got c g b i := fun i => by simp only [got, Term.simp_den]
  simp only [emitted, e]

theorem emit_array {name : String} {xs : List Arg} (h : Typed [.bytes] xs) (hg : (emitPlan name c g cs).guard.holds xs = true) :
    ∃ b, xs = [.bytes b] ∧ b.size < 2 ^ 62 := by
  obtain ⟨b, rfl, hb⟩ := typed_bytes h
  exact ⟨b, rfl, below hb (Bool.and_eq_true_iff.mp hg).1⟩

/-- `emitPlan` with its proofs, for every condition and every body. -/
def emitRule (name : String) (c : Term 32 .cond) (g : Term 32 .word) (cs : List Nat) : Rule where
  toPlan := emitPlan name c g cs
  bounds h hg := by
    obtain ⟨b, rfl, hb⟩ := emit_array h hg
    exact (emit_base hb).1
  same k fs hk := by
    obtain ⟨k', hk', e⟩ := Option.map_eq_some_iff.mp hk
    cases e
    have := fun {b} => emit_fast (b := b) hk'
    refine ⟨(this (b := .empty) (by decide)).1, (this (b := .empty) (by decide)).2.1, fun h hg => ?_⟩
    obtain ⟨b, rfl, hb⟩ := emit_array h hg
    exact ⟨(this hb).2.2.1, (this hb).2.2.2.trans (emit_base hb).2.symm⟩

end Entry
