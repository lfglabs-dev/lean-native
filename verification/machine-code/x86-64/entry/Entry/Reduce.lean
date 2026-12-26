import Entry.Fold
import Entry.EmitProof
import Rules.Reduce

/-!
# One loop for every minimum, maximum, and fold of bits over an array

`joinRule op g i`: for every operation of `Join` and every body `g` on 64 bits, two kernels that join `g` of all elements to `i`, one element or
eight at a time. The proof is one for all operations and bodies: the operations may be done in any order.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop Loops

/-! ## The kernels -/

/-- Lane by lane. The minimum and the maximum are a comparison and a choice, for the loop language has no operation for them on lanes of 64 bits. -/
def Join.vexp : Join → VExp 8 .i64 → VExp 8 .i64 → VExp 8 .i64
  | .xor, a, b => .bin .xor a b
  | .and, a, b => .bin .and_ a b
  | .or, a, b => .bin .or_ a b
  | .min, a, b => .sel .ult a b a b
  | .max, a, b => .sel .ult a b b a

theorem Join.vexp_eval (op : Join) (a b : VExp 8 .i64) (env : Env) :
    (op.vexp a b).eval env = Vector.zipWith op.den (a.eval env) (b.eval env) := by
  cases op with
  | xor | and | or => rfl
  | min | max =>
    apply Vector.ext
    intro j hj
    rw [Vector.getElem_zipWith]
    exact Vector.getElem_ofFn _

/-- Vectors of 8 words: 0 elements, 1 what the body makes of them, 2 the result so far. -/
def joinBlock (op : Join) (r : VExp 8 .i64) : Stmt := block [
  .vload 8 .i64 0 (.inp 0) (.bin .shl (v64 1) (c64 3)),
  .vset 8 .i64 0 (.bin .lshr (.var 0) (.splat (.lit 1#64))),
  .vset 8 .i64 1 r,
  .vset 8 .i64 2 (op.vexp (.var 2) (.var 1))]

/-- Every lane of vector 2 joined with the lane `d` further on, around the end. -/
def swirl (op : Join) (d : Nat) : Stmt :=
  .vset 8 .i64 2 (op.vexp (.var 2) (.shuffle ((List.range 8).map fun i => (i + d) % 8) (.var (n := 8) 2) (.var 2)))

/-- The kernel for eight elements at a time. None: the body has no vector form. -/
def joinFast (name : String) (op : Join) (g : Term 64 .word) (e : Exp .i64) (i : Nat) (cs : List Nat) : Option K := do
  let r ← g.vexp 8 cs (w := .i64) (.var 0)
  return {
    name := name ++ "_avx512"
    params := [.bytes]
    body := block [set 3 (c64 i), set 10 (.bin .shl (lshr (v64 0) 6) (c64 3)), hoist 8 .i64 first cs,
      .vset 8 .i64 2 (.splat (.lit (BitVec.ofNat 64 (op.unit 64)))),
      .for_ 1 (c64 0) (v64 10) (c64 8) (joinBlock op r),
      swirl op 4, swirl op 2, swirl op 1, .lane 8 .i64 5 (.var 2) 0, set 3 (op.exp (v64 3) (v64 5)),
      .for_ 1 (v64 10) (lshr (v64 0) 3) (c64 1) (joinBody op e)]
    out := .word .i64 (v64 3) }

variable {op : Join} {g : BitVec 64 → BitVec 64} {i : Nat} {b : ByteArray} {inp : Nat → ByteArray} {s : St} {e : Exp .i64}

/-! ## Eight at a time -/

/-- All lanes joined, in the order of the shuffles. -/
def across (op : Join) (v : Vector (BitVec 64) 8) : BitVec 64 :=
  op.den (op.den (op.den v[0] v[4]) (op.den v[2] v[6])) (op.den (op.den v[1] v[5]) (op.den v[3] v[7]))

theorem across_zip (v w : Vector (BitVec 64) 8) : across op (Vector.zipWith op.den v w) = op.den (across op v) (across op w) := by
  simp only [across, Vector.getElem_zipWith]; ac_rfl

theorem across_unit : across op (Vector.ofFn fun _ => BitVec.ofNat 64 (op.unit 64)) = BitVec.ofNat 64 (op.unit 64) := by
  simp only [across, Vector.getElem_ofFn, op.unit_right]

def lanes8 (b : ByteArray) (o : Nat) : Vector (BitVec 64) 8 := Vector.ofFn fun j => boxedAt b (o + j)

theorem vload8_exec {x j o : Nat} {off : Exp .i64} (h0 : inp j = b) (ho : off.eval s.vars = BitVec.ofNat 64 (8 * o))
    (hs : 8 * o + 64 ≤ b.size) (hl : 8 * o < 2 ^ 64) (hk : s.ok = true) :
    (Stmt.vload 8 .i64 x (.inp j) off).exec inp s = s.setVar (.vec 8 .i64, x) (lanes8 b o) := by
  have : s.need (decide ((off.eval s.vars).toNat + 8 * 8 ≤ b.size) && laneOk 8 .i64) = s := by
    rw [at_ ho hl, decide_eq_true hs, show laneOk 8 .i64 = true from by decide]
    cases s; simp only [St.need, Bool.and_true]
  show (s.need (decide ((off.eval s.vars).toNat + 8 * 8 ≤ (inp j).size) && laneOk 8 .i64)).setVar (.vec 8 .i64, x)
    (Vector.ofFn fun i : Fin 8 => BitVec.ofNat 64 (readLE (inp j) ((off.eval s.vars).toNat + i * 8) 8)) = _
  rw [h0, this, at_ ho hl]
  refine congrArg (s.setVar (.vec 8 .i64, x)) (congrArg Vector.ofFn (funext fun i => ?_))
  rw [boxedAt, Nat.mul_add, Nat.mul_comm i.val 8]

/-- After `k` blocks. -/
structure Blocks (op : Join) (g : BitVec 64 → BitVec 64) (i : Nat) (cs : List Nat) (b : ByteArray) (k : Nat) (s : St) : Prop where
  ok : s.ok = true
  v0 : s.vars.get (.i64, 0) = BitVec.ofNat 64 b.size
  v3 : s.vars.get (.i64, 3) = BitVec.ofNat 64 i
  v10 : s.vars.get (.i64, 10) = BitVec.ofNat 64 (8 * (b.size / 64))
  consts : Hoisted 8 .i64 cs s.vars
  sofar : op.den (BitVec.ofNat 64 i) (across op (s.vars.get (.vec 8 .i64, 2))) = met op g i b (8 * k)

/-- Variables that the blocks may write. -/
structure Spare (v : Var) : Prop where
  v0 : v ≠ (.i64, 0)
  v3 : v ≠ (.i64, 3)
  v10 : v ≠ (.i64, 10)
  consts : ∀ j, v ≠ (.vec 8 .i64, first + j)

theorem spare_low {j : Nat} (h : j < first) : Spare (.vec 8 .i64, j) :=
  ⟨fun e => Ty.noConfusion (congrArg Prod.fst e), fun e => Ty.noConfusion (congrArg Prod.fst e), fun e => Ty.noConfusion (congrArg Prod.fst e),
    fun k e => by have : j = first + k := congrArg Prod.snd e; omega⟩
theorem spare_word {j : Nat} (h0 : j ≠ 0) (h3 : j ≠ 3) (h10 : j ≠ 10) : Spare (.i64, j) :=
  ⟨fun e => h0 (congrArg Prod.snd e), fun e => h3 (congrArg Prod.snd e), fun e => h10 (congrArg Prod.snd e),
    fun _ e => Ty.noConfusion (congrArg Prod.fst e)⟩

theorem Blocks.keep {cs : List Nat} {k k' : Nat} (h : Blocks op g i cs b k s) {v : Var} (hv : Spare v) (a : v.1.Val)
    (h2 : op.den (BitVec.ofNat 64 i) (across op ((s.setVar v a).vars.get (.vec 8 .i64, 2))) = met op g i b (8 * k')) :
    Blocks op g i cs b k' (s.setVar v a) :=
  ⟨h.ok, (get_setVar_ne _ _ hv.v0.symm).trans h.v0, (get_setVar_ne _ _ hv.v3.symm).trans h.v3, (get_setVar_ne _ _ hv.v10.symm).trans h.v10,
    fun j u hu => (get_setVar_ne _ _ (hv.consts j).symm).trans (h.consts j u hu), h2⟩

theorem Blocks.pass {cs : List Nat} {k : Nat} (h : Blocks op g i cs b k s) {v : Var} (hv : Spare v) (a : v.1.Val)
    (h2 : (.vec 8 .i64, 2) ≠ v) : Blocks op g i cs b k (s.setVar v a) :=
  h.keep hv a (by rw [get_setVar_ne _ _ h2]; exact h.sofar)

/-- Eight elements more. -/
theorem den8 (a : BitVec 64) (x : Nat → BitVec 64) :
    op.den (op.den (op.den (op.den (op.den (op.den (op.den (op.den a (x 0)) (x 1)) (x 2)) (x 3)) (x 4)) (x 5)) (x 6)) (x 7) =
      op.den a (across op (Vector.ofFn fun j : Fin 8 => x j)) := by
  simp only [across, Vector.getElem_ofFn]
  generalize x 0 = x0, x 1 = x1, x 2 = x2, x 3 = x3, x 4 = x4, x 5 = x5, x 6 = x6, x 7 = x7
  ac_rfl

theorem met_block (k : Nat) : met op g i b (8 * (k + 1)) =
    op.den (met op g i b (8 * k)) (across op (Vector.ofFn fun j : Fin 8 => g (boxedAt b (8 * k + j) >>> 1))) := by
  rw [Nat.mul_succ, met_add]
  generalize met op g i b (8 * k) = a
  exact den8 a fun j => g (boxedAt b (8 * k + j) >>> 1)

theorem shr1 (x : BitVec 64) : VBin.eval .lshr x 1#64 = x >>> 1 := rfl

theorem joinBlock_inv {t : Term 64 .word} {cs : List Nat} {r : VExp 8 .i64} (hr : t.vexp 8 cs (w := .i64) (.var 0) = some r) (h0 : inp 0 = b)
    (hb : b.size < 2 ^ 64) {k : Nat} (hk : k < b.size / 64) (h : Blocks op t.den i cs b k s)
    (h1 : s.vars.get (.i64, 1) = BitVec.ofNat 64 (8 * k)) : Blocks op t.den i cs b (k + 1) ((joinBlock op r).exec inp s) := by
  let s1 := s.setVar (.vec 8 .i64, 0) (lanes8 b (8 * k))
  have x1 : (Stmt.vload 8 .i64 0 (.inp 0) (.bin .shl (v64 1) (c64 3))).exec inp s = s1 :=
    vload8_exec h0 (offset h1) (by omega) (by omega) h.ok
  have b1 : Blocks op t.den i cs b k s1 := h.pass (spare_low (by decide)) _ (by decide)
  let f : Fin 8 → BitVec 64 := fun j => boxedAt b (8 * k + j) >>> 1
  let s2 := s1.setVar (.vec 8 .i64, 0) (Vector.ofFn f)
  have x2 : (Stmt.vset 8 .i64 0 (.bin .lshr (.var 0) (.splat (.lit 1#64)))).exec inp s1 = s2 := by
    refine congrArg (s1.setVar (.vec 8 .i64, 0)) ?_
    have ha : (VExp.var 0 : VExp 8 .i64).eval s1.vars = Vector.ofFn fun j : Fin 8 => boxedAt b (8 * k + j) := get_setVar _ _ _
    refine (vbin_ofFn (v := .lshr) ha (splat_eval (w := .i64) 1#64 _)).trans (congrArg Vector.ofFn (funext fun j => ?_))
    exact shr1 _
  have b2 : Blocks op t.den i cs b k s2 := b1.pass (spare_low (by decide)) _ (by decide)
  let s3 := s2.setVar (.vec 8 .i64, 1) (Vector.ofFn fun j => t.den (f j))
  have x3 : (Stmt.vset 8 .i64 1 r).exec inp s2 = s3 :=
    congrArg (s2.setVar (.vec 8 .i64, 1)) (t.vexp_eval b2.consts (e := .var 0) (get_setVar _ _ _) hr)
  have b3 : Blocks op t.den i cs b k s3 := b2.pass (spare_low (by decide)) _ (by decide)
  have : (joinBlock op r).exec inp s = s3.setVar (.vec 8 .i64, 2)
      (Vector.zipWith op.den (s3.vars.get (.vec 8 .i64, 2)) (s3.vars.get (.vec 8 .i64, 1))) := by
    show (Stmt.vset 8 .i64 2 _).exec inp ((Stmt.vset 8 .i64 1 r).exec inp ((Stmt.vset ..).exec inp ((Stmt.vload ..).exec inp s))) = _
    rw [x1, x2, x3]
    exact congrArg (s3.setVar (.vec 8 .i64, 2)) (op.vexp_eval (.var 2) (.var 1) s3.vars)
  rw [this]
  refine b3.keep (spare_low (by decide)) _ ?_
  have e1 : s3.vars.get (.vec 8 .i64, 1) = Vector.ofFn fun j => t.den (f j) := get_setVar _ _ _
  refine (congrArg (fun v => op.den (BitVec.ofNat 64 i) (across op v)) (get_setVar _ _ _)).trans ?_
  refine (congrArg (op.den _) (across_zip (s3.vars.get (.vec 8 .i64, 2)) (s3.vars.get (.vec 8 .i64, 1)))).trans ?_
  rw [← op.assoc, met_block]
  exact congr (congrArg op.den b3.sofar) (congrArg (across op) e1)

theorem join_blocks {t : Term 64 .word} {cs : List Nat} {r : VExp 8 .i64} (hr : t.vexp 8 cs (w := .i64) (.var 0) = some r) (h0 : inp 0 = b)
    (hb : b.size < 2 ^ 64) (h : Blocks op t.den i cs b 0 s) :
    Blocks op t.den i cs b (b.size / 64) ((Stmt.for_ 1 (c64 0) (v64 10) (c64 8) (joinBlock op r)).exec inp s) := by
  rw [for_exec (hi := v64 10) (l := 0) (n := b.size / 64) (d := 8) rfl (h.v10.trans (by congr 1; omega)) rfl (by omega) (by omega) h.ok]
  have := loop_inv (f := fun i t => (joinBlock op r).exec inp (t.setVar (.i64, 1) (BitVec.ofNat 64 i))) (d := 8)
    (Blocks op t.den i cs b) (b.size / 64) 0 s 0 h fun j u hj hu =>
      joinBlock_inv hr h0 hb (by omega) (hu.pass (spare_word (by decide) (by decide) (by decide)) _ (by decide))
        ((get_setVar _ _ _).trans (by congr 1; omega))
  rw [Nat.zero_add] at this
  exact this.pass (spare_word (by decide) (by decide) (by decide)) _ (by decide)

def swirled (op : Join) (d : Nat) (c : Vector (BitVec 64) 8) : Vector (BitVec 64) 8 :=
  Vector.zipWith op.den c
    (Vector.ofFn fun i => (c ++ c).toArray.getD (maskAt ((List.range 8).map fun i => (i + d) % 8) 8 i) 0)

theorem swirled_get (d : Nat) (c : Vector (BitVec 64) 8) (i : Nat) (hi : i < 8) :
    (swirled op d c)[i] = op.den c[i] (c[(i + d) % 8]'(Nat.mod_lt _ (by decide))) := by
  have hm : maskAt ((List.range 8).map fun i => (i + d) % 8) 8 i = (i + d) % 8 := by
    rw [maskAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    exact Nat.mod_eq_of_lt (by show (i + d) % 8 < 16; omega)
  have hl : (i + d) % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [swirled, Vector.getElem_zipWith, Vector.getElem_ofFn, hm]
  refine congrArg (op.den c[i]) ?_
  rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_append_left hl, Vector.getElem?_eq_getElem hl]; rfl

theorem swirl_across (v : Vector (BitVec 64) 8) :
    (swirled op 1 (swirled op 2 (swirled op 4 v))).toArray.getD 0 0 = across op v := by
  have g : ∀ v : Vector (BitVec 64) 8, v.toArray.getD 0 0 = v[0] := fun v => by
    rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_eq_getElem (by decide)]; rfl
  rw [g]
  simp only [swirled_get, Nat.reduceAdd, Nat.reduceMod, across]

theorem swirl_exec {d : Nat} {c : Vector (BitVec 64) 8} (h : s.vars.get (.vec 8 .i64, 2) = c) :
    (swirl op d).exec inp s = s.setVar (.vec 8 .i64, 2) (swirled op d c) := by
  rw [← h]
  exact congrArg (s.setVar (.vec 8 .i64, 2)) (op.vexp_eval _ _ s.vars)

theorem join_fast {name : String} {t : Term 64 .word} {cs : List Nat} {k : K} (he : ∀ env : Env, e.eval env = t.den (env.get (.i64, 4)))
    (hk : joinFast name op t e i cs = some k) (hb : b.size < 2 ^ 64) :
    k.params = [.bytes] ∧ k.out = .word .i64 (v64 3) ∧ k.inBounds [.bytes b] = true ∧
      k.denote [.bytes b] = .word .i64 (met op t.den i b (b.size / 8)) := by
  simp only [joinFast, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hk
  obtain ⟨r, hr, rfl⟩ := hk
  refine ⟨rfl, rfl, ?_⟩
  let inp := inputBuf [.bytes b]
  let s0 : St := { vars := [⟨(.i64, 0), BitVec.ofNat 64 b.size⟩] }
  let s1 := (set 3 (c64 i)).exec inp s0
  let s2 := (set 10 (.bin .shl (lshr (v64 0) 6) (c64 3))).exec inp s1
  have g10 : s2.vars.get (.i64, 10) = BitVec.ofNat 64 (8 * (b.size / 64)) := by
    refine (get_setVar _ _ _).trans ?_
    show (BitVec.ofNat 64 b.size >>> 6) <<< 3 = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  obtain ⟨h1, _, h3, h4⟩ := hoist_exec (inp := inp) (n := 8) (w := .i64) cs first s2
  let s3 := (hoist 8 .i64 first cs).exec inp s2
  have old : ∀ j, s3.vars.get (.i64, j) = s2.vars.get (.i64, j) := fun j => h3 _ fun _ e => Ty.noConfusion (congrArg Prod.fst e)
  let s4 := (Stmt.vset 8 .i64 2 (.splat (.lit (BitVec.ofNat 64 (op.unit 64))))).exec inp s3
  have b4 : Blocks op t.den i cs b 0 s4 := by
    refine ⟨h1, ?_, ?_, ?_, fun j u hu => ?_, ?_⟩
    · exact (get_setVar_ne _ _ (by decide)).trans (old 0)
    · exact (get_setVar_ne _ _ (by decide)).trans (old 3)
    · exact (get_setVar_ne _ _ (by decide)).trans ((old 10).trans g10)
    · exact (get_setVar_ne _ _ ((spare_low (by decide)).consts j).symm).trans (h4 j u hu)
    · have g2 : s4.vars.get (.vec 8 .i64, 2) = Vector.ofFn fun _ => BitVec.ofNat 64 (op.unit 64) := (get_setVar _ _ _).trans (splat_eval _ _)
      exact (congrArg (op.den _) ((congrArg (across op) g2).trans across_unit)).trans (op.unit_right _)
  let s5 := (Stmt.for_ 1 (c64 0) (v64 10) (c64 8) (joinBlock op r)).exec inp s4
  have b5 : Blocks op t.den i cs b (b.size / 64) s5 := join_blocks hr rfl hb b4
  let v := s5.vars.get (.vec 8 .i64, 2)
  let s6 := ((s5.setVar (.vec 8 .i64, 2) (swirled op 4 v)).setVar (.vec 8 .i64, 2) (swirled op 2 (swirled op 4 v))).setVar (.vec 8 .i64, 2)
    (swirled op 1 (swirled op 2 (swirled op 4 v)))
  have x6 : (swirl op 1).exec inp ((swirl op 2).exec inp ((swirl op 4).exec inp s5)) = s6 := by
    have a := swirl_exec (inp := inp) (op := op) (d := 4) (s := s5) (c := v) rfl
    have b := swirl_exec (inp := inp) (op := op) (d := 2) (s := s5.setVar (.vec 8 .i64, 2) (swirled op 4 v)) (get_setVar _ _ _)
    have c := swirl_exec (inp := inp) (op := op) (d := 1)
      (s := (s5.setVar (.vec 8 .i64, 2) (swirled op 4 v)).setVar (.vec 8 .i64, 2) (swirled op 2 (swirled op 4 v))) (get_setVar _ _ _)
    exact (congrArg (fun t => (swirl op 1).exec inp ((swirl op 2).exec inp t)) a).trans ((congrArg ((swirl op 1).exec inp) b).trans c)
  have same : ∀ j, s6.vars.get (.i64, j) = s5.vars.get (.i64, j) := fun j =>
    have ne : ((.i64, j) : Var) ≠ (.vec 8 .i64, 2) := fun e => Ty.noConfusion (congrArg Prod.fst e)
    (get_setVar_ne _ _ ne).trans ((get_setVar_ne _ _ ne).trans (get_setVar_ne _ _ ne))
  let s7 := (Stmt.lane 8 .i64 5 (.var 2) 0).exec inp s6
  have e7 : s7 = s6.setVar (.i64, 5) (across op v) := by
    refine congrArg (s6.setVar (.i64, 5)) ?_
    have g2 : s6.vars.get (.vec 8 .i64, 2) = swirled op 1 (swirled op 2 (swirled op 4 v)) := get_setVar _ _ _
    exact (congrArg (fun v : Vector (BitVec 64) 8 => v.toArray.getD 0 0) g2).trans (swirl_across v)
  let s8 := (set 3 (op.exp (v64 3) (v64 5))).exec inp s7
  have e8 : s8 = s7.setVar (.i64, 3) (met op t.den i b (8 * (b.size / 64))) := by
    refine congrArg (s7.setVar (.i64, 3)) ?_
    rw [op.exp_eval]
    have g3 : s7.vars.get (.i64, 3) = BitVec.ofNat 64 i :=
      (congrArg (fun t : St => t.vars.get (.i64, 3)) e7).trans ((get_setVar_ne _ _ (by decide)).trans ((same 3).trans b5.v3))
    have g5 : s7.vars.get (.i64, 5) = across op v := (congrArg (fun t : St => t.vars.get (.i64, 5)) e7).trans (get_setVar _ _ _)
    exact (congr (congrArg op.den g3) g5).trans b5.sofar
  have g8 : ∀ j, j ≠ 3 → j ≠ 5 → s8.vars.get (.i64, j) = s5.vars.get (.i64, j) := fun j h3 h5 =>
    (congrArg (fun t : St => t.vars.get (.i64, j)) e8).trans ((get_setVar_ne _ _ (fun e => h3 (congrArg Prod.snd e))).trans
      ((congrArg (fun t : St => t.vars.get (.i64, j)) e7).trans ((get_setVar_ne _ _ (fun e => h5 (congrArg Prod.snd e))).trans (same j))))
  have m8 : Met op t.den i b (8 * (b.size / 64)) s8 := by
    refine ⟨?_, (g8 0 (by decide) (by decide)).trans b5.v0, ?_⟩
    · rw [e8, e7]; exact b5.ok
    · rw [e8]; exact get_setVar _ _ _
  have last := join_words (e := e) (b := b) he (inp := inp) rfl hb (lo := v64 10) (by omega) ((g8 10 (by decide) (by decide)).trans b5.v10) m8
  refine run_word (u := (Stmt.for_ 1 (v64 10) (lshr (v64 0) 3) (c64 1) (joinBody op e)).exec inp s8) rfl ?_ ⟨last.ok, last.v3⟩
  show (Stmt.for_ ..).exec inp ((set 3 _).exec inp ((Stmt.lane ..).exec inp ((swirl op 1).exec inp ((swirl op 2).exec inp ((swirl op 4).exec inp s5))))) = _
  rw [x6]

/-! ## The plan and its rule -/

/-- The plan for `joined op g i` with elements of `n` bits, with the constants `cs` in registers. -/
def joinPlan (name : String) (n : Nat) (op : Join) (g : Term 64 .word) (i : Nat) (cs : List Nat) : Plan where
  name := name
  guard := []
  base := joinK name op (foldExp n g) i
  needs := if shortBody n g then [.sse2, .cmov] else [.sse2, .cmov, .avx512f, .avx512dq]
  fast := (joinFast name op (foldTerm n g) (foldExp n g) i cs).map fun k => (k, [.sse2, .cmov, .avx512f, .avx512dq])

def joinRule (name : String) (n : Nat) (op : Join) (g : Term 64 .word) (i : Nat) (cs : List Nat) : Rule where
  toPlan := joinPlan name n op g i cs
  bounds h _ := by
    obtain ⟨b, rfl, hb⟩ := typed_bytes h
    exact (join_base (g := (foldTerm n g).den) (foldExp_eval n g) hb).1
  same k fs hk := by
    obtain ⟨k', hk', e⟩ := Option.map_eq_some_iff.mp hk
    cases e
    have := fun {b} => join_fast (b := b) (t := foldTerm n g) (foldExp_eval n g) hk'
    refine ⟨(this (b := .empty) (by decide)).1, (this (b := .empty) (by decide)).2.1, fun h _ => ?_⟩
    obtain ⟨b, rfl, hb⟩ := typed_bytes h
    exact ⟨(this hb).2.2.1, (this hb).2.2.2.trans (join_base (g := (foldTerm n g).den) (foldExp_eval n g) hb).2.symm⟩

end Entry
