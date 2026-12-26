import LeanNative.Roadmap.Loop.CompactProof4

/-!
# A filter from the elements of one Lean `Array UInt32` to those of another

An element `v` has a slot of 8 bytes with the word `2 * v + 1`. The programs here copy the slots that they keep as they are, so
nothing is packed to 4 bytes and unpacked again: a vector holds 2 slots, and the test looks at the 32 bits above the lowest
one. `slotFrame_exec` says what is in the buffer: the words of `keptWords`.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Compact

open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.E3

abbrev M2 := VExp 2 .i1
abbrev V2 := VExp 2 .i64

namespace Pred
def test2 (op : CmpOp) (a b : V2) : M2 := .sel op a b (.splat (.lit 1#1)) (.splat (.lit 0#1))

/-- The test of the low 32 bits of each lane; `k` gives the vector with one constant in both lanes. -/
def vec2 (k : BitVec 64 → V2) (x : V2) : Pred → M2
  | .dvd d inv => test2 .ule (.bin .and_ (.bin .mul x (k (inv.toBitVec.setWidth 64))) (k 0xffffffff#64))
    (k ((quot d).setWidth 64))
  | .eq c => test2 .eq (.bin .and_ x (k 0xffffffff#64)) (k (c.toBitVec.setWidth 64))
  | .ne c => test2 .ne (.bin .and_ x (k 0xffffffff#64)) (k (c.toBitVec.setWidth 64))
  | .lt c => test2 .ult (.bin .and_ x (k 0xffffffff#64)) (k (c.toBitVec.setWidth 64))
  | .le c => test2 .ule (.bin .and_ x (k 0xffffffff#64)) (k (c.toBitVec.setWidth 64))
  | .gt c => test2 .ult (k (c.toBitVec.setWidth 64)) (.bin .and_ x (k 0xffffffff#64))
  | .ge c => test2 .ule (k (c.toBitVec.setWidth 64)) (.bin .and_ x (k 0xffffffff#64))
  | .mask m c => test2 .eq (.bin .and_ x (k (m.toBitVec.setWidth 64))) (k (c.toBitVec.setWidth 64))
  | .conj a b => .bin .and_ (a.vec2 k x) (b.vec2 k x)
  | .disj a b => .bin .or_ (a.vec2 k x) (b.vec2 k x)
  | .neg a => .bin .xor (a.vec2 k x) (.splat (.lit 1#1))

/-- The constants that stay in registers. -/
def pool2 (p : Pred) : List (BitVec 64) :=
  (1#64 :: 0xffffffff#64 :: p.lits.map (·.setWidth 64)).eraseDups.take 6
end Pred

/-- As `held` and `hold`, for lanes of 64 bits. -/
def held2 (pool : List (BitVec 64)) (v : BitVec 64) : V2 :=
  if v ∈ pool then .var (8 + pool.idxOf v) else .splat (.lit v)

def hold2 (i : Nat) : List (BitVec 64) → Stmt
  | [] => .skip
  | v :: vs => .seq (.vset 2 .i64 (8 + i) (.splat (.lit v))) (hold2 (i + 1) vs)

def w2 (i : Nat) : V2 := .var i
def m2 : M2 := .var 0

/-- 2 slots: the test on the numbers, the kept slots as they are, and a 1 for each kept slot. -/
def twoBlock (p : Pred) : List Stmt :=
  let k := held2 p.pool2
  [.vload 2 .i64 0 (.inp 0) (q 2),
   .vset 2 .i1 0 (p.vec2 k (.bin .lshr (w2 0) (.splat (.lit 1#64)))),
   .vstore 2 .i64 0 (q 3) (.compress m2 (w2 0)),
   .vset 2 .i64 1 (.compress m2 (k 1#64)),
   .vset 2 .i64 1 (.bin .add (w2 1) (.shuffle [1, 0] (w2 1) (w2 1))),
   .lane 2 .i64 4 (w2 1) 0]

def twoSlots (p : Pred) : Stmt := .seq (block (twoBlock p)) (step (q 4))

/-- Write the slot and keep it if its number passes the test. -/
def oneSlot (p : Pred) : Stmt :=
  .seq (.load .i64 4 (.inp 0) (q 2))
  (.seq (.set .i32 0 (.conv false .i32 (.bin .lshr (q 4) (c 1))))
  (.seq (.store .i64 0 (q 3) (q 4))
    (step (.conv false .i64 (p.scalar (.var 0))))))

def slotFrame (p : Pred) (m : Stmt) : Stmt :=
  .seq (.set .i64 5 (.bin .mul (.bin .udiv (q 0) (c 8)) (c 8)))
  (.seq (.store .i64 0 (c 8) (.bin .udiv (q 0) (c 8)))
  (.seq (.set .i64 3 (c 16))
  (.seq m
  (.seq (.for_ 2 (q 1) (q 5) (c 8) (oneSlot p))
    (.store .i64 0 (c 0) (.bin .udiv (q 3 - c 16) (c 8)))))))

def slotBlocks (p : Pred) : Stmt :=
  .seq (hold2 0 p.pool2)
  (.seq (.set .i64 1 (.bin .mul (.bin .udiv (q 0) (c 16)) (c 16)))
    (.for_ 2 (c 0) (q 1) (c 16) (twoSlots p)))

/-- The program with this frame, for a buffer of `16 + 8 * (size / 8)` bytes. -/
def slotK (name : String) (p : Pred) (m : Stmt) : K where
  name := name
  params := [.bytes]
  body := slotFrame p m
  out := .into (c 16 + c 8 * .bin .udiv (q 0) (c 8))

def slotArmK (name : String) (p : Pred) : K := slotK name p (slotBlocks p)
def slotWordK (name : String) (p : Pred) : K := slotK name p (.set .i64 1 (c 0))
section
set_option allowUnsafeReducibility true
attribute [local reducible] IntWidth.bits

abbrev W64 := BitVec IntWidth.i64.bits

/-! ## The kept slots -/

/-- The test on the number of a slot. -/
def Pred.slot (p : Pred) (w : BitVec 64) : Bool := p.bit ((w >>> 1).setWidth 32)

/-- Those of the first `t` slots of `b` that are kept. -/
def keptWords (p : Pred) (b : ByteArray) (t : Nat) : List (BitVec 64) := ((List.range t).map (rd .i64 b)).filter p.slot

theorem keptWords_le (p : Pred) (b : ByteArray) (t : Nat) : (keptWords p b t).length ≤ t := by
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  rw [List.length_map, List.length_range]; exact Nat.le_refl _

theorem keptWords_succ (p : Pred) (b : ByteArray) (t : Nat) :
    keptWords p b (t + 1) = keptWords p b t ++ if p.slot (rd .i64 b t) then [rd .i64 b t] else [] := by
  unfold keptWords
  rw [List.range_succ, List.map_append]
  refine (List.filter_append ..).trans (congrArg (HAppend.hAppend _) ?_)
  exact List.filter_cons

/-- The state after `t` of `n` slots. -/
structure SInv (p : Pred) (b : ByteArray) (n t : Nat) (s : St) : Prop where
  j : rg s 3 = 16 + 8 * (keptWords p b t).length
  slot : ∀ i, i < (keptWords p b t).length → rd .i64 (s.bufs.get 0) (2 + i) = (keptWords p b t).getD i 0
  cap : rd .i64 (s.bufs.get 0) 1 = BitVec.ofNat 64 n

theorem SInv.set {p : Pred} {b : ByteArray} {n t : Nat} {s : St} (I : SInv p b n t s) (v : Var) (a : v.1.Val)
    (h : v ≠ (.i64, 3)) : SInv p b n t (s.setVar v a) :=
  ⟨(congrArg BitVec.toNat (setVar_ne _ _ h.symm)).trans I.j, I.slot, I.cap⟩

theorem SInv.setVar {p : Pred} {b : ByteArray} {n t : Nat} {s : St} (I : SInv p b n t s) (a : BitVec 64) :
    SInv p b n t (s.setVar (.i64, 2) a) := I.set (.i64, 2) a (by decide)

theorem getD_left {l l' : List (BitVec 64)} {i : Nat} (h : i < l.length) : (l ++ l').getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_right {l l' : List (BitVec 64)} {i : Nat} (h : l.length ≤ i) : (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- More kept slots `B` for the slots from `t` to `t'`, behind those before. -/
theorem SInv.more {p : Pred} {b : ByteArray} {n t t' : Nat} {s s' : St} {B : List (BitVec 64)} (I : SInv p b n t s)
    (hk : keptWords p b t' = keptWords p b t ++ B) (hj : rg s' 3 = 16 + 8 * (keptWords p b t).length + B.length * 8)
    (old : ∀ i, i < 2 + (keptWords p b t).length → rd .i64 (s'.bufs.get 0) i = rd .i64 (s.bufs.get 0) i)
    (new : ∀ i, i < B.length → rd .i64 (s'.bufs.get 0) (2 + (keptWords p b t).length + i) = B.getD i 0) :
    SInv p b n t' s' := by
  refine ⟨by rw [hj, hk, List.length_append]; omega, fun i hi => ?_, (old 1 (by omega)).trans I.cap⟩
  rw [hk] at hi ⊢
  rw [List.length_append] at hi
  by_cases h : i < (keptWords p b t).length
  · rw [getD_left h, ← I.slot i h]; exact old _ (by omega)
  · rw [getD_right (by omega), ← new _ (by omega)]
    exact congrArg (rd .i64 _) (by omega)

theorem oneSlot_exec {inp : Nat → ByteArray} {s : St} (p : Pred) {n t : Nat} (I : SInv p (inp 0) n t s)
    (h2 : rg s 2 = t * 8) (ht : t < n) (hn : n = (inp 0).size / 8) (hb : (s.bufs.get 0).size = 16 + 8 * n)
    (hs : n < 2 ^ 60) :
    ((oneSlot p).exec inp s).ok = s.ok ∧ SInv p (inp 0) n (t + 1) ((oneSlot p).exec inp s) := by
  have hm := keptWords_le p (inp 0) t
  have hk := keptWords_succ p (inp 0) t
  obtain ⟨w, ew⟩ : ∃ w, w = rd .i64 (inp 0) t := ⟨_, rfl⟩
  have r1 : (Stmt.load .i64 4 (.inp 0) (q 2)).exec inp s = s.setVar (.i64, 4) w := by
    rw [ew]; exact exec_load (i := t) (show EvN s.vars (q 2) (t * 8) from h2) (by show t * 8 + 8 ≤ (inp 0).size; omega)
  rw [← ew] at hk
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = s.setVar (.i64, 4) w := ⟨_, rfl⟩
  have w1 : s1.vars.get (.i64, 4) = w := by rw [e1]; exact setVar_same _ _ _
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = s1.setVar (.i32, 0) ((w >>> 1).setWidth 32) := ⟨_, rfl⟩
  have r2 : (Stmt.set .i32 0 (.conv false .i32 (.bin .lshr (q 4) (c 1)))).exec inp s1 = s2 := by
    rw [e2]
    refine congrArg (s1.setVar (.i32, 0)) ?_
    show ((s1.vars.get (.i64, 4) : BitVec 64) >>> (1#64)).setWidth 32 = _
    rw [w1]; rfl
  have w2 : s2.vars.get (.i64, 4) = w := by rw [e2]; exact (setVar_ne _ _ (by decide)).trans w1
  have x2 : s2.vars.get (.i32, 0) = (w >>> 1).setWidth 32 := by rw [e2]; exact setVar_same _ _ _
  have j2 : rg s2 3 = 16 + 8 * (keptWords p (inp 0) t).length := by
    rw [← I.j, e2, e1]
    exact congrArg BitVec.toNat ((setVar_ne _ _ (by decide)).trans (setVar_ne _ _ (by decide)))
  have b2 : s2.bufs = s.bufs := by rw [e2, e1]; rfl
  have z2 : (2 + (keptWords p (inp 0) t).length) * 8 + 8 ≤ (s2.bufs.get 0).size := by rw [b2]; omega
  have r3 : (Stmt.store .i64 0 (q 3) (q 4)).exec inp s2 = s2.put .i64 0 (2 + (keptWords p (inp 0) t).length) w := by
    rw [← w2]
    exact exec_store (e := q 4) (i := 2 + (keptWords p (inp 0) t).length)
      (show EvN s2.vars (q 3) ((2 + (keptWords p (inp 0) t).length) * 8) from j2.trans (by omega)) z2
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = s2.put .i64 0 (2 + (keptWords p (inp 0) t).length) w := ⟨_, rfl⟩
  have rb : ∀ i, rd .i64 (s3.bufs.get 0) i = if i = 2 + (keptWords p (inp 0) t).length then w else rd .i64 (s.bufs.get 0) i := by
    intro i; rw [e3, put_rd (by decide) _ _ z2, b2]
  have v3 : s3.vars = s2.vars := by rw [e3]; rfl
  have ex : (oneSlot p).exec inp s = (next (.conv false .i64 (p.scalar (.var 0)))).exec inp s3 := by
    rw [e3, ← r3, ← r2, e1, ← r1]; exact step_eq _ _ _
  have hc : EvN s3.vars (.conv false .i64 (p.scalar (.var 0))) (if p.slot w then [w] else []).length := by
    show ((Exp.eval s3.vars (p.scalar (.var 0))).setWidth 64).toNat = _
    rw [Pred.scalar_eval, v3, show (Exp.var 0 : Exp .i32).eval s2.vars = (w >>> 1).setWidth 32 from x2, Pred.slot]
    cases p.bit ((w >>> 1).setWidth 32) <;> rfl
  have hB : (if p.slot w then [w] else []).length ≤ 1 := by split <;> simp
  have hj := next_exec (inp := inp) (J := 16 + 8 * (keptWords p (inp 0) t).length) (by unfold rg; rw [v3]; exact j2) hc
    (by omega)
  have hbuf : ((oneSlot p).exec inp s).bufs = s3.bufs := by rw [ex]; rfl
  refine ⟨by rw [ex, show ((next (.conv false .i64 (p.scalar (.var 0)))).exec inp s3).ok = s3.ok from rfl, e3, e2, e1]; rfl,
    I.more hk (by rw [ex]; exact hj) (fun i hi => by rw [hbuf, rb, ite_eq_right (by omega)]) fun i hi => ?_⟩
  have h0 : i = 0 := by omega
  subst h0
  rw [hbuf, rb, ite_eq_left (Nat.add_zero _)]
  split at hi
  · next h => rw [ite_eq_left h]; rfl
  · exact absurd hi (by simp)

/-! ## 2 lanes -/

def L2 (f : Nat → W64) : Vector W64 2 := Vector.ofFn fun i => f i
def B2 (f : Nat → Bool) : Vector (BitVec 1) 2 := Vector.ofFn fun i => BitVec.ofBool (f i)

theorem L2_congr {f g : Nat → W64} (h : ∀ i, i < 2 → f i = g i) : L2 f = L2 g := by
  unfold L2; congr 1; funext i; exact h i i.isLt

theorem B2_bin {o : BitVec 1 → BitVec 1 → BitVec 1} {o' : Bool → Bool → Bool}
    (h : ∀ a b, o (BitVec.ofBool a) (BitVec.ofBool b) = BitVec.ofBool (o' a b)) (f g : Nat → Bool) :
    Vector.zipWith o (B2 f) (B2 g) = B2 fun i => o' (f i) (g i) := by
  apply Vector.ext; intro i hi; simp [B2, h]

theorem bin2 {env : Env} (op : VBin) {x y : V2} {f g : Nat → W64} (hx : x.eval env = L2 f) (hy : y.eval env = L2 g) :
    (VExp.bin op x y).eval env = L2 fun i => op.eval (f i) (g i) := by
  show Vector.zipWith op.eval (x.eval env) (y.eval env) = _
  rw [hx, hy]; apply Vector.ext; intro i hi; simp [L2]

theorem shuffle2 {env : Env} {mask : List Nat} {x : V2} {f : Nat → W64} (hx : x.eval env = L2 f)
    (hm : ∀ i, i < 2 → maskAt mask 2 i < 2) :
    (VExp.shuffle mask x x : V2).eval env = L2 fun i => f (maskAt mask 2 i) := by
  show Vector.ofFn (fun i : Fin 2 => (x.eval env ++ x.eval env).toArray.getD (maskAt mask 2 i) 0) = _
  rw [hx]
  refine L2_congr (f := fun i => (L2 f ++ L2 f).toArray.getD (maskAt mask 2 i) 0) fun i hi => ?_
  have hm := hm i hi
  generalize maskAt mask 2 i = m at hm
  have hs : m < (L2 f ++ L2 f).toArray.size := by rw [Vector.size_toArray]; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs, Option.getD_some]
  refine (Vector.getElem_append (xs := L2 f) (ys := L2 f) (by omega)).trans ?_
  rw [dite_eq_left hm]
  exact Vector.getElem_ofFn _

theorem vload2 {inp : Nat → ByteArray} {s : St} {x : Nat} {src : Src} {off : Q} {p : Nat}
    (ho : EvN s.vars off (p * 8)) (hs : (p + 2) * 8 ≤ (src.get inp s).size) :
    (Stmt.vload 2 .i64 x src off).exec inp s =
      s.setVar (.vec 2 .i64, x) (L2 fun l => rd .i64 (src.get inp s) (p + l)) := by
  unfold EvN at ho
  simp only [Stmt.exec, ho]
  rw [need_true _ (by rw [Bool.and_eq_true]; exact ⟨decide_eq_true (by show p * 8 + 2 * 8 ≤ _; omega), by decide⟩)]
  refine congrArg (s.setVar _) (L2_congr (f := fun i => BitVec.ofNat 64 (readLE _ (p * 8 + i * 8) 8)) fun i _ => ?_)
  show _ = BitVec.ofNat 64 (readLE _ ((p + i) * 8) 8)
  rw [Nat.add_mul]

/-- Words `p` and `p + 1` of buffer `b` become `f`. -/
def put2 (s : St) (b p : Nat) (f : Nat → W64) : St :=
  { s with bufs := s.bufs.modify b fun a => writeWords a (p * 8) 8 ((List.range 2).map fun i => (f i).toNat) }

theorem vstore2 {inp : Nat → ByteArray} {s : St} {b : Nat} {off : Q} {e : V2} {p : Nat}
    {f : Nat → W64} (ho : EvN s.vars off (p * 8)) (he : e.eval s.vars = L2 f)
    (hs : (p + 2) * 8 ≤ (s.bufs.get b).size) :
    (Stmt.vstore 2 .i64 b off e).exec inp s = put2 s b p f := by
  unfold EvN at ho
  simp only [Stmt.exec, ho]
  rw [ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨decide_eq_true (by show p * 8 + 2 * 8 ≤ _; omega), by decide⟩),
    he, show (L2 f).toList = (List.range 2).map f from rfl, List.map_map]
  rfl

theorem rd_put2 {s : St} {b p : Nat} {f : Nat → W64} (hs : (p + 2) * 8 ≤ (s.bufs.get b).size) (r : Nat) :
    rd .i64 ((put2 s b p f).bufs.get b) r =
      if r = p then f 0 else if r = p + 1 then f 1 else rd .i64 (s.bufs.get b) r := by
  rw [put2, get_modify _ _ _ _ (lt_of_get_size (by omega)), ite_eq_left rfl]
  show rd .i64 (writeLE (writeLE (s.bufs.get b) (p * 8) 8 (f 0).toNat) (p * 8 + 8) 8 (f 1).toNat) r = _
  rw [show p * 8 + 8 = (p + 1) * 8 by omega]
  refine (rd_write (w := .i64) (by decide) _ (p + 1) r (f 1) (by rw [size_writeLE]; show (p + 1) * 8 + 8 ≤ _; omega)).trans ?_
  have h := rd_write (w := .i64) (by decide) (s.bufs.get b) p r (f 0) (by show p * 8 + 8 ≤ _; omega)
  by_cases h1 : r = p + 1
  · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]; exact h

theorem test2_eval {env : Env} {op : CmpOp} {a b : V2} {f g : Nat → W64} (ha : a.eval env = L2 f)
    (hb : b.eval env = L2 g) : (Pred.test2 op a b).eval env = B2 fun i => op.eval (f i) (g i) := by
  show Vector.ofFn (fun i : Fin 2 => if op.eval (a.eval env)[i] (b.eval env)[i] then
    (Vector.replicate 2 1#1)[i] else (Vector.replicate 2 0#1)[i]) = _
  rw [ha, hb]
  apply Vector.ext; intro i hi
  simp only [Vector.getElem_ofFn, Fin.getElem_fin, L2, Vector.getElem_replicate, B2]
  cases op.eval (f i) (g i) <;> rfl

/-! The low 32 bits of a lane as a word of 64 bits. -/

theorem low_word (x : BitVec 64) : x &&& 0xffffffff#64 = (x.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  refine (Nat.and_two_pow_sub_one_eq_mod _ 32).trans ?_
  omega

theorem low_mul (x : BitVec 64) (y : BitVec 32) :
    (x * y.setWidth 64) &&& 0xffffffff#64 = (x.setWidth 32 * y).setWidth 64 := by
  rw [low_word, BitVec.setWidth_mul _ _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

theorem low_and (x : BitVec 64) (y : BitVec 32) : x &&& y.setWidth 64 = (x.setWidth 32 &&& y).setWidth 64 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [h, BitVec.getLsbD_eq_getElem hi]
  · simp [BitVec.getLsbD_of_ge y i (by omega)]

theorem wide_eq (x y : BitVec 32) : (x.setWidth 64 == y.setWidth 64) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  refine ⟨fun h => BitVec.eq_of_toNat_eq ?_, congrArg _⟩
  have h := congrArg BitVec.toNat h
  have := x.isLt; have := y.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at h
  omega

theorem wide_le (x y : BitVec 32) : (x.setWidth 64).ule (y.setWidth 64) = x.ule y := by
  have := x.isLt; have := y.isLt
  rw [BitVec.ule, BitVec.ule, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem wide_lt (x y : BitVec 32) : (x.setWidth 64).ult (y.setWidth 64) = x.ult y := by
  have := x.isLt; have := y.isLt
  rw [BitVec.ult, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem B2_congr {f g : Nat → Bool} (h : ∀ i, f i = g i) : B2 f = B2 g := congrArg B2 (funext h)

theorem vec2_eval {env : Env} {k : BitVec 64 → V2} (hk : ∀ v, (k v).eval env = L2 fun _ => v) {x : V2}
    {f : Nat → BitVec 64} (hx : x.eval env = L2 f) (p : Pred) :
    (p.vec2 k x).eval env = B2 fun i => p.bit ((f i).setWidth 32) := by
  have low : (VExp.bin .and_ x (k 0xffffffff#64)).eval env = L2 fun i => ((f i).setWidth 32).setWidth 64 :=
    (bin2 .and_ hx (hk _)).trans (L2_congr fun i _ => low_word _)
  induction p with
  | dvd d inv =>
    exact (test2_eval ((bin2 .and_ (bin2 .mul hx (hk _)) (hk _)).trans (L2_congr fun i _ => low_mul (f i) inv.toBitVec)) (hk _)).trans
      (B2_congr fun i => wide_le _ _)
  | mask m c =>
    exact (test2_eval ((bin2 .and_ hx (hk _)).trans (L2_congr fun i _ => low_and (f i) m.toBitVec)) (hk _)).trans
      (B2_congr fun i => wide_eq _ _)
  | eq c => exact (test2_eval low (hk _)).trans (B2_congr fun i => wide_eq _ _)
  | ne c => exact (test2_eval low (hk _)).trans (B2_congr fun i => congrArg not (wide_eq _ _))
  | lt c => exact (test2_eval low (hk _)).trans (B2_congr fun i => wide_lt _ _)
  | le c => exact (test2_eval low (hk _)).trans (B2_congr fun i => wide_le _ _)
  | gt c => exact (test2_eval (hk _) low).trans (B2_congr fun i => wide_lt _ _)
  | ge c => exact (test2_eval (hk _) low).trans (B2_congr fun i => wide_le _ _)
  | conj a b iha ihb =>
    show Vector.zipWith _ ((a.vec2 k x).eval env) ((b.vec2 k x).eval env) = _
    rw [iha, ihb]; exact B2_bin (o' := fun a b => a && b) Pred.ofBool_and _ _
  | disj a b iha ihb =>
    show Vector.zipWith _ ((a.vec2 k x).eval env) ((b.vec2 k x).eval env) = _
    rw [iha, ihb]; exact B2_bin (o' := fun a b => a || b) Pred.ofBool_or _ _
  | neg a ih =>
    show Vector.zipWith _ ((a.vec2 k x).eval env) (Vector.replicate 2 1#1) = _
    rw [ih]
    exact (B2_bin (o' := fun a b => a != b) (g := fun _ => true) (fun a b => by cases a <;> cases b <;> rfl) _).trans
      (B2_congr fun i => by
        show (a.bit ((f i).setWidth 32) != true) = !a.bit ((f i).setWidth 32); cases a.bit ((f i).setWidth 32) <;> rfl)

/-- The variables of the pool hold it. -/
def Held2 (pool : List (BitVec 64)) (env : Env) : Prop := ∀ v, (held2 pool v).eval env = L2 fun _ => v

theorem held2_iff {pool : List (BitVec 64)} {env : Env}
    (h : ∀ i v, pool[i]? = some v → env.get (.vec 2 .i64, 8 + i) = L2 fun _ => v) : Held2 pool env := by
  intro v
  unfold held2
  split
  · rename_i hv
    have hi := List.idxOf_lt_length_iff.mpr hv
    exact h _ _ ((List.getElem?_eq_getElem hi).trans (congrArg some (List.getElem_idxOf hi)))
  · rfl

theorem Held2.keep {pool : List (BitVec 64)} {e e' : Env} (h : Held2 pool e)
    (k : ∀ i, e'.get (.vec 2 .i64, 8 + i) = e.get (.vec 2 .i64, 8 + i)) : Held2 pool e' := by
  intro v; rw [← h v]; unfold held2
  split
  · exact k _
  · rfl

theorem hold2_exec {inp : Nat → ByteArray} : ∀ (vs : List (BitVec 64)) (i : Nat) (s : St),
    ((hold2 i vs).exec inp s).ok = s.ok ∧ ((hold2 i vs).exec inp s).bufs = s.bufs ∧
    (∀ j v, vs[j]? = some v → ((hold2 i vs).exec inp s).vars.get (.vec 2 .i64, 8 + (i + j)) = L2 fun _ => v) ∧
    ∀ u, (∀ j, u ≠ (.vec 2 .i64, 8 + (i + j))) → ((hold2 i vs).exec inp s).vars.get u = s.vars.get u
  | [], i, s => ⟨rfl, rfl, fun j v h => by simp at h, fun _ _ => rfl⟩
  | v :: vs, i, s => by
    obtain ⟨s1, e1⟩ : ∃ s1, s1 = s.setVar (.vec 2 .i64, 8 + i) (L2 fun _ => v) := ⟨_, rfl⟩
    have r : (hold2 i (v :: vs)).exec inp s = (hold2 (i + 1) vs).exec inp s1 := by rw [e1]; rfl
    obtain ⟨a1, a2, a3, a4⟩ := hold2_exec (inp := inp) vs (i + 1) s1
    rw [r]
    refine ⟨a1.trans (by rw [e1]; rfl), a2.trans (by rw [e1]; rfl), fun j w hw => ?_, fun u hu => ?_⟩
    · cases j with
      | zero =>
        obtain rfl : v = w := by simpa using hw
        refine (a4 _ fun j e => ?_).trans (by rw [e1]; exact setVar_same _ _ _)
        have := (Prod.mk.inj e).2
        omega
      | succ j =>
        have := a3 j w (by simpa using hw)
        rwa [show i + 1 + j = i + (j + 1) by omega] at this
    · refine (a4 u fun j => ?_).trans ?_
      · have := hu (1 + j); rwa [← Nat.add_assoc i] at this
      · rw [e1]; exact setVar_ne _ _ (hu 0)

theorem hold2_assigned : ∀ (vs : List (BitVec 64)) (i : Nat) (j : Nat), (Ty.i64, j) ∉ (hold2 i vs).assigned
  | [], _, _ => by simp [hold2, Stmt.assigned]
  | _ :: vs, i, j => by simp [hold2, Stmt.assigned, hold2_assigned vs (i + 1) j]

/-- The kept words of a block. -/
def block2 (g : Nat → Bool) (f : Nat → W64) : List (BitVec 64) := ((List.range 2).filter g).map f

theorem block2_le (g : Nat → Bool) (f : Nat → W64) : (block2 g f).length ≤ 2 := by
  rw [block2, List.length_map]; exact List.length_filter_le _ _

theorem compress2 {env : Env} {m : M2} {x : V2} {g : Nat → Bool} {f : Nat → W64} (hm : m.eval env = B2 g)
    (hx : x.eval env = L2 f) : (VExp.compress m x).eval env = L2 fun i => (block2 g f).getD i 0 := by
  show pack (m.eval env) (x.eval env) = _
  rw [hm, hx]
  have h0 : ((B2 g)[(0 : Fin 2)] == 1#1) = g 0 := by
    rw [show (B2 g)[(0 : Fin 2)] = BitVec.ofBool (g 0) from Vector.getElem_ofFn _]; cases g 0 <;> rfl
  have h1 : ((B2 g)[(1 : Fin 2)] == 1#1) = g 1 := by
    rw [show (B2 g)[(1 : Fin 2)] = BitVec.ofBool (g 1) from Vector.getElem_ofFn _]; cases g 1 <;> rfl
  have f0 : (L2 f)[(0 : Fin 2)] = f 0 := Vector.getElem_ofFn _
  have f1 : (L2 f)[(1 : Fin 2)] = f 1 := Vector.getElem_ofFn _
  have hk : Loop.keptLanes (B2 g) (L2 f) = block2 g f := by
    unfold Loop.keptLanes block2
    rw [show List.finRange 2 = [0, 1] from rfl, show List.range 2 = [0, 1] from rfl]
    simp only [List.filterMap_cons, List.filterMap_nil, h0, h1, f0, f1, List.filter_cons, List.filter_nil]
    cases g 0 <;> cases g 1 <;> rfl
  unfold pack; rw [hk]; rfl

theorem kept_block2 (p : Pred) (b : ByteArray) (t : Nat) :
    keptWords p b (t + 2) = keptWords p b t ++ block2 (fun i => p.slot (rd .i64 b (t + i))) fun i => rd .i64 b (t + i) := by
  unfold keptWords block2
  rw [List.range_add, List.map_append]
  refine (List.filter_append ..).trans (congrArg (HAppend.hAppend _) ?_)
  rw [List.map_map]
  exact List.filter_map ..

theorem twoBlock_exec {inp : Nat → ByteArray} {s : St} (p : Pred) {t J : Nat} (hh : Held2 p.pool2 s.vars)
    (h2 : rg s 2 = t * 8) (h3 : rg s 3 = J * 8) (ht : (t + 2) * 8 ≤ (inp 0).size) (hJ : (J + 2) * 8 ≤ (s.bufs.get 0).size) :
    let B := block2 (fun i => p.slot (rd .i64 (inp 0) (t + i))) fun i => rd .i64 (inp 0) (t + i)
    let u := (block (twoBlock p)).exec inp s
    u.ok = s.ok ∧ rg u 3 = J * 8 ∧ rg u 4 = B.length ∧
      ∀ i, rd .i64 (u.bufs.get 0) i = if i = J then B.getD 0 0 else if i = J + 1 then B.getD 1 0 else rd .i64 (s.bufs.get 0) i := by
  intro B u
  obtain ⟨f, ef⟩ : ∃ f : Nat → BitVec 64, f = fun i => rd .i64 (inp 0) (t + i) := ⟨_, rfl⟩
  obtain ⟨g, eg⟩ : ∃ g : Nat → Bool, g = fun i => p.slot (f i) := ⟨_, rfl⟩
  have eB : B = block2 g f := by rw [eg, ef]
  have hu3 : rg u 3 = rg s 3 := congrArg BitVec.toNat (exec_vars inp _ (by simp [twoBlock, block, Stmt.assigned]) s)
  suffices h : u.ok = s.ok ∧ rg u 4 = B.length ∧
      ∀ i, rd .i64 (u.bufs.get 0) i = if i = J then B.getD 0 0 else if i = J + 1 then B.getD 1 0 else rd .i64 (s.bufs.get 0) i from
    ⟨h.1, hu3.trans h3, h.2.1, h.2.2⟩
  rw [eB]
  show ((block (twoBlock p)).exec inp s).ok = _ ∧ rg ((block (twoBlock p)).exec inp s) 4 = _ ∧
    ∀ i, rd .i64 (((block (twoBlock p)).exec inp s).bufs.get 0) i = _
  unfold twoBlock
  simp only [exec_block_cons]
  rw [vload2 (src := .inp 0) (p := t) (show EvN s.vars (q 2) (t * 8) from h2) (show (t + 2) * 8 ≤ (inp 0).size from ht),
    show (Src.inp 0).get inp s = inp 0 from rfl, ← ef]
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = s.setVar (.vec 2 .i64, 0) (L2 f) := ⟨_, rfl⟩
  rw [← e1]
  have v1 : (w2 0).eval s1.vars = L2 f := by rw [e1]; exact setVar_same _ _ _
  have H1 : Held2 p.pool2 s1.vars := hh.keep fun i => by
    rw [e1]; exact setVar_ne _ _ fun e => by have := (Prod.mk.inj e).2; omega
  have r2 : (Stmt.vset 2 .i1 0 (p.vec2 (held2 p.pool2) (.bin .lshr (w2 0) (.splat (.lit 1#64))))).exec inp s1 =
      s1.setVar (.vec 2 .i1, 0) (B2 g) := by
    refine congrArg (s1.setVar _) ((vec2_eval H1 (bin2 .lshr v1 (g := fun _ => 1#64) rfl) p).trans ?_)
    rw [eg]; rfl
  rw [r2]
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = s1.setVar (.vec 2 .i1, 0) (B2 g) := ⟨_, rfl⟩
  rw [← e2]
  have m2' : m2.eval s2.vars = B2 g := by rw [e2]; exact setVar_same _ _ _
  have v2 : (w2 0).eval s2.vars = L2 f := by rw [e2]; exact (setVar_ne _ _ (by decide)).trans v1
  have H2 : Held2 p.pool2 s2.vars := H1.keep fun i => by
    rw [e2]; exact setVar_ne _ _ fun e => by cases (Prod.mk.inj e).1
  have j2 : rg s2 3 = J * 8 := by
    rw [← h3, e2, e1]; exact congrArg BitVec.toNat ((setVar_ne _ _ (by decide)).trans (setVar_ne _ _ (by decide)))
  have b2 : s2.bufs = s.bufs := by rw [e2, e1]; rfl
  have z2 : (J + 2) * 8 ≤ (s2.bufs.get 0).size := by rw [b2]; exact hJ
  rw [vstore2 (p := J) (show EvN s2.vars (q 3) (J * 8) from j2) (compress2 m2' v2) z2]
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = put2 s2 0 J fun i => (block2 g f).getD i 0 := ⟨_, rfl⟩
  rw [← e3]
  have w3 : s3.vars = s2.vars := by rw [e3]; rfl
  obtain ⟨n, en⟩ : ∃ n, n = (block2 g f).length := ⟨_, rfl⟩
  have hn : n ≤ 2 := by rw [en]; exact block2_le _ _
  obtain ⟨h, eh⟩ : ∃ h : Nat → Nat, h = fun i => if i < n then 1 else 0 := ⟨_, rfl⟩
  have ones : ∀ i, (block2 g fun _ => 1#64).getD i 0 = BitVec.ofNat 64 (h i) := by
    intro i
    have a : block2 g (fun _ => 1#64) = List.replicate n 1#64 := by
      rw [en, block2, block2, List.length_map]; exact List.map_const' ..
    rw [a, List.getD_eq_getElem?_getD, List.getElem?_replicate, eh]
    show Option.getD (if i < n then _ else _) _ = BitVec.ofNat 64 (if i < n then 1 else 0)
    split <;> rfl
  have r4 : (Stmt.vset 2 .i64 1 (.compress m2 (held2 p.pool2 1#64))).exec inp s3 =
      s3.setVar (.vec 2 .i64, 1) (L2 fun i => BitVec.ofNat 64 (h i)) := by
    refine congrArg (s3.setVar _) ((compress2 (by rw [w3]; exact m2') (by rw [w3]; exact H2 1#64)).trans (L2_congr fun i _ => ones i))
  rw [r4]
  obtain ⟨s4, e4⟩ : ∃ s4, s4 = s3.setVar (.vec 2 .i64, 1) (L2 fun i => BitVec.ofNat 64 (h i)) := ⟨_, rfl⟩
  have v4 : (w2 1).eval s4.vars = L2 fun i => BitVec.ofNat 64 (h i) := by rw [e4]; exact setVar_same _ _ _
  have r5 : (Stmt.vset 2 .i64 1 (.bin .add (w2 1) (.shuffle [1, 0] (w2 1) (w2 1)))).exec inp s4 =
      s4.setVar (.vec 2 .i64, 1) (L2 fun i => BitVec.ofNat 64 (h i + h (maskAt [1, 0] 2 i))) := by
    refine congrArg (s4.setVar _) ((bin2 .add v4 (shuffle2 v4 (by decide))).trans (L2_congr fun i _ => ?_))
    show BitVec.ofNat 64 (h i) + BitVec.ofNat 64 (h (maskAt [1, 0] 2 i)) = _
    rw [BitVec.ofNat_add]
  rw [← e4, r5]
  refine ⟨by rw [e4]; show s3.ok = _; rw [e3, e2, e1]; rfl, ?_, fun i => ?_⟩
  · refine (congrArg BitVec.toNat (setVar_same _ _ _)).trans ?_
    rw [show ∀ env : Env, (w2 1).eval env = env.get (.vec 2 .i64, 1) from fun _ => rfl, setVar_same, ← en]
    show (BitVec.ofNat 64 (h 0 + h 1)).toNat = n
    rw [eh]
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with e | e | e <;> subst e <;> rfl
  · rw [e4]
    show rd .i64 (s3.bufs.get 0) i = _
    rw [e3, rd_put2 z2, b2]

theorem twoSlots_exec {inp : Nat → ByteArray} {s : St} (p : Pred) {n t : Nat} (I : SInv p (inp 0) n t s)
    (hh : Held2 p.pool2 s.vars) (h2 : rg s 2 = t * 8) (ht : t + 2 ≤ n) (hn : n = (inp 0).size / 8)
    (hb : (s.bufs.get 0).size = 16 + 8 * n) (hs : n < 2 ^ 60) :
    ((twoSlots p).exec inp s).ok = s.ok ∧ SInv p (inp 0) n (t + 2) ((twoSlots p).exec inp s) := by
  have hm := keptWords_le p (inp 0) t
  obtain ⟨a1, a2, a3, a4⟩ := twoBlock_exec (inp := inp) (J := 2 + (keptWords p (inp 0) t).length) p hh h2
    (I.j.trans (by omega)) (by omega) (by omega)
  have hB := block2_le (fun i => p.slot (rd .i64 (inp 0) (t + i))) fun i => rd .i64 (inp 0) (t + i)
  have hk := kept_block2 p (inp 0) t
  generalize block2 (fun i => p.slot (rd .i64 (inp 0) (t + i))) (fun i => rd .i64 (inp 0) (t + i)) = B at a3 a4 hB hk
  have hj := next_exec (inp := inp) (e := q 4) (m := B.length) a2 a3 (by omega)
  have ex : (twoSlots p).exec inp s = (next (q 4)).exec inp ((block (twoBlock p)).exec inp s) := step_eq _ _ _
  rw [ex]
  refine ⟨a1, I.more hk (hj.trans (by omega)) (fun i hi => ?_) fun i hi => ?_⟩
  · exact (a4 i).trans (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
  · refine (a4 _).trans ?_
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ite_eq_left rfl
    · rw [ite_eq_right (by omega), ite_eq_left rfl]

/-! ## The whole program -/

/-- `m` treats the first `t` slots, for some `t`, and leaves `8 * t` in variable 1. -/
def SlotMiddle (p : Pred) (m : Stmt) : Prop :=
  (.i64, 5) ∉ m.assigned ∧ ∀ (inp : Nat → ByteArray) (s : St) (z n : Nat), rg s 0 = z → z = (inp 0).size → n = z / 8 →
    (s.bufs.get 0).size = 16 + 8 * n → z < 2 ^ 60 → s.ok = true → SInv p (inp 0) n 0 s →
    ∃ t, t ≤ n ∧ (m.exec inp s).ok = true ∧ SInv p (inp 0) n t (m.exec inp s) ∧ rg (m.exec inp s) 1 = t * 8

theorem none_slotMiddle (p : Pred) : SlotMiddle p (.set .i64 1 (c 0)) :=
  ⟨by simp [Stmt.assigned], fun inp s z n _ _ _ _ _ ok I =>
    ⟨0, Nat.zero_le _, ok, ⟨(congrArg BitVec.toNat (setVar_ne _ _ (by decide))).trans I.j, I.slot, I.cap⟩,
      (set_ok (inp := inp) (EvN.lit 0 (by decide))).1⟩⟩

theorem twoSlots_assigned (p : Pred) : (twoSlots p).assigned = [(.vec 2 .i64, 0), (.vec 2 .i1, 0), (.vec 2 .i64, 1),
    (.vec 2 .i64, 1), (.i64, 4), (.i64, 3)] := rfl

theorem slotBlocks_middle (p : Pred) : SlotMiddle p (slotBlocks p) := by
  refine ⟨?_, fun inp s z n h0 hz hn hb small ok I => ?_⟩
  · simp [slotBlocks, Stmt.assigned, hold2_assigned, twoSlots_assigned]
  have d16 := Nat.div_mul_le_self z 16
  obtain ⟨a1, a2, a3, a4⟩ := hold2_exec (inp := inp) p.pool2 0 s
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = (hold2 0 p.pool2).exec inp s := ⟨_, rfl⟩
  rw [← e1] at a1 a2 a3 a4
  have r1 : ∀ j, rg s1 j = rg s j := fun j => congrArg BitVec.toNat (a4 _ fun _ e => by cases (Prod.mk.inj e).1)
  have H1 : Held2 p.pool2 s1.vars := held2_iff fun i v h => by have := a3 i v h; rwa [Nat.zero_add] at this
  obtain ⟨b1, b2⟩ := set_ok (inp := inp) (s := s1) (i := 1) (x := z / 16 * 16)
    (e := .bin .mul (.bin .udiv (q 0) (c 16)) (c 16))
    (EvN.mul (evDiv (show EvN s1.vars (q 0) z from (r1 0).trans h0) 16 (by decide)) (EvN.lit 16 (by decide)) (by omega))
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = (Stmt.set .i64 1 (.bin .mul (.bin .udiv (q 0) (c 16)) (c 16))).exec inp s1 := ⟨_, rfl⟩
  have x2 : s2.bufs = s1.bufs ∧ s2.ok = s1.ok := by rw [e2]; exact setVar_bufs _ _ _
  have H2 : Held2 p.pool2 s2.vars := by
    intro v; rw [← H1 v, e2]; unfold held2
    split
    · exact setVar_ne _ _ fun e => by cases (Prod.mk.inj e).1
    · rfl
  rw [← e2] at b1 b2
  have B2 : (s2.bufs.get 0).size = 16 + 8 * n := by rw [x2.1, a2, hb]
  have I2 : SInv p (inp 0) n (0 * 2) s2 :=
    ⟨(b2 3 (by decide)).trans ((r1 3).trans I.j), by rw [x2.1, a2]; exact I.slot, by rw [x2.1, a2]; exact I.cap⟩
  obtain ⟨o3, J3, H3⟩ := for_rule (inp := inp) (x := 2) (lo := c 0) (hi := q 1) (step := c 16) (body := twoSlots p) (s := s2)
    (fun k t => SInv p (inp 0) n (k * 2) t ∧ Held2 p.pool2 t.vars) (EvN.lit 0 (by decide)) (show EvN s2.vars (q 1) _ from b1)
    (EvN.lit 16 (by decide)) (by decide) (by omega) (by rw [x2.2, a1, ok])
    (fun k t a I => ⟨I.1.setVar a, I.2.keep fun _ => setVar_ne _ _ fun e => by cases (Prod.mk.inj e).1⟩) ⟨I2, H2⟩
    (fun k t hk I ot ar h2 => by
      obtain ⟨y1, y2⟩ := twoSlots_exec (inp := inp) p I.1 I.2 (h2.trans (by omega)) (by omega) (by omega)
        ((ar.size 0).trans B2) (by omega)
      exact ⟨y1.trans ot, by rw [Nat.succ_mul]; exact y2, I.2.keep fun i =>
        exec_vars inp _ (by rw [twoSlots_assigned]; simp; omega) t⟩)
  rw [trip_mul (by decide)] at J3
  have ex : (slotBlocks p).exec inp s = (Stmt.for_ 2 (c 0) (q 1) (c 16) (twoSlots p)).exec inp s2 := by rw [e2, e1]; rfl
  rw [ex]
  refine ⟨z / 16 * 2, by omega, o3, J3, Eq.trans ?_ (b1.trans (by omega))⟩
  exact congrArg BitVec.toNat (exec_vars inp _ (by simp [Stmt.assigned, twoSlots_assigned]) s2)

theorem slotFrame_exec {p : Pred} {m : Stmt} (hm : SlotMiddle p m) {inp : Nat → ByteArray} {s : St} {n z : Nat}
    (h0 : rg s 0 = z) (hz : z = (inp 0).size)
    (hn : n = z / 8) (hb : (s.bufs.get 0).size = 16 + 8 * n) (small : z < 2 ^ 60) (ok : s.ok = true) :
    ((slotFrame p m).exec inp s).ok = true ∧
      rd .i64 (((slotFrame p m).exec inp s).bufs.get 0) 0 = BitVec.ofNat 64 (keptWords p (inp 0) n).length ∧
      rd .i64 (((slotFrame p m).exec inp s).bufs.get 0) 1 = BitVec.ofNat 64 n ∧
      ∀ i, i < (keptWords p (inp 0) n).length →
        rd .i64 (((slotFrame p m).exec inp s).bufs.get 0) (2 + i) = (keptWords p (inp 0) n).getD i 0 := by
  have d8 := Nat.div_mul_le_self z 8
  obtain ⟨a2, a2'⟩ := set_ok (inp := inp) (s := s) (i := 5) (x := z / 8 * 8)
    (e := .bin .mul (.bin .udiv (q 0) (c 8)) (c 8)) (EvN.mul (evDiv (show EvN s.vars (q 0) z from h0) 8 (by decide)) (EvN.lit 8 (by decide)) (by omega))
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = (Stmt.set .i64 5 (.bin .mul (.bin .udiv (q 0) (c 8)) (c 8))).exec inp s := ⟨_, rfl⟩
  have x2 : s2.bufs = s.bufs ∧ s2.ok = s.ok := by rw [e2]; exact setVar_bufs _ _ _
  rw [← e2] at a2 a2'
  have h2 := (a2' 0 (by decide)).trans h0
  have v3 : EvN s2.vars (.bin .udiv (q 0) (c 8)) n := by rw [hn]; exact evDiv (show EvN s2.vars (q 0) z from h2) 8 (by decide)
  have b2 : (s2.bufs.get 0).size = 16 + 8 * n := by rw [x2.1, hb]
  have z3 : 1 * 8 + 8 ≤ (s2.bufs.get 0).size := by omega
  have r3 : (Stmt.store .i64 0 (c 8) (.bin .udiv (q 0) (c 8))).exec inp s2 = s2.put .i64 0 1 (BitVec.ofNat 64 n) := by
    rw [show BitVec.ofNat 64 n = Exp.eval s2.vars (.bin .udiv (q 0) (c 8)) from
      (congrArg (BitVec.ofNat 64) v3).symm.trans (BitVec.ofNat_toNat ..|>.trans (BitVec.setWidth_eq _))]
    exact exec_store (i := 1) (EvN.lit 8 (by decide)) z3
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = s2.put .i64 0 1 (BitVec.ofNat 64 n) := ⟨_, rfl⟩
  have w3 : s3.vars = s2.vars ∧ s3.ok = s2.ok := by rw [e3]; exact ⟨rfl, rfl⟩
  have b3 : (s3.bufs.get 0).size = 16 + 8 * n := by rw [e3, put_size _ _ z3, b2]
  have c3 : rd .i64 (s3.bufs.get 0) 1 = BitVec.ofNat 64 n := by
    rw [e3, put_rd (by decide) _ _ z3, ite_eq_left rfl]
  obtain ⟨a4, a4'⟩ := set_ok (inp := inp) (s := s3) (i := 3) (x := 16) (e := c 16) (EvN.lit 16 (by decide))
  obtain ⟨s4, e4⟩ : ∃ s4, s4 = (Stmt.set .i64 3 (c 16)).exec inp s3 := ⟨_, rfl⟩
  have x4 : s4.bufs = s3.bufs ∧ s4.ok = s3.ok := by rw [e4]; exact setVar_bufs _ _ _
  rw [← e4] at a4 a4'
  have g0 : rg s4 0 = z := by
    rw [a4' 0 (by decide)]; unfold rg; rw [w3.1]; exact h2
  have g5 : rg s4 5 = z / 8 * 8 := by
    rw [a4' 5 (by decide)]; unfold rg; rw [w3.1]; exact a2
  have b4 : (s4.bufs.get 0).size = 16 + 8 * n := by rw [x4.1, b3]
  have ok4 : s4.ok = true := by rw [x4.2, w3.2, x2.2, ok]
  have I4 : SInv p (inp 0) n 0 s4 := ⟨a4, fun i hi => absurd hi (by simp [keptWords]), by rw [x4.1, c3]⟩
  obtain ⟨t, ht, o5, I5, g1'⟩ := hm.2 inp s4 z n g0 hz hn b4 small ok4 I4
  have g5' : rg (m.exec inp s4) 5 = z / 8 * 8 := by
    rw [← g5]; exact congrArg BitVec.toNat (exec_vars inp _ hm.1 s4)
  have b5 := (exec_size inp m s4 0).trans b4
  obtain ⟨s5, e5⟩ : ∃ s5, s5 = m.exec inp s4 := ⟨_, rfl⟩
  rw [← e5] at o5 I5 g5' g1' b5
  -- the rest
  obtain ⟨o6, I6⟩ := for_rule (inp := inp) (x := 2) (lo := q 1) (hi := q 5) (step := c 8) (body := oneSlot p) (s := s5)
    (fun k u => SInv p (inp 0) n (t + k) u) (show EvN s5.vars (q 1) _ from g1') (show EvN s5.vars (q 5) _ from g5')
    (EvN.lit 8 (by decide)) (by decide) (by omega) o5 (fun k t a I => I.setVar a) I5
    (fun k u hk I ot ar h2 => by
      obtain ⟨y1, y2⟩ := oneSlot_exec (inp := inp) p I (h2.trans (by omega)) (by omega) (by omega)
        ((ar.size 0).trans b5) (by omega)
      exact ⟨y1.trans ot, y2⟩)
  have b6 := (exec_size inp (Stmt.for_ 2 (q 1) (q 5) (c 8) (oneSlot p)) s5 0).trans b5
  obtain ⟨s6, e6⟩ : ∃ s6, s6 = (Stmt.for_ 2 (q 1) (q 5) (c 8) (oneSlot p)).exec inp s5 := ⟨_, rfl⟩
  rw [← e6] at o6 I6 b6
  have et : t + trip (t * 8) (z / 8 * 8) 8 = n := by
    unfold trip; rw [ite_eq_right (by decide)]; omega
  rw [et] at I6
  -- the size
  have hm := keptWords_le p (inp 0) n
  obtain ⟨K, eK⟩ : ∃ K, K = keptWords p (inp 0) n := ⟨_, rfl⟩
  have I1 := I6.j; have I2 := I6.slot; have I3 := I6.cap
  rw [← eK] at hm I1 I2 ⊢
  have v7 : EvN s6.vars (.bin .udiv (q 3 - c 16) (c 8)) K.length :=
    (evDiv (EvN.sub (show EvN s6.vars (q 3) _ from I1) (EvN.lit 16 (by decide)) (by omega)) 8 (by decide)).to (by omega)
  have z7 : 0 * 8 + 8 ≤ (s6.bufs.get 0).size := by omega
  have r7 : (Stmt.store .i64 0 (c 0) (.bin .udiv (q 3 - c 16) (c 8))).exec inp s6 =
      s6.put .i64 0 0 (BitVec.ofNat 64 K.length) := by
    rw [show BitVec.ofNat 64 K.length = Exp.eval s6.vars (.bin .udiv (q 3 - c 16) (c 8)) from
      (congrArg (BitVec.ofNat 64) v7).symm.trans (BitVec.ofNat_toNat ..|>.trans (BitVec.setWidth_eq _))]
    exact exec_store (i := 0) (EvN.lit 0 (by decide)) z7
  have ex : (slotFrame p m).exec inp s = s6.put .i64 0 0 (BitVec.ofNat 64 K.length) := by
    rw [← r7, e6, e5, e4, e3, ← r3, e2]; rfl
  have rb : ∀ i, rd .i64 (((slotFrame p m).exec inp s).bufs.get 0) i =
      if i = 0 then BitVec.ofNat 64 K.length else rd .i64 (s6.bufs.get 0) i := by
    intro i; rw [ex, put_rd (by decide) _ _ z7]
  refine ⟨by rw [ex]; exact o6, (rb 0).trans (ite_eq_left rfl), (rb 1).trans ((ite_eq_right (by decide)).trans I3), fun i hi => ?_⟩
  rw [rb, ite_eq_right (by omega)]; exact I2 i hi

end
end LeanNative.Loop.Compact
