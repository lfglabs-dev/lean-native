import Rules.Steps

/-!
# Two lanes of 64 bits

What the vector statements do with two words of 8 bytes. `block2 g f` are the words `f 0` and `f 1` for which `g` holds.
-/

namespace Entry.Loops

open LeanNative.Backend.TargetIR LeanNative.Loop

set_option allowUnsafeReducibility true
attribute [local reducible] IntWidth.bits

abbrev W64 := BitVec IntWidth.i64.bits
abbrev Mask := VExp 2 .i1
abbrev Pair := VExp 2 .i64

theorem getD_left {l l' : List (BitVec 64)} {i : Nat} (h : i < l.length) : (l ++ l').getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_right {l l' : List (BitVec 64)} {i : Nat} (h : l.length ≤ i) : (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

def L2 (f : Nat → W64) : Vector W64 2 := Vector.ofFn fun i => f i
def B2 (f : Nat → Bool) : Vector (BitVec 1) 2 := Vector.ofFn fun i => BitVec.ofBool (f i)

theorem L2_congr {f g : Nat → W64} (h : ∀ i, i < 2 → f i = g i) : L2 f = L2 g := by
  unfold L2; congr 1; funext i; exact h i i.isLt

theorem bin2 {env : Env} (op : VBin) {x y : Pair} {f g : Nat → W64} (hx : x.eval env = L2 f) (hy : y.eval env = L2 g) :
    (VExp.bin op x y).eval env = L2 fun i => op.eval (f i) (g i) := by
  show Vector.zipWith op.eval (x.eval env) (y.eval env) = _
  rw [hx, hy]; apply Vector.ext; intro i hi; simp [L2]

theorem shuffle2 {env : Env} {mask : List Nat} {x : Pair} {f : Nat → W64} (hx : x.eval env = L2 f)
    (hm : ∀ i, i < 2 → maskAt mask 2 i < 2) :
    (VExp.shuffle mask x x : Pair).eval env = L2 fun i => f (maskAt mask 2 i) := by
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

theorem vload2 {inp : Nat → ByteArray} {s : St} {x : Nat} {src : Src} {off : Exp .i64} {p : Nat}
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

theorem vstore2 {inp : Nat → ByteArray} {s : St} {b : Nat} {off : Exp .i64} {e : Pair} {p : Nat}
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

/-- The kept words of a block. -/
def block2 (g : Nat → Bool) (f : Nat → W64) : List (BitVec 64) := ((List.range 2).filter g).map f

theorem block2_le (g : Nat → Bool) (f : Nat → W64) : (block2 g f).length ≤ 2 := by
  rw [block2, List.length_map]; exact List.length_filter_le _ _

theorem compress2 {env : Env} {m : Mask} {x : Pair} {g : Nat → Bool} {f : Nat → W64} (hm : m.eval env = B2 g)
    (hx : x.eval env = L2 f) : (VExp.compress m x).eval env = L2 fun i => (block2 g f).getD i 0 := by
  show pack (m.eval env) (x.eval env) = _
  rw [hm, hx]
  have h0 : ((B2 g)[(0 : Fin 2)] == 1#1) = g 0 := by
    rw [show (B2 g)[(0 : Fin 2)] = BitVec.ofBool (g 0) from Vector.getElem_ofFn _]; cases g 0 <;> rfl
  have h1 : ((B2 g)[(1 : Fin 2)] == 1#1) = g 1 := by
    rw [show (B2 g)[(1 : Fin 2)] = BitVec.ofBool (g 1) from Vector.getElem_ofFn _]; cases g 1 <;> rfl
  have f0 : (L2 f)[(0 : Fin 2)] = f 0 := Vector.getElem_ofFn _
  have f1 : (L2 f)[(1 : Fin 2)] = f 1 := Vector.getElem_ofFn _
  have hk : keptLanes (B2 g) (L2 f) = block2 g f := by
    unfold keptLanes block2
    rw [show List.finRange 2 = [0, 1] from rfl, show List.range 2 = [0, 1] from rfl]
    simp only [List.filterMap_cons, List.filterMap_nil, h0, h1, f0, f1, List.filter_cons, List.filter_nil]
    cases g 0 <;> cases g 1 <;> rfl
  unfold pack; rw [hk]; rfl

end Entry.Loops
