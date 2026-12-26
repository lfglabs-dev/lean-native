import LeanNative.Roadmap.Loop.CompactK4

/-!
# What `frame` leaves in the buffer

`frame_exec`: the number kept, the number read and the kept words, for each middle part that keeps the invariant
`Inv`. `blocks4_middle` and `none_middle` give the two middle parts of `CompactK4`.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Compact

open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.E3

section
set_option allowUnsafeReducibility true
attribute [local reducible] IntWidth.bits

def next (e : Exp .i64) : Stmt := .set .i64 3 (q 3 + .bin .mul e (c 8))

/-- `wordRest` with a multiplication. -/
def oneRest (p : Pred) : Stmt :=
  .seq (.store .i64 0 (q 3) (.bin .add (.bin .shl (.conv false .i64 (.var 0 : Exp .i32)) (c 1)) (c 1)))
    (next (.conv false .i64 (p.scalar (.var 0))))

def one (p : Pred) : Stmt := .seq (.load .i32 0 (.inp 0) (q 2)) (oneRest p)

/-- The 32 words that a block writes. -/
def halves (l : List (BitVec 32)) (k : Nat) : BitVec 32 :=
  if k % 2 = 0 then l.getD (k / 2) 0 <<< 1 ||| 1#32 else l.getD (k / 2) 0 >>> 31

def kept (p : Pred) (b : ByteArray) (t : Nat) : List (BitVec 32) := ((List.range t).map (rd .i32 b)).filter p.bit

theorem kept_le (p : Pred) (b : ByteArray) (t : Nat) : (kept p b t).length ≤ t := by
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  rw [List.length_map, List.length_range]; exact Nat.le_refl _

theorem kept_succ (p : Pred) (b : ByteArray) (t : Nat) :
    kept p b (t + 1) = kept p b t ++ if p.bit (rd .i32 b t) then [rd .i32 b t] else [] := by
  unfold kept
  rw [List.range_succ, List.map_append]
  refine (List.filter_append ..).trans (congrArg (HAppend.hAppend _) ?_)
  exact List.filter_cons

structure Inv (p : Pred) (b : ByteArray) (n t : Nat) (s : St) : Prop where
  j : rg s 3 = 16 + 8 * (kept p b t).length
  slot : ∀ i, i < (kept p b t).length → rd .i64 (s.bufs.get 0) (2 + i) = box32 ((kept p b t).getD i 0)
  cap : rd .i64 (s.bufs.get 0) 1 = BitVec.ofNat 64 n

theorem halves_box (l : List (BitVec 32)) (b : ByteArray) (i k : Nat)
    (h1 : rd .i32 b (2 * i) = halves l (2 * k)) (h2 : rd .i32 b (2 * i + 1) = halves l (2 * k + 1)) :
    rd .i64 b i = box32 (l.getD k 0) := by
  unfold halves at h1 h2
  rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega] at h1
  rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega] at h2
  generalize l.getD k 0 = v at h1 h2 ⊢
  refine rd_whole (h1.trans ?_) (h2.trans ?_)
  · show (BitVec.or (BitVec.shiftLeft v 1) 1#32 : BitVec 32) = _
    rw [← box32_eq]
    change BitVec 32 at v
    show (v <<< 1 ||| 1#32) = ((v.setWidth 64 <<< 1) + 1#64).setWidth 32
    apply BitVec.eq_of_toNat_eq
    have hv := v.isLt
    have ho : (v <<< 1 ||| 1#32) = (v <<< 1) + 1#32 := by
      refine (BitVec.add_eq_or_of_and_eq_zero _ _ ?_).symm
      ext i hi
      cases i <;> simp
    rw [ho]
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  · change BitVec 32 at v
    show (v >>> 31) = ((box32 v) >>> 32).setWidth 32
    apply BitVec.eq_of_toNat_eq
    have hv := v.isLt
    rw [box32]
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega

theorem getD_append_lt {l l' : List (BitVec 32)} {i : Nat} (h : i < l.length) : (l ++ l').getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_append_ge {l l' : List (BitVec 32)} {i : Nat} (h : l.length ≤ i) : (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- A word of 64 bits outside the words of 32 bits that have changed. -/
theorem rd_keep {b b' : ByteArray} {i : Nat} (h1 : rd .i32 b' (2 * i) = rd .i32 b (2 * i))
    (h2 : rd .i32 b' (2 * i + 1) = rd .i32 b (2 * i + 1)) : rd .i64 b' i = rd .i64 b i := by
  apply BitVec.eq_of_toNat_eq
  rw [rd_nat, rd_nat, h1, h2]

theorem next_exec {inp : Nat → ByteArray} {s : St} {e : Exp .i64} {J m : Nat} (hj : rg s 3 = J)
    (he : EvN s.vars e m) (h : J + m * 8 < 2 ^ 64) : rg ((next e).exec inp s) 3 = J + m * 8 :=
  (set_ok (inp := inp) (s := s) (i := 3) (EvN.add (show EvN s.vars (q 3) J from hj)
    (EvN.mul he (EvN.lit 8 (by decide)) (by omega)) h)).1

/-- One number: it is in variable 0, wherever it came from. -/
theorem rest_exec {inp : Nat → ByteArray} {b : ByteArray} {t1 : St} (p : Pred) {n t : Nat} (I : Inv p b n t t1)
    (w0 : t1.vars.get (.i32, 0) = rd .i32 b t) (ht : t < n) (hb : (t1.bufs.get 0).size = 16 + 8 * n)
    (hs : n < 2 ^ 60) :
    ((oneRest p).exec inp t1).ok = t1.ok ∧ Inv p b n (t + 1) ((oneRest p).exec inp t1) := by
  have hm := kept_le p b t
  have hk := kept_succ p b t
  obtain ⟨K, eK⟩ : ∃ K, K = kept p b t := ⟨_, rfl⟩
  have I1 := I.j; have I2 := I.slot; have I3 := I.cap
  rw [← eK] at hm hk I1 I2
  obtain ⟨v, ev⟩ : ∃ v, v = rd .i32 b t := ⟨_, rfl⟩
  rw [← ev] at hk
  have j1 : rg t1 3 = 16 + 8 * K.length := I1
  have w1 : t1.vars.get (.i32, 0) = v := w0.trans ev.symm
  have z1 : (2 + K.length) * 8 + 8 ≤ (t1.bufs.get 0).size := by omega
  obtain ⟨E, eE⟩ : ∃ E : Exp .i64, E = .bin .add (.bin .shl (.conv false .i64 (.var 0 : Exp .i32)) (c 1)) (c 1) := ⟨_, rfl⟩
  have hE : E.eval t1.vars = box32 v := by
    rw [eE]
    show ((t1.vars.get (.i32, 0)).setWidth 64 <<< 1) + 1#64 = _
    rw [w1]; exact box32_eq v
  have r2 : (Stmt.store .i64 0 (q 3) E).exec inp t1 = t1.put .i64 0 (2 + K.length) (box32 v) := by
    rw [← hE]
    exact exec_store (i := 2 + K.length) (show EvN t1.vars (q 3) ((2 + K.length) * 8) from j1.trans (by omega)) z1
  obtain ⟨t2, e2⟩ : ∃ t2, t2 = t1.put .i64 0 (2 + K.length) (box32 v) := ⟨_, rfl⟩
  have rb : ∀ i, rd .i64 (t2.bufs.get 0) i = if i = 2 + K.length then box32 v else rd .i64 (t1.bufs.get 0) i := by
    intro i; rw [e2, put_rd (by decide) _ _ z1]
  have w2 : t2.vars = t1.vars := by rw [e2]; rfl
  have ex : (oneRest p).exec inp t1 = (next (.conv false .i64 (p.scalar (.var 0)))).exec inp t2 := by
    rw [e2, ← r2, eE]; rfl
  have hc : EvN t2.vars (.conv false .i64 (p.scalar (.var 0))) (if p.bit v then 1 else 0) := by
    show ((Exp.eval t2.vars (p.scalar (.var 0))).setWidth 64).toNat = _
    rw [Pred.scalar_eval, w2, show (Exp.var 0 : Exp .i32).eval t1.vars = v from w1]
    cases p.bit v <;> rfl
  have hj := next_exec (inp := inp) (J := 16 + 8 * K.length) (by unfold rg; rw [w2]; exact j1) hc (by split <;> omega)
  have hbuf : ((oneRest p).exec inp t1).bufs = t2.bufs := by rw [ex]; rfl
  refine ⟨by rw [ex, show ((next (.conv false .i64 (p.scalar (.var 0)))).exec inp t2).ok = t2.ok from rfl, e2]; rfl, ?_, ?_, ?_⟩
  · rw [ex, hj, hk, List.length_append]; cases p.bit v <;> simp <;> omega
  · intro i hi
    rw [hk] at hi ⊢
    rw [hbuf, rb]
    by_cases h : i < K.length
    · rw [getD_append_lt h, ← I2 i h, ite_eq_right (by omega)]
    · rw [List.length_append] at hi
      rw [getD_append_ge (by omega)]
      cases hb : p.bit v
      · rw [hb] at hi; simp at hi; omega
      · rw [hb] at hi; simp at hi
        rw [ite_eq_left (by omega), show i - K.length = 0 by omega]; rfl
  · rw [hbuf, rb, ite_eq_right (by omega), I3]

/-- A variable that is not the end of the output. -/
theorem Inv.set {p : Pred} {b : ByteArray} {n t : Nat} {s : St} (I : Inv p b n t s) (v : Var) (a : v.1.Val)
    (h : v ≠ (.i64, 3)) : Inv p b n t (s.setVar v a) :=
  ⟨(congrArg BitVec.toNat (setVar_ne _ _ h.symm)).trans I.j, I.slot, I.cap⟩

theorem one_exec {inp : Nat → ByteArray} {s : St} (p : Pred) {n t : Nat} (I : Inv p (inp 0) n t s)
    (h2 : rg s 2 = t * 4) (ht : t < n) (hn : n * 4 ≤ (inp 0).size) (hb : (s.bufs.get 0).size = 16 + 8 * n)
    (hs : n < 2 ^ 60) :
    ((one p).exec inp s).ok = s.ok ∧ Inv p (inp 0) n (t + 1) ((one p).exec inp s) := by
  have r1 : (Stmt.load .i32 0 (.inp 0) (q 2)).exec inp s = s.setVar (.i32, 0) (rd .i32 (inp 0) t) :=
    exec_load (i := t) (show EvN s.vars (q 2) (t * 4) from h2) (by show t * 4 + 4 ≤ (inp 0).size; omega)
  have ex : (one p).exec inp s = (oneRest p).exec inp (s.setVar (.i32, 0) (rd .i32 (inp 0) t)) := by
    rw [← r1]; rfl
  rw [ex]
  exact rest_exec (inp := inp) p (I.set (.i32, 0) _ (by decide)) (setVar_same _ _ _) ht hb hs

theorem Inv.setVar {p : Pred} {b : ByteArray} {n t : Nat} {s : St} (I : Inv p b n t s) (a : BitVec 64) :
    Inv p b n t (s.setVar (.i64, 2) a) :=
  ⟨(congrArg BitVec.toNat (setVar_ne _ _ (by decide))).trans I.j, I.slot, I.cap⟩

theorem setVar_bufs {inp : Nat → ByteArray} (s : St) (i : Nat) (e : Exp .i64) :
    ((Stmt.set .i64 i e).exec inp s).bufs = s.bufs ∧ ((Stmt.set .i64 i e).exec inp s).ok = s.ok := ⟨rfl, rfl⟩

theorem evDiv {env : Env} {a : Exp .i64} {x : Nat} (ha : EvN env a x) (d : Nat) (hd : d < 2 ^ 64) :
    EvN env (.bin .udiv a (c d)) (x / d) := by
  show (a.eval env / BitVec.ofNat 64 d).toNat = _
  unfold EvN at ha
  rw [BitVec.toNat_udiv, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]

/-! ## 4 lanes -/

def L4 (f : Nat → W32) : Vector W32 4 := Vector.ofFn fun i => f i
def B4 (f : Nat → Bool) : Vector (BitVec 1) 4 := Vector.ofFn fun i => BitVec.ofBool (f i)

theorem L4_congr {f g : Nat → W32} (h : ∀ i, i < 4 → f i = g i) : L4 f = L4 g := by
  unfold L4; congr 1; funext i; exact h i i.isLt

theorem L4_bin (o : W32 → W32 → W32) (f g : Nat → W32) :
    Vector.zipWith o (L4 f) (L4 g) = L4 fun i => o (f i) (g i) := by
  apply Vector.ext; intro i hi; simp [L4]

theorem B4_bin {o : BitVec 1 → BitVec 1 → BitVec 1} {o' : Bool → Bool → Bool}
    (h : ∀ a b, o (BitVec.ofBool a) (BitVec.ofBool b) = BitVec.ofBool (o' a b)) (f g : Nat → Bool) :
    Vector.zipWith o (B4 f) (B4 g) = B4 fun i => o' (f i) (g i) := by
  apply Vector.ext; intro i hi; simp [B4, h]

theorem bin4 {env : Env} (op : VBin) {x y : V4} {f g : Nat → W32} (hx : x.eval env = L4 f) (hy : y.eval env = L4 g) :
    (VExp.bin op x y).eval env = L4 fun i => op.eval (f i) (g i) := by
  show Vector.zipWith op.eval (x.eval env) (y.eval env) = _
  rw [hx, hy]; exact L4_bin _ f g

theorem shuffle4 {env : Env} {mask : List Nat} {a b : V4} {f g : Nat → W32} (ha : a.eval env = L4 f)
    (hb : b.eval env = L4 g) : (VExp.shuffle (n := 4) mask a b).eval env =
      L4 fun i => if maskAt mask 4 i < 4 then f (maskAt mask 4 i) else g (maskAt mask 4 i - 4) := by
  show Vector.ofFn (fun i : Fin 4 => (a.eval env ++ b.eval env).toArray.getD (maskAt mask 4 i) 0) = _
  rw [ha, hb]
  refine L4_congr (f := fun i => (L4 f ++ L4 g).toArray.getD (maskAt mask 4 i) 0) fun i _ => ?_
  have hm : maskAt mask 4 i < 8 := Nat.mod_lt _ (by decide)
  generalize maskAt mask 4 i = m at hm
  have hs : m < (L4 f ++ L4 g).toArray.size := by rw [Vector.size_toArray]; exact hm
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs, Option.getD_some]
  refine (Vector.getElem_append (xs := L4 f) (ys := L4 g) hm).trans ?_
  split
  · exact Vector.getElem_ofFn _
  · exact Vector.getElem_ofFn _

theorem vload4 {inp : Nat → ByteArray} {s : St} {x : Nat} {src : Src} {off : Q} {p : Nat}
    (ho : EvN s.vars off (p * 4)) (hs : (p + 4) * 4 ≤ (src.get inp s).size) :
    (Stmt.vload 4 .i32 x src off).exec inp s =
      s.setVar (.vec 4 .i32, x) (L4 fun l => rd .i32 (src.get inp s) (p + l)) := by
  unfold EvN at ho
  simp only [Stmt.exec, ho]
  rw [need_true _ (by rw [Bool.and_eq_true]; exact ⟨decide_eq_true (by show p * 4 + 4 * 4 ≤ _; omega), by decide⟩)]
  refine congrArg (s.setVar _) (L4_congr (f := fun i => BitVec.ofNat 32 (readLE _ (p * 4 + i * 4) 4)) fun i _ => ?_)
  show _ = BitVec.ofNat 32 (readLE _ ((p + i) * 4) 4)
  rw [Nat.add_mul]

/-- Words `p, …, p + 3` of buffer `b` become `f`. -/
def put4 (s : St) (b p : Nat) (f : Nat → W32) : St :=
  { s with bufs := s.bufs.modify b fun a => writeWords a (p * 4) 4 ((List.range 4).map fun i => (f i).toNat) }

theorem vstore4 {inp : Nat → ByteArray} {s : St} {b : Nat} {off : Q} {e : V4} {p : Nat}
    {f : Nat → W32} (ho : EvN s.vars off (p * 4)) (he : e.eval s.vars = L4 f)
    (hs : (p + 4) * 4 ≤ (s.bufs.get b).size) :
    (Stmt.vstore 4 .i32 b off e).exec inp s = put4 s b p f := by
  unfold EvN at ho
  simp only [Stmt.exec, ho]
  rw [ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨decide_eq_true (by show p * 4 + 4 * 4 ≤ _; omega), by decide⟩),
    he, show (L4 f).toList = (List.range 4).map f from rfl, List.map_map]
  rfl

theorem rd_put4 {s : St} {b p : Nat} {f : Nat → W32} (hs : (p + 4) * 4 ≤ (s.bufs.get b).size) (r : Nat) :
    rd .i32 ((put4 s b p f).bufs.get b) r =
      if p ≤ r ∧ r < p + 4 then f (r - p) else rd .i32 (s.bufs.get b) r := by
  rw [put4, get_modify _ _ _ _ (lt_of_get_size (by omega)), ite_eq_left rfl]
  exact rd_writeWords hs r

theorem size_put4 {s : St} {b p c : Nat} {f : Nat → W32} (hs : (p + 4) * 4 ≤ (s.bufs.get b).size) :
    ((put4 s b p f).bufs.get c).size = (s.bufs.get c).size := by
  rw [put4, get_modify _ _ _ _ (lt_of_get_size (by omega))]
  split
  · rename_i e; subst e; exact size_writeWords _ _ _ _
  · rfl

theorem test4_eval {env : Env} {op : CmpOp} {a b : V4} {f g : Nat → W32} (ha : a.eval env = L4 f)
    (hb : b.eval env = L4 g) : (Pred.test4 op a b).eval env = B4 fun i => op.eval (f i) (g i) := by
  show Vector.ofFn (fun i : Fin 4 => if op.eval (a.eval env)[i] (b.eval env)[i] then
    (Vector.replicate 4 1#1)[i] else (Vector.replicate 4 0#1)[i]) = _
  rw [ha, hb]
  apply Vector.ext; intro i hi
  simp only [Vector.getElem_ofFn, Fin.getElem_fin, L4, Vector.getElem_replicate, B4]
  cases op.eval (f i) (g i) <;> rfl

theorem vec4_eval {env : Env} {k : BitVec 32 → V4} (hk : ∀ v, (k v).eval env = L4 fun _ => v) {x : V4}
    {f : Nat → W32} (hx : x.eval env = L4 f) (p : Pred) : (p.vec4 k x).eval env = B4 fun i => p.bit (f i) := by
  induction p with
  | dvd d inv => exact test4_eval (bin4 .mul hx (hk _)) (hk _)
  | mask m c => exact test4_eval (bin4 .and_ hx (hk _)) (hk _)
  | eq c | ne c | lt c | le c => exact test4_eval hx (hk _)
  | gt c | ge c => exact test4_eval (hk _) hx
  | conj a b iha ihb =>
    show Vector.zipWith _ ((a.vec4 k x).eval env) ((b.vec4 k x).eval env) = _
    rw [iha, ihb]; exact B4_bin (o' := fun a b => a && b) Pred.ofBool_and _ _
  | disj a b iha ihb =>
    show Vector.zipWith _ ((a.vec4 k x).eval env) ((b.vec4 k x).eval env) = _
    rw [iha, ihb]; exact B4_bin (o' := fun a b => a || b) Pred.ofBool_or _ _
  | neg a ih =>
    show Vector.zipWith _ ((a.vec4 k x).eval env) (Vector.replicate 4 1#1) = _
    rw [ih]
    exact (B4_bin (o' := fun a b => a != b) (g := fun _ => true) (fun a b => by cases a <;> cases b <;> rfl) _).trans
      (congrArg B4 (funext fun i => by show (a.bit (f i) != true) = !a.bit (f i); cases a.bit (f i) <;> rfl))

/-- The variables of the pool hold it. -/
def Held (pool : List (BitVec 32)) (env : Env) : Prop := ∀ v, (held pool v).eval env = L4 fun _ => v

theorem held_iff {pool : List (BitVec 32)} {env : Env}
    (h : ∀ i v, pool[i]? = some v → env.get (.vec 4 .i32, 8 + i) = L4 fun _ => v) : Held pool env := by
  intro v
  unfold held
  split
  · rename_i hv
    have hi := List.idxOf_lt_length_iff.mpr hv
    exact h _ _ ((List.getElem?_eq_getElem hi).trans (congrArg some (List.getElem_idxOf hi)))
  · rfl

theorem Held.keep {pool : List (BitVec 32)} {e e' : Env} (h : Held pool e)
    (k : ∀ i, e'.get (.vec 4 .i32, 8 + i) = e.get (.vec 4 .i32, 8 + i)) : Held pool e' := by
  intro v; rw [← h v]; unfold held
  split
  · exact k _
  · rfl

theorem hold_exec {inp : Nat → ByteArray} : ∀ (vs : List (BitVec 32)) (i : Nat) (s : St),
    ((hold i vs).exec inp s).ok = s.ok ∧ ((hold i vs).exec inp s).bufs = s.bufs ∧
    (∀ j v, vs[j]? = some v → ((hold i vs).exec inp s).vars.get (.vec 4 .i32, 8 + (i + j)) = L4 fun _ => v) ∧
    ∀ u, (∀ j, u ≠ (.vec 4 .i32, 8 + (i + j))) → ((hold i vs).exec inp s).vars.get u = s.vars.get u
  | [], i, s => ⟨rfl, rfl, fun j v h => by simp at h, fun _ _ => rfl⟩
  | v :: vs, i, s => by
    obtain ⟨s1, e1⟩ : ∃ s1, s1 = s.setVar (.vec 4 .i32, 8 + i) (L4 fun _ => v) := ⟨_, rfl⟩
    have r : (hold i (v :: vs)).exec inp s = (hold (i + 1) vs).exec inp s1 := by rw [e1]; rfl
    obtain ⟨a1, a2, a3, a4⟩ := hold_exec (inp := inp) vs (i + 1) s1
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

theorem keptLanes4 (g : Nat → Bool) (f : Nat → W32) :
    Loop.keptLanes (B4 g) (L4 f) = ((List.range 4).filter g).map f := by
  rw [show List.range 4 = (List.finRange 4).map fun i => i.val by decide]; unfold Loop.keptLanes
  generalize List.finRange 4 = l
  have hb (i : Fin 4) : ((B4 g)[i] == 1#1) = g i := by
    rw [show (B4 g)[i] = BitVec.ofBool (g i) from Vector.getElem_ofFn _]; cases g i <;> rfl
  have hf (i : Fin 4) : (L4 f)[i] = f i := Vector.getElem_ofFn _
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.filterMap_cons, hb, hf, List.map_cons, List.filter_cons]
    cases g i
    · exact ih
    · exact congrArg (f i :: ·) ih

/-- The kept numbers of a block. -/
def block4 (g : Nat → Bool) (f : Nat → W32) : List (BitVec 32) := ((List.range 4).filter g).map f

theorem block4_length (g : Nat → Bool) (f : Nat → W32) : (block4 g f).length = (List.range 4).countP g := by
  rw [block4, List.length_map, List.countP_eq_length_filter]

theorem block4_le (g : Nat → Bool) (f : Nat → W32) : (block4 g f).length ≤ 4 := by
  rw [block4, List.length_map]; exact List.length_filter_le _ _

theorem compress4 {env : Env} {m : M4} {x : V4} {g : Nat → Bool} {f : Nat → W32} (hm : m.eval env = B4 g)
    (hx : x.eval env = L4 f) : (VExp.compress m x).eval env = L4 fun i => (block4 g f).getD i 0 := by
  show pack (m.eval env) (x.eval env) = _
  rw [hm, hx]; unfold pack; rw [keptLanes4]; rfl

theorem lo4 (i : Nat) (hi : i < 4) : maskAt [0, 4, 1, 5] 4 i = if i % 2 = 0 then i / 2 else 4 + i / 2 := by
  revert i; decide
theorem hi4 (i : Nat) (hi : i < 4) : maskAt [2, 6, 3, 7] 4 i = if i % 2 = 0 then 2 + i / 2 else 6 + i / 2 := by
  revert i; decide

theorem twice (v : BitVec 32) : (v + v ||| 1#32 : BitVec 32) = v <<< 1 ||| 1#32 := by
  rw [show v + v = v <<< 1 from by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega]

/-- Four numbers: they are in vector variable 0, wherever they came from. -/
theorem packRest_exec {inp : Nat → ByteArray} {s1 : St} (p : Pred) {J : Nat} {f : Nat → W32} (h1 : Held p.pool s1.vars)
    (v1 : (w4 0).eval s1.vars = L4 f) (hJ : rg s1 3 = J * 4)
    (hj : (J + 8) * 4 ≤ (s1.bufs.get 0).size) (hs : (s1.bufs.get 0).size < 2 ^ 64) :
    ((block (packRest p)).exec inp s1).ok = s1.ok ∧
    ((block (packRest p)).exec inp s1).vars.get (.vec 4 .i1, 0) = B4 (fun i => p.bit (f i)) ∧
    ∀ x, rd .i32 (((block (packRest p)).exec inp s1).bufs.get 0) x =
      if J ≤ x ∧ x < J + 8 then halves (block4 (fun i => p.bit (f i)) f) (x - J)
      else rd .i32 (s1.bufs.get 0) x := by
  obtain ⟨g, eg⟩ : ∃ g : Nat → Bool, g = fun i => p.bit (f i) := ⟨_, rfl⟩
  rw [← eg]
  generalize hl : block4 g f = l
  -- a variable below 8 does not touch the pool
  have keepH : ∀ {t : St} {i : Nat} (a), i < 8 → Held p.pool t.vars → Held p.pool (t.setVar (.vec 4 .i32, i) a).vars := by
    intro t i a hi h v
    rw [← h v]; unfold held
    split
    · exact setVar_ne _ _ fun e => by have := (Prod.mk.inj e).2; omega
    · rfl
  unfold packRest
  simp only [exec_block_cons]
  have r1 : (Stmt.vset 4 .i1 0 (p.vec4 (held p.pool) (w4 0))).exec inp s1 = s1.setVar (.vec 4 .i1, 0) (B4 g) :=
    congrArg (s1.setVar _) ((vec4_eval h1 v1 p).trans (by rw [eg]))
  rw [r1]
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = s1.setVar (.vec 4 .i1, 0) (B4 g) := ⟨_, rfl⟩
  rw [← e2]
  have v2 : (w4 0).eval s2.vars = L4 f := by rw [e2]; exact (setVar_ne _ _ (by decide)).trans v1
  have h2 : Held p.pool s2.vars := by
    intro v; rw [← h1 v, e2]; unfold held
    split
    · exact setVar_ne _ _ fun e => by cases (Prod.mk.inj e).1
    · rfl
  have m2 : m4.eval s2.vars = B4 g := by rw [e2]; exact setVar_same _ _ _
  have r2 : (Stmt.vset 4 .i32 1 (.compress m4 (w4 0))).exec inp s2 =
      s2.setVar (.vec 4 .i32, 1) (L4 fun i => l.getD i 0) :=
    congrArg (s2.setVar _) ((compress4 m2 v2).trans (by rw [hl]))
  rw [r2]
  obtain ⟨s3, e3⟩ : ∃ s3, s3 = s2.setVar (.vec 4 .i32, 1) (L4 fun i => l.getD i 0) := ⟨_, rfl⟩
  rw [← e3]
  have v3 : (w4 1).eval s3.vars = L4 fun i => l.getD i 0 := by rw [e3]; exact setVar_same _ _ _
  have h3 : Held p.pool s3.vars := by rw [e3]; exact keepH _ (by decide) h2
  obtain ⟨lo, elo⟩ : ∃ lo : Nat → W32, lo = fun i => (l.getD i 0 <<< 1 ||| 1#32 : BitVec 32) := ⟨_, rfl⟩
  obtain ⟨hi, ehi⟩ : ∃ hi : Nat → W32, hi = fun i => (l.getD i 0 >>> 31 : BitVec 32) := ⟨_, rfl⟩
  have r3 : (Stmt.vset 4 .i32 2 (.bin .or_ (.bin .add (w4 1) (w4 1)) (held p.pool 1#32))).exec inp s3 =
      s3.setVar (.vec 4 .i32, 2) (L4 lo) := by
    refine congrArg (s3.setVar _) ((bin4 .or_ (bin4 .add v3 v3) (h3 1#32)).trans ?_)
    rw [elo]; exact L4_congr fun i _ => twice _
  rw [r3]
  obtain ⟨s4, e4⟩ : ∃ s4, s4 = s3.setVar (.vec 4 .i32, 2) (L4 lo) := ⟨_, rfl⟩
  rw [← e4]
  have v4 : (w4 1).eval s4.vars = L4 fun i => l.getD i 0 := by
    rw [e4]; exact (setVar_ne _ _ (by decide)).trans v3
  have r4 : (Stmt.vset 4 .i32 3 (.bin .lshr (w4 1) (.splat (.lit 31#32)))).exec inp s4 =
      s4.setVar (.vec 4 .i32, 3) (L4 hi) :=
    congrArg (s4.setVar _) ((bin4 .lshr v4 (g := fun _ => 31#32) rfl).trans (by rw [ehi]; rfl))
  rw [r4]
  obtain ⟨s5, e5⟩ : ∃ s5, s5 = s4.setVar (.vec 4 .i32, 3) (L4 hi) := ⟨_, rfl⟩
  rw [← e5]
  have a2 : (w4 2).eval s5.vars = L4 lo := by
    rw [e5]; refine (setVar_ne _ _ (by decide)).trans ?_; rw [e4]; exact setVar_same _ _ _
  have a3 : (w4 3).eval s5.vars = L4 hi := by rw [e5]; exact setVar_same _ _ _
  have j5 : rg s5 3 = J * 4 := by
    rw [← hJ, e5, e4, e3, e2]; refine congrArg BitVec.toNat ?_
    iterate 3 refine (setVar_ne _ _ (by decide)).trans ?_
    exact setVar_ne _ _ (by decide)
  have b5 : s5.bufs = s1.bufs := by rw [e5, e4, e3, e2]; rfl
  have m5 : s5.vars.get (.vec 4 .i1, 0) = B4 g := by
    rw [e5, e4, e3]
    iterate 3 refine (setVar_ne _ _ (by decide)).trans ?_
    exact m2
  have o5 : s5.ok = s1.ok := by rw [e5, e4, e3, e2]; rfl
  rw [vstore4 (p := J) (show EvN s5.vars (q 3) (J * 4) from j5) (shuffle4 a2 a3) (by rw [b5]; omega)]
  have j6 : EvN s5.vars (q 3 + c 16) ((J + 4) * 4) :=
    (EvN.add (show EvN s5.vars (q 3) (J * 4) from j5) (EvN.lit 16 (by decide)) (by omega)).to (by omega)
  have z5 : (J + 4) * 4 ≤ (s5.bufs.get 0).size := by rw [b5]; omega
  rw [vstore4 (p := J + 4) (by exact j6) (shuffle4 (by exact a2) (by exact a3)) (by rw [size_put4 z5, b5]; omega)]
  refine ⟨o5, m5, fun x => ?_⟩
  show rd .i32 ((put4 _ _ _ _).bufs.get 0) x = _
  rw [rd_put4 (by rw [size_put4 z5, b5]; omega), rd_put4 z5, b5]
  by_cases h1 : J + 4 ≤ x ∧ x < J + 4 + 4
  · rw [ite_eq_left h1, ite_eq_left (show J ≤ x ∧ x < J + 8 by omega), hi4 _ (by omega)]
    unfold halves
    by_cases h2 : (x - (J + 4)) % 2 = 0
    · rw [ite_eq_left h2, ite_eq_left (by omega), ite_eq_left (by omega), elo]
      show (l.getD _ 0 <<< 1 ||| 1#32 : BitVec 32) = _
      rw [show 2 + (x - (J + 4)) / 2 = (x - J) / 2 by omega]
    · rw [ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega), ehi]
      show (l.getD _ 0 >>> 31 : BitVec 32) = _
      rw [show 6 + (x - (J + 4)) / 2 - 4 = (x - J) / 2 by omega]
  · rw [ite_eq_right h1]
    by_cases h2 : J ≤ x ∧ x < J + 4
    · rw [ite_eq_left h2, ite_eq_left (show J ≤ x ∧ x < J + 8 by omega), lo4 _ (by omega)]
      unfold halves
      by_cases h3 : (x - J) % 2 = 0
      · rw [ite_eq_left h3, ite_eq_left (by omega), ite_eq_left h3, elo]
      · rw [ite_eq_right h3, ite_eq_right (by omega), ite_eq_right h3, ehi]
        show (l.getD _ 0 >>> 31 : BitVec 32) = _
        rw [show 4 + (x - J) / 2 - 4 = (x - J) / 2 by omega]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem count_ones (g : Nat → Bool) (i : Nat) :
    (block4 g fun _ => 1#32).getD i 0 = BitVec.ofNat 32 (if i < (List.range 4).countP g then 1 else 0) := by
  have h : block4 g (fun _ => 1#32) = List.replicate ((List.range 4).countP g) 1#32 := by
    rw [block4, List.countP_eq_length_filter]
    exact List.map_const' ..
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem fold4 {inp : Nat → ByteArray} {s : St} {h : Nat → Nat} (mask : List Nat)
    (hm : ∀ i, i < 4 → maskAt mask 4 i < 4)
    (hv : s.vars.get (.vec 4 .i32, 4) = L4 fun i => BitVec.ofNat 32 (h i)) :
    (Stmt.vset 4 .i32 4 (.bin .add (w4 4) (.shuffle mask (w4 4) (w4 4)))).exec inp s =
      s.setVar (.vec 4 .i32, 4) (L4 fun i => BitVec.ofNat 32 (h i + h (maskAt mask 4 i))) := by
  refine congrArg (s.setVar _) ?_
  refine (bin4 .add (show (w4 4).eval s.vars = _ from hv)
    (shuffle4 (mask := mask) (show (w4 4).eval s.vars = _ from hv) (show (w4 4).eval s.vars = _ from hv))).trans ?_
  refine L4_congr fun i hi => ?_
  show BitVec.ofNat 32 (h i) + (if maskAt mask 4 i < 4 then BitVec.ofNat 32 (h (maskAt mask 4 i)) else _) = _
  rw [ite_eq_left (hm i hi), BitVec.ofNat_add]

theorem count4_exec {inp : Nat → ByteArray} {s : St} {g : Nat → Bool} (p : Pred) (hh : Held p.pool s.vars)
    (hm : s.vars.get (.vec 4 .i1, 0) = B4 g) :
    ((block (count4 p)).exec inp s).ok = s.ok ∧ ((block (count4 p)).exec inp s).bufs = s.bufs ∧
    ((block (count4 p)).exec inp s).vars.get (.i32, 0) = BitVec.ofNat 32 ((List.range 4).countP g) := by
  obtain ⟨n, en⟩ : ∃ n, n = (List.range 4).countP g := ⟨_, rfl⟩
  have hn : n ≤ 4 := by rw [en]; exact List.countP_le_length
  obtain ⟨h, eh⟩ : ∃ h : Nat → Nat, h = fun i => if i < n then 1 else 0 := ⟨_, rfl⟩
  unfold count4
  simp only [exec_block_cons]
  have r0 : (Stmt.vset 4 .i32 4 (.compress m4 (held p.pool 1#32))).exec inp s =
      s.setVar (.vec 4 .i32, 4) (L4 fun i => BitVec.ofNat 32 (h i)) := by
    refine congrArg (s.setVar _) ((compress4 (show m4.eval s.vars = _ from hm) (hh 1#32)).trans (L4_congr fun i _ => ?_))
    rw [eh, en]; exact count_ones g i
  rw [r0, fold4 [2, 3, 0, 1] (by decide) (setVar_same _ _ _), fold4 [1, 2, 3, 0] (by decide) (setVar_same _ _ _)]
  refine ⟨rfl, rfl, ?_⟩
  refine (setVar_same _ _ _).trans ?_
  rw [show ∀ env : Env, (w4 4).eval env = env.get (.vec 4 .i32, 4) from fun _ => rfl, setVar_same, ← en]
  show BitVec.ofNat 32 (h 0 + h 2 + (h 1 + h 3)) = _
  congr 1
  rw [eh]
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with e | e | e | e | e <;> subst e <;> rfl

theorem kept_block4 (p : Pred) (b : ByteArray) (t : Nat) :
    kept p b (t + 4) = kept p b t ++ block4 (fun i => p.bit (rd .i32 b (t + i))) fun i => rd .i32 b (t + i) := by
  unfold kept block4
  rw [List.range_add, List.map_append]
  refine (List.filter_append ..).trans (congrArg (HAppend.hAppend _) ?_)
  rw [List.map_map]
  exact List.filter_map ..

theorem step_eq (e : Exp .i64) (inp : Nat → ByteArray) (s : St) : (step e).exec inp s = (next e).exec inp s := by
  refine congrArg (s.setVar _) (congrArg (_ + ·) ?_)
  show (e.eval s.vars : BitVec 64) <<< 3 = (e.eval s.vars : BitVec 64) * 8#64
  generalize (e.eval s.vars : BitVec 64) = x
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]; rfl

theorem word_exec {inp : Nat → ByteArray} (p : Pred) (s : St) : (oneWord p).exec inp s = (one p).exec inp s :=
  step_eq (.conv false .i64 (p.scalar (.var 0))) inp _

/-- `four` behind the load. -/
def fourRest (p : Pred) : Stmt :=
  .seq (block (packRest p)) (.seq (block (count4 p)) (step (.conv false .i64 (.var 0 : Exp .i32))))

theorem fourRest_exec {inp : Nat → ByteArray} {b : ByteArray} {s : St} (p : Pred) {n t : Nat} (I : Inv p b n t s)
    (hh : Held p.pool s.vars) (v1 : (w4 0).eval s.vars = L4 fun i => rd .i32 b (t + i)) (ht : t + 4 ≤ n)
    (hb : (s.bufs.get 0).size = 16 + 8 * n) (hs : n < 2 ^ 60) :
    ((fourRest p).exec inp s).ok = s.ok ∧ Inv p b n (t + 4) ((fourRest p).exec inp s) := by
  have hm := kept_le p b t
  have hk := kept_block4 p b t
  obtain ⟨K, eK⟩ : ∃ K, K = kept p b t := ⟨_, rfl⟩
  have I1 := I.j; have I2 := I.slot; have I3 := I.cap
  rw [← eK] at hm hk I1 I2
  obtain ⟨a1, a2, a3⟩ := packRest_exec (inp := inp) (s1 := s) p (J := 2 * (2 + K.length)) hh v1
    (by omega) (by omega) (by omega)
  have a4 : rg ((block (packRest p)).exec inp s) 3 = rg s 3 :=
    congrArg BitVec.toNat (exec_vars inp _ (by simp [packRest, block, Stmt.assigned]) s)
  have a5 : Held p.pool ((block (packRest p)).exec inp s).vars :=
    hh.keep fun i => exec_vars inp _ (by simp [packRest, block, Stmt.assigned]; omega) s
  obtain ⟨t1, e1⟩ : ∃ t1, t1 = (block (packRest p)).exec inp s := ⟨_, rfl⟩
  rw [← e1] at a1 a2 a3 a4 a5
  obtain ⟨b1, b2, b3⟩ := count4_exec (inp := inp) p a5 a2
  have b4 : rg ((block (count4 p)).exec inp t1) 3 = rg t1 3 :=
    congrArg BitVec.toNat (exec_vars inp _ (by simp [count4, block, Stmt.assigned]) t1)
  obtain ⟨t2, e2⟩ : ∃ t2, t2 = (block (count4 p)).exec inp t1 := ⟨_, rfl⟩
  rw [← e2] at b1 b2 b3 b4
  obtain ⟨B, eB⟩ : ∃ B, B = block4 (fun i => p.bit (rd .i32 b (t + i))) fun i => rd .i32 b (t + i) := ⟨_, rfl⟩
  have hB : B.length ≤ 4 := by rw [eB]; exact block4_le _ _
  rw [← block4_length _ fun i => rd .i32 b (t + i), ← eB] at b3
  rw [← eB] at a3 hk
  have hc : EvN t2.vars (.conv false .i64 (.var 0 : Exp .i32)) B.length := by
    show ((t2.vars.get (.i32, 0)).setWidth 64).toNat = _
    rw [b3, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    show B.length % 2 ^ 32 % 2 ^ 64 = _
    omega
  have ex : (fourRest p).exec inp s = (next (.conv false .i64 (.var 0 : Exp .i32))).exec inp t2 := by
    rw [e2, e1]; exact step_eq _ _ _
  have hbuf : ((fourRest p).exec inp s).bufs = t1.bufs := by rw [ex]; exact b2
  have hj := next_exec (inp := inp) (b4.trans (a4.trans I1)) hc (by omega)
  refine ⟨by rw [ex]; exact b1.trans a1, ?_, ?_, ?_⟩
  · rw [ex, hj, hk, List.length_append]; omega
  · intro i hi
    rw [hk] at hi ⊢
    rw [List.length_append] at hi
    rw [hbuf]
    by_cases h : i < K.length
    · rw [getD_append_lt h, ← I2 i h]
      exact rd_keep ((a3 _).trans (ite_eq_right (by omega))) ((a3 _).trans (ite_eq_right (by omega)))
    · rw [getD_append_ge (by omega)]
      exact halves_box B _ _ _ ((a3 _).trans ((ite_eq_left (by omega)).trans (congrArg (halves B) (by omega))))
        ((a3 _).trans ((ite_eq_left (by omega)).trans (congrArg (halves B) (by omega))))
  · rw [hbuf, ← I3]
    exact rd_keep ((a3 _).trans (ite_eq_right (by omega))) ((a3 _).trans (ite_eq_right (by omega)))

theorem four_exec {inp : Nat → ByteArray} {s : St} (p : Pred) {n t : Nat} (I : Inv p (inp 0) n t s)
    (hh : Held p.pool s.vars) (h2 : rg s 2 = t * 4) (ht : t + 4 ≤ n) (hn : n * 4 ≤ (inp 0).size)
    (hb : (s.bufs.get 0).size = 16 + 8 * n) (hs : n < 2 ^ 60) :
    ((four p).exec inp s).ok = s.ok ∧ Inv p (inp 0) n (t + 4) ((four p).exec inp s) := by
  have r1 := vload4 (inp := inp) (x := 0) (src := .inp 0) (p := t) (show EvN s.vars (q 2) (t * 4) from h2)
    (show (t + 4) * 4 ≤ (inp 0).size by omega)
  have ex : (four p).exec inp s = (fourRest p).exec inp
      (s.setVar (.vec 4 .i32, 0) (L4 fun l => rd .i32 (inp 0) (t + l))) := by
    refine Eq.trans ?_ (congrArg ((fourRest p).exec inp) r1); rfl
  rw [ex]
  exact fourRest_exec (inp := inp) p (I.set (.vec 4 .i32, 0) _ (by simp))
    (hh.keep fun i => setVar_ne _ _ fun e => by have := (Prod.mk.inj e).2; omega) (setVar_same _ _ _) ht hb hs

/-- `m` treats the first `t` numbers, for some `t`, and leaves `4 * t` in variable 1. -/
def Middle (p : Pred) (m : Stmt) : Prop :=
  (.i64, 5) ∉ m.assigned ∧ ∀ (inp : Nat → ByteArray) (s : St) (z n : Nat), rg s 0 = z → z = (inp 0).size → n = z / 4 →
    (s.bufs.get 0).size = 16 + 8 * n → z < 2 ^ 60 → s.ok = true → Inv p (inp 0) n 0 s →
    ∃ t, t ≤ n ∧ (m.exec inp s).ok = true ∧ Inv p (inp 0) n t (m.exec inp s) ∧ rg (m.exec inp s) 1 = t * 4

theorem none_middle (p : Pred) : Middle p (.set .i64 1 (c 0)) :=
  ⟨by simp [Stmt.assigned], fun inp s z n _ _ _ _ _ ok I =>
    ⟨0, Nat.zero_le _, ok, ⟨(congrArg BitVec.toNat (setVar_ne _ _ (by decide))).trans I.j, I.slot, I.cap⟩,
      (set_ok (inp := inp) (EvN.lit 0 (by decide))).1⟩⟩

theorem hold_assigned : ∀ (vs : List (BitVec 32)) (i : Nat) (j : Nat), (Ty.i64, j) ∉ (hold i vs).assigned
  | [], _, _ => by simp [hold, Stmt.assigned]
  | _ :: vs, i, j => by simp [hold, Stmt.assigned, hold_assigned vs (i + 1) j]

theorem four_assigned (p : Pred) : (four p).assigned = [(.vec 4 .i32, 0), (.vec 4 .i1, 0), (.vec 4 .i32, 1),
    (.vec 4 .i32, 2), (.vec 4 .i32, 3), (.vec 4 .i32, 4), (.vec 4 .i32, 4), (.vec 4 .i32, 4), (.i32, 0), (.i64, 3)] := rfl

theorem blocks4_middle (p : Pred) : Middle p (blocks4 p) := by
  refine ⟨?_, fun inp s z n h0 hz hn hb small ok I => ?_⟩
  · simp [blocks4, Stmt.assigned, hold_assigned, four_assigned]
  have d16 := Nat.div_mul_le_self z 16
  obtain ⟨a1, a2, a3, a4⟩ := hold_exec (inp := inp) p.pool 0 s
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = (hold 0 p.pool).exec inp s := ⟨_, rfl⟩
  rw [← e1] at a1 a2 a3 a4
  have r1 : ∀ j, rg s1 j = rg s j := fun j => congrArg BitVec.toNat (a4 _ fun _ e => by cases (Prod.mk.inj e).1)
  have H1 : Held p.pool s1.vars := held_iff fun i v h => by have := a3 i v h; rwa [Nat.zero_add] at this
  obtain ⟨b1, b2⟩ := set_ok (inp := inp) (s := s1) (i := 1) (x := z / 16 * 16)
    (e := .bin .mul (.bin .udiv (q 0) (c 16)) (c 16))
    (EvN.mul (evDiv (show EvN s1.vars (q 0) z from (r1 0).trans h0) 16 (by decide)) (EvN.lit 16 (by decide)) (by omega))
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = (Stmt.set .i64 1 (.bin .mul (.bin .udiv (q 0) (c 16)) (c 16))).exec inp s1 := ⟨_, rfl⟩
  have x2 : s2.bufs = s1.bufs ∧ s2.ok = s1.ok := by rw [e2]; exact setVar_bufs _ _ _
  have H2 : Held p.pool s2.vars := by
    intro v; rw [← H1 v, e2]; unfold held
    split
    · exact setVar_ne _ _ fun e => by cases (Prod.mk.inj e).1
    · rfl
  rw [← e2] at b1 b2
  have B2 : (s2.bufs.get 0).size = 16 + 8 * n := by rw [x2.1, a2, hb]
  have I2 : Inv p (inp 0) n (0 * 4) s2 :=
    ⟨(b2 3 (by decide)).trans ((r1 3).trans I.j), by rw [x2.1, a2]; exact I.slot, by rw [x2.1, a2]; exact I.cap⟩
  obtain ⟨o3, J3, H3⟩ := for_rule (inp := inp) (x := 2) (lo := c 0) (hi := q 1) (step := c 16) (body := four p) (s := s2)
    (fun k t => Inv p (inp 0) n (k * 4) t ∧ Held p.pool t.vars) (EvN.lit 0 (by decide)) (show EvN s2.vars (q 1) _ from b1)
    (EvN.lit 16 (by decide)) (by decide) (by omega) (by rw [x2.2, a1, ok])
    (fun k t a I => ⟨I.1.setVar a, I.2.keep fun _ => setVar_ne _ _ fun e => by cases (Prod.mk.inj e).1⟩) ⟨I2, H2⟩
    (fun k t hk I ot ar h2 => by
      obtain ⟨y1, y2⟩ := four_exec (inp := inp) p I.1 I.2 (h2.trans (by omega)) (by omega) (by omega)
        ((ar.size 0).trans B2) (by omega)
      exact ⟨y1.trans ot, by rw [Nat.succ_mul]; exact y2, I.2.keep fun i =>
        exec_vars inp _ (by rw [four_assigned]; simp; omega) t⟩)
  rw [trip_mul (by decide)] at J3
  have ex : (blocks4 p).exec inp s = (Stmt.for_ 2 (c 0) (q 1) (c 16) (four p)).exec inp s2 := by rw [e2, e1]; rfl
  rw [ex]
  refine ⟨z / 16 * 4, by omega, o3, J3, Eq.trans ?_ (b1.trans (by omega))⟩
  exact congrArg BitVec.toNat (exec_vars inp _ (by simp [Stmt.assigned, four_assigned]) s2)

theorem frame_exec {p : Pred} {m : Stmt} (hm : Middle p m) {inp : Nat → ByteArray} {s : St} {n z : Nat}
    (h0 : rg s 0 = z) (hz : z = (inp 0).size)
    (hn : n = z / 4) (hb : (s.bufs.get 0).size = 16 + 8 * n) (small : z < 2 ^ 60) (ok : s.ok = true) :
    ((frame p m).exec inp s).ok = true ∧
      rd .i64 (((frame p m).exec inp s).bufs.get 0) 0 = BitVec.ofNat 64 (kept p (inp 0) n).length ∧
      rd .i64 (((frame p m).exec inp s).bufs.get 0) 1 = BitVec.ofNat 64 n ∧
      ∀ i, i < (kept p (inp 0) n).length →
        rd .i64 (((frame p m).exec inp s).bufs.get 0) (2 + i) = box32 ((kept p (inp 0) n).getD i 0) := by
  have d4 := Nat.div_mul_le_self z 4
  obtain ⟨a2, a2'⟩ := set_ok (inp := inp) (s := s) (i := 5) (x := z / 4 * 4)
    (e := .bin .mul (.bin .udiv (q 0) (c 4)) (c 4)) (EvN.mul (evDiv (show EvN s.vars (q 0) z from h0) 4 (by decide)) (EvN.lit 4 (by decide)) (by omega))
  obtain ⟨s2, e2⟩ : ∃ s2, s2 = (Stmt.set .i64 5 (.bin .mul (.bin .udiv (q 0) (c 4)) (c 4))).exec inp s := ⟨_, rfl⟩
  have x2 : s2.bufs = s.bufs ∧ s2.ok = s.ok := by rw [e2]; exact setVar_bufs _ _ _
  rw [← e2] at a2 a2'
  have h2 := (a2' 0 (by decide)).trans h0
  have v3 : EvN s2.vars (.bin .udiv (q 0) (c 4)) n := by rw [hn]; exact evDiv (show EvN s2.vars (q 0) z from h2) 4 (by decide)
  have b2 : (s2.bufs.get 0).size = 16 + 8 * n := by rw [x2.1, hb]
  have z3 : 1 * 8 + 8 ≤ (s2.bufs.get 0).size := by omega
  have r3 : (Stmt.store .i64 0 (c 8) (.bin .udiv (q 0) (c 4))).exec inp s2 = s2.put .i64 0 1 (BitVec.ofNat 64 n) := by
    rw [show BitVec.ofNat 64 n = Exp.eval s2.vars (.bin .udiv (q 0) (c 4)) from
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
  have g5 : rg s4 5 = z / 4 * 4 := by
    rw [a4' 5 (by decide)]; unfold rg; rw [w3.1]; exact a2
  have b4 : (s4.bufs.get 0).size = 16 + 8 * n := by rw [x4.1, b3]
  have ok4 : s4.ok = true := by rw [x4.2, w3.2, x2.2, ok]
  have I4 : Inv p (inp 0) n 0 s4 := ⟨a4, fun i hi => absurd hi (by simp [kept]), by rw [x4.1, c3]⟩
  obtain ⟨t, ht, o5, I5, g1'⟩ := hm.2 inp s4 z n g0 hz hn b4 small ok4 I4
  have g5' : rg (m.exec inp s4) 5 = z / 4 * 4 := by
    rw [← g5]; exact congrArg BitVec.toNat (exec_vars inp _ hm.1 s4)
  have b5 := (exec_size inp m s4 0).trans b4
  obtain ⟨s5, e5⟩ : ∃ s5, s5 = m.exec inp s4 := ⟨_, rfl⟩
  rw [← e5] at o5 I5 g5' g1' b5
  -- the rest
  obtain ⟨o6, I6⟩ := for_rule (inp := inp) (x := 2) (lo := q 1) (hi := q 5) (step := c 4) (body := oneWord p) (s := s5)
    (fun k u => Inv p (inp 0) n (t + k) u) (show EvN s5.vars (q 1) _ from g1') (show EvN s5.vars (q 5) _ from g5')
    (EvN.lit 4 (by decide)) (by decide) (by omega) o5 (fun k t a I => I.setVar a) I5
    (fun k u hk I ot ar h2 => by
      rw [word_exec]
      obtain ⟨y1, y2⟩ := one_exec (inp := inp) p I (h2.trans (by omega)) (by omega) (by omega)
        ((ar.size 0).trans b5) (by omega)
      exact ⟨y1.trans ot, y2⟩)
  have b6 := (exec_size inp (Stmt.for_ 2 (q 1) (q 5) (c 4) (oneWord p)) s5 0).trans b5
  obtain ⟨s6, e6⟩ : ∃ s6, s6 = (Stmt.for_ 2 (q 1) (q 5) (c 4) (oneWord p)).exec inp s5 := ⟨_, rfl⟩
  rw [← e6] at o6 I6 b6
  have et : t + trip (t * 4) (z / 4 * 4) 4 = n := by
    unfold trip; rw [ite_eq_right (by decide)]; omega
  rw [et] at I6
  -- the size
  have hm := kept_le p (inp 0) n
  obtain ⟨K, eK⟩ : ∃ K, K = kept p (inp 0) n := ⟨_, rfl⟩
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
  have ex : (frame p m).exec inp s = s6.put .i64 0 0 (BitVec.ofNat 64 K.length) := by
    rw [← r7, e6, e5, e4, e3, ← r3, e2]; rfl
  have rb : ∀ i, rd .i64 (((frame p m).exec inp s).bufs.get 0) i =
      if i = 0 then BitVec.ofNat 64 K.length else rd .i64 (s6.bufs.get 0) i := by
    intro i; rw [ex, put_rd (by decide) _ _ z7]
  refine ⟨by rw [ex]; exact o6, (rb 0).trans (ite_eq_left rfl), (rb 1).trans ((ite_eq_right (by decide)).trans I3), fun i hi => ?_⟩
  rw [rb, ite_eq_right (by omega)]; exact I2 i hi

end
end LeanNative.Loop.Compact
