import X86Lower.WidenAll
import X86Lower.WidenBytes
import LeanNative.Roadmap.Loop.Into

/-!
# Loops that store a word in each round

`for x = lo; x < hi; x += 1 { s; out[x] = e }`, where `s` is as in `Widen.lean` and has no sums, and loads from inputs only.
The vectors store eight words at a time. The last step before the last round stores some words again, with the same values.
-/

namespace X86Lower.Wide

open LeanNative.Loop LeanNative.Backend.TargetIR

/-- `out[x] = e`. -/
def put (x d : Nat) (e : Exp .i64) : Stmt := .store .i64 d (.bin .shl (.var x) (lit 3)) e

/-- No statement looks at a buffer that can change. -/
def apart : Stmt → Bool
  | .skip | .set .. | .vset .. | .load _ _ (.inp _) _ | .vload _ _ _ (.inp _) _ => true
  | .seq a b => apart a && apart b
  | _ => false

def St.with (t : St) (B : Bufs) : St := { t with bufs := B }

variable {inp : Nat → ByteArray} {p : Plan} {W D D' : List Nat} {x d : Nat} {b t u : St} {s : Stmt} {e : Exp .i64}

theorem apart_exec (B : Bufs) : ∀ (s : Stmt) (t : St), apart s = true → s.exec inp (St.with t B) = St.with (s.exec inp t) B
  | .skip, _, _ | .set .., _, _ | .vset .., _, _ | .load _ _ (.inp _) _, _, _ | .vload _ _ _ (.inp _) _, _, _ => rfl
  | .seq a c, t, h => by
    simp only [apart, Bool.and_eq_true] at h
    rw [Stmt.exec, Stmt.exec, apart_exec B a t h.1, apart_exec B c _ h.2]

theorem apart_bufs (s : Stmt) (t : St) (h : apart s = true) : (s.exec inp t).bufs = t.bufs :=
  (congrArg St.bufs (apart_exec (inp := inp) t.bufs s t h) :)

/-- What round `k` stores. -/
def out (inp : Nat → ByteArray) (x : Nat) (s : Stmt) (e : Exp .i64) (b : St) (k : Nat) : Nat :=
  (show BitVec 64 from e.eval (round inp x s k b).vars).toNat

/-- The buffer after `n` rounds from round `i` on. -/
def puts (inp : Nat → ByteArray) (x : Nat) (s : Stmt) (e : Exp .i64) (b : St) (i n : Nat) (a : ByteArray) : ByteArray :=
  writeWords a (8 * i) 8 ((List.range' i n).map (out inp x s e b))

theorem puts_add (i n m : Nat) (a : ByteArray) :
    puts inp x s e b i (n + m) a = puts inp x s e b (i + n) m (puts inp x s e b i n a) := by
  unfold puts
  rw [show List.range' i (n + m) = List.range' i n ++ List.range' (i + n) m by
    rw [List.range'_append_1], List.map_append, writeWords_append, List.length_map, List.length_range', Nat.mul_add]

theorem puts_again (i n k m : Nat) (a : ByteArray) :
    puts inp x s e b (i + n) (k + m) (puts inp x s e b i (n + k) a) = puts inp x s e b i (n + k + m) a := by
  rw [puts_add (i + n) k m, puts_add i n k, puts_add i (n + k) m, puts_add i n k]
  congr 1
  · omega
  · exact writeWords_twice ..

theorem size_puts (i n : Nat) (a : ByteArray) : (puts inp x s e b i n a).size = a.size := size_writeWords ..

theorem store_exec {off : Exp .i64} {n : Nat} (o : BitVec.toNat (off.eval t.vars) = n) (g : n + 8 ≤ (t.bufs.get d).size) :
    (Stmt.store .i64 d off e).exec inp t =
      St.with t (t.bufs.modify d fun a => writeWords a n 8 [(show BitVec 64 from e.eval t.vars).toNat]) := by
  subst o; exact ite_eq_left g

/-- One store, if it is in range. -/
theorem put_exec {k : Nat} (hx : word t x = BitVec.ofNat 64 k) (h : k < 2 ^ 60) (ok : ((put x d e).exec inp t).ok = true) :
    8 * k + 8 ≤ (t.bufs.get d).size ∧ t.ok = true ∧
      (put x d e).exec inp t = St.with t (t.bufs.modify d fun a => writeWords a (8 * k) 8 [(show BitVec 64 from e.eval t.vars).toNat]) := by
  have o : ((Exp.bin .shl (.var x) (lit 3) : Exp .i64).eval t.vars).toNat = 8 * k := by
    rw [Exp.eval, show (Exp.var x : Exp .i64).eval t.vars = _ from hx]
    exact shl_nat h _ (lit_nat (n := 3) (by decide) t.vars)
  rw [put, Stmt.exec] at ok ⊢
  simp only [o] at ok ⊢
  split at ok
  · rename_i g
    exact ⟨g, ok, ite_eq_left g⟩
  · simp [St.need] at ok

/-! ## The loop as written -/

/-- What the search has checked for `s` and `out[x] = e`. -/
structure Body (p : Plan) (W D' : List Nat) (x : Nat) (s : Stmt) (e : Exp .i64) : Prop where
  ok : okS p W x s [x] = some D'
  sums : p.sums = []
  loads : apart s = true
  all : ∀ y ∈ W, y ∈ D'
  value : okE W D' e = true
  mem : x ∈ W
  sets : ∀ y ∈ sets s, y ∈ W ∧ y ≠ x
  base : ∀ y ∈ W, y < p.base
  log : p.log ≤ 3

theorem Body.one (H : Body p W D' x s e) : Body p.one W D' x s e :=
  { H with ok := (okS_one ..).trans H.ok, log := Nat.zero_le 3 }

/-- All words but those in `W`. -/
abbrev Frame (W : List Nat) (b t : St) : Prop := ∀ w y, (w = .i64 → y ∉ W) → wd t w y = wd b w y

theorem Body.frame (H : Body p W D' x s e) (k : Nat) : Frame W b (round inp x s k b) :=
  (old_frame (i := k) H.mem H.ok H.sets ⟨fun _ _ _ => rfl, rfl⟩ 1).1

/-- A round gives the same from all states that agree outside of `W`. -/
theorem Body.round (H : Body p W D' x s e) (hb : b.ok = true) (h : Frame W b u) (k : Nat) :
    (∀ w y, wd (round inp x s k u) w y = wd (round inp x s k b) w y) ∧ (round inp x s k u).bufs = u.bufs ∧
      ((round inp x s k u).ok = true → (round inp x s k b).ok = true) := by
  have A : Agree (Known p W [x]) (St.with (u.setVar (.int .i64, x) (BitVec.ofNat 64 k)) b.bufs)
      (b.setVar (.int .i64, x) (BitVec.ofNat 64 k)) := by
    refine ⟨fun w y g => ?_, rfl, fun _ => hb⟩
    by_cases c : (w, y) = (.i64, x)
    · cases c; exact (wd_same u .i64 _ _).trans (wd_same b .i64 _ _).symm
    · refine (wd_word u _ _ _ _ _ c).trans ((h w y fun c' => ?_).trans (wd_word b _ _ _ _ _ c).symm)
      rcases g c' with m | m | m
      · exact m
      · rw [H.sums] at m; cases m
      · exact absurd (by rw [c', List.mem_singleton.1 m]) c
  have R := (body_agree (inp := inp) s H.ok (.head _) A).2
  rw [apart_exec _ _ _ H.loads] at R
  exact ⟨fun w y => R.wd w y fun _ => (Classical.em (y ∈ W)).elim (fun m => .inr (.inr (H.all y m))) .inl,
    apart_bufs _ _ H.loads, R.ok⟩

theorem keeps : ∀ (s : Stmt) (t : St), apart s = true → x ∉ sets s → word (s.exec inp t) x = word t x
  | .skip, _, _, _ => rfl
  | .vset .., _, _, _ | .vload _ _ _ (.inp _) _, _, _, _ => Env.get_set_ne _ _ (by simp)
  | .seq a c, t, h, n => by
    simp only [apart, Bool.and_eq_true] at h
    simp only [Wide.sets, List.mem_append, not_or] at n
    exact (keeps c _ h.2 n.2).trans (keeps a t h.1 n.1)
  | .set w y v, t, _, n | .load w y (.inp _) v, t, _, n =>
    wd_word _ w .i64 y x _ fun e => n (by cases e; exact .head _)

theorem get_modify (B : Bufs) (d : Nat) (f : ByteArray → ByteArray) (h : ∀ a, (f a).size = a.size) :
    (Bufs.get (B.modify d f) d).size = (Bufs.get B d).size := by
  simp only [Bufs.get, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  cases B[d]? <;> simp [h]

theorem modify_modify (B : Bufs) (d : Nat) (f g : ByteArray → ByteArray) :
    (B.modify d f).modify d g = B.modify d fun a => g (f a) := by
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_modify]
  split <;> simp [Function.comp_def]

theorem modify_id (B : Bufs) (d : Nat) : B.modify d (fun a => a) = B := by
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_modify]
  split <;> simp

/-- The state after `n` rounds, if no access was out of range. -/
theorem Body.rounds (H : Body p W D' x s e) (hb : b.ok = true) (h : Frame W b u) (i : Nat) : ∀ n, i + n ≤ 2 ^ 60 →
    (loop (Wide.round inp x (.seq s (put x d e))) 1 n i u).ok = true →
    let t := loop (Wide.round inp x (.seq s (put x d e))) 1 n i u
    u.ok = true ∧ Frame W b t ∧ t.bufs = u.bufs.modify d (puts inp x s e b i n) ∧
      (∀ j < n, (Wide.round inp x s (i + j) b).ok = true ∧ 8 * (i + j) + 8 ≤ (u.bufs.get d).size) ∧
      ∀ m, n = m + 1 → ∀ w y, wd t w y = wd (Wide.round inp x s (i + m) b) w y
  | 0, _, o => ⟨o, h, (modify_id _ _).symm, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => by cases h⟩
  | n + 1, hi, o => by
    rw [loop_next] at o ⊢
    have L := (round_later inp x (.seq s (put x d e)) (i + n) (loop (Wide.round inp x (.seq s (put x d e))) 1 n i u)).1 o
    obtain ⟨h1, h2, h3, h4, -⟩ := Body.rounds H hb h i n (by omega) L
    generalize loop (Wide.round inp x (.seq s (put x d e))) 1 n i u = t at *
    obtain ⟨r1, r2, r3⟩ := H.round (inp := inp) hb h2 (i + n)
    have hx : word (Wide.round inp x s (i + n) t) x = BitVec.ofNat 64 (i + n) :=
      (keeps s _ H.loads fun m => (H.sets x m).2 rfl).trans (wd_same t .i64 _ _)
    obtain ⟨p1, p2, p3⟩ := put_exec (d := d) (e := e) hx (by omega) o
    have ev : e.eval (Wide.round inp x s (i + n) t).vars = e.eval (Wide.round inp x s (i + n) b).vars :=
      eval_congr e fun w y _ => r1 w y
    rw [r2, h3, get_modify _ _ _ fun a => size_puts ..] at p1
    have q : Wide.round inp x (.seq s (put x d e)) (i + n) t = St.with (Wide.round inp x s (i + n) t)
        (u.bufs.modify d (puts inp x s e b i (n + 1))) := by
      have one : ∀ a, writeWords (puts inp x s e b i n a) (8 * (i + n)) 8 [(show BitVec 64 from
          e.eval (Wide.round inp x s (i + n) b).vars).toNat] = puts inp x s e b i (n + 1) a := fun a => by
        rw [puts_add]; rfl
      rw [show Wide.round inp x (.seq s (put x d e)) (i + n) t = (put x d e).exec inp (Wide.round inp x s (i + n) t) from rfl,
        p3, r2, h3, modify_modify, ev, funext one]
    rw [q]
    refine ⟨h1, fun w' y g => (r1 w' y).trans (H.frame _ w' y g), rfl, fun j hj => ?_, fun m hm => by cases hm; exact r1⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact h4 j hj
    · exact ⟨r3 p2, p1⟩

/-! ## Vectors -/

/-- `out[x] = e` in all lanes. -/
def stores (p : Plan) (W : List Nat) (x d : Nat) (e : Exp .i64) : Stmt :=
  each p fun c => .vstore 8 .i64 d (.bin .shl (.bin .add (.var x) (lit (8 * c))) (lit 3)) (exp p W c e)

theorem vstore_exec {off : Exp .i64} {v : VExp 8 .i64} {n : Nat} {l : List Nat}
    (o : BitVec.toNat (off.eval t.vars) = n) (h : (v.eval t.vars).toList.map BitVec.toNat = l)
    (fits : n + 64 ≤ (t.bufs.get d).size) :
    (Stmt.vstore 8 .i64 d off v).exec inp t = St.with t (t.bufs.modify d fun a => writeWords a n 8 l) := by
  subst o h
  exact ite_eq_left (Bool.and_eq_true_iff.2 ⟨decide_eq_true fits, rfl⟩)

theorem stores_exec {i : Nat} (hx : word t x = BitVec.ofNat 64 i) (hi : i + p.lanes ≤ 2 ^ 60)
    (hs : 8 * (i + p.lanes) ≤ (t.bufs.get d).size)
    (hv : ∀ j < p.lanes, lane ((exp p W (j / 8) e).eval t.vars) j = e.eval (round inp x s (i + j) b).vars) :
    (stores p W x d e).exec inp t = St.with t (t.bufs.modify d (puts inp x s e b i p.lanes)) := by
  have part : ∀ n ≤ p.copies, (block ((List.range n).map fun c => (.vstore 8 .i64 d
      (.bin .shl (.bin .add (.var x) (lit (8 * c))) (lit 3)) (exp p W c e) : Stmt))).exec inp t =
      St.with t (t.bufs.modify d (puts inp x s e b i (8 * n))) := by
    intro n
    induction n with
    | zero => exact fun _ => congrArg (St.with t) (modify_id _ _).symm
    | succ n ih =>
      intro hn
      have hn8 : 8 * n + 8 ≤ p.lanes := by show _ ≤ 8 * p.copies; omega
      rw [List.range_succ, List.map_append, block_append, ih (by omega)]
      have o : BitVec.toNat ((Exp.bin .shl (.bin .add (.var x) (lit (8 * n))) (lit 3) : Exp .i64).eval t.vars) =
          8 * (i + 8 * n) := by
        have a : (Exp.bin .add (.var x) (lit (8 * n)) : Exp .i64).eval t.vars = BitVec.ofNat 64 (i + 8 * n) := by
          rw [BitVec.ofNat_add]; exact congrArg (· + BitVec.ofNat 64 (8 * n)) hx
        rw [Exp.eval, a]
        exact shl_nat (by omega) _ (lit_nat (n := 3) (by decide) t.vars)
      have v : ((exp p W n e).eval t.vars).toList.map BitVec.toNat = (List.range' (i + 8 * n) 8).map (out inp x s e b) := by
        refine List.ext_getElem (by simp) fun l h1 h2 => ?_
        have hl : l < 8 := by simpa using h1
        have q := hv (8 * n + l) (by omega)
        rw [show (8 * n + l) / 8 = n by omega] at q
        simp only [lane, show (8 * n + l) % 8 = l by omega] at q
        simp only [List.getElem_map, Vector.getElem_toList, List.getElem_range', Nat.one_mul]
        exact congrArg BitVec.toNat (q.trans (by rw [Nat.add_assoc]))
      have z : (Bufs.get (t.bufs.modify d (puts inp x s e b i (8 * n))) d).size = (t.bufs.get d).size :=
        get_modify _ _ _ fun a => size_puts ..
      have one : ∀ a, writeWords (puts inp x s e b i (8 * n) a) (8 * (i + 8 * n)) 8 ((List.range' (i + 8 * n) 8).map (out inp x s e b)) =
          puts inp x s e b i (8 * (n + 1)) a := fun a => (puts_add ..).symm
      have fits : 8 * (i + 8 * n) + 64 ≤ (Bufs.get (t.bufs.modify d (puts inp x s e b i (8 * n))) d).size := by
        rw [z]; omega
      refine (vstore_exec (inp := inp) (t := St.with t (t.bufs.modify d (puts inp x s e b i (8 * n)))) o v fits).trans ?_
      show St.with t (Array.modify (t.bufs.modify d _) d _) = _
      rw [modify_modify]
      exact congrArg (fun f => St.with t (t.bufs.modify d f)) (funext one)
  exact part _ (Nat.le_refl _)

theorem apart_block : ∀ l : List Stmt, (∀ s ∈ l, apart s = true) → apart (block l) = true
  | [], _ => rfl
  | s :: l, h => Bool.and_eq_true_iff.2 ⟨h s (.head _), apart_block l fun s m => h s (.tail _ m)⟩

theorem apart_each {f : Nat → Stmt} (h : ∀ c, apart (f c) = true) : apart (each p f) = true :=
  apart_block _ fun s m => by obtain ⟨c, _, rfl⟩ := List.mem_map.1 m; exact h c

theorem apart_wide : ∀ s : Stmt, apart s = true → apart (wide p W x s) = true
  | .skip, _ | .vset .., _ | .vload .., _ => rfl
  | .seq a c, h => by
    simp only [apart, Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.2 ⟨apart_wide a h.1, apart_wide c h.2⟩
  | .set w y v, _ => by
    cases w <;> try rfl
    unfold wide
    split
    · split
      · exact apart_each fun _ => rfl
      · rfl
    · exact apart_each fun _ => rfl
  | .load w y (.inp _) v, _ => by
    cases w <;> try rfl
    exact apart_each fun _ => rfl

/-- The body with vectors. -/
def vbody (p : Plan) (W : List Nat) (x : Nat) (s : Stmt) (d : Nat) (e : Exp .i64) : Stmt :=
  .seq (.seq (counters p x) (wide p W x s)) (stores p W x d e)

/-- Rounds that are in contract. -/
abbrev Good (inp : Nat → ByteArray) (x : Nat) (s : Stmt) (b : St) (B : Bufs) (d i n : Nat) : Prop :=
  ∀ j < n, (round inp x s (i + j) b).ok = true ∧ 8 * (i + j) + 8 ≤ (B.get d).size

variable {T : St} {i : Nat}

theorem Body.vstep (H : Body p W D' x s e) (hb : b.ok = true) (R : Ready p x b (St.with T b.bufs)) (o : T.ok = true)
    (hT : word T x = BitVec.ofNat 64 i) (hi : i + p.lanes ≤ 2 ^ 60) (g : Good inp x s b T.bufs d i p.lanes) :
    let T' := (vbody p W x s d e).exec inp T
    Ready p x b (St.with T' b.bufs) ∧ T'.ok = true ∧ T'.bufs = T.bufs.modify d (puts inp x s e b i p.lanes) := by
  let V := fun j => loop (Wide.round inp x s) 1 j i b
  have next : ∀ j, V (j + 1) = Wide.round inp x s (i + j) (V j) := fun j => loop_next _ _ _ _
  have hV := old_frame (inp := inp) (i := i) (U1 := b) H.mem H.ok H.sets ⟨fun _ _ _ => rfl, rfl⟩
  have same : ∀ j, (V j).ok = true → ∀ w y, wd (V (j + 1)) w y = wd (Wide.round inp x s (i + j) b) w y := fun j _ => by
    rw [next]; exact (H.round (inp := inp) hb (hV j).1 (i + j)).1
  have oks : ∀ j ≤ p.lanes, (V j).ok = true := by
    intro j
    induction j with
    | zero => exact fun _ => hb
    | succ j ih =>
      intro hj
      rw [next]
      exact (H.round (inp := inp) (ih (by omega)) (fun w y n => ((hV j).1 w y n).symm) (i + j)).2.2 (g j hj).1
  have L := (lanes_lt H.log).1
  obtain ⟨r1, _, r3, r4, r5⟩ := wide_step (inp := inp) (V := V) R hT H.mem H.base (by rw [H.sums]; simp) hi H.ok H.sets
    (fun j _ => next j) hV
  have ap : apart (.seq (counters p x) (wide p W x s)) = true :=
    Bool.and_eq_true_iff.2 ⟨apart_each fun _ => rfl, apart_wide s H.loads⟩
  have bu := apart_bufs (inp := inp) _ T ap
  rw [apart_exec _ _ _ ap] at r1 r3 r4 r5
  intro T'
  have e1 : T' = (stores p W x d e).exec inp ((Stmt.seq (counters p x) (wide p W x s)).exec inp T) := rfl
  generalize (Stmt.seq (counters p x) (wide p W x s)).exec inp T = T1 at r1 r3 r4 r5 bu e1
  have gl := (g (p.lanes - 1) (by omega)).2
  rw [stores_exec (inp := inp) (b := b) (s := s) (t := T1) (i := i) (Eq.trans r4 hT) hi (by rw [bu]; omega) fun j hj => ?_] at e1
  · rw [e1]
    exact ⟨r1, r3 o fun j hj => oks (j + 1) hj, congrArg (fun B : Bufs => B.modify d _) bu⟩
  · refine exp_eval (t := St.with T1 b.bufs) (u := Wide.round inp x s (i + j) b) (D := D') (b := b)
      ⟨r1.few, fun w y n => r1.words w y fun e e' => n e (e' ▸ H.mem), r1.pool, r1.iota⟩
      (fun y n => H.frame (i + j) .i64 y fun _ => n) (fun y m => ⟨(r5 y m).1, ?_⟩) e H.value
    exact ((r5 y m).2 j hj).trans (same j (oks j (by omega)) .i64 y)

theorem Body.vsteps (H : Body p W D' x s e) (hb : b.ok = true) : ∀ (q i : Nat) {T : St}, Ready p x b (St.with T b.bufs) →
    T.ok = true → i + q * p.lanes ≤ 2 ^ 60 → Good inp x s b T.bufs d i (q * p.lanes) →
    let T' := loop (Wide.round inp x (vbody p W x s d e)) p.lanes q i T
    Ready p x b (St.with T' b.bufs) ∧ T'.ok = true ∧ T'.bufs = T.bufs.modify d (puts inp x s e b i (q * p.lanes))
  | 0, i, T, R, o, _, _ => ⟨R, o, by rw [Nat.zero_mul]; exact (modify_id _ _).symm⟩
  | q + 1, i, T, R, o, hi, g => by
    have hq : (q + 1) * p.lanes = p.lanes + q * p.lanes := by rw [Nat.add_mul]; omega
    rw [hq] at hi g ⊢
    obtain ⟨a1, a2, a3⟩ := H.vstep (inp := inp) (d := d) (T := T.setVar (.int .i64, x) (BitVec.ofNat 64 i)) (i := i) hb (R.set _) o
      (wd_same T .i64 _ _) (by omega) fun j hj => g j (by omega)
    have a3 : (Wide.round inp x (vbody p W x s d e) i T).bufs = T.bufs.modify d _ := a3
    obtain ⟨b1, b2, b3⟩ := Body.vsteps H hb q (i + p.lanes) (T := Wide.round inp x (vbody p W x s d e) i T) a1 a2 (by omega)
      fun j hj => by
        rw [a3, get_modify _ _ _ fun a => size_puts .., Nat.add_assoc]; exact g (p.lanes + j) (by omega)
    refine ⟨b1, b2, b3.trans ?_⟩
    rw [a3, modify_modify]
    exact congrArg (fun f => T.bufs.modify d f) (funext fun a => (puts_add ..).symm)

/-- Between the loops. -/
structure Between (p : Plan) (x : Nat) (b T : St) : Prop where
  ready : Ready p x b (St.with T b.bufs)
  words : ∀ w y, wd T w y = wd b w y
  ok : T.ok = true

theorem Body.vfor {lo' hi' n : Exp .i64} {m q : Nat} (H : Body p W D' x s e) (hb : b.ok = true) (M : Between p x b T)
    (hlo : (lo'.eval b.vars).toNat = m) (hhi : (hi'.eval b.vars).toNat = m + q * p.lanes)
    (hn : ∀ env, (n.eval env).toNat = p.lanes) (h60 : m + q * p.lanes < 2 ^ 60) (g : Good inp x s b T.bufs d m (q * p.lanes)) :
    let T' := (Stmt.for_ x lo' hi' n (vbody p W x s d e)).exec inp T
    Between p x b T' ∧ T'.bufs = T.bufs.modify d (puts inp x s e b m (q * p.lanes)) := by
  obtain ⟨n1, n2⟩ := lanes_lt H.log
  have ev : ∀ e : Exp .i64, e.eval T.vars = e.eval b.vars := fun e => eval_congr e fun w y _ => M.words w y
  rw [for_exec T _ _ p.lanes ((congrArg BitVec.toNat (ev lo')).trans hlo) ((congrArg BitVec.toNat (ev hi')).trans hhi) (hn _)
    (by omega) (by omega), trip_mul _ _ n1]
  obtain ⟨a1, a2, a3⟩ := H.vsteps (inp := inp) (d := d) hb q m M.ready M.ok (by omega) g
  exact ⟨⟨a1.set _, back_words a1.words _ (M.words .i64 x), a2⟩, a3⟩

/-! ## All loops -/

/-- One round as written, in contract. -/
theorem Body.last (H : Body p W D' x s e) (hb : b.ok = true) (h : Frame W b T) (o : T.ok = true) {k : Nat} (hk : k < 2 ^ 60)
    (g : Good inp x s b T.bufs d k 1) :
    let T' := Wide.round inp x (.seq s (put x d e)) k T
    (∀ w y, wd T' w y = wd (Wide.round inp x s k b) w y) ∧ T'.ok = true ∧ T'.bufs = T.bufs.modify d (puts inp x s e b k 1) := by
  obtain ⟨g1, g2⟩ := g 0 (by decide)
  obtain ⟨r1, r2, -⟩ := H.round (inp := inp) hb h k
  have r3 := (H.round (inp := inp) o (fun w y n => (h w y n).symm) k).2.2 g1
  have hx : word (Wide.round inp x s k T) x = BitVec.ofNat 64 k :=
    (keeps s _ H.loads fun m => (H.sets x m).2 rfl).trans (wd_same T .i64 _ _)
  have ev : e.eval (Wide.round inp x s k T).vars = e.eval (Wide.round inp x s k b).vars := eval_congr e fun w y _ => r1 w y
  have off : ((Exp.bin .shl (.var x) (lit 3) : Exp .i64).eval (Wide.round inp x s k T).vars).toNat = 8 * k := by
    rw [Exp.eval, show (Exp.var x : Exp .i64).eval (Wide.round inp x s k T).vars = _ from hx]
    exact shl_nat hk _ (lit_nat (n := 3) (by decide) (Wide.round inp x s k T).vars)
  have q := store_exec (inp := inp) (d := d) (e := e) off (by rw [r2]; exact g2)
  rw [r2, ev] at q
  intro T'
  have q : T' = _ := q
  rw [q]
  exact ⟨r1, r3, rfl⟩

/-- All loops together: the third stores some words again. -/
theorem puts_all {A r q q' : Nat} (hq : q ≤ q') (hr : r < 8) (h : 0 < q') (a : ByteArray) :
    puts inp x s e b (A + q' * 8 + r) 1 (puts inp x s e b (A + q' * 8 + r - 8) (1 * 8) (puts inp x s e b (A + q * 8) ((q' - q) * 8)
      (puts inp x s e b A (q * 8) a))) = puts inp x s e b A (q' * 8 + r + 1) a := by
  obtain ⟨n, hn⟩ : ∃ n, q' * 8 = n + (8 - r) := ⟨q' * 8 - (8 - r), by omega⟩
  rw [← puts_add, show q * 8 + (q' - q) * 8 = n + (8 - r) by omega, show A + q' * 8 + r - 8 = A + n by omega,
    show 1 * 8 = 8 - r + r by omega, puts_again, show A + q' * 8 + r = A + (n + (8 - r) + r) by omega, ← puts_add]
  congr 1; omega

/-- `fast` for a loop that stores. -/
def fastS (p : Plan) (x : Nat) (lo hi : Exp .i64) (s : Stmt) (d : Nat) (e : Exp .i64) : Stmt :=
  let W := x :: sets s
  .ite (long lo hi)
    (.seq (pre p)
      (.seq (if p.log = 0 then .skip else .for_ x lo (middle p lo hi) (lit (2 ^ (3 + p.log))) (vbody p W x s d e))
        (.seq (.for_ x (if p.log = 0 then lo else middle p lo hi) (middle p.one lo hi) (lit 8) (vbody p.one W x s d e))
          (.seq (.for_ x (.bin .sub hi (lit 9)) (Wide.last hi) (lit 8) (vbody p.one W x s d e))
            (.for_ x (Wide.last hi) hi (lit 1) (.seq s (put x d e)))))))
    (.for_ x lo hi (lit 1) (.seq s (put x d e)))

/-- Can a loop that stores have vectors? -/
def fitsS (p : Plan) (x : Nat) (lo hi : Exp .i64) (s : Stmt) (e : Exp .i64) : Bool :=
  let W := sets s
  match okS p (x :: W) x s [x] with
  | some D => apart s && okE (x :: W) D e && decide (x ∉ W ∧ x < p.base ∧ p.sums = [] ∧ p.log ≤ 3 ∧ x ∈ D ∧
      (∀ y ∈ W, y < p.base ∧ y ∈ D) ∧ (∀ y ∈ reads lo ++ reads hi, y ≠ x ∧ y ∉ W))
  | none => false

theorem Good.part {B : Bufs} {j n m : Nat} (g : Good inp x s b B d i n) (h : j + m ≤ n) : Good inp x s b B d (i + j) m := fun k hk => by
  rw [Nat.add_assoc]; exact g (j + k) (by omega)

theorem Good.bufs {B B' : Bufs} {n : Nat} (g : Good inp x s b B d i n) (h : (B'.get d).size = (B.get d).size) : Good inp x s b B' d i n :=
  fun k hk => by rw [h]; exact g k hk

/-- The new loops do what the old loop does, if that is in contract. -/
theorem fastS_exec {lo hi : Exp .i64} (h : fitsS p x lo hi s e = true) (b : St)
    (o : ((Stmt.for_ x lo hi (lit 1) (.seq s (put x d e))).exec inp b).ok = true) :
    Rel ((Stmt.for_ x lo hi (lit 1) (.seq s (put x d e))).exec inp b) ((fastS p x lo hi s d e).exec inp b) := by
  have hb := (exec_later inp _ b).1 o
  simp only [fitsS] at h
  split at h
  case h_2 => cases h
  rename_i D hok
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hap, he⟩, h⟩ := h
  obtain ⟨hx, hxb, hsum, hlog, hxD, hW, hr⟩ := of_decide_eq_true h
  have H : Body p (x :: sets s) D x s e := ⟨hok, hsum, hap, List.forall_mem_cons.2 ⟨hxD, fun y m => (hW y m).2⟩, he, .head _,
    fun y m => ⟨.tail _ m, fun e => hx (e ▸ m)⟩, List.forall_mem_cons.2 ⟨hxb, fun y m => (hW y m).1⟩, hlog⟩
  simp only [fastS, Stmt.exec.eq_6]
  split
  case isFalse => exact .refl _
  rename_i hlong
  obtain ⟨l1, l2, l3⟩ := long_spec hlong
  have l3 : 8 < (hi.eval b.vars).toNat - (lo.eval b.vars).toNat := Nat.lt_of_le_of_lt (by decide) l3
  have l4 : 9 ≤ (hi.eval b.vars).toNat := by omega
  obtain ⟨q1, m1, m2⟩ := middle_spec hlog l1
  obtain ⟨q2, k1, k2⟩ := middle_spec (p := p.one) (Nat.zero_le 3) l1
  have k1 : _ = (lo.eval b.vars).toNat + q2 * 8 := k1
  have k2 : (lo.eval b.vars).toNat + q2 * 8 < _ := k2
  have k3 := middle_nat _ _ _ _ 3 (lit_nat (n := 1) (by decide) b.vars) (lit_nat (n := 2 ^ 3 - 1) (by decide) b.vars) l1
  have k3 : ((middle p.one lo hi).eval b.vars).toNat = _ := k3
  have k3 : (lo.eval b.vars).toNat + q2 * 8 =
      (hi.eval b.vars).toNat - 1 - ((hi.eval b.vars).toNat - 1 - (lo.eval b.vars).toNat) % 8 := k1.symm.trans k3
  have k5 : ((Wide.last hi).eval b.vars).toNat = (hi.eval b.vars).toNat - 1 := less_nat _ _ (lit_nat (n := 1) (by decide) b.vars) (Nat.le_trans (by decide) l4)
  have k6 : (show BitVec 64 from (Exp.bin .sub hi (lit 9) : Exp .i64).eval b.vars).toNat = (hi.eval b.vars).toNat - 9 :=
    less_nat _ _ (lit_nat (n := 9) (by decide) b.vars) l4
  have k7 : ((Wide.last hi).eval b.vars).toNat = (hi.eval b.vars).toNat - 9 + 1 * p.one.lanes := by
    rw [k5, show 1 * p.one.lanes = 8 from rfl]; omega
  rw [for_exec b (lo.eval b.vars).toNat (hi.eval b.vars).toNat 1 rfl rfl (lit_nat (by decide) _) (by decide) (by omega), trip_one] at o ⊢
  -- the old loop
  obtain ⟨-, -, s1, s2, s3⟩ := H.rounds (inp := inp) (d := d) (u := b) hb (fun _ _ _ => rfl) (lo.eval b.vars).toNat _ (by omega) o
  have s3 := s3 _ (show _ = (hi.eval b.vars).toNat - (lo.eval b.vars).toNat - 1 + 1 by omega)
  have o : (loop _ _ _ _ b).ok = true := o
  generalize loop (Wide.round inp x (.seq s (put x d e))) 1 _ _ b = F at s1 s3 o ⊢
  have s2 : Good inp x s b b.bufs d (lo.eval b.vars).toNat ((hi.eval b.vars).toNat - (lo.eval b.vars).toNat) := s2
  -- before the loops
  simp only [Stmt.exec.eq_2]
  have P := pre_exec (inp := inp) (W := x :: sets s) (x := x) b (Nat.pow_le_pow_right (by decide) hlog) (p := p) (by rw [hsum]; simp)
  have M0 : Between p x b ((pre p).exec inp b) := by
    refine ⟨?_, pre_words b (by rw [hsum]; simp), P.ok hb⟩
    rw [show St.with ((pre p).exec inp b) b.bufs = (pre p).exec inp b by rw [← P.ready.bufs]; rfl]
    exact P.ready
  have B0 := P.ready.bufs
  generalize (pre p).exec inp b = t0 at M0 B0 ⊢
  -- all copies
  have M1 : ∃ q, ((if p.log = 0 then lo else middle p lo hi).eval b.vars).toNat = (lo.eval b.vars).toNat + q * 8 ∧
      (lo.eval b.vars).toNat + q * 8 < (hi.eval b.vars).toNat ∧
      let T := ((if p.log = 0 then .skip else .for_ x lo (middle p lo hi) (lit (2 ^ (3 + p.log))) (vbody p (x :: sets s) x s d e) : Stmt).exec inp t0)
      Between p.one x b T ∧ T.bufs = b.bufs.modify d (puts inp x s e b (lo.eval b.vars).toNat (q * 8)) := by
    by_cases c : p.log = 0
    · simp only [ite_eq_left c]
      have : p.one = p := by cases p; cases c; rfl
      exact ⟨0, by omega, by omega, by rw [this]; exact M0, by rw [Nat.zero_mul]; exact B0.trans (modify_id _ _).symm⟩
    · simp only [ite_eq_right c]
      have e8 : q1 * p.lanes = q1 * p.copies * 8 := by
        rw [show p.lanes = 8 * p.copies from rfl, Nat.mul_assoc, Nat.mul_comm 8]
      refine ⟨q1 * p.copies, by omega, by omega, ?_⟩
      obtain ⟨M, B⟩ := H.vfor (inp := inp) (d := d) (lo' := lo) (hi' := middle p lo hi) (n := lit (2 ^ (3 + p.log))) (q := q1) hb M0 rfl m1
        (fun env => (lit_nat (by rw [← lanes_pow]; have := lanes_lt hlog; omega) env).trans (lanes_pow p).symm) (by omega)
        ((s2.part (j := 0) (by omega)).bufs (by rw [B0]))
      rw [e8, B0] at B
      exact ⟨⟨⟨show 1 ≤ 8 by decide, M.ready.words, M.ready.pool, M.ready.iota, M.ready.bufs⟩, M.words, M.ok⟩, B⟩
  obtain ⟨q, n1, n2, M1, B1⟩ := M1
  generalize (if p.log = 0 then _ else _ : Stmt).exec inp t0 = t1 at M1 B1 ⊢
  -- one copy
  have hq : q ≤ q2 := by omega
  have h8 : (q2 - q) * p.one.lanes = (q2 - q) * 8 := rfl
  obtain ⟨M2, B2⟩ := H.one.vfor (inp := inp) (d := d) (lo' := if p.log = 0 then lo else middle p lo hi) (hi' := middle p.one lo hi)
    (n := lit 8) (q := q2 - q) hb M1 n1 (by omega) (fun env => lit_nat (by decide) env) (by omega)
    ((s2.part (j := q * 8) (by omega)).bufs (by rw [B1, get_modify _ _ _ fun a => size_puts ..]))
  rw [B1, modify_modify] at B2
  generalize Stmt.exec inp (.for_ x _ _ (lit 8) _) t1 = t2 at M2 B2 ⊢
  -- the rounds that are left before the last, and some again
  have G3 := s2.part (j := (hi.eval b.vars).toNat - 9 - (lo.eval b.vars).toNat) (m := 8) (by omega)
  rw [show (lo.eval b.vars).toNat + ((hi.eval b.vars).toNat - 9 - (lo.eval b.vars).toNat) = (hi.eval b.vars).toNat - 9 by omega] at G3
  obtain ⟨M3, B3⟩ := H.one.vfor (inp := inp) (d := d) (lo' := .bin .sub hi (lit 9)) (hi' := Wide.last hi) (n := lit 8) (q := 1) (m := (hi.eval b.vars).toNat - 9) hb M2 k6
    k7 (fun env => lit_nat (by decide) env) (show (hi.eval b.vars).toNat - 9 + 1 * 8 < 2 ^ 60 by omega)
    (G3.bufs (by rw [B2, get_modify _ _ _ fun a => (size_puts ..).trans (size_puts ..)]))
  rw [B2, modify_modify] at B3
  generalize Stmt.exec inp (.for_ x (.bin .sub hi (lit 9)) _ (lit 8) _) t2 = t3 at M3 B3 ⊢
  -- the last round
  have ev : ∀ e : Exp .i64, e.eval t3.vars = e.eval b.vars := fun e => eval_congr e fun w y _ => M3.words w y
  have G4 := s2.part (j := (hi.eval b.vars).toNat - (lo.eval b.vars).toNat - 1) (m := 1) (by omega)
  have eN : (lo.eval b.vars).toNat + ((hi.eval b.vars).toNat - (lo.eval b.vars).toNat - 1) = (hi.eval b.vars).toNat - 1 := by omega
  rw [eN] at G4 s3
  obtain ⟨c1, c2, c3⟩ := H.last (inp := inp) (d := d) (T := t3) (k := (hi.eval b.vars).toNat - 1) hb (fun w y _ => M3.words w y) M3.ok (by omega)
    (G4.bufs (by rw [B3, get_modify _ _ _ fun a => (size_puts ..).trans ((size_puts ..).trans (size_puts ..))]))
  rw [B3, modify_modify] at c3
  rw [for_exec t3 ((hi.eval b.vars).toNat - 1) (hi.eval b.vars).toNat 1 ((congrArg BitVec.toNat (ev _)).trans k5) (congrArg BitVec.toNat (ev _))
    (lit_nat (by decide) _) (by decide) (by omega), trip_one, show (hi.eval b.vars).toNat - ((hi.eval b.vars).toNat - 1) = 1 by omega,
    show word t3 x = word b x from M3.words .i64 x]
  refine Agree.put (s := F) (t := Wide.round inp x (.seq s (put x d e)) ((hi.eval b.vars).toNat - 1) t3) ⟨fun w y _ => (s3 w y).trans (c1 w y).symm, s1.trans (Eq.trans ?_ c3.symm), fun _ => c2⟩ .i64 x _
  exact congrArg (fun f => b.bufs.modify d f) (funext fun a => by
    have w := puts_all (inp := inp) (x := x) (s := s) (e := e) (b := b) (A := (lo.eval b.vars).toNat)
      (r := ((hi.eval b.vars).toNat - 1 - (lo.eval b.vars).toNat) % 8)
      hq (Nat.mod_lt _ (by decide)) (by omega) a
    rw [show (lo.eval b.vars).toNat + q2 * 8 + ((hi.eval b.vars).toNat - 1 - (lo.eval b.vars).toNat) % 8 = (hi.eval b.vars).toNat - 1 by omega,
      show q2 * 8 + ((hi.eval b.vars).toNat - 1 - (lo.eval b.vars).toNat) % 8 + 1 = (hi.eval b.vars).toNat - (lo.eval b.vars).toNat by omega] at w
    exact w.symm)

/-! ## Programs -/

/-- `Sim` from states in which the old statement is in contract. -/
def SimOk (inp : Nat → ByteArray) (s s' : Stmt) : Prop :=
  ∀ a b, Rel a b → (s.exec inp a).ok = true → Rel (s.exec inp a) (s'.exec inp b)

variable {s' u' v v' : Stmt} {a c : St}

theorem Sim.toOk (h : Sim inp s s') : SimOk inp s s' := fun a b r _ => h a b r

theorem SimOk.seq (h : SimOk inp s s') (h' : SimOk inp v v') : SimOk inp (.seq s v) (.seq s' v') := fun a b r o =>
  h' _ _ (h a b r ((exec_later inp v _).1 o)) o

theorem SimOk.ite (h : SimOk inp s s') (h' : SimOk inp v v') (c : Exp .i1) : SimOk inp (.ite c s v) (.ite c s' v') := by
  intro a b r o
  simp only [Stmt.exec, r.eval' c] at o ⊢
  split at o <;> rename_i g
  · rw [ite_eq_left g, ite_eq_left g]; exact h _ _ r o
  · rw [ite_eq_right g, ite_eq_right g]; exact h' _ _ r o

theorem SimOk.loop (h : SimOk inp s s') (x d : Nat) : ∀ (n i : Nat) {a b : St}, Rel a b →
    (loop (Wide.round inp x s) d n i a).ok = true → Rel (loop (Wide.round inp x s) d n i a) (loop (Wide.round inp x s') d n i b)
  | 0, _, _, _, r, _ => r
  | n + 1, i, _, _, r, o => SimOk.loop h x d n _
      (h _ _ (r.put .i64 x (BitVec.ofNat 64 i)) ((loop_later (round_later inp x s) _ _ _ _).1 o)) o

theorem SimOk.for_ (h : SimOk inp s s') (x : Nat) (lo hi d : Exp .i64) : SimOk inp (.for_ x lo hi d s) (.for_ x lo hi d s') := by
  intro a b r o
  simp only [Stmt.exec, r.eval' lo, r.eval' hi, r.eval' d] at o ⊢
  rw [show a.vars.get (.i64, x) = b.vars.get (.i64, x) from r.wd .i64 x fun _ => trivial]
  exact (h.loop x _ _ _ (r.need _) o).put .i64 x _

theorem SimOk.while_ (h : SimOk inp s s') (f : Exp .i64) (c : Exp .i1) : SimOk inp (.while_ f c s) (.while_ f c s') := by
  intro a b r o
  simp only [Stmt.exec, r.eval' f] at o ⊢
  generalize (f.eval b.vars).toNat = n at o ⊢
  induction n generalizing a b with
  | zero => simp only [whileLoop, r.eval' c]; exact r.need _
  | succ n ih =>
    simp only [whileLoop, r.eval' c] at o ⊢
    split at o
    · rename_i g
      rw [ite_eq_left g, ite_eq_left g]
      exact ih _ _ (h _ _ r ((while_later (exec_later inp s) n _).1 o)) o
    · rename_i g
      rw [ite_eq_right g, ite_eq_right g]
      exact r

theorem SimOk.alloc (h : SimOk inp s s') (b : Nat) (n : Exp .i64) : SimOk inp (.alloc b n s) (.alloc b n s') := by
  intro a c r o
  simp only [Stmt.exec, r.eval' n] at o ⊢
  have q := h (a.push b (n.eval c.vars).toNat) (c.push b (n.eval c.vars).toNat) ⟨r.wd, by simp only [St.push, r.bufs], fun o => by
    simp only [St.push, Bool.and_eq_true] at o ⊢; exact ⟨r.ok o.1, o.2⟩⟩ o
  exact ⟨q.wd, by simp only [q.bufs, r.bufs], q.ok⟩

/-- The body before its last statement, if that is `out[x] = e`: then `out` and `e` too. -/
def cut (x : Nat) : Stmt → Option (Stmt × Nat × Exp .i64)
  | .seq a c => (cut x c).map fun q => (.seq a q.1, q.2)
  | .store .i64 d (.bin .shl (.var y) (.lit v)) e => if y = x ∧ v.toNat = 3 then some (.skip, d, e) else none
  | _ => none

theorem cut_exec : ∀ (s : Stmt) {s' : Stmt} {d : Nat} {e : Exp .i64}, cut x s = some (s', d, e) →
    ∀ t, s.exec inp t = (Stmt.seq s' (put x d e)).exec inp t
  | .seq a c, s', d, e, h, t => by
    simp only [cut, Option.map_eq_some_iff] at h
    obtain ⟨⟨q, d', e'⟩, h1, h2⟩ := h
    cases h2
    exact cut_exec c h1 (a.exec inp t)
  | .store w b o v, s', d, e, h, t => by
    unfold cut at h
    split at h <;> try (cases h; done)
    · rename_i heq; cases heq
    rename_i heq
    cases heq
    split at h
    · rename_i g
      obtain ⟨rfl, g⟩ := g
      cases h
      rw [BitVec.eq_of_toNat_eq (y := BitVec.ofNat 64 3) g]
      rfl
    · cases h

/-- As `plan`. -/
def planS (x log limit : Nat) (s : Stmt) (e : Exp .i64) : Plan where
  log := log
  sums := []
  pool := ((leaves (x :: sets s) s ++ leavesE (x :: sets s) e).eraseDups.filter (· ≠ .lit 0)).take limit
  base := (x :: sets s).foldl max 0 + 1

/-- A loop that stores with vectors, if that is possible. -/
def tryS (log limit x : Nat) (lo hi : Exp .i64) (s : Stmt) : Option Stmt :=
  match cut x s with
  | some (s', d, e) =>
    let p := planS x log limit s' e
    if fitsS p x lo hi s' e then some (fastS p x lo hi s' d e) else none
  | none => none

/-- All loops of a statement, those that store too. -/
def stmtS (log limit : Nat) : Stmt → Stmt
  | .seq a b => .seq (stmtS log limit a) (stmtS log limit b)
  | .ite c a b => .ite c (stmtS log limit a) (stmtS log limit b)
  | .while_ f c s => .while_ f c (stmtS log limit s)
  | .for_ x lo hi (.lit d) s =>
    let p := plan x log limit s
    if d.toNat = 1 ∧ fits p x lo hi s then fast p x lo hi s
    else if d.toNat = 1 then (tryS log limit x lo hi s).getD (.for_ x lo hi (.lit (w := .i64) d) (stmtS log limit s))
    else .for_ x lo hi (.lit (w := .i64) d) (stmtS log limit s)
  | .for_ x lo hi d s => .for_ x lo hi d (stmtS log limit s)
  | .alloc b n s => .alloc b n (stmtS log limit s)
  | s => s

theorem tryS_exec {l m : Nat} {lo hi : Exp .i64} (hs : scalar s = true) (h : tryS l m x lo hi s = some s') :
    SimOk inp (.for_ x lo hi (lit 1) s) s' := by
  unfold tryS at h
  split at h
  case h_2 => cases h
  rename_i s1 d e hc
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i hf
  cases h
  have E : ∀ t, (Stmt.for_ x lo hi (lit 1) s).exec inp t = (Stmt.for_ x lo hi (lit 1) (.seq s1 (put x d e))).exec inp t := fun t => by
    simp only [Stmt.exec.eq_7, funext (cut_exec (inp := inp) s hc)]
  intro a b r o
  have R := Sim.same (inp := inp) (.for_ x lo hi (lit 1) s) hs a b r
  have o := R.ok o
  rw [E b] at R o
  exact R.trans (fastS_exec hf b o)

theorem stmtS_sim (l m : Nat) (s : Stmt) (h : scalar s = true) : SimOk inp s (stmtS l m s) := by
  induction s with
  | seq a b iha ihb =>
    simp only [scalar, Bool.and_eq_true] at h
    exact (iha h.1).seq (ihb h.2)
  | ite c a b iha ihb =>
    simp only [scalar, Bool.and_eq_true] at h
    exact (iha h.1).ite (ihb h.2) c
  | for_ x lo hi d s ih =>
    cases d with
    | lit d =>
      simp only [stmtS]
      split
      · rename_i hd
        have e : d = BitVec.ofNat 64 1 := BitVec.eq_of_toNat_eq hd.1
        subst e
        exact fun a b r _ => ((Sim.same s h).for_ x lo hi _ a b r).trans (fast_exec hd.2 b)
      · split
        · rename_i hd
          have e : d = BitVec.ofNat 64 1 := BitVec.eq_of_toNat_eq hd
          subst e
          cases c : tryS l m x lo hi s with
          | none => exact (ih h).for_ x lo hi _
          | some s' => exact tryS_exec h c
        · exact (ih h).for_ x lo hi _
    | _ => exact (ih h).for_ x lo hi _
  | while_ f c s ih => exact (ih h).while_ f c
  | alloc b n s ih => exact (ih h).alloc b n
  | _ => exact (Sim.same _ h).toOk

end X86Lower.Wide

namespace X86Lower

open LeanNative.Loop

/-- As `widen`, for loops that store a word in each round too. -/
def widenStore (log limit : Nat) (k : K) : K :=
  if Wide.scalar k.body then { k with body := Wide.stmtS log limit k.body } else k

theorem widenStore_run (l m : Nat) (k : K) (xs : List Arg) (h : k.inBounds xs = true) :
    Wide.Rel (k.run xs) ((widenStore l m k).run xs) := by
  unfold widenStore
  split
  · exact Wide.stmtS_sim l m k.body ‹_› _ _ (.refl _) h
  · exact .refl _

/-- **`widenStore` keeps the result**, for arguments in contract. For others it can store more or less. -/
theorem widenStore_denote (l m : Nat) (k : K) (xs : List Arg) (h : k.inBounds xs = true) :
    (widenStore l m k).denote xs = k.denote xs := by
  have r := widenStore_run l m k xs h
  have e : (widenStore l m k).out = k.out := by unfold widenStore; split <;> rfl
  simp only [K.denote, e, r.eval', r.bufs]

/-- **`widenStore` keeps the contract.** -/
theorem widenStore_inBounds (l m : Nat) (k : K) (xs : List Arg) (h : k.inBounds xs = true) :
    (widenStore l m k).inBounds xs = true :=
  (widenStore_run l m k xs h).ok h

end X86Lower
