import Entry.Fold
import Entry.Join

/-!
# One loop for every sum, minimum, maximum, and fold of bits over an array

`foldRule op g i`: for `op` addition or an operation of `Join`, and every body `g` on 64 bits, two kernels that join `g` of all elements to `i`:
one slot at a time, or a loop of `Rounds.lean` with up to eight results so far, each in a vector of its own. The proof is one for all operations,
all bodies, and all numbers of vectors: the operations may be done in any order.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop X86Lower.Programs

/-! ## The operations -/

inductive Acc where
  | add | join (op : Join)
  deriving Repr, DecidableEq

def Acc.den : Acc → BitVec 64 → BitVec 64 → BitVec 64
  | .add, a, b => a + b
  | .join op, a, b => op.den a b

/-- The word that changes nothing. -/
def Acc.unit : Acc → Nat
  | .add => 0
  | .join op => op.unit 64

section
variable (op : Acc)

theorem Acc.comm (a b : BitVec 64) : op.den a b = op.den b a := by
  cases op with
  | add => exact BitVec.add_comm _ _
  | join op => exact op.comm _ _
theorem Acc.assoc (a b c : BitVec 64) : op.den (op.den a b) c = op.den a (op.den b c) := by
  cases op with
  | add => exact BitVec.add_assoc _ _ _
  | join op => exact op.assoc _ _ _
theorem Acc.unit_right (a : BitVec 64) : op.den a (BitVec.ofNat 64 op.unit) = a := by
  cases op with
  | add => exact BitVec.add_zero _
  | join op => exact op.unit_right _

instance : Std.Commutative op.den := ⟨op.comm⟩
instance : Std.Associative op.den := ⟨op.assoc⟩
end

def Acc.exp : Acc → Exp .i64 → Exp .i64 → Exp .i64
  | .add, a, b => .bin .add a b
  | .join .xor, a, b => .bin .xor a b
  | .join .and, a, b => .bin .and_ a b
  | .join .or, a, b => .bin .or_ a b
  | .join .min, a, b => .sel (.cmp .ult a b) a b
  | .join .max, a, b => .sel (.cmp .ult a b) b a

theorem Acc.exp_eval (op : Acc) (a b : Exp .i64) (env : Env) : (op.exp a b).eval env = op.den (a.eval env) (b.eval env) := by
  cases op with
  | add => rfl
  | join op => cases op with
    | xor | and | or => rfl
    | min | max => exact sel_eval rfl

/-- Lane by lane. The minimum and the maximum are a comparison and a choice; the lowering has one instruction for that. -/
def Acc.vexp : Acc → VExp 8 .i64 → VExp 8 .i64 → VExp 8 .i64
  | .add, a, b => .bin .add a b
  | .join .xor, a, b => .bin .xor a b
  | .join .and, a, b => .bin .and_ a b
  | .join .or, a, b => .bin .or_ a b
  | .join .min, a, b => .sel .ult a b a b
  | .join .max, a, b => .sel .ult a b b a

theorem lanewise (f : Join) (p : BitVec 64 → BitVec 64 → BitVec 64) (h : ∀ x y, p x y = f.den x y) (x y : Vector (BitVec 64) 8) :
    (Vector.ofFn fun i : Fin 8 => p x[i] y[i]) = Vector.zipWith f.den x y := by
  apply Vector.ext; intro j hj; rw [Vector.getElem_ofFn, Vector.getElem_zipWith, h]; rfl

theorem Acc.vexp_eval (op : Acc) (a b : VExp 8 .i64) (env : Env) :
    (op.vexp a b).eval env = Vector.zipWith op.den (a.eval env) (b.eval env) := by
  cases op with
  | add => rfl
  | join op => cases op with
    | xor | and | or => rfl
    | min => exact lanewise .min (fun x y => if CmpOp.ult.eval x y then x else y) (fun _ _ => rfl) _ _
    | max => exact lanewise .max (fun x y => if CmpOp.ult.eval x y then y else x) (fun _ _ => rfl) _ _

/-! ## The kernels -/

/-- What the rule is free to choose: `2 ^ e` blocks in a round, the constants in registers, and the terms that a step computes first, for a slot
and for a block. -/
structure Shape where
  e : Nat
  consts : List Nat
  words : List (Term 64 .word)
  lanes : List (Term 64 .word)
  /-- The lanes work on `2 v + 1`, with one shift behind the loop (`Late.lean`). -/
  late : Bool := false
  deriving Repr, DecidableEq

/-- 64-bit variables, with those of `Rounds.lean`: 3 the result so far, 4 a slot, 5 the result of the blocks, from 20 on the terms of the shape. -/
def foldSlot (op : Acc) (g : Term 64 .word) (ws : List (Term 64 .word)) : Stmt :=
  let r := lets .i64 4 20 [] ws
  .seq (.load .i64 4 (.inp 0) (.bin .shl (v64 1) (c64 3))) (.seq r.1 (set 3 (op.exp (v64 3) (g.exp r.2 (v64 4)))))

def foldK (name : String) (op : Acc) (g : Term 64 .word) (i : Nat) (ws : List (Term 64 .word)) : K where
  name := name
  params := [.bytes]
  body := block [ends 0, set 3 (c64 i), slotsLoop (c64 0) (foldSlot op g ws)]
  out := .word .i64 (v64 3)

/-- Vectors of 8 words: 0 slots, from 1 on the results so far, 9 lanes that have moved, from 16 on the constants and then the terms of the shape. -/
def foldStep (op : Acc) (terms : Stmt) (r : VExp 8 .i64) (j : Nat) : Stmt :=
  .seq (.vload 8 .i64 0 (.inp 0) (spot j)) (.seq terms (.vset 8 .i64 (1 + j) (op.vexp (.var (1 + j)) r)))

/-- Of `n + n` results the last `n` go into the first `n`, side by side. -/
def halve (op : Acc) (n : Nat) : Stmt := rounds (fun j => .vset 8 .i64 (1 + j) (op.vexp (.var (1 + j)) (.var (1 + (n + j))))) n

/-- The `2 ^ e` results become one, in `e` steps of which each waits only for the one before. -/
def merge (op : Acc) : Nat → Stmt
  | 0 => .skip
  | e + 1 => .seq (halve op (2 ^ e)) (merge op e)

/-- Every lane of vector 1 joined with the lane `d` further on, around the end. -/
def swirl (op : Acc) (d : Nat) : Stmt :=
  .seq (.vset 8 .i64 9 (.shuffle ((List.range 8).map fun i => (i + d) % 8) (.var (n := 8) 1) (.var 1))) (.vset 8 .i64 1 (op.vexp (.var 1) (.var 9)))

/-- The kernel for eight slots at a time. None: the body has no vector form. -/
def foldFast (name : String) (op : Acc) (g : Term 64 .word) (i : Nat) (h : Shape) : Option K :=
  if 2 ^ h.e ≤ 8 then do
    let t ← vlets 8 .i64 0 (16 + h.consts.length) (hoisted 64 16 h.consts) h.lanes
    let r ← g.vexp 8 (w := .i64) t.2 (.var 0)
    return {
      name := name ++ "_avx512"
      params := [.bytes]
      body := block [ends h.e, set 3 (c64 i), hoist 8 .i64 16 h.consts,
        rounds (fun j => .vset 8 .i64 (1 + j) (.splat (.lit (BitVec.ofNat 64 op.unit)))) (2 ^ h.e),
        blocksLoop h.e (foldStep op t.1 r),
        merge op h.e,
        swirl op 4, swirl op 2, swirl op 1, .lane 8 .i64 5 (.var 1) 0, set 3 (op.exp (v64 3) (v64 5)),
        slotsLoop (v64 10) (foldSlot op g h.words)]
      out := .word .i64 (v64 3) }
  else none

/-! ## What they compute -/

/-- The result after `k` elements. -/
def met (op : Acc) (g : BitVec 64 → BitVec 64) (i : Nat) (b : ByteArray) (k : Nat) : BitVec 64 :=
  (List.range k).foldl (fun a j => op.den a (g (slotAt b j))) (BitVec.ofNat 64 i)

variable {op : Acc} {g : BitVec 64 → BitVec 64} {i : Nat} {b : ByteArray} {inp : Nat → ByteArray} {s : St} {t : Term 64 .word}

theorem met_succ (k : Nat) : met op g i b (k + 1) = op.den (met op g i b k) (g (slotAt b k)) := by
  rw [met, List.range_succ, List.foldl_append]; rfl

theorem foldSlot_exec (ws : List (Term 64 .word)) (h0 : inp 0 = b) (hb : b.size < 2 ^ 64) {k : Nat} (hk : k < b.size / 8) (ok : s.ok = true)
    (h1 : s.vars.get (.i64, 1) = BitVec.ofNat 64 k) (h : s.vars.get (.i64, 3) = met op t.den i b k) :
    Same s ((foldSlot op t ws).exec inp s) ∧ ((foldSlot op t ws).exec inp s).vars.get (.i64, 3) = met op t.den i b (k + 1) := by
  let s1 := s.setVar (.i64, 4) (slotAt b k)
  have x1 : (Stmt.load .i64 4 (.inp 0) (.bin .shl (v64 1) (c64 3))).exec inp s = s1 := load_exec h0 (slot_eval h1) (by omega) (by omega) ok
  have g4 : s1.vars.get (.i64, 4) = slotAt b k := get_setVar _ _ _
  obtain ⟨a, kn⟩ := lets_exec (inp := inp) (w := .i64) (x := 4) ws 20 [] s1 (by omega) (fun _ h => nomatch h) (fun _ h => nomatch h)
  let s2 := (lets .i64 4 20 [] ws).1.exec inp s1
  have e : (t.exp (lets .i64 4 20 [] ws).2 (v64 4)).eval s2.vars = t.den (slotAt b k) := by
    have a4 : (v64 4).eval s2.vars = s1.vars.get (.i64, 4) := a.low (by omega)
    have := t.exp_eval (e := v64 4) (a4.symm ▸ kn)
    exact this.trans (congrArg t.den (a4.trans g4))
  have : (foldSlot op t ws).exec inp s = s2.setVar (.i64, 3) (met op t.den i b (k + 1)) := by
    show (set 3 _).exec inp ((lets .i64 4 20 [] ws).1.exec inp ((Stmt.load ..).exec inp s)) = _
    rw [x1, met_succ]
    refine congrArg (s2.setVar (.i64, 3)) ((op.exp_eval _ _ _).trans ?_)
    exact congr (congrArg op.den ((a.low (by omega)).trans ((get_setVar_ne _ _ (by decide)).trans h))) e
  rw [this]
  exact ⟨((Same.word s _ (by decide)).trans (a.same_word (by omega))).trans (Same.word s2 _ (by decide)), get_setVar _ _ _⟩

/-- The loop over the slots from `k` on. -/
theorem fold_slots (ws : List (Term 64 .word)) (h0 : inp 0 = b) (hb : b.size < 2 ^ 64) {lo : Exp .i64} {k : Nat} (hk : k ≤ b.size / 8)
    (ok : s.ok = true) (h11 : s.vars.get (.i64, 11) = BitVec.ofNat 64 (b.size / 8)) (hlo : lo.eval s.vars = BitVec.ofNat 64 k)
    (h : s.vars.get (.i64, 3) = met op t.den i b k) :
    ((slotsLoop lo (foldSlot op t ws)).exec inp s).ok = true ∧
      ((slotsLoop lo (foldSlot op t ws)).exec inp s).vars.get (.i64, 3) = met op t.den i b (b.size / 8) := by
  have := over_slots (inp := inp) (P := fun k t' => t'.vars.get (.i64, 3) = met op t.den i b k) (slot := foldSlot op t ws) (by omega) hk ok h11 hlo
    (fun _ _ _ h => (get_setVar_ne _ _ (by decide)).trans h) h fun j u hj ok h1 h => foldSlot_exec ws h0 hb hj ok h1 h
  exact ⟨this.1.ok, this.2⟩

theorem run_word {k : K} {x : Exp .i64} {xs : List Arg} {u : St} {r : BitVec 64} (ho : k.out = .word .i64 x)
    (hr : k.run xs = u) (hu : u.ok = true ∧ x.eval u.vars = r) : k.inBounds xs = true ∧ k.denote xs = .word .i64 r := by
  refine ⟨(congrArg St.ok hr).trans hu.1, ?_⟩
  rw [K.denote, ho, hr, ← hu.2]

/-- The state before the body. -/
def begin1 (b : ByteArray) : St := { vars := [⟨(.i64, 0), BitVec.ofNat 64 b.size⟩] }

theorem fold_base {name : String} (ws : List (Term 64 .word)) (hb : b.size < 2 ^ 64) :
    (foldK name op t i ws).inBounds [.bytes b] = true ∧ (foldK name op t i ws).denote [.bytes b] = .word .i64 (met op t.den i b (b.size / 8)) := by
  let inp := inputBuf [.bytes b]
  obtain ⟨a, _, _⟩ := ends_exec (inp := inp) (s := begin1 b) (e := 0) (by decide) hb rfl rfl
  have h := a.same (Same.word _ (BitVec.ofNat 64 i) (i := 3) (by decide))
  exact run_word rfl rfl (fold_slots (op := op) (i := i) (t := t) (inp := inp) (lo := c64 0) (k := 0) ws rfl hb (Nat.zero_le _) h.ok h.v11 rfl
    (get_setVar _ _ _))

/-! ## Eight at a time -/

/-- All lanes joined, in the order of the shuffles. -/
def across (op : Acc) (v : Vector (BitVec 64) 8) : BitVec 64 :=
  op.den (op.den (op.den v[0] v[4]) (op.den v[2] v[6])) (op.den (op.den v[1] v[5]) (op.den v[3] v[7]))

theorem across_zip (v w : Vector (BitVec 64) 8) : across op (Vector.zipWith op.den v w) = op.den (across op v) (across op w) := by
  simp only [across, Vector.getElem_zipWith]; ac_rfl

theorem across_unit : across op (Vector.replicate 8 (BitVec.ofNat 64 op.unit)) = BitVec.ofNat 64 op.unit := by
  simp only [across, Vector.getElem_replicate, op.unit_right]

/-- Eight elements more. -/
theorem den8 (a : BitVec 64) (x : Nat → BitVec 64) :
    op.den (op.den (op.den (op.den (op.den (op.den (op.den (op.den a (x 0)) (x 1)) (x 2)) (x 3)) (x 4)) (x 5)) (x 6)) (x 7) =
      op.den a (across op (Vector.ofFn fun j : Fin 8 => x j)) := by
  simp only [across, Vector.getElem_ofFn]
  generalize x 0 = x0, x 1 = x1, x 2 = x2, x 3 = x3, x 4 = x4, x 5 = x5, x 6 = x6, x 7 = x7
  ac_rfl

theorem met_add (n k : Nat) :
    met op g i b (n + k) = (List.range k).foldl (fun a j => op.den a (g (slotAt b (n + j)))) (met op g i b n) := by
  unfold met
  rw [List.range_add, List.foldl_append, List.foldl_map]

theorem met_block (k : Nat) : met op g i b (8 * (k + 1)) =
    op.den (met op g i b (8 * k)) (across op (Vector.ofFn fun j : Fin 8 => g (slotAt b (8 * k + j)))) := by
  rw [Nat.mul_succ, met_add]
  generalize met op g i b (8 * k) = a
  exact den8 a fun j => g (slotAt b (8 * k + j))

/-- `a` joined with the first `u` results. -/
def every (op : Acc) (u : Nat) (F : Nat → BitVec 64) (a : BitVec 64) : BitVec 64 := (List.range u).foldl (fun a j => op.den a (F j)) a

theorem every_succ (u : Nat) (F : Nat → BitVec 64) (a : BitVec 64) : every op (u + 1) F a = op.den (every op u F a) (F u) := by
  rw [every, List.range_succ, List.foldl_append]; rfl

theorem every_same {F G : Nat → BitVec 64} {a : BitVec 64} : ∀ u, (∀ j, j < u → F j = G j) → every op u F a = every op u G a
  | 0, _ => rfl
  | u + 1, h => by rw [every_succ, every_succ, every_same u fun j hj => h j (Nat.lt_succ_of_lt hj), h u (Nat.lt_succ_self u)]

theorem every_unit {F : Nat → BitVec 64} {a : BitVec 64} : ∀ u, (∀ j, j < u → F j = BitVec.ofNat 64 op.unit) → every op u F a = a
  | 0, _ => rfl
  | u + 1, h => by rw [every_succ, h u (Nat.lt_succ_self u), op.unit_right, every_unit u fun j hj => h j (Nat.lt_succ_of_lt hj)]

/-- One of the results changes. -/
theorem every_change {F G : Nat → BitVec 64} {a x : BitVec 64} {m : Nat} (hm : G m = op.den (F m) x) :
    ∀ u, m < u → (∀ j, j < u → j ≠ m → G j = F j) → every op u G a = op.den (every op u F a) x
  | u + 1, h, ho => by
    rw [every_succ, every_succ]
    by_cases e : m = u
    · subst e
      rw [hm, every_same m fun j hj => ho j (by omega) (by omega), op.assoc]
    · rw [every_change hm u (by omega) fun j hj => ho j (by omega), ho u (by omega) fun h => e h.symm]
      ac_rfl

/-- Result `j` so far. -/
abbrev part (op : Acc) (s : St) (j : Nat) : BitVec 64 := across op (s.vars.get (.vec 8 .i64, 1 + j))

/-- After `k` blocks. -/
structure Blocks (op : Acc) (g : BitVec 64 → BitVec 64) (i : Nat) (cs : List Nat) (b : ByteArray) (u k : Nat) (s : St) : Prop where
  v3 : s.vars.get (.i64, 3) = BitVec.ofNat 64 i
  consts : ∀ f : Fin 8 → BitVec 64, VKnown (w := .i64) (hoisted 64 16 cs) f s.vars
  sofar : every op u (part op s) (BitVec.ofNat 64 i) = met op g i b (8 * k)

theorem vec_ne {i j : Nat} (h : i ≠ j) : ((.vec 8 .i64, i) : Var) ≠ (.vec 8 .i64, j) := fun e => h (congrArg Prod.snd e)
theorem vec_word {i j : Nat} : ((.i64, i) : Var) ≠ (.vec 8 .i64, j) := fun e => Ty.noConfusion (congrArg Prod.fst e)
theorem word_vec {i j : Nat} : ((.vec 8 .i64, i) : Var) ≠ (.i64, j) := fun e => Ty.noConfusion (congrArg Prod.fst e)

theorem foldStep_exec {cs : List Nat} {ts : List (Term 64 .word)} {l : Stmt × Table 64} {r : VExp 8 .i64} {u : Nat} (hu : u ≤ 8)
    (hl : vlets 8 .i64 0 (16 + cs.length) (hoisted 64 16 cs) ts = some l) (hr : t.vexp 8 (w := .i64) l.2 (.var 0) = some r)
    (h0 : inp 0 = b) (hb : b.size < 2 ^ 64) {j k : Nat} (hj : j < u) (hk : k + j < b.size / 64) (ok : s.ok = true)
    (h1 : s.vars.get (.i64, 1) = BitVec.ofNat 64 (8 * k)) (h : Blocks op t.den i cs b u (k + j) s) :
    Same s ((foldStep op l.1 r j).exec inp s) ∧ Blocks op t.den i cs b u (k + j + 1) ((foldStep op l.1 r j).exec inp s) := by
  let f : Fin 8 → BitVec 64 := fun m => slotAt b (8 * (k + j) + m)
  let s1 := s.setVar (.vec 8 .i64, 0) (Vector.ofFn f)
  have x1 : (Stmt.vload 8 .i64 0 (.inp 0) (spot j)).exec inp s = s1 := vload_exec h0 (spot_eval h1) (by omega) (by omega) ok
  have low : ∀ p ∈ hoisted 64 16 cs, 16 ≤ p.2 ∧ p.2 < 16 + cs.length := fun p hp => hoisted_range hp
  have c1 : VKnown (w := .i64) (hoisted 64 16 cs) f s1.vars := (h.consts f).keep fun p hp =>
    get_setVar_ne _ _ (vec_ne (by have := low p hp; omega))
  obtain ⟨a, kn⟩ := vlets_exec (inp := inp) (w := .i64) ts _ _ s1 l hl (by omega) (fun p hp => (low p hp).2) (get_setVar _ _ _) c1
  let s2 := l.1.exec inp s1
  have g0 : s2.vars.get (.vec 8 .i64, 0) = Vector.ofFn f := (a.low (by omega)).trans (get_setVar _ _ _)
  have er : r.eval s2.vars = Vector.ofFn fun m => t.den (f m) := t.vexp_eval kn (e := .var 0) g0 hr
  have old : ∀ m, m < 16 → m ≠ 0 → s2.vars.get (.vec 8 .i64, m) = s.vars.get (.vec 8 .i64, m) := fun m hm h =>
    (a.low (by omega)).trans (get_setVar_ne _ _ (vec_ne h))
  let v := Vector.zipWith op.den (s2.vars.get (.vec 8 .i64, 1 + j)) (Vector.ofFn fun m => t.den (f m))
  have x : (foldStep op l.1 r j).exec inp s = s2.setVar (.vec 8 .i64, 1 + j) v := by
    show (Stmt.vset 8 .i64 (1 + j) _).exec inp (l.1.exec inp ((Stmt.vload ..).exec inp s)) = _
    rw [x1]
    refine congrArg (s2.setVar (.vec 8 .i64, 1 + j)) ((op.vexp_eval _ _ _).trans ?_)
    exact congrArg (Vector.zipWith op.den _) er
  rw [x]
  refine ⟨((Same.vec s _).trans a.same_vec).trans (Same.vec s2 _), (get_setVar_ne _ _ vec_word).trans ((a.other fun e => Ty.noConfusion e).trans
    ((get_setVar_ne _ _ vec_word).trans h.v3)), fun f p hp => ?_, ?_⟩
  · have := low p hp
    exact (get_setVar_ne _ _ (vec_ne (by omega))).trans ((a.low (by omega)).trans ((get_setVar_ne _ _ (vec_ne (by omega))).trans (h.consts f p hp)))
  · rw [met_block, ← h.sofar]
    refine every_change (F := part op s) (m := j) ?_ u hj fun m hm hm' => ?_
    · refine (congrArg (across op) (get_setVar _ _ _)).trans ((across_zip _ _).trans ?_)
      exact congrArg (fun v => op.den (across op v) _) (old _ (by omega) (by omega))
    · exact congrArg (across op) ((get_setVar_ne _ _ (vec_ne (by omega))).trans (old _ (by omega) (by omega)))

/-! ### All results in one -/

def swirled (op : Acc) (d : Nat) (c : Vector (BitVec 64) 8) : Vector (BitVec 64) 8 :=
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

theorem swirl_exec {d : Nat} {c : Vector (BitVec 64) 8} (h : s.vars.get (.vec 8 .i64, 1) = c) :
    let s' := (swirl op d).exec inp s
    Same s s' ∧ s'.vars.get (.i64, 3) = s.vars.get (.i64, 3) ∧ s'.vars.get (.vec 8 .i64, 1) = swirled op d c := by
  subst h
  let c := s.vars.get (.vec 8 .i64, 1)
  let m : Vector (BitVec 64) 8 := Vector.ofFn fun i => (c ++ c).toArray.getD (maskAt ((List.range 8).map fun i => (i + d) % 8) 8 i) 0
  let s1 := s.setVar (.vec 8 .i64, 9) m
  have x : (swirl op d).exec inp s = s1.setVar (.vec 8 .i64, 1) (Vector.zipWith op.den (s1.vars.get (.vec 8 .i64, 1)) (s1.vars.get (.vec 8 .i64, 9))) :=
    congrArg (s1.setVar (.vec 8 .i64, 1)) (op.vexp_eval _ _ s1.vars)
  rw [x]
  refine ⟨(Same.vec s _).trans (Same.vec s1 _), (get_setVar_ne _ _ vec_word).trans (get_setVar_ne _ _ vec_word), (get_setVar _ _ _).trans ?_⟩
  have g1 : s1.vars.get (.vec 8 .i64, 1) = c := get_setVar_ne _ _ (vec_ne (by decide))
  have g9 : s1.vars.get (.vec 8 .i64, 9) = m := get_setVar _ _ _
  rw [g1, g9]; rfl

/-- `n` results more go into the first `n`, one by one: the same as into `a`. -/
theorem every_more (n : Nat) (F : Nat → BitVec 64) (a : BitVec 64) :
    ∀ m, every op (n + m) F a = every op m (fun j => F (n + j)) (every op n F a)
  | 0 => rfl
  | m + 1 => by rw [← Nat.add_assoc, every_succ, every_succ, every_more n F a m]

theorem every_zip (F G : Nat → BitVec 64) (a : BitVec 64) :
    ∀ n, every op n (fun j => op.den (F j) (G j)) a = every op n G (every op n F a)
  | 0 => rfl
  | n + 1 => by
    have out : ∀ m x y, every op m G (op.den x y) = op.den (every op m G x) y := fun m x y => by
      induction m with
      | zero => rfl
      | succ m ih => rw [every_succ, every_succ, ih]; ac_rfl
    rw [every_succ, every_succ, every_succ, every_zip F G a n, out]; ac_rfl

theorem halve_exec {a : BitVec 64} (n : Nat) (s : St) :
    let s' := (halve op n).exec inp s
    Same s s' ∧ s'.vars.get (.i64, 3) = s.vars.get (.i64, 3) ∧ every op n (part op s') a = every op (n + n) (part op s) a := by
  have := rounds_inv (inp := inp) (step := fun j => .vset 8 .i64 (1 + j) (op.vexp (.var (1 + j)) (.var (1 + (n + j)))))
    (fun m t => Same s t ∧ t.vars.get (.i64, 3) = s.vars.get (.i64, 3) ∧ (∀ j, j < m → part op t j = op.den (part op s j) (part op s (n + j))) ∧
      ∀ j, m ≤ j → t.vars.get (.vec 8 .i64, 1 + j) = s.vars.get (.vec 8 .i64, 1 + j)) n s
    ⟨.refl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ fun m t hm ⟨h1, h2, h3, h4⟩ => by
      have x : (Stmt.vset 8 .i64 (1 + m) (op.vexp (.var (1 + m)) (.var (1 + (n + m))))).exec inp t =
          t.setVar (.vec 8 .i64, 1 + m) (Vector.zipWith op.den (t.vars.get (.vec 8 .i64, 1 + m)) (t.vars.get (.vec 8 .i64, 1 + (n + m)))) :=
        congrArg (t.setVar (.vec 8 .i64, 1 + m)) (op.vexp_eval _ _ _)
      rw [x]
      refine ⟨h1.trans (Same.vec t _), (get_setVar_ne _ _ vec_word).trans h2, fun j hj => ?_,
        fun j hj => (get_setVar_ne _ _ (vec_ne (by omega))).trans (h4 j (by omega))⟩
      by_cases e : j = m
      · subst e
        refine (congrArg (across op) (get_setVar _ _ _)).trans ((across_zip _ _).trans ?_)
        rw [h4 j (Nat.le_refl _), h4 (n + j) (by omega)]
      · exact (congrArg (across op) (get_setVar_ne _ _ (vec_ne (by omega)))).trans (h3 j (by omega))
  exact ⟨this.1, this.2.1, (every_same n this.2.2.1).trans ((every_zip _ _ _ n).trans (every_more n _ _ n).symm)⟩

/-- All `2 ^ e` results go into result 0. -/
theorem merge_exec {a : BitVec 64} : ∀ (e : Nat) (s : St),
    let s' := (merge op e).exec inp s
    Same s s' ∧ s'.vars.get (.i64, 3) = s.vars.get (.i64, 3) ∧ op.den a (part op s' 0) = every op (2 ^ e) (part op s) a
  | 0, _ => ⟨.refl, rfl, rfl⟩
  | e + 1, s => by
    obtain ⟨h1, w1, p1⟩ := halve_exec (op := op) (inp := inp) (a := a) (2 ^ e) s
    obtain ⟨h2, w2, p2⟩ := merge_exec (a := a) e ((halve op (2 ^ e)).exec inp s)
    exact ⟨h1.trans h2, w2.trans w1, p2.trans (p1.trans (by rw [Nat.pow_succ, Nat.mul_two]))⟩

theorem units_exec (n : Nat) (s : St) :
    let s' := (rounds (fun j => .vset 8 .i64 (1 + j) (.splat (.lit (BitVec.ofNat 64 op.unit)))) n).exec inp s
    Same s s' ∧ s'.vars.get (.i64, 3) = s.vars.get (.i64, 3) ∧ (∀ j, j < n → part op s' j = BitVec.ofNat 64 op.unit) ∧
      ∀ j, n < j → s'.vars.get (.vec 8 .i64, j) = s.vars.get (.vec 8 .i64, j) :=
  rounds_inv (inp := inp) (fun m t => Same s t ∧ t.vars.get (.i64, 3) = s.vars.get (.i64, 3) ∧ (∀ j, j < m → part op t j = BitVec.ofNat 64 op.unit) ∧
      ∀ j, m < j → t.vars.get (.vec 8 .i64, j) = s.vars.get (.vec 8 .i64, j)) n s
    ⟨.refl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ fun m t _ ⟨h1, h2, h3, h4⟩ =>
      ⟨h1.trans (Same.vec t _), (get_setVar_ne _ _ vec_word).trans h2, fun j hj => by
        by_cases e : j = m
        · subst e; exact (congrArg (across op) (get_setVar _ _ _)).trans across_unit
        · exact (congrArg (across op) (get_setVar_ne _ _ (vec_ne (by omega)))).trans (h3 j (by omega)),
        fun j hj => (get_setVar_ne _ _ (vec_ne (by omega))).trans (h4 j (by omega))⟩

/-- The statements before the loops. -/
theorem open_exec {cs : List Nat} (u : Nat) (hu : u ≤ 8) (h3 : s.vars.get (.i64, 3) = BitVec.ofNat 64 i) :
    let s' := (rounds (fun j => .vset 8 .i64 (1 + j) (.splat (.lit (BitVec.ofNat 64 op.unit)))) u).exec inp ((hoist 8 .i64 16 cs).exec inp s)
    Same s s' ∧ Blocks op g i cs b u 0 s' := by
  obtain ⟨h, c⟩ := hoist_exec (inp := inp) (n := 8) (w := .i64) cs 16 s
  obtain ⟨h4, w4, p4, o4⟩ := units_exec (op := op) (inp := inp) u ((hoist 8 .i64 16 cs).exec inp s)
  refine ⟨h.same_vec.trans h4, w4.trans ((h.other fun e => Ty.noConfusion e).trans h3), fun f p hp => ?_, every_unit u p4⟩
  exact (o4 _ (by have := hoisted_range (n := 64) hp; omega)).trans (c f p hp)

/-- The lanes of result 0 go into the result. -/
theorem close_exec {a : BitVec 64} (h3 : s.vars.get (.i64, 3) = a) :
    let s' := (set 3 (op.exp (v64 3) (v64 5))).exec inp ((Stmt.lane 8 .i64 5 (.var 1) 0).exec inp
      ((swirl op 1).exec inp ((swirl op 2).exec inp ((swirl op 4).exec inp s))))
    Same s s' ∧ s'.vars.get (.i64, 3) = op.den a (part op s 0) := by
  let v : Vector (BitVec 64) 8 := s.vars.get (.vec 8 .i64, 1)
  obtain ⟨a1, w1, x1⟩ := swirl_exec (op := op) (inp := inp) (d := 4) (s := s) (c := v) rfl
  generalize (swirl op 4).exec inp s = s1 at a1 w1 x1 ⊢
  obtain ⟨a2, w2, x2⟩ := swirl_exec (op := op) (inp := inp) (d := 2) x1
  generalize (swirl op 2).exec inp s1 = s2 at a2 w2 x2 ⊢
  obtain ⟨a3, w3, x3⟩ := swirl_exec (op := op) (inp := inp) (d := 1) x2
  generalize (swirl op 1).exec inp s2 = s3 at a3 w3 x3 ⊢
  let s4 := s3.setVar (.i64, 5) (across op v)
  have x4 : (Stmt.lane 8 .i64 5 (.var 1) 0).exec inp s3 = s4 := by
    refine congrArg (s3.setVar (.i64, 5)) ?_
    exact (congrArg (fun v : Vector (BitVec 64) 8 => v.toArray.getD 0 0) x3).trans (swirl_across v)
  let s5 := s4.setVar (.i64, 3) (op.den a (across op v))
  have x5 : (set 3 (op.exp (v64 3) (v64 5))).exec inp s4 = s5 := by
    refine congrArg (s4.setVar (.i64, 3)) ((op.exp_eval _ _ _).trans ?_)
    have g : s4.vars.get (.i64, 3) = a := (get_setVar_ne _ _ (by decide)).trans (w3.trans (w2.trans (w1.trans h3)))
    exact congr (congrArg op.den g) (get_setVar _ _ _)
  rw [x4, x5]
  exact ⟨((a1.trans a2).trans a3).trans ((Same.word s3 _ (by decide)).trans (Same.word _ _ (by decide))), get_setVar _ _ _⟩

theorem Blocks.still {cs : List Nat} {u : Nat} : Still (Blocks op g i cs b u) := fun _ _ _ h =>
  ⟨(get_setVar_ne _ _ (by decide)).trans h.v3, fun f p hp => (get_setVar_ne _ _ word_vec).trans (h.consts f p hp),
    (every_same u fun _ _ => congrArg (across op) (get_setVar_ne _ _ word_vec)).trans h.sofar⟩

/-- All statements between `ends` and the loop over the slots. -/
theorem blocks_exec {e : Nat} (he : 2 ^ e ≤ 8) {cs : List Nat} {ts : List (Term 64 .word)} {l : Stmt × Table 64} {r : VExp 8 .i64}
    (hl : vlets 8 .i64 0 (16 + cs.length) (hoisted 64 16 cs) ts = some l) (hr : t.vexp 8 (w := .i64) l.2 (.var 0) = some r)
    (h0 : inp 0 = b) (hb : b.size < 2 ^ 64) (a : Marks b e s) (h3 : s.vars.get (.i64, 3) = BitVec.ofNat 64 i) (S1 S2 S3 S4 : St)
    (e1 : S1 = (rounds (fun j => .vset 8 .i64 (1 + j) (.splat (.lit (BitVec.ofNat 64 op.unit)))) (2 ^ e)).exec inp ((hoist 8 .i64 16 cs).exec inp s))
    (e2 : S2 = (blocksLoop e (foldStep op l.1 r)).exec inp S1)
    (e3 : S3 = (merge op e).exec inp S2)
    (e4 : S4 = (set 3 (op.exp (v64 3) (v64 5))).exec inp ((Stmt.lane 8 .i64 5 (.var 1) 0).exec inp
      ((swirl op 1).exec inp ((swirl op 2).exec inp ((swirl op 4).exec inp S3))))) :
    S4.ok = true ∧ (∀ j, 9 ≤ j → j ≤ 11 → S4.vars.get (.i64, j) = s.vars.get (.i64, j)) ∧
      S4.vars.get (.i64, 3) = met op t.den i b (8 * (b.size / 64)) := by
  obtain ⟨h1, b1⟩ := open_exec (op := op) (g := t.den) (b := b) (inp := inp) (cs := cs) (2 ^ e) he h3
  rw [← e1] at h1 b1
  have a1 := a.same h1
  obtain ⟨h2, b2⟩ := over_blocks (inp := inp) (step := foldStep op l.1 r) he (by omega) a1.ok a1.v9 a1.v10 Blocks.still
    b1 fun j k t hj hk ok h1 h => foldStep_exec he hl hr h0 hb hj hk ok h1 h
  rw [← e2] at h2 b2
  obtain ⟨h3, w3, p3⟩ := merge_exec (op := op) (inp := inp) (a := BitVec.ofNat 64 i) e S2
  rw [← e3] at h3 w3 p3
  rw [b2.sofar] at p3
  obtain ⟨h4, w4⟩ := close_exec (op := op) (inp := inp) (w3.trans b2.v3)
  rw [← e4] at h4 w4
  have all := h3.trans h4
  exact ⟨all.ok.trans h2.ok, fun j h h' => (all.vars j (.inr ⟨h, h'⟩)).trans ((h2.vars j h h').trans (h1.vars j (.inr ⟨h, h'⟩))), w4.trans p3⟩

theorem fold_fast {name : String} {h : Shape} {k : K} (hk : foldFast name op t i h = some k) (hb : b.size < 2 ^ 64) :
    k.params = [.bytes] ∧ k.out = .word .i64 (v64 3) ∧ k.inBounds [.bytes b] = true ∧
      k.denote [.bytes b] = .word .i64 (met op t.den i b (b.size / 8)) := by
  unfold foldFast at hk
  split at hk
  case isFalse => cases hk
  rename_i he
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hk
  obtain ⟨l, hl, r, hr, rfl⟩ := hk
  refine ⟨rfl, rfl, ?_⟩
  let inp := inputBuf [.bytes b]
  obtain ⟨a, _, _⟩ := ends_exec (inp := inp) (s := begin1 b) (e := h.e) he hb rfl rfl
  have a2 := a.same (Same.word _ (BitVec.ofNat 64 i) (i := 3) (by decide))
  obtain ⟨ok, vars, h3⟩ := blocks_exec (op := op) (i := i) (b := b) (inp := inp) he hl hr rfl hb a2 (get_setVar _ _ _) _ _ _ _ rfl rfl rfl rfl
  exact run_word rfl rfl (fold_slots (op := op) (i := i) (t := t) (inp := inp) (b := b) h.words rfl hb (lo := v64 10) (k := 8 * (b.size / 64))
    (by omega) ok ((vars 11 (by omega) (by omega)).trans a2.v11) ((vars 10 (by omega) (by omega)).trans a2.v10) h3)

end Entry
