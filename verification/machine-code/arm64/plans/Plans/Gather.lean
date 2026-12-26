import Plans.EmitProof
import Entry.FilterProof
import Rules.Boxes

/-!
# The operations of a fold over an array, and the loop for one element

A kernel of `mixPlan` joins `g` of all elements to `i`, for every operation of `Mix` and every body `g`. It reads the elements as Lean has
them, each a word of 8 bytes that holds `2 * v + 1`. The operations may be done in any order. Every CPU has the vectors that a fold uses, so
there is no version for SVE.
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop Loops

/-! ## The operations -/

inductive Mix where
  | add
  | join (op : Join)
  deriving Repr, DecidableEq

namespace Mix

def den {n : Nat} : Mix → BitVec n → BitVec n → BitVec n
  | .add, a, b => a + b
  | .join op, a, b => op.den a b

/-- The word that changes nothing. -/
def unit : Mix → Nat
  | .add => 0
  | .join op => op.unit 64

def exp : Mix → Exp .i64 → Exp .i64 → Exp .i64
  | .add, a, b => .bin .add a b
  | .join op, a, b => op.exp a b

/-- Lane by lane. The minimum and the maximum are a comparison and a choice: there is no operation for them on lanes of 64 bits. -/
def vexp : Mix → Pair → Pair → Pair
  | .add, a, b => .bin .add a b
  | .join .xor, a, b => .bin .xor a b
  | .join .and, a, b => .bin .and_ a b
  | .join .or, a, b => .bin .or_ a b
  | .join .min, a, b => .sel .ult a b a b
  | .join .max, a, b => .sel .ult a b b a

variable {n : Nat} (op : Mix)

theorem comm (a b : BitVec n) : op.den a b = op.den b a := by
  cases op with
  | add => exact BitVec.add_comm _ _
  | join op => exact op.comm _ _

theorem assoc (a b c : BitVec n) : op.den (op.den a b) c = op.den a (op.den b c) := by
  cases op with
  | add => exact BitVec.add_assoc _ _ _
  | join op => exact op.assoc _ _ _

instance : Std.Commutative (op.den (n := n)) := ⟨op.comm⟩
instance : Std.Associative (op.den (n := n)) := ⟨op.assoc⟩

theorem unit_right (a : BitVec 64) : op.den a (BitVec.ofNat 64 op.unit) = a := by
  cases op with
  | add => exact BitVec.add_zero _
  | join op => exact op.unit_right _

theorem exp_eval (a b : Exp .i64) (env : Env) : (op.exp a b).eval env = op.den (a.eval env) (b.eval env) := by
  cases op with
  | add => rfl
  | join op => exact op.exp_eval _ _ _

theorem vexp_eval (a b : Pair) (env : Env) : (op.vexp a b).eval env = Vector.zipWith op.den (a.eval env) (b.eval env) := by
  cases op with
  | add => rfl
  | join op =>
    cases op with
    | xor | and | or => rfl
    | min | max =>
      apply Vector.ext
      intro j hj
      rw [Vector.getElem_zipWith]
      exact Vector.getElem_ofFn _

end Mix

/-! ## The loop for one element

64-bit variables: 0 size in bytes, 1 number of the element, 2 as Lean has it, 4 the element and then what the body makes of it, 3 the result
so far. It does what the rounds of `Rounds.lean` and `WordRounds.lean` leave. -/

def oneGather (op : Mix) (e : Exp .i64) : Stmt := block [
  .load .i64 2 (.inp 0) (.bin .shl (v64 1) (c64 3)),
  set 4 (lshr (v64 2) 1), set 4 e, set 3 (op.exp (v64 3) (v64 4))]

/-! ## What they compute -/

/-- The result after `k` elements. -/
def gathered (op : Mix) (g : BitVec 64 → BitVec 64) (i : Nat) (b : ByteArray) (k : Nat) : BitVec 64 :=
  (List.range k).foldl (fun a j => op.den a (g (boxedAt b j >>> 1))) (BitVec.ofNat 64 i)

variable {op : Mix} {g : BitVec 64 → BitVec 64} {i : Nat} {b : ByteArray} {inp : Nat → ByteArray} {s : St} {e : Exp .i64}

theorem gathered_succ (k : Nat) : gathered op g i b (k + 1) = op.den (gathered op g i b k) (g (boxedAt b k >>> 1)) := by
  rw [gathered, List.range_succ, List.foldl_append]; rfl

structure Gathered (op : Mix) (g : BitVec 64 → BitVec 64) (i : Nat) (b : ByteArray) (k : Nat) (s : St) : Prop where
  ok : s.ok = true
  v0 : s.vars.get (.i64, 0) = BitVec.ofNat 64 b.size
  v3 : s.vars.get (.i64, 3) = gathered op g i b k

theorem oneGather_inv (he : ∀ env : Env, e.eval env = g (env.get (.i64, 4))) (h0 : inp 0 = b) (hb : b.size < 2 ^ 64) {k : Nat}
    (hk : k < b.size / 8) (h : Gathered op g i b k s) (h1 : s.vars.get (.i64, 1) = BitVec.ofNat 64 k) :
    Gathered op g i b (k + 1) ((oneGather op e).exec inp s) := by
  have ho := offset h1
  let s1 := (Stmt.load .i64 2 (.inp 0) (.bin .shl (v64 1) (c64 3))).exec inp s
  have ok : s1.ok = true := load64_ok (x := 2) h0 ho hk hb h.ok
  have g2 : s1.vars.get (.i64, 2) = boxedAt b k := by
    refine (Env.get_set_same _ _ _).trans ?_
    rw [at_ ho (by omega)]; exact congrArg (fun c => BitVec.ofNat 64 (readLE c (8 * k) 8)) h0
  have g3 : s1.vars.get (.i64, 3) = gathered op g i b k := (Env.get_set_ne _ _ (by decide)).trans h.v3
  have g0 : s1.vars.get (.i64, 0) = BitVec.ofNat 64 b.size := (Env.get_set_ne _ _ (by decide)).trans h.v0
  let s2 := s1.setVar (.i64, 4) (boxedAt b k >>> 1)
  have x2 : (set 4 (lshr (v64 2) 1)).exec inp s1 = s2 := by
    show s1.setVar (.i64, 4) ((show BitVec 64 from s1.vars.get (.i64, 2)) >>> 1) = _
    rw [g2]
  let s3 := s2.setVar (.i64, 4) (g (boxedAt b k >>> 1))
  have x3 : (set 4 e).exec inp s2 = s3 := by
    show s2.setVar (.i64, 4) (e.eval s2.vars) = _
    rw [he]; exact congrArg (fun a => s2.setVar (.i64, 4) (g a)) (get_setVar _ _ _)
  have keep : ∀ v : Var, v ≠ (.i64, 4) → s3.vars.get v = s1.vars.get v := fun v hv => (get_setVar_ne _ _ hv).trans (get_setVar_ne _ _ hv)
  have : (oneGather op e).exec inp s = s3.setVar (.i64, 3) (gathered op g i b (k + 1)) := by
    show (set 3 (op.exp (v64 3) (v64 4))).exec inp ((set 4 e).exec inp ((set 4 (lshr (v64 2) 1)).exec inp s1)) = _
    rw [x2, x3, gathered_succ]
    show s3.setVar (.i64, 3) ((op.exp (v64 3) (v64 4)).eval s3.vars) = _
    rw [op.exp_eval]
    show s3.setVar (.i64, 3) (op.den (s3.vars.get (.i64, 3)) (s3.vars.get (.i64, 4))) = _
    have g4 : s3.vars.get (.i64, 4) = g (boxedAt b k >>> 1) := get_setVar _ _ _
    rw [show s3.vars.get (.i64, 3) = gathered op g i b k from (keep _ (by decide)).trans g3, g4]; rfl
  rw [this]
  exact ⟨ok, (get_setVar_ne _ _ (by decide)).trans ((keep _ (by decide)).trans g0), get_setVar _ _ _⟩

/-- The loop over the elements from `k` on. -/
theorem gather_words (he : ∀ env : Env, e.eval env = g (env.get (.i64, 4))) (h0 : inp 0 = b) (hb : b.size < 2 ^ 64) {lo : Exp .i64} {k : Nat}
    (hk : k ≤ b.size / 8) (hlo : lo.eval s.vars = BitVec.ofNat 64 k) (h : Gathered op g i b k s) :
    Gathered op g i b (b.size / 8) ((Stmt.for_ 1 lo (lshr (v64 0) 3) (c64 1) (oneGather op e)).exec inp s) := by
  rw [for_exec (l := k) (n := b.size / 8 - k) (d := 1) hlo ((count8 hb h.v0).trans (by congr 1; omega)) rfl (by omega) (by omega) h.ok]
  have := loop_inv (f := fun i t => (oneGather op e).exec inp (t.setVar (.i64, 1) (BitVec.ofNat 64 i))) (d := 1) (Gathered op g i b)
    (b.size / 8 - k) k s k h fun j t hj ht =>
      oneGather_inv he h0 hb (by omega) ⟨ht.ok, (get_setVar_ne _ _ (by decide)).trans ht.v0, (get_setVar_ne _ _ (by decide)).trans ht.v3⟩
        ((get_setVar _ _ _).trans (by congr 1; omega))
  rw [show k + (b.size / 8 - k) = b.size / 8 by omega] at this
  exact ⟨this.ok, (get_setVar_ne _ _ (by decide)).trans this.v0, (get_setVar_ne _ _ (by decide)).trans this.v3⟩

/-! ## Two at a time -/

def lanes2 (b : ByteArray) (o : Nat) : Vector (BitVec 64) 2 := Vector.ofFn fun j => boxedAt b (o + j)

theorem vloadTwo_exec {x j o : Nat} {off : Exp .i64} (h0 : inp j = b) (ho : off.eval s.vars = BitVec.ofNat 64 (8 * o))
    (hs : 8 * o + 16 ≤ b.size) (hl : 8 * o < 2 ^ 64) (hk : s.ok = true) :
    (Stmt.vload 2 .i64 x (.inp j) off).exec inp s = s.setVar (.vec 2 .i64, x) (lanes2 b o) := by
  have : s.need (decide ((off.eval s.vars).toNat + 2 * 8 ≤ b.size) && laneOk 2 .i64) = s := by
    rw [at_ ho hl, decide_eq_true hs, show laneOk 2 .i64 = true from by decide]
    cases s; simp only [St.need, Bool.and_true]
  show (s.need (decide ((off.eval s.vars).toNat + 2 * 8 ≤ (inp j).size) && laneOk 2 .i64)).setVar (.vec 2 .i64, x)
    (Vector.ofFn fun i : Fin 2 => BitVec.ofNat 64 (readLE (inp j) ((off.eval s.vars).toNat + i * 8) 8)) = _
  rw [h0, this, at_ ho hl]
  refine congrArg (s.setVar (.vec 2 .i64, x)) (congrArg Vector.ofFn (funext fun i => ?_))
  rw [boxedAt, Nat.mul_add, Nat.mul_comm i.val 8]

/-- The two lanes together. -/
def across (op : Mix) (v : Vector (BitVec 64) 2) : BitVec 64 := op.den v[0] v[1]

theorem across_zip (a c : Vector (BitVec 64) 2) : across op (Vector.zipWith op.den a c) = op.den (across op a) (across op c) := by
  simp only [across, Vector.getElem_zipWith]
  generalize a[0] = a0, a[1] = a1, c[0] = c0, c[1] = c1
  ac_rfl

end Entry
