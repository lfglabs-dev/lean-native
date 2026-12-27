import Plans.EmitProof
import Entry.FilterProof
import Rules.Boxes

/-!
# One loop for every sum, minimum, maximum, and fold of bits over an array

`mixPlan` has, for every operation of `Mix` and every body `g`, a kernel that joins `g` of all elements to `i`, two
elements at a time if the body has a vector form. It reads the elements as Lean has them, each a word of 8 bytes that holds `2 * v + 1`.
The proof is one for all operations and bodies: the operations may be done in any order. Every CPU has these vectors, so there is no
version for SVE.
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

/-! ## The kernels

64-bit variables: 0 size in bytes, 1 number of the element, 2 as Lean has it, 4 the element and then what the body makes of it, 3 the result
so far, 10 end of the pairs, 5 and 6 the results of the two lanes. Vectors: 0 elements, 1 what the body makes of them, 2 the result so far,
from `first` on the constants. -/

def oneGather (op : Mix) (e : Exp .i64) : Stmt := block [
  .load .i64 2 (.inp 0) (.bin .shl (v64 1) (c64 3)),
  set 4 (lshr (v64 2) 1), set 4 e, set 3 (op.exp (v64 3) (v64 4))]

def gatherK (name : String) (op : Mix) (e : Exp .i64) (i : Nat) : K where
  name := name
  params := [.bytes]
  body := block [set 3 (c64 i), .for_ 1 (c64 0) (lshr (v64 0) 3) (c64 1) (oneGather op e)]
  out := .word .i64 (v64 3)

def twoGather (op : Mix) (r : Pair) : Stmt := block [
  .vload 2 .i64 0 (.inp 0) (.bin .shl (v64 1) (c64 3)),
  .vset 2 .i64 0 (.bin .lshr (.var 0) (.splat (.lit 1#64))),
  .vset 2 .i64 1 r,
  .vset 2 .i64 2 (op.vexp (.var 2) (.var 1))]

/-- `r` is the body on two lanes, where the constants `cs` have registers. -/
def gatherPairs (name : String) (op : Mix) (r : Pair) (e : Exp .i64) (i : Nat) (cs : List Nat) : K where
  name := name
  params := [.bytes]
  body := block [
    set 3 (c64 i),
    set 10 (.bin .shl (lshr (v64 0) 4) (c64 1)),
    hoist 2 .i64 first cs,
    .vset 2 .i64 2 (.splat (.lit (BitVec.ofNat 64 op.unit))),
    .for_ 1 (c64 0) (v64 10) (c64 2) (twoGather op r),
    .lane 2 .i64 5 (.var 2) 0,
    .lane 2 .i64 6 (.var 2) 1,
    set 3 (op.exp (v64 3) (op.exp (v64 5) (v64 6))),
    .for_ 1 (v64 10) (lshr (v64 0) 3) (c64 1) (oneGather op e)]
  out := .word .i64 (v64 3)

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

theorem gather_run {name : String} (he : ∀ env : Env, e.eval env = g (env.get (.i64, 4))) (hb : b.size < 2 ^ 64) :
    (gatherK name op e i).inBounds [.bytes b] = true ∧
      (gatherK name op e i).denote [.bytes b] = .word .i64 (gathered op g i b (b.size / 8)) := by
  have := gather_words (op := op) (i := i) (inp := inputBuf [.bytes b]) (lo := c64 0) (k := 0) he rfl hb (Nat.zero_le _) rfl
    (s := (set 3 (c64 i)).exec (inputBuf [.bytes b]) { vars := [⟨(.i64, 0), BitVec.ofNat 64 b.size⟩] }) ⟨rfl, rfl, rfl⟩
  exact run_word rfl rfl ⟨this.ok, this.v3⟩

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

/-- After `k` pairs. -/
structure Blocks (op : Mix) (g : BitVec 64 → BitVec 64) (i : Nat) (cs : List Nat) (b : ByteArray) (k : Nat) (s : St) : Prop where
  ok : s.ok = true
  v0 : s.vars.get (.i64, 0) = BitVec.ofNat 64 b.size
  v3 : s.vars.get (.i64, 3) = BitVec.ofNat 64 i
  v10 : s.vars.get (.i64, 10) = BitVec.ofNat 64 (2 * (b.size / 16))
  consts : Hoisted 2 .i64 cs s.vars
  sofar : op.den (BitVec.ofNat 64 i) (across op (s.vars.get (.vec 2 .i64, 2))) = gathered op g i b (2 * k)

/-- Variables that the pairs may write. -/
structure Spare (v : Var) : Prop where
  v0 : v ≠ (.i64, 0)
  v3 : v ≠ (.i64, 3)
  v10 : v ≠ (.i64, 10)
  consts : ∀ j, v ≠ (.vec 2 .i64, first + j)

theorem spare_low {j : Nat} (h : j < first) : Spare (.vec 2 .i64, j) :=
  ⟨fun e => Ty.noConfusion (congrArg Prod.fst e), fun e => Ty.noConfusion (congrArg Prod.fst e), fun e => Ty.noConfusion (congrArg Prod.fst e),
    fun k e => by have : j = first + k := congrArg Prod.snd e; omega⟩
theorem spare_word {j : Nat} (h0 : j ≠ 0) (h3 : j ≠ 3) (h10 : j ≠ 10) : Spare (.i64, j) :=
  ⟨fun e => h0 (congrArg Prod.snd e), fun e => h3 (congrArg Prod.snd e), fun e => h10 (congrArg Prod.snd e),
    fun _ e => Ty.noConfusion (congrArg Prod.fst e)⟩

theorem Blocks.keep {cs : List Nat} {k k' : Nat} (h : Blocks op g i cs b k s) {v : Var} (hv : Spare v) (a : v.1.Val)
    (h2 : op.den (BitVec.ofNat 64 i) (across op ((s.setVar v a).vars.get (.vec 2 .i64, 2))) = gathered op g i b (2 * k')) :
    Blocks op g i cs b k' (s.setVar v a) :=
  ⟨h.ok, (get_setVar_ne _ _ hv.v0.symm).trans h.v0, (get_setVar_ne _ _ hv.v3.symm).trans h.v3, (get_setVar_ne _ _ hv.v10.symm).trans h.v10,
    fun j u hu => (get_setVar_ne _ _ (hv.consts j).symm).trans (h.consts j u hu), h2⟩

theorem Blocks.pass {cs : List Nat} {k : Nat} (h : Blocks op g i cs b k s) {v : Var} (hv : Spare v) (a : v.1.Val)
    (h2 : (.vec 2 .i64, 2) ≠ v) : Blocks op g i cs b k (s.setVar v a) :=
  h.keep hv a (by rw [get_setVar_ne _ _ h2]; exact h.sofar)

theorem across_zip (a c : Vector (BitVec 64) 2) : across op (Vector.zipWith op.den a c) = op.den (across op a) (across op c) := by
  simp only [across, Vector.getElem_zipWith]
  generalize a[0] = a0, a[1] = a1, c[0] = c0, c[1] = c1
  ac_rfl

theorem gathered_pair (k : Nat) : gathered op g i b (2 * (k + 1)) =
    op.den (gathered op g i b (2 * k)) (across op (Vector.ofFn fun j : Fin 2 => g (boxedAt b (2 * k + j) >>> 1))) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, gathered_succ, gathered_succ, op.assoc]
  simp only [across, Vector.getElem_ofFn]; rfl

theorem shr1 (x : BitVec 64) : VBin.eval .lshr x 1#64 = x >>> 1 := rfl

theorem twoGather_inv {t : Term 64 .word} {cs : List Nat} {r : Pair} (hr : t.vexp 2 cs (w := .i64) (.var 0) = some r) (h0 : inp 0 = b)
    (hb : b.size < 2 ^ 64) {k : Nat} (hk : k < b.size / 16) (h : Blocks op t.den i cs b k s)
    (h1 : s.vars.get (.i64, 1) = BitVec.ofNat 64 (2 * k)) : Blocks op t.den i cs b (k + 1) ((twoGather op r).exec inp s) := by
  let s1 := s.setVar (.vec 2 .i64, 0) (lanes2 b (2 * k))
  have x1 : (Stmt.vload 2 .i64 0 (.inp 0) (.bin .shl (v64 1) (c64 3))).exec inp s = s1 :=
    vloadTwo_exec h0 (offset h1) (by omega) (by omega) h.ok
  have b1 : Blocks op t.den i cs b k s1 := h.pass (spare_low (by decide)) _ (by decide)
  let f : Fin 2 → BitVec 64 := fun j => boxedAt b (2 * k + j) >>> 1
  let s2 := s1.setVar (.vec 2 .i64, 0) (Vector.ofFn f)
  have x2 : (Stmt.vset 2 .i64 0 (.bin .lshr (.var 0) (.splat (.lit 1#64)))).exec inp s1 = s2 := by
    refine congrArg (s1.setVar (.vec 2 .i64, 0)) ?_
    have ha : (VExp.var 0 : Pair).eval s1.vars = Vector.ofFn fun j : Fin 2 => boxedAt b (2 * k + j) := get_setVar _ _ _
    refine (vbin_ofFn (v := .lshr) ha (splat_eval (w := .i64) 1#64 _)).trans (congrArg Vector.ofFn (funext fun j => ?_))
    exact shr1 _
  have b2 : Blocks op t.den i cs b k s2 := b1.pass (spare_low (by decide)) _ (by decide)
  let s3 := s2.setVar (.vec 2 .i64, 1) (Vector.ofFn fun j => t.den (f j))
  have x3 : (Stmt.vset 2 .i64 1 r).exec inp s2 = s3 :=
    congrArg (s2.setVar (.vec 2 .i64, 1)) (t.vexp_eval b2.consts (e := .var 0) (get_setVar _ _ _) hr)
  have b3 : Blocks op t.den i cs b k s3 := b2.pass (spare_low (by decide)) _ (by decide)
  have : (twoGather op r).exec inp s = s3.setVar (.vec 2 .i64, 2)
      (Vector.zipWith op.den (s3.vars.get (.vec 2 .i64, 2)) (s3.vars.get (.vec 2 .i64, 1))) := by
    show (Stmt.vset 2 .i64 2 _).exec inp ((Stmt.vset 2 .i64 1 r).exec inp ((Stmt.vset ..).exec inp ((Stmt.vload ..).exec inp s))) = _
    rw [x1, x2, x3]
    exact congrArg (s3.setVar (.vec 2 .i64, 2)) (op.vexp_eval (.var 2) (.var 1) s3.vars)
  rw [this]
  refine b3.keep (spare_low (by decide)) _ ?_
  have e1 : s3.vars.get (.vec 2 .i64, 1) = Vector.ofFn fun j => t.den (f j) := get_setVar _ _ _
  refine (congrArg (fun v => op.den (BitVec.ofNat 64 i) (across op v)) (get_setVar _ _ _)).trans ?_
  refine (congrArg (op.den _) (across_zip (s3.vars.get (.vec 2 .i64, 2)) (s3.vars.get (.vec 2 .i64, 1)))).trans ?_
  rw [← op.assoc, gathered_pair]
  exact congr (congrArg op.den b3.sofar) (congrArg (across op) e1)

theorem gather_blocks {t : Term 64 .word} {cs : List Nat} {r : Pair} (hr : t.vexp 2 cs (w := .i64) (.var 0) = some r) (h0 : inp 0 = b)
    (hb : b.size < 2 ^ 64) (h : Blocks op t.den i cs b 0 s) :
    Blocks op t.den i cs b (b.size / 16) ((Stmt.for_ 1 (c64 0) (v64 10) (c64 2) (twoGather op r)).exec inp s) := by
  rw [for_exec (hi := v64 10) (l := 0) (n := b.size / 16) (d := 2) rfl (h.v10.trans (by congr 1; omega)) rfl (by omega) (by omega) h.ok]
  have := loop_inv (f := fun i t => (twoGather op r).exec inp (t.setVar (.i64, 1) (BitVec.ofNat 64 i))) (d := 2)
    (Blocks op t.den i cs b) (b.size / 16) 0 s 0 h fun j u hj hu =>
      twoGather_inv hr h0 hb (by omega) (hu.pass (spare_word (by decide) (by decide) (by decide)) _ (by decide))
        ((get_setVar _ _ _).trans (by congr 1; omega))
  rw [Nat.zero_add] at this
  exact this.pass (spare_word (by decide) (by decide) (by decide)) _ (by decide)

theorem pairs_run {name : String} {t : Term 64 .word} {cs : List Nat} {r : Pair} (he : ∀ env : Env, e.eval env = t.den (env.get (.i64, 4)))
    (hr : t.vexp 2 cs (w := .i64) (.var 0) = some r) (hb : b.size < 2 ^ 64) :
    (gatherPairs name op r e i cs).inBounds [.bytes b] = true ∧
      (gatherPairs name op r e i cs).denote [.bytes b] = .word .i64 (gathered op t.den i b (b.size / 8)) := by
  let inp := inputBuf [.bytes b]
  let s0 : St := { vars := [⟨(.i64, 0), BitVec.ofNat 64 b.size⟩] }
  let s1 := (set 3 (c64 i)).exec inp s0
  let s2 := (set 10 (.bin .shl (lshr (v64 0) 4) (c64 1))).exec inp s1
  have g10 : s2.vars.get (.i64, 10) = BitVec.ofNat 64 (2 * (b.size / 16)) := by
    refine (get_setVar _ _ _).trans ?_
    show (BitVec.ofNat 64 b.size >>> 4) <<< 1 = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  obtain ⟨h1, _, h3, h4⟩ := hoist_exec (inp := inp) (n := 2) (w := .i64) cs first s2
  let s3 := (hoist 2 .i64 first cs).exec inp s2
  have old : ∀ j, s3.vars.get (.i64, j) = s2.vars.get (.i64, j) := fun j => h3 _ fun _ e => Ty.noConfusion (congrArg Prod.fst e)
  let s4 := (Stmt.vset 2 .i64 2 (.splat (.lit (BitVec.ofNat 64 op.unit)))).exec inp s3
  have b4 : Blocks op t.den i cs b 0 s4 := by
    refine ⟨h1, ?_, ?_, ?_, fun j u hu => ?_, ?_⟩
    · exact (get_setVar_ne _ _ (by decide)).trans (old 0)
    · exact (get_setVar_ne _ _ (by decide)).trans (old 3)
    · exact (get_setVar_ne _ _ (by decide)).trans ((old 10).trans g10)
    · exact (get_setVar_ne _ _ ((spare_low (by decide)).consts j).symm).trans (h4 j u hu)
    · have g2 : s4.vars.get (.vec 2 .i64, 2) = Vector.ofFn fun _ => BitVec.ofNat 64 op.unit := (get_setVar _ _ _).trans (splat_eval _ _)
      have u2 : across op (Vector.ofFn fun _ => BitVec.ofNat 64 op.unit) = BitVec.ofNat 64 op.unit := by
        simp only [across, Vector.getElem_ofFn]; exact op.unit_right _
      exact (congrArg (op.den _) ((congrArg (across op) g2).trans u2)).trans (op.unit_right _)
  let s5 := (Stmt.for_ 1 (c64 0) (v64 10) (c64 2) (twoGather op r)).exec inp s4
  have b5 : Blocks op t.den i cs b (b.size / 16) s5 := gather_blocks hr rfl hb b4
  let v := s5.vars.get (.vec 2 .i64, 2)
  let s6 := (Stmt.lane 2 .i64 5 (.var 2) 0).exec inp s5
  let s7 := (Stmt.lane 2 .i64 6 (.var 2) 1).exec inp s6
  have at' : ∀ (v : Vector (BitVec 64) 2) (j : Nat) (hj : j < 2), v.toArray.getD j 0 = v[j] := fun v j hj => by
    rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_eq_getElem hj]; rfl
  have g5 : s7.vars.get (.i64, 5) = v[0] := (get_setVar_ne _ _ (by decide)).trans ((get_setVar _ _ _).trans (at' _ 0 (by decide)))
  have g6 : s7.vars.get (.i64, 6) = v[1] := by
    refine (get_setVar _ _ _).trans ((at' _ 1 (by decide)).trans ?_)
    exact congrArg (fun v : Vector (BitVec 64) 2 => v[1]) (get_setVar_ne (u := (.vec 2 .i64, 2)) s5 _ (by decide))
  have same : ∀ j, j ≠ 5 → j ≠ 6 → s7.vars.get (.i64, j) = s5.vars.get (.i64, j) := fun j h5 h6 =>
    (get_setVar_ne _ _ fun e => h6 (congrArg Prod.snd e)).trans (get_setVar_ne _ _ fun e => h5 (congrArg Prod.snd e))
  let s8 := (set 3 (op.exp (v64 3) (op.exp (v64 5) (v64 6)))).exec inp s7
  have m8 : Gathered op t.den i b (2 * (b.size / 16)) s8 := by
    refine ⟨b5.ok, (get_setVar_ne _ _ (by decide)).trans ((same 0 (by decide) (by decide)).trans b5.v0), (get_setVar _ _ _).trans ?_⟩
    rw [op.exp_eval, op.exp_eval]
    show op.den (s7.vars.get (.i64, 3)) (op.den (s7.vars.get (.i64, 5)) (s7.vars.get (.i64, 6))) = _
    rw [g5, g6, same 3 (by decide) (by decide), b5.v3]
    exact b5.sofar
  have g10 : s8.vars.get (.i64, 10) = BitVec.ofNat 64 (2 * (b.size / 16)) :=
    (get_setVar_ne _ _ (by decide)).trans ((same 10 (by decide) (by decide)).trans b5.v10)
  have last := gather_words (e := e) (b := b) he (inp := inp) rfl hb (lo := v64 10) (by omega) g10 m8
  exact run_word (u := (Stmt.for_ 1 (v64 10) (lshr (v64 0) 3) (c64 1) (oneGather op e)).exec inp s8) rfl rfl ⟨last.ok, last.v3⟩

/-! ## The plan and its rule -/

/-- The kernel for the term `t` on the elements: in pairs with the constants `cs` in registers, or one element at a time. -/
def gatherKernel (name : String) (op : Mix) (t : Term 64 .word) (i : Nat) : Option (List Nat) → Option K
  | some cs => (t.vexp 2 cs (w := .i64) (.var 0)).map fun r => gatherPairs name op r (t.flat (v64 4)) i cs
  | none => some (gatherK name op (t.flat (v64 4)) i)

theorem gatherKernel_run {name : String} {t : Term 64 .word} {cs : Option (List Nat)} {k : K} (h : gatherKernel name op t i cs = some k) :
    k.params = [.bytes] ∧ k.out = .word .i64 (v64 3) ∧ ∀ {b : ByteArray}, b.size < 2 ^ 64 → k.inBounds [.bytes b] = true ∧
      k.denote [.bytes b] = .word .i64 (gathered op t.den i b (b.size / 8)) := by
  have he : ∀ env : Env, (t.flat (v64 4)).eval env = t.den (env.get (.i64, 4)) := fun env => Term.flat_eval env (v64 4) t
  cases cs with
  | none => cases h; exact ⟨rfl, rfl, gather_run he⟩
  | some cs =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨rfl, rfl, fun hb => ?_⟩
    exact pairs_run (name := name) (op := op) (i := i) he hr hb

def gatherPlan (name : String) (op : Mix) (t : Term 64 .word) (i : Nat) (cs : Option (List Nat)) : Option Plan :=
  (gatherKernel name op t i cs).map fun base => { name, guard := [], base }

/-- **The code of every accepted plan does what its kernel says.** -/
theorem gather_fits {name : String} {t : Term 64 .word} {cs : Option (List Nat)} {p : Plan} (hp : gatherPlan name op t i cs = some p)
    {f k : ArmLower.Found} {bytes : List (BitVec 8)} (h : check p f k bytes = true) : Fits p.task bytes := by
  obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.1 hp
  have bounds : ∀ {xs}, Typed K.params xs → Guard.holds [] xs = true → K.inBounds xs = true := fun ty _ => by
    rw [(gatherKernel_run hK).1] at ty
    obtain ⟨b, rfl, hb⟩ := typed_bytes ty
    exact ((gatherKernel_run hK).2.2 hb).1
  exact check_fits (r := { name, guard := [], base := K, bounds, same := fun _ e => by cases e }) h

/-! ## On the elements of a Lean array -/

/-- The passes for a body on elements of `n` bits with a result of `m` bits. With vectors products have a mask if the upper bits do not matter: a
lane has the lower half of a product only. -/
def gatherPasses (n m : Nat) (op : Mix) (vectors : Bool) : List (Term 64 .word → Term 64 .word) :=
  [Term.simp, Term.thin (2 ^ n - 1)] ++ if vectors then [Term.noShl, Term.lowMul (op != .add || decide (32 < m))] else []

/-- The body for elements of `n` bits and results of `m` bits. -/
def gatherTerm {m : Nat} (n : Nat) (op : Mix) (g : Term m .word) (vectors : Bool) : Term 64 .word :=
  Term.passes (gatherPasses n m op vectors) (g.simp.widen 64 (op != .add))

/-- What a loop of a program starts from. -/
def Mix.start (op : Mix) (m i : Nat) : Nat := if op = .add then i else i % 2 ^ m

/-- The function of a program that the loop is for. -/
def mixed {α β : Type} {n m : Nat} [Word α n] [Word β m] (op : Mix) (g : Term m .word) (i : Nat) (xs : Array α) : β :=
  match op with
  | .add => total g i xs
  | .join op => joined op g i xs

section
variable {α β : Type} {n m : Nat} [Word α n] [Word β m]

theorem gatherTerm_eq (op : Mix) (g : Term m .word) (v : Bool) : gatherTerm n op g v =
    let t := foldTerm n (g.simp.widen 64 (op != .add))
    if v then t.noShl.lowMul (op != .add || decide (32 < m)) else t := by cases v <;> rfl

theorem gatherTerm_low (hm : m ≤ 64) (g : Term m .word) (v : Bool) (x : BitVec 64) :
    ((gatherTerm n .add g v).den x).setWidth m = ((foldTerm n (g.simp.widen 64 false)).den x).setWidth m := by
  cases v with
  | false => rfl
  | true =>
    by_cases h : 32 < m
    · have : gatherTerm n .add g true = (foldTerm n (g.simp.widen 64 false)).noShl.lowMul true := by simp [gatherTerm_eq, h]
      rw [this]
      have l : _ = _ := Term.lowMul_den x true (foldTerm n (g.simp.widen 64 false)).noShl
      rw [l, Term.noShl_den]
    · have : gatherTerm n .add g true = (foldTerm n (g.simp.widen 64 false)).noShl.lowMul false := by simp [gatherTerm_eq, h]
      rw [this]
      have l : BitVec.setWidth 32 _ = BitVec.setWidth 32 _ := Term.lowMul_den x false (foldTerm n (g.simp.widen 64 false)).noShl
      rw [Term.noShl_den] at l
      have := congrArg (BitVec.setWidth m) l
      rwa [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_setWidth_of_le _ (by omega)] at this

theorem gatherTerm_exact (op : Join) (g : Term m .word) (v : Bool) :
    (gatherTerm n (.join op) g v).den = (foldTerm n (g.simp.widen 64 true)).den := by
  funext x
  cases v with
  | false => rfl
  | true =>
    have : gatherTerm n (.join op) g true = (foldTerm n (g.simp.widen 64 true)).noShl.lowMul true := by
      have e : (Mix.join op != .add) = true := rfl
      simp only [gatherTerm_eq, e, Bool.true_or, ite_true]
    rw [this]
    have l : _ = _ := Term.lowMul_den x true (foldTerm n (g.simp.widen 64 true)).noShl
    rw [l, Term.noShl_den]

theorem gathered_low (hm : m ≤ 64) {f g : BitVec 64 → BitVec 64} (h : ∀ x, (f x).setWidth m = (g x).setWidth m) (i : Nat) (b : ByteArray)
    (k : Nat) : (gathered .add f i b k).setWidth m = (summed g b k + BitVec.ofNat 64 i).setWidth m := by
  induction k with
  | zero => exact congrArg (BitVec.setWidth m) (BitVec.zero_add _).symm
  | succ k ih =>
    rw [gathered_succ, summed, List.range_succ, List.foldl_append]
    show (gathered .add f i b k + f _).setWidth m = (summed g b k + g _ + _).setWidth m
    rw [BitVec.setWidth_add _ _ hm, ih, h, ← BitVec.setWidth_add _ _ hm]
    congr 1; ac_rfl

/-- **The low bits of the kernel's word are the result.** -/
theorem gathered_mixed (op : Mix) (hn : n ≤ 32) (nm : n ≤ m) (hm : m ≤ 64) (h0 : 0 < m) (g : Term m .word) (i : Nat) (v : Bool)
    (xs : Array α) : (gathered op (gatherTerm n op g v).den (op.start m i) (boxed xs) xs.size).setWidth m = Word.bits (mixed op g i xs : β) := by
  cases op with
  | add =>
    refine (gathered_low hm (gatherTerm_low hm g v) i _ _).trans ((summed_total (β := β) hn nm hm h0 g.simp i xs).trans ?_)
    show Word.bits (total g.simp i xs : β) = Word.bits (total g i xs : β)
    simp only [total, Term.simp_den]
  | join op =>
    have e : gathered (.join op) (gatherTerm n (.join op) g v).den ((Mix.join op).start m i) (boxed xs) xs.size =
        met op (foldTerm n (g.simp.widen 64 true)).den (i % 2 ^ m) (boxed xs) xs.size := by
      rw [gatherTerm_exact, show (Mix.join op).start m i = i % 2 ^ m from ite_eq_right nofun]; rfl
    rw [e, met_joined (β := β) op hn nm hm h0 g.simp i xs]
    refine ((again hm).trans (BitVec.setWidth_eq _)).trans ?_
    show Word.bits (joined op g.simp i xs : β) = Word.bits (joined op g i xs : β)
    simp only [joined, Term.simp_den]

end

/-- The plan for `total g i` or `joined op g i` with elements of `n` bits and a result of `m` bits. There is none for sizes that
`gathered_mixed` does not cover: a result with fewer bits than the elements would come from their low bits only. -/
def mixPlan {m : Nat} (name : String) (n : Nat) (op : Mix) (g : Term m .word) (i : Nat) (cs : Option (List Nat)) : Option Plan :=
  if n ≤ 32 ∧ n ≤ m ∧ m ≤ 64 ∧ 0 < m then gatherPlan name op (gatherTerm n op g cs.isSome) (op.start m i) cs else none

theorem mixPlan_some {m : Nat} {name : String} {n : Nat} {op : Mix} {g : Term m .word} {i : Nat} {cs : Option (List Nat)} {p : Plan}
    (hp : mixPlan name n op g i cs = some p) :
    (n ≤ 32 ∧ n ≤ m ∧ m ≤ 64 ∧ 0 < m) ∧ gatherPlan name op (gatherTerm n op g cs.isSome) (op.start m i) cs = some p := by
  unfold mixPlan at hp
  split at hp
  · exact ⟨‹_›, hp⟩
  · cases hp

end Entry
