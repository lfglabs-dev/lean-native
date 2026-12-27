import Rules.Fold
import Rules.Join

/-!
# The operations of a fold as expressions of a kernel, and what a loop over an array makes of them
-/

namespace Entry

open LeanNative.Backend.TargetIR LeanNative.Loop Loops

def Join.exp : Join → Exp .i64 → Exp .i64 → Exp .i64
  | .xor, a, b => .bin .xor a b
  | .and, a, b => .bin .and_ a b
  | .or, a, b => .bin .or_ a b
  | .min, a, b => .sel (.cmp .ult a b) a b
  | .max, a, b => .sel (.cmp .ult a b) b a

theorem Join.exp_eval (op : Join) (a b : Exp .i64) (env : Env) : (op.exp a b).eval env = op.den (a.eval env) (b.eval env) := by
  cases op with
  | xor | and | or => rfl
  | min | max => exact sel_eval rfl

/-- The addition too: the operations of a fold that may be done in any order. -/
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

end Mix

/-- The result after `k` elements. -/
def met (op : Join) (g : BitVec 64 → BitVec 64) (i : Nat) (b : ByteArray) (k : Nat) : BitVec 64 :=
  (List.range k).foldl (fun a j => op.den a (g (boxedAt b j >>> 1))) (BitVec.ofNat 64 i)

variable {op : Join} {g : BitVec 64 → BitVec 64} {i : Nat} {b : ByteArray} {inp : Nat → ByteArray} {s : St}

theorem offset {k : Nat} (h1 : s.vars.get (.i64, 1) = BitVec.ofNat 64 k) : (Exp.bin .shl (v64 1) (c64 3)).eval s.vars = BitVec.ofNat 64 (8 * k) := by
  show (show BitVec 64 from s.vars.get (.i64, 1)) <<< 3 = _
  rw [h1]; exact shift3 k

theorem count8 (hb : b.size < 2 ^ 64) (h : s.vars.get (.i64, 0) = BitVec.ofNat 64 b.size) :
    (lshr (v64 0) 3).eval s.vars = BitVec.ofNat 64 (b.size / 8) := by
  show (show BitVec 64 from s.vars.get (.i64, 0)) >>> 3 = _
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem run_word {k : K} {x : Exp .i64} {xs : List Arg} {u : St} {r : BitVec 64} (ho : k.out = .word .i64 x)
    (hr : k.run xs = u) (hu : u.ok = true ∧ x.eval u.vars = r) : k.inBounds xs = true ∧ k.denote xs = .word .i64 r := by
  refine ⟨(congrArg St.ok hr).trans hu.1, ?_⟩
  rw [K.denote, ho, hr, ← hu.2]

end Entry
