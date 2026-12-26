import LeanNative.Transform.Replace.Kernel

/-! # Sums over the numbers below a word

`U` is the syntax of one turn of a loop over `i < n.toNat` with a `UInt64` accumulator, as the source writes it.
`U.split` finds the term of the sum: if it gives `e`, then the turn adds `e` to the accumulator, on every path, and `e`
does not depend on the accumulator. This is all that the threads need, `e` may be any function of `i` and `n`.
The theorems are in `Proofs/Par/Sum`. -/

namespace ThreadRules
open LeanNative.Replace (Exp Op Cmp)

/-- The conditions of `if`. `beq` and `bne` are the tests with a `Bool` result, `eq` and `ne` the propositions. -/
inductive Cnd where | eq | ne | beq | bne | lt | le
  deriving DecidableEq, Repr

def Cnd.eval : Cnd → UInt64 → UInt64 → Bool
  | .eq, a, b | .beq, a, b => a == b
  | .ne, a, b | .bne, a, b => !(a == b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)

/-- `n`: the parameter; `shl`, `shr`: by a literal. -/
inductive U where
  | acc
  | idx
  | n
  | lit (k : Nat)
  | bin (op : Op) (a b : U)
  | shl (a : U) (k : Nat)
  | shr (a : U) (k : Nat)
  | ite (c : Cnd) (a b t e : U)

/-- Meaning, given the parameter, the index and the accumulator. -/
def U.val (n i acc : UInt64) : U → UInt64
  | .acc => acc
  | .idx => i
  | .n => n
  | .lit k => UInt64.ofNat k
  | .bin op a b => op.eval (a.val n i acc) (b.val n i acc)
  | .shl a k => a.val n i acc <<< UInt64.ofNat k
  | .shr a k => a.val n i acc >>> UInt64.ofNat k
  | .ite c a b t e => if c.eval (a.val n i acc) (b.val n i acc) then t.val n i acc else e.val n i acc

/-- The value as a word expression of the loop language. -/
def U.exp : U → Exp
  | .acc => .acc
  | .idx => .idx
  | .n => .param 0
  | .lit k => .lit k
  | .bin op a b => .bin op a.exp b.exp
  | .shl a k => .bin .mul a.exp (.lit (2 ^ (k % 64)))
  | .shr a k => .bin .div a.exp (.lit (2 ^ (k % 64)))
  | .ite c a b t e => match c with
    | .eq | .beq => .ite .eq a.exp b.exp t.exp e.exp
    | .ne | .bne => .ite .eq a.exp b.exp e.exp t.exp
    | .lt => .ite .lt a.exp b.exp t.exp e.exp
    | .le => .ite .le a.exp b.exp t.exp e.exp

/-- The accumulator does not occur. -/
def U.free : U → Bool
  | .acc => false
  | .idx | .n | .lit _ => true
  | .bin _ a b => a.free && b.free
  | .shl a _ | .shr a _ => a.free
  | .ite _ a b t e => a.free && b.free && t.free && e.free

/-- `a + b` without a 0 that `split` made. -/
def U.plus : U → U → U
  | .lit 0, b => b
  | a, b => .bin .add a b

/-- `some e`: the value is `acc + e`. -/
def U.split : U → Option U
  | .acc => some (.lit 0)
  | .bin .add a b =>
    if b.free then a.split.map (·.plus b) else if a.free then b.split.map (·.plus a) else none
  | .bin .sub a b => if b.free then a.split.map (.bin .sub · b) else none
  | .ite c a b t e => if a.free && b.free then do return .ite c a b (← t.split) (← e.split) else none
  | _ => none

/-- One turn of a `for` loop: `if`s whose branches go on with a new accumulator. -/
inductive Turn where
  | yield (u : U)
  | ite (c : Cnd) (a b : U) (t e : Turn)

def Turn.u : Turn → U
  | .yield u => u
  | .ite c a b t e => .ite c a b t.u e.u

/-- The loops of the library that are read. -/
inductive Loop where
  /-- `n.toNat.fold (fun i _ acc => u) 0` -/
  | fold (u : U)
  /-- `(List.range n.toNat).foldl (fun acc i => u) 0` -/
  | range (u : U)
  /-- `for i in [0:n.toNat] do` with one variable that starts at 0 and is the result -/
  | forIn (t : Turn)

def Loop.turn : Loop → U
  | .fold u | .range u => u
  | .forIn t => t.u

/-- The term of the sum, a word expression without the accumulator. -/
def Loop.term? (l : Loop) : Option Exp := l.turn.split.map U.exp

end ThreadRules
