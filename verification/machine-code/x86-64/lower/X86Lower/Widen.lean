import LeanNative.Roadmap.Loop.Lang

/-!
# Loops with many rounds at a time

`widen` maps a program without vectors to one that runs its innermost loops over 64-bit words with vectors of eight
lanes, one or more vectors for each variable: lane `l` of copy `c` is round `x + 8 * c + l`. A loop is taken if its step
is 1, its body is a straight line of assignments and loads `src[x]`, and each variable of the body is either set before
it is read or only added to. After the loop with all copies comes one with a single vector for each variable, then one step
for up to seven rounds that are left. The last round stays as it is, so every variable gets its last value there.
`WidenProof.lean` proves that the meaning is kept, for any choice of `Plan`.
-/

namespace X86Lower.Wide

open LeanNative.Loop LeanNative.Backend.TargetIR

abbrev V8 := VExp 8 .i64

def lit (n : Nat) : Exp .i64 := .lit (w := .i64) (BitVec.ofNat 64 n)

/-- A word with one value during the loop. -/
inductive Leaf
  | lit (v : BitVec 64)
  | var (i : Nat)
  deriving DecidableEq

def Leaf.exp : Leaf → Exp .i64
  | .lit v => .lit (w := .i64) v
  | .var i => .var i

/-- What the search chooses for a loop. -/
structure Plan where
  /-- There are `2 ^ log` copies of the body. -/
  log : Nat
  /-- Variables that the body only adds to. -/
  sums : List Nat
  /-- Words that get a vector register before the loop. -/
  pool : List Leaf
  /-- Copy `c` of variable `y` is vector variable `y + c * base`. After eight copies, the most there can be, there is one
  for each word of `pool`, then one for 0, 1, .., 7. -/
  base : Nat

variable (p : Plan) (W : List Nat) (x : Nat)

abbrev Plan.copies : Nat := 2 ^ p.log
def Plan.at (c y : Nat) : Nat := y + c * p.base
def Plan.words : Nat := 8 * p.base
def Plan.iota : Nat := p.words + p.pool.length
/-- The same with one copy. -/
abbrev Plan.one : Plan := { p with log := 0 }

/-- The word variables of width i64 that a straight line of code sets. -/
def sets : Stmt → List Nat
  | .seq a b => sets a ++ sets b
  | .set .i64 y _ | .load .i64 y _ _ => [y]
  | _ => []

def leaf (l : Leaf) : V8 := if l ∈ p.pool then .var (p.words + p.pool.idxOf l) else .splat l.exp

def lanewise : BinOp → Option VBin
  | .add => some .add | .sub => some .sub | .mul => some .mul
  | .and_ => some .and_ | .or_ => some .or_ | .xor => some .xor
  | _ => none

def shifts : BinOp → Option VBin
  | .shl => some .shl | .lshr => some .lshr | .ashr => some .ashr
  | _ => none

/-- Can `e` be computed lane by lane? `W`: the variables that change in a round. `D`: those of them that are set. -/
def okE (D : List Nat) : {w : IntWidth} → Exp w → Bool
  | .i64, .lit _ => true
  | .i64, .var y => decide (y ∈ D ∨ y ∉ W)
  | .i64, .bin op a b =>
    okE D a && match shifts op, b with
      | some _, .lit _ => true
      | _, b => (lanewise op).isSome && okE D b
  | .i64, .sel (.cmp (w := .i64) _ a b) t e => okE D a && okE D b && okE D t && okE D e
  | _, _ => false

/-- `e` in the lanes of copy `c`. -/
def exp (c : Nat) : {w : IntWidth} → Exp w → V8
  | .i64, .lit v => leaf p (.lit v)
  | .i64, .var y => if y ∈ W then .var (p.at c y) else leaf p (.var y)
  | .i64, .bin op a b =>
    match shifts op, b with
    | some op, .lit v => .bin op (exp c a) (.splat (.lit (w := .i64) v))
    | _, b => .bin ((lanewise op).getD .add) (exp c a) (exp c b)
  | .i64, .sel (.cmp (w := .i64) op a b) t e => .sel op (exp c a) (exp c b) (exp c t) (exp c e)
  | _, _ => .splat (lit 0)

def block : List Stmt → Stmt
  | [] => .skip
  | s :: ss => .seq s (block ss)

/-- One statement for each copy. -/
def each (f : Nat → Stmt) : Stmt := block ((List.range p.copies).map f)

/-- The variables set after `s`, if `D` are set before it and it can be computed lane by lane. -/
def okS : Stmt → List Nat → Option (List Nat)
  | .skip, D => some D
  | .seq a b, D => (okS a D).bind (okS b)
  | .set .i64 y e, D =>
    if y ∈ p.sums then
      match e with
      | .bin .add (.var z) e => if z = y ∧ okE W D e then some D else none
      | _ => none
    else if okE W D e then some (y :: D) else none
  | .load .i64 y _ (.bin .shl (.var z) (.lit c)), D =>
    if y ∉ p.sums ∧ z = x ∧ c.toNat = 3 then some (y :: D) else none
  | _, _ => none

/-- `s` in all lanes. -/
def wide : Stmt → Stmt
  | .seq a b => .seq (wide a) (wide b)
  | .set .i64 y e =>
    if y ∈ p.sums then
      match e with
      | .bin .add _ e => each p fun c => .vset 8 .i64 (p.at c y) (.bin .add (.var (p.at c y)) (exp p W c e))
      | _ => .skip
    else each p fun c => .vset 8 .i64 (p.at c y) (exp p W c e)
  | .load .i64 y src _ => each p fun c =>
    .vload 8 .i64 (p.at c y) src (.bin .shl (.bin .add (.var x) (lit (8 * c))) (lit 3))
  | _ => .skip

/-- The lanes from lane `n` on, first of `a`, then of `b`. -/
def window (n : Nat) (a b : V8) : V8 := .shuffle ((List.range 8).map (· + n)) a b

/-- 0, 1, .., 7 in vector variable `i`: lane `l` begins with 1 if `l` is not 0, then adds the lanes 1, 2 and 4 before. -/
def count (i : Nat) : Stmt :=
  let up (n : Nat) : Stmt := .vset 8 .i64 i (.bin .add (.var i) (window (8 - n) (.splat (lit 0)) (.var i)))
  .seq (.vset 8 .i64 i (window 7 (.splat (lit 0)) (.splat (lit 1)))) (.seq (up 1) (.seq (up 2) (up 4)))

/-- The words `ls` in the vector variables from `n` on. -/
def fill : Nat → List Leaf → Stmt
  | _, [] => .skip
  | n, l :: ls => .seq (.vset 8 .i64 n (.splat l.exp)) (fill (n + 1) ls)

/-- Before the loop. -/
def pre : Stmt :=
  .seq (fill p.words p.pool) (.seq (count p.iota)
    (block (p.sums.map fun a => each p fun c => .vset 8 .i64 (p.at c a) (.splat (lit 0)))))

/-- The numbers of the rounds. -/
def counters : Stmt :=
  each p fun c => .vset 8 .i64 (p.at c x) (.bin .add (.splat (.bin .add (.var x) (lit (8 * c)))) (.var p.iota))

/-- Add all copies of variable `a` to copy 0. -/
def fold (a : Nat) : Stmt :=
  block ((List.range (p.copies - 1)).map fun c => .vset 8 .i64 a (.bin .add (.var a) (.var (p.at (c + 1) a))))

/-- Add all lanes of variable `a` to word `a`. -/
def total (a : Nat) : Stmt :=
  let turn (n : Nat) : Stmt := .vset 8 .i64 a (.bin .add (.var a) (window n (.var a) (.var a)))
  .seq (turn 4) (.seq (turn 2) (.seq (turn 1) (.lane 8 .i64 a (.bin .add (.var a) (.splat (.var a))) 0)))

/-- The word variables of an expression. -/
def reads : {w : IntWidth} → Exp w → List Nat
  | _, .lit _ => []
  | _, .var i => [i]
  | _, .bin _ a b | _, .cmp _ a b => reads a ++ reads b
  | _, .sel c a b => reads c ++ (reads a ++ reads b)
  | _, .conv _ _ a | _, .popcount a => reads a

/-- The last round. -/
def last (hi : Exp .i64) : Exp .i64 := .bin .sub hi (lit 1)

/-- The rounds between the loop with vectors and the last round. -/
def odd (lo hi : Exp .i64) : Exp .i64 := .bin .and_ (.bin .sub (last hi) lo) (lit (2 ^ (3 + p.log) - 1))

/-- Where the loop with vectors ends: at least one round is left. -/
def middle (lo hi : Exp .i64) : Exp .i64 := .bin .sub (last hi) (odd p lo hi)

/-- A loop gets vectors if it has more rounds than this, at least 8. The number is measured, and one for all loops. -/
def least : Nat := 16

/-- There are more than `least` rounds, and `8 * hi` does not wrap. One comparison is enough if `lo` is known. -/
def long (lo hi : Exp .i64) : Exp .i1 :=
  let all := .bin .and_ (.cmp .ult lo hi)
    (.bin .and_ (.cmp .ult hi (lit (2 ^ 60))) (.cmp .ult (lit least) (.bin .sub hi lo)))
  match lo with
  | .lit (w := .i64) v =>
    let n := BitVec.toNat v + least + 1
    if n < 2 ^ 60 then .cmp .ult (.bin .sub hi (lit n)) (lit (2 ^ 60 - n)) else all
  | _ => all

/-- The loop with `2 ^ log` vectors for each variable. -/
def main (lo hi : Exp .i64) (s : Stmt) : Stmt :=
  .for_ x lo (middle p lo hi) (lit (2 ^ (3 + p.log))) (.seq (counters p x) (wide p W x s))

/-- The rounds from `middle` to the last one, in one step. It does the eight rounds before the last one, and adds
only those lanes to the sums that are new. So no load is outside of what the loop loads. -/
def rest (lo hi : Exp .i64) (s : Stmt) : Stmt :=
  let old := p.at 1
  .for_ x (.bin .sub hi (lit 9)) (last hi) (lit 8)
    (.seq (block (p.sums.map fun a => .vset 8 .i64 (old a) (.var a)))
      (.seq (block (p.sums.map fun a => .vset 8 .i64 a (.splat (lit 0))))
        (.seq (.seq (counters p x) (wide p W x s))
          (block (p.sums.map fun a => .vset 8 .i64 a (.bin .add (.var (old a))
            (.sel .ult (.var p.iota) (.splat (.bin .sub (lit 8) (odd p lo hi))) (.splat (lit 0)) (.var a))))))))

/-- Is `for x = lo; x < hi; x += 1` with body `s` a loop for the plan? -/
def fits (lo hi : Exp .i64) (s : Stmt) : Bool :=
  let W := sets s
  match okS p (x :: W) x s [x] with
  | some D => decide (x ∉ W ∧ x < p.base ∧ p.sums.Nodup ∧ p.log ≤ 3 ∧ (∀ a ∈ p.sums, a ∈ W) ∧
      (∀ y ∈ W, y < p.base ∧ (y ∈ p.sums ∨ y ∈ D)) ∧ (∀ y ∈ reads lo ++ reads hi, y ≠ x ∧ y ∉ W))
  | none => false

/-- Before the last round: with all copies, then with one, then the rest. -/
def fast (lo hi : Exp .i64) (s : Stmt) : Stmt :=
  let W := x :: sets s
  .ite (long lo hi)
    (.seq (pre p)
      (.seq (if p.log = 0 then .skip else .seq (main p W x lo hi s) (block (p.sums.map (fold p))))
        (.seq (.for_ x (if p.log = 0 then lo else middle p lo hi) (middle p.one lo hi) (lit 8)
            (.seq (counters p.one x) (wide p.one W x s)))
          (.seq (rest p.one W x lo hi s)
            (.seq (block (p.sums.map total)) (.for_ x (last hi) hi (lit 1) s))))))
    (.for_ x lo hi (lit 1) s)

/-! ## The search -/

/-- `y` is set only by `y := y + e`. -/
def onlyAdds (y : Nat) : Stmt → Bool
  | .seq a b => onlyAdds y a && onlyAdds y b
  | .set .i64 z (.bin .add (.var u) _) => z != y || u == y
  | .set .i64 z _ | .load .i64 z _ _ => z != y
  | _ => true

def leavesE : {w : IntWidth} → Exp w → List Leaf
  | .i64, .lit v => [.lit v]
  | .i64, .var y => if y ∈ W then [] else [.var y]
  | _, .bin op a b => leavesE a ++ if (shifts op).isSome then [] else leavesE b
  | _, .cmp _ a b => leavesE a ++ leavesE b
  | _, .sel c a b => leavesE c ++ (leavesE a ++ leavesE b)
  | _, _ => []

def leaves : Stmt → List Leaf
  | .seq a b => leaves a ++ leaves b
  | .set _ _ e => leavesE W e
  | _ => []

/-- `2 ^ log` copies, and at most `limit` words in registers. -/
def plan (log limit : Nat) (s : Stmt) : Plan where
  log := log
  sums := (sets s).eraseDups.filter fun y => onlyAdds y s
  pool := ((leaves (x :: sets s) s).eraseDups.filter (· ≠ .lit 0)).take limit
  base := (x :: sets s).foldl max 0 + 1

/-- All loops of a statement. -/
def stmt (log limit : Nat) : Stmt → Stmt
  | .seq a b => .seq (stmt log limit a) (stmt log limit b)
  | .ite c a b => .ite c (stmt log limit a) (stmt log limit b)
  | .while_ f c s => .while_ f c (stmt log limit s)
  | .for_ x lo hi (.lit d) s =>
    let p := plan x log limit s
    if d.toNat = 1 ∧ fits p x lo hi s then fast p x lo hi s else .for_ x lo hi (.lit (w := .i64) d) (stmt log limit s)
  | .for_ x lo hi d s => .for_ x lo hi d (stmt log limit s)
  | .alloc b n s => .alloc b n (stmt log limit s)
  | s => s

/-- Has the statement no vectors? -/
def scalar : Stmt → Bool
  | .seq a b | .ite _ a b => scalar a && scalar b
  | .for_ _ _ _ _ s | .while_ _ _ s | .alloc _ _ s => scalar s
  | .vset .. | .vload .. | .vstore .. | .lane .. | .count .. => false
  | _ => true

end X86Lower.Wide

namespace X86Lower

open LeanNative.Loop

/-- `k` with many rounds at a time where that is possible: vectors of eight words, `2 ^ log` for each variable, and at
most `limit` constant words in registers. -/
def widen (log limit : Nat) (k : K) : K :=
  if Wide.scalar k.body then { k with body := Wide.stmt log limit k.body } else k

end X86Lower
