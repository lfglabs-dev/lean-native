import LeanNative.Tests.SourceRewriteTests

/-! # `Driver.LinearSearch`: which loops to a first hit start near it, and which look like one but must stay -/

namespace LeanNative.Tests.LinearSearch
open Lean LeanNative.Driver SourceRewrite

/-- The same search, written in different ways: other types, orders, directions of the test, places of the counter, results, and forms of
the fact that the data is sorted. `y7` starts at a number that only looks like a literal: its value is computed once, before the loop around the search. -/
def forms : String := "
structure Sorted where
  keys : Array UInt32
  sorted : ∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1]
def firstGE (a : Array UInt32) (q : UInt32) (i : Nat) : Nat := if h : i < a.size then if a[i] ≥ q then i else firstGE a q (i + 1) else a.size
@[noinline] def y1 (x : Sorted) (qs : Array UInt32) : Array Nat := qs.map fun q => firstGE x.keys q 0
def price (i day : Nat) (t : Array (Nat × String)) : Option String := if h : i < t.size then if t[i].1 < day then price (i + 1) day t else some t[i].2 else none
@[noinline] def y2 (t : Array (Nat × String)) (_ : ∀ i j, (h : i < j) → (h' : j < t.size) → t[i].1 ≤ t[j].1) (d : Nat) : String := (price 0 d t).getD \"?\"
@[noinline] def y3 (a : Array Int) (_ : ∀ i, (h : i + 1 < a.size) → a[i + 1] ≤ a[i]) (q : Int) : Nat := go 0
where go (i : Nat) : Nat := if h : i < a.size then if a[i] < q then i else go (i + 1) else 0
def findEnd (ends : Array Nat) (pos i : Nat) : Nat := if h : i < ends.size then if pos < ends[i] then i else findEnd ends pos (i + 1) else ends.size
@[noinline] def y4 (a : Array Nat) (_ : a.toList.Pairwise (· ≤ ·)) (pos : Nat) : Nat := findEnd a pos 0
@[noinline] def y5 (a : Array Nat) (_ : ∀ i j (_ : i ≤ j) (h : j < a.size), a[i] ≤ a[j]) (pos : Nat) : Nat := findEnd a pos 3
def costly (n : Nat) : Nat := n.fold (fun i _ s => s + i) 0
@[noinline] def y6 (a : Array Nat) (_ : ∀ i, (h : i + 1 < a.size) → a[i] ≤ a[i + 1]) (n : Nat) : Nat := findEnd a (costly n) 0
def firstOver (q i : Nat) : Nat := if i < 1000 then if i ≥ q then i else firstOver q (i + 1) else 1000
@[noinline] def y7 (n q : Nat) : Nat × Nat := (costly n, Nat.fold 100 (fun j _ s => s + firstOver (q + j) (@OfNat.ofNat Nat (nat_lit 0) ⟨costly n % 10⟩)) 0)
"

/-- Loops of nearly the same form for which a search is wrong, nobody has a proof for it, or somebody could see it. -/
def lookalikes : String := "
@[noinline] def n1 (a : Array UInt32) (q : UInt32) : Nat := firstGE a q 0
def firstEq (a : Array UInt32) (q : UInt32) (i : Nat) : Nat := if h : i < a.size then if a[i] = q then i else firstEq a q (i + 1) else a.size
@[noinline] def n2 (x : Sorted) (q : UInt32) : Nat := firstEq x.keys q 0
def firstF (a : Array Float) (q : Float) (i : Nat) : Nat := if h : i < a.size then if a[i] ≥ q then i else firstF a q (i + 1) else a.size
@[noinline] def n3 (a : Array Float) (_ : ∀ i, (h : i + 1 < a.size) → a[i] ≤ a[i + 1]) (q : Float) : Nat := firstF a q 0
@[noinline] def n4 (a : Array UInt32) (_ : ∀ i, (h : i + 1 < a.size) → a[i] ≥ a[i + 1]) (q : UInt32) : Nat := firstGE a q 0
@[noinline] def n5 (t : Array (Nat × Nat)) (_ : ∀ i, (h : i + 1 < t.size) → t[i].2 ≤ t[i + 1].2) (d : Nat) : Nat := go 0
where go (i : Nat) : Nat := if h : i < t.size then if t[i].1 ≥ d then i else go (i + 1) else 0
def moving (a : Array UInt32) (q : UInt32) (i : Nat) : Nat := if h : i < a.size then if a[i] ≥ q then i else moving a (q + 1) (i + 1) else 0
@[noinline] def n6 (x : Sorted) (q : UInt32) : Nat := moving x.keys q 0
def skip (a : Array UInt32) (q : UInt32) (i : Nat) : Nat := if h : i < a.size then if a[i] ≥ q then i else skip a q (i + 2) else a.size
@[noinline] def n7 (x : Sorted) (q : UInt32) : Nat := skip x.keys q 0
structure Table where
  n : Nat
  get : Nat → Nat
  grows : ∀ i, i + 1 < n → get i ≤ get (i + 1)
def firstAbove (t : Table) (x i : Nat) : Option Nat := if i < t.n then if t.get i > x then some i else firstAbove t x (i + 1) else none
@[noinline] def n8 (t : Table) (x : Nat) : Option Nat := firstAbove t x 0
def loud (a : Array UInt32) (q : UInt32) (i : Nat) : Nat := if h : i < a.size then if a[i] ≥ dbgTrace \"t\" fun _ => q then i else loud a q (i + 1) else a.size
@[noinline] def n9 (x : Sorted) (q : UInt32) : Nat := loud x.keys q 0
def slow (n : Nat) : Nat := n.fold (fun _ _ s => s + 1) 0
def firstSlow (a : Array Nat) (q i : Nat) : Nat := if h : i < a.size then if slow a[i] ≥ q then i else firstSlow a q (i + 1) else a.size
@[noinline] def n10 (a : Array Nat) (_ : ∀ i, (h : i + 1 < a.size) → slow a[i] ≤ slow a[i + 1]) (q : Nat) : Nat := firstSlow a q 0
def firstSquare (a : Array Nat) (q i : Nat) : Nat := if h : i < a.size then if a[i] * a[i] ≥ q then i else firstSquare a q (i + 1) else a.size
@[noinline] def n11 (a : Array Nat) (_ : ∀ i, (h : i + 1 < a.size) → a[i] * a[i] ≤ a[i + 1] * a[i + 1]) (q : Nat) : Nat := firstSquare a q 0
def UInt64.delay (n : Nat) : Nat := n.fold (fun _ _ s => s + 1) 0
def firstDelay (a : Array Nat) (q i : Nat) : Nat := if h : i < a.size then if UInt64.delay a[i] ≥ q then i else firstDelay a q (i + 1) else a.size
@[noinline] def n12 (a : Array Nat) (_ : ∀ i, (h : i + 1 < a.size) → UInt64.delay a[i] ≤ UInt64.delay a[i + 1]) (q : Nat) : Nat := firstDelay a q 0
def firstNext (a : Array Nat) (q i : Nat) : Nat := if h : i < a.size then if a[i] + 1 ≥ q then i else firstNext a q (i + 1) else a.size
@[noinline] def n13 (a : Array Nat) (_ : ∀ i, (h : i + 1 < a.size) → a[i] + 1 ≤ a[i + 1] + 1) (q : Nat) : Nat := firstNext a q 0
def firstTwo (t : Array (Nat × Nat)) (q r i : Nat) : Nat := if h : i < t.size then if t[i].1 ≥ q ∧ t[i].2 ≥ r then i else firstTwo t q r (i + 1) else t.size
@[noinline] def n14 (t : Array (Nat × Nat)) (_ : ∀ i, (h : i + 1 < t.size) → t[i].1 ≤ t[i + 1].1 ∧ t[i].2 ≤ t[i + 1].2) (q : Nat) : Nat := firstTwo t q q 0
def firstLazy (a : Array Nat) (q i : Nat) : Nat := if h : i < a.size then if (if a[i] < 1000 then q else slow 100000) ≥ a[i] then firstLazy a q (i + 1) else i else a.size
@[noinline] def n15 (a : Array Nat) (q : Nat) (_ : ∀ i, (h : i + 1 < a.size) → ¬ (if a[i] < 1000 then q else slow 100000) ≥ a[i] → ¬ (if a[i + 1] < 1000 then q else slow 100000) ≥ a[i + 1]) : Nat := firstLazy a q 0
inductive Tree where | leaf (v : Nat) | node (l r : Tree)
def Tree.up : Tree → Tree | .leaf v => .leaf (v + 1) | .node l r => .node l.up r.up
def Tree.sum : Tree → Nat | .leaf v => v | .node l r => l.sum + r.sum
@[noinline] def n16 (x : Sorted) (q : UInt32) (t : Tree) : Nat := ((9 : Nat).fold (fun _ _ t => t.up) t).sum + firstGE x.keys q 0 + firstGE x.keys q 0
structure Row where
  key : UInt64
  v : Nat
  w : Nat
instance : LE Row := ⟨fun a b => a.key ≤ b.key⟩
@[inline] instance (a b : Row) : Decidable (a ≤ b) := if b.v ≤ b.w then inferInstanceAs (Decidable (a.key ≤ b.key)) else inferInstanceAs (Decidable (a.key ≤ b.key))
def firstRow (t : Array Row) (q : Row) (i : Nat) : Nat := if h : i < t.size then if q ≤ t[i] then i else firstRow t q (i + 1) else t.size
@[noinline] def n17 (t : Array Row) (q : Row) (_ : ∀ i, (h : i + 1 < t.size) → q ≤ t[i] → q ≤ t[i + 1]) : Nat := firstRow t q 0
@[inline] def mark (p : Nat × Nat) : UInt8 := if p.1 ≤ p.2 then 1 else 0
def firstPair (t : Array (Nat × Nat)) (i : Nat) : Nat := if h : i < t.size then if mark t[i] ≥ (1 : UInt8) then i else firstPair t (i + 1) else t.size
@[noinline] def n18 (t : Array (Nat × Nat)) (_ : ∀ i, (h : i + 1 < t.size) → mark t[i] ≥ 1 → mark t[i + 1] ≥ 1) : Nat := firstPair t 0
@[inline] def side (p : Nat × Nat) : Nat := if p.1 ≤ p.2 then 1 else 0
def firstSide (t : Array (Nat × Nat)) (i : Nat) : Nat := if h : i < t.size then if side t[i] ≥ 1 then i else firstSide t (i + 1) else t.size
@[noinline] def n19 (t : Array (Nat × Nat)) (_ : ∀ i, (h : i + 1 < t.size) → side t[i] ≥ 1 → side t[i + 1] ≥ 1) : Nat := firstSide t 0
@[inline] def view (x : UInt32) : UInt32 := if x < 1000 then x else if (Array.range 100000).size == 0 then 1000 else x
def firstView (a : Array UInt32) (q : UInt32) (i : Nat) : Nat := if h : i < a.size then if q < view a[i] then i else firstView a q (i + 1) else a.size
@[noinline] def n20 (a : Array UInt32) (q : UInt32) (_ : ∀ i, (h : i + 1 < a.size) → q < view a[i] → q < view a[i + 1]) : Nat := firstView a q 0
"

/-- Run everything on data with repeated values and all queries around it, also behind the end and from the end on. -/
def runs : String := "
def sorted32 (a : Array UInt32) : Sorted := if h : ∀ i : Fin a.size, (h : i.val + 1 < a.size) → a[i] ≤ a[i.val + 1] then ⟨a, fun i k => h ⟨i, by omega⟩ k⟩ else ⟨#[], fun _ h => absurd h (Nat.not_lt_zero _)⟩
#eval show IO Unit from do
  for n in [0, 1, 2, 7, 8, 9, 10, 40, 300] do
    let nat := (Array.range n).map fun i => i * i / 9 + 1
    let x := sorted32 (nat.map (·.toUInt32))
    let qs := (Array.range 60).map fun i => i * i * 3
    IO.println s!\"{y1 x (qs.map (·.toUInt32))}\"
    for q in qs do
      if h : ∀ i : Fin nat.size, ∀ j : Fin nat.size, i.val ≤ j.val → nat[i] ≤ nat[j] then IO.print s!\"{y5 nat (fun i j k l => h ⟨i, by omega⟩ ⟨j, l⟩ k) q} {y6 nat (fun i k => h ⟨i, by omega⟩ ⟨i + 1, k⟩ (by simp)) (q % 40)} \"
      let t := nat.map fun v => (v, toString v)
      if h : ∀ i : Fin t.size, ∀ j : Fin t.size, i.val ≤ j.val → t[i].1 ≤ t[j].1 then IO.print s!\"{y2 t (fun i j k l => h ⟨i, by omega⟩ ⟨j, l⟩ (by simp; omega)) q} \"
      let down := nat.map fun (v : Nat) => (50 : Int) - Int.ofNat v
      if h : ∀ i : Fin down.size, ∀ j : Fin down.size, i.val ≤ j.val → down[j] ≤ down[i] then IO.print s!\"{y3 down (fun i k => h ⟨i, by omega⟩ ⟨i + 1, k⟩ (by simp)) (50 - (q : Int))} \"
      if h : nat.toList.Pairwise (· ≤ ·) then IO.print s!\"{y4 nat h q} \"
      let q := q.toUInt32
      IO.print s!\"{n1 #[5, 1, 9] q} {n2 x q} {n3 #[] (fun _ h => absurd h (Nat.not_lt_zero _)) 1} {n4 #[] (fun _ h => absurd h (Nat.not_lt_zero _)) q} {n5 #[] (fun _ h => absurd h (Nat.not_lt_zero _)) 1} {n6 x q} {n7 x q} {n10 #[] (fun _ h => absurd h (Nat.not_lt_zero _)) 1} {n11 #[] (fun _ h => absurd h (Nat.not_lt_zero _)) 1} {n12 #[] (fun _ h => absurd h (Nat.not_lt_zero _)) 1} {n13 #[] (fun _ h => absurd h (Nat.not_lt_zero _)) 1} {n14 #[] (fun _ h => absurd h (Nat.not_lt_zero _)) 1} {y7 50 q.toNat} {n15 #[] 1 (fun _ h => absurd h (Nat.not_lt_zero _))} {n16 x q (.node (.leaf 1) (.leaf 2))} {n17 #[] ⟨0, 0, 0⟩ (fun _ h => absurd h (Nat.not_lt_zero _))} {n18 #[] (fun _ h => absurd h (Nat.not_lt_zero _))} {n19 #[] (fun _ h => absurd h (Nat.not_lt_zero _))} {n20 #[] q (fun _ h => absurd h (Nat.not_lt_zero _))} {n8 ⟨9, (· * 7), fun _ _ => by omega⟩ q.toNat}\"
    IO.println \"\"
"

def reasons : List (String × String) :=
  [("n1", "stays true"), ("n2", "stays true"), ("n3", "stays true"), ("n4", "stays true"), ("n5", "stays true"),
   -- the search looks at elements behind the first hit, and one of them could take for ever: by a stored function, a loop, or a product of big numbers
   ("n8", "does not reach"), ("n10", "does not reach"), ("n11", "does not reach"),
   -- a loop with the name of a step of the library, a new number made from a big one, and a second comparison of numbers that can be big
   ("n12", "does not reach"), ("n13", "does not reach"), ("n14", "does not reach"),
   -- a constant that is computed when it is read first, also if it is only a range
   ("n15", "does not reach"), ("n20", "does not reach"),
   -- the comparison in the code is not the one that is written: an order of the program, or a second one below a comparison of a fixed size
   ("n17", "does not reach"), ("n18", "does not reach"), ("n19", "does not reach")]

run_cmd Elab.Command.liftCoreM do
  let (entries, _, new) ← build (forms ++ lookalikes ++ runs)
  let (_, _, old) ← build (forms ++ lookalikes ++ runs) (rewrite := false)
  unless new == old && !new.isEmpty do throwError "with rewrites:\n{new}\nwithout:\n{old}"
  let text (e : Json) (field : String) := (e.getObjValAs? String field).toOption.getD ""
  for i in List.range 7 do
    let some e := entries.find? (text · "function" == s!"y{i + 1}") | throwError "y{i + 1} was not recognized"
    unless installed e && contains (toString e) "linear-search" do throwError "{e}"
  for e in entries do
    if (text e "function").startsWith "n" && installed e && contains (toString e) "linear-search" then throwError "{e}"
  for (f, why) in reasons do
    unless entries.any fun e => text e "function" == f && contains (text e "reason") why do throwError "{f}: not refused because of {why}: {entries}"

/-- The refuted mutant: a start by the same rule in data that is not sorted. The loop finds 9, from the later start it finds 100. -/
def data : Array Nat := (Array.range 200).map fun i => if i == 9 || i ≥ 100 then 5 else 0
def first (i : Nat) : Nat := if h : i < data.size then if data[i] ≥ 5 then i else first (i + 1) else data.size
#guard first 0 == 9 && first (SearchLaws.skip data.size (fun i _ => data[i] ≥ 5) 0) == 100

-- a hit that is near stays with the loop, the bound of `tests_le` is met, and a far hit takes few tests
def hits (r : Nat) (i : Nat) (_ : i < 999) : Bool := i ≥ r
#guard (List.range 64).all fun r => SearchLaws.skip 999 (hits r) 0 == 0
#guard (List.range 1001).all fun r => SearchLaws.skipTests 999 (hits r) 0 ≤ SearchLaws.scanTests 999 (hits r) 0 + 1
#guard (List.range 1001).any fun r => SearchLaws.skipTests 999 (hits r) 0 == SearchLaws.scanTests 999 (hits r) 0 + 1
#guard SearchLaws.skipTests 1000000 (fun i _ => i ≥ 900000) 0 ≤ 50
-- with a bound that is no small number it does nothing, as with a start behind the end
#guard SearchLaws.skip (2 ^ 32) (fun i _ => i ≥ 900) 5 == 5 && SearchLaws.skip (2 ^ 32 - 1) (fun i _ => i ≥ 900) 5 == 900 && SearchLaws.skip 9 (fun i _ => i ≥ 5) (2 ^ 99) == 2 ^ 99

end LeanNative.Tests.LinearSearch
