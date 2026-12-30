import LeanNative.Driver.FoldFusion

/-! # `Driver.FoldFusion`: what is joined, what is left alone, and that a wrong join is no theorem -/

namespace LeanNative.Tests.FoldFusion
open Lean Meta LeanNative.Driver.FoldFusion

def odd (x : Nat) : Option Nat := if x % 2 == 1 then some (x * x) else none
def prepare (a : Array Nat) : Array Nat := (a.map (· + 5)).filterMap odd

def four (a : Array UInt32) : UInt64 :=
  (((a.map (· * 3)).filter fun (x : UInt32) => x &&& 5 != 0).map fun (x : UInt32) => x ^^^ (x >>> 7)).foldl (fun s x => s + x.toUInt64) 0
def helper (a : Array Nat) : Nat := (prepare a).foldl (fun s x => s * 31 + x) 7
def steps (a : Array Nat) : Nat :=
  let b := a.filter (· % 3 != 0)
  let c := b.map (· + 1)
  let r := c.foldl (fun (lo, hi) x => (min lo x, max hi x)) (100, 0)
  r.1 + r.2
def lists (a : List Nat) : Nat := ((a.map (· * 3)).filter (· % 2 == 0)).foldl (· - ·) 1000
def anyType {α β : Type} (f : α → β) (p : β → Bool) (g : Nat → β → Nat) (a : Array α) : Nat := ((a.map f).filter p).foldl g 3
def rows (a : Array (Array Nat)) : Nat := (a.map fun r => (r.map (· + 1)).foldl (· + ·) 0).foldl max 0

def part (a : Array Nat) : Nat := (a.map (· + 1)).foldl (· + ·) 0 1 3
def partOfFilter (a : Array Nat) : Nat := (a.filter (· > 1) 1 3).foldl (· + ·) 0
def twice (a : Array Nat) : Nat := let b := a.map (· + 1); b.foldl (· + ·) 0 * b.size
def inLambda (a : Array Nat) : Nat := let b := a.map (· + 1); (a.map fun x => b.foldl (· + ·) x).size
/-- `table` is computed once for the program, and Lean also takes the closed list out of `closed`. -/
def table : List Nat := (List.range 100).map (· * 7)
def shared (i : Nat) : Nat := table.foldl (· + ·) i
def closed (i : Nat) : Nat := ((List.range 100).map (· * 7)).foldl (· + ·) i
/-- The end of an array beside a zero, in a call that is no range. -/
def noRange (a : Array Nat) : Nat := let b := a.map (· + 1); Nat.add 0 a.size + b.foldl (· + ·) 0
/-- The type of the array can have another name; a helper's argument that takes work is not moved into the loop. -/
abbrev Named := Array Nat
def named (a : Named) : Nat := (a.map (· + 1)).foldl (· + ·) 0
def add (k : Nat) (a : Array Nat) : Array Nat := a.map (· + k)
def plain (k : Nat) (a : Array Nat) : Nat := (add k (a.filter (· > 1))).foldl (· + ·) 0
def work (a : Array Nat) : Nat := (add (a.foldl max 0) a).foldl (· + ·) 0
def addTo (n : Nat) (a : Array Nat) : Array Nat := a.map (Nat.add n)
def partly (a : Array Nat) : Nat := (addTo (a.foldl max 0) a).foldl (· + ·) 0
def combine (k s x : Nat) : Nat := s + x + k
def operator (a : Array Nat) : Nat := (a.map (· + 1)).foldl (combine (a.foldl max 0)) 0
class Offset where
  offset : Nat
@[noinline, instance_reducible] def offsetOf (n : Nat) : Offset := ⟨(List.range n).foldl max 0⟩
def move (c : Offset) (a : Array Nat) : Array Nat := a.map (· + c.offset)
def context (n : Nat) (a : Array Nat) : Nat := (move (offsetOf n) a).foldl (· + ·) 0
def constant (k : Nat) (a : Array Nat) : Nat := (a.map (Nat.add 2)).foldl (combine k) 0
/-- An applied function and a test that takes work: both are computed once, before the loop. -/
def applied (k : Nat) (a : Array Nat) := (fun n => a.map (fun x => n + x)) k
def redex (a : Array Nat) : Nat := (applied (a.foldl max 0) a).foldl (· + ·) 0
def when {p : Prop} (d : Decidable p) (a : Array Nat) : Array Nat := a.map fun x => @ite _ p d (x + 1) x
def test (b c a : Array Nat) : Nat := (when (inferInstance : Decidable (b = c)) a).foldl (· + ·) 0
/-- Not every number or instance is a value. -/
@[reducible] def zero (a : Array Nat) : OfNat Nat 0 := ⟨a.foldl max 0⟩
def literal (a : Array Nat) : Nat := (add (@OfNat.ofNat Nat (nat_lit 0) (id (zero a))) a).foldl (· + ·) 0
def inOperator (a : Array Nat) : Nat := (a.map (· + 1)).foldl (combine (@OfNat.ofNat Nat (nat_lit 0) (OfNat.mk (a.foldl max 0)))) 0
/-- The width is not known, so `2 ^ n` is computed for the number, and again for each use. -/
def shift (n : Nat) (k : BitVec n) (a : Array Nat) : Array Nat := a.map (· + k.toNat)
def width (n : Nat) (a : Array Nat) : Nat := (shift n 1 a).foldl (· + ·) 0
/-- Lean's compiler would copy the test and the instance into the loop. -/
def pick (t : Bool) (a : Array Nat) : Array Nat := a.map fun x => if t then x + 1 else x
def equal (b c a : Array Nat) : Nat := (pick (b = c) a).foldl (· + ·) 0
def movePair (p : Offset × Nat) (a : Array Nat) : Array Nat := a.map (· + p.1.offset + p.2)
def pair (n : Nat) (a : Array Nat) : Nat := (movePair (offsetOf n, 0) a).foldl (· + ·) 0
def named' (b c a : Array Nat) : Nat := let t := decide (b = c); (pick t a).foldl (· + ·) 0
def matched (b c a : Array Nat) : Nat := match decide (b = c), a with | t, a => (pick t a).foldl (· + ·) 0
def bound (b c a : Array Nat) : Nat := Id.run do let t ← pure (decide (b = c)); return (pick t a).foldl (· + ·) 0
def bare (a : Array Nat) : Nat := a.foldl (· + ·) 0

/-- All arguments are values, but the call computes the function, once before the loop. -/
def choose (α : Type) (f g : α) (n : Nat) : α := if table.foldl (· + ·) n == 0 then f else g
def chosen (n : Nat) (a : Array Nat) : Nat := (a.map (choose (Nat → Nat) (· + 1) (· + 2) n)).foldl (· + ·) 0
def chosenStep (n : Nat) (a : Array Nat) : Nat := (a.map (· + 1)).foldl (choose (Nat → Nat → Nat) Nat.add Nat.mul n) 0
/-- These wait for the element. -/
def waiting (n : Nat) (a : Array Nat) : Nat := (a.map (Nat.add n)).foldl max 0
/-- The `let` is the function of an application. -/
def letHead (b c : Nat) (a : Array Nat) : Nat := (let t := decide (b = c); fun u => (a.map fun x => if t then x + 1 else x).foldl (· + ·) u) 0

/-- Under `Elab.async` a refusal of the kernel would only be logged. -/
def checked {α : Type} (act : MetaM α) : MetaM α := withOptions (Elab.async.set · false) act

def rules : Rules where
  helper := (`LeanNative.Tests.FoldFusion).isPrefixOf
  quiet? _ := return none
  still? _ := return none

/-- The stages found in `f`, after the kernel has accepted the equation. -/
def joined (f : Name) : MetaM (List (List String)) := checked do
  let d ← getConstInfoDefn f
  lambdaTelescope d.value fun xs body => do
    let { found, new, proof, .. } ← rewrite rules body
    if found.isEmpty then return []
    let type ← mkForallFVars xs (← mkEq body new)
    let env ← getEnv
    addDecl <| .thmDecl {
      name := f ++ `joined, levelParams := d.levelParams, type, value := ← instantiateMVars (← mkLambdaFVars xs proof) }
    setEnv env
    -- no producer is left, or the fold still reads an intermediate array
    let left := new.getUsedConstants.filter [``Array.map, ``Array.filter, ``Array.filterMap, ``List.map, ``List.filter, ``List.filterMap, ``prepare].contains
    unless left.isEmpty do throwError "{f}: {left} left"
    return found.map (·.2)

run_meta
  for (f, want) in [(``four, [["map", "filter", "map"]]), (``helper, [["filterMap", "map"]]), (``steps, [["map", "filter"]]),
      (``lists, [["filter", "map"]]), (``anyType, [["filter", "map"]]), (``rows, [["map"], ["map"]]),
      (``part, []), (``partOfFilter, []), (``twice, []), (``inLambda, []), (``shared, []), (``closed, []), (``noRange, [["map"]]), (``named, [["map"]]),
      (``plain, [["map", "filter"]]), (``work, [["map"]]), (``redex, [["map"]]), (``test, []),
      (``partly, [["map"]]), (``operator, []), (``context, []), (``constant, [["map"]]), (``bare, []),
      (``literal, [["map"]]), (``width, [["map"]]), (``inOperator, []), (``equal, [["map"]]), (``pair, [["map"]]), (``named', [["map"]]), (``matched, [["map"]]), (``bound, [["map"]]),
      (``chosen, []), (``chosenStep, []), (``waiting, [["map"]]), (``letHead, [["map"]])] do
    let got ← joined f
    unless got == want do throwError "{f}: {repr got}"

/-- What takes work and does not depend on the element stays before the loop: no function of the new body contains it, and the
loop is a function of its own. -/
def outside (f heavy : Name) : MetaM Unit := checked do
  let d ← getConstInfoDefn f
  lambdaTelescope d.value fun xs body => do
    let made ← IO.mkRef #[]
    let { new := joined, .. } ← rewrite rules body
    let new ← apart (.num (f ++ `loop)) d.levelParams made (← IO.mkRef 0) joined
    check (← mkLambdaFVars xs new)
    unless (← made.get).size == 1 && (← isDefEq joined new) do throwError "{f}: {new}"
    if (← getConstInfoDefn (.num (f ++ `loop) 0)).value.getUsedConstants.contains heavy && heavy != ``Array.foldl then throwError "{f}: {heavy} is in the loop"
    let inside ← IO.mkRef false
    new.forEach' fun e => do
      if e.isLambda && e.getUsedConstants.contains heavy then inside.set true
      return true
    if (← inside.get) || !new.getUsedConstants.contains heavy then throwError "{f}: {heavy} is not before the loop in {new}"
run_meta
  for (f, heavy) in [(``work, ``Array.foldl), (``partly, ``Array.foldl), (``redex, ``Array.foldl), (``literal, ``zero), (``width, ``BitVec.instOfNat),
    (``equal, ``Decidable.decide), (``pair, ``offsetOf), (``named', ``Decidable.decide), (``matched, ``Decidable.decide), (``bound, ``Decidable.decide), (``letHead, ``Decidable.decide)] do outside f heavy

/-- A mapped element is computed once, also where the operator reads it twice. -/
def square (f : Nat → Nat) (a : Array Nat) : Nat := (a.map f).foldl (fun s x => s + x * x) 0
run_meta
  let d ← getConstInfoDefn ``square
  lambdaTelescope d.value fun xs body => do
    let { new, .. } ← rewrite rules body
    let count ← IO.mkRef (0 : Nat)
    new.forEach' fun e => do
      if e.isApp && e.appFn! == xs[0]! then count.modify (· + 1)
      return true
    let n ← count.get
    unless n == 1 do throwError "{n} calls of f in {new}"

/-- The program's own instances do not get into the joined loop. -/
@[instance_reducible, instance 2000] def loud (b : Bool) : Decidable (b = true) := dbgTrace "loud" fun _ => Bool.decEq b true
def keepOdd (a : List Nat) : Nat := (a.filter fun x => Nat.beq (x % 2) 1).foldl Nat.add 0
run_meta
  let { new, found, .. } ← rewrite rules (← getConstInfoDefn ``keepOdd).value
  unless found == [("fold-fusion", ["filter"])] && !new.getUsedConstants.contains ``loud do throwError "{new}"
attribute [-instance] loud

-- shared subterms are visited once: as a tree this term has 2^64 leaves
run_meta withLocalDeclD `x (mkConst ``Nat) fun x => do
  let double (e : Expr) := (List.range 64).foldl (fun e _ => mkApp2 (mkConst ``Nat.add) e e) e
  unless reads x.fvarId! (double x) == 2 && reads x.fvarId! (mkApp2 (mkConst ``Nat.add) x (double (mkNatLit 1))) == 1 do
    throwError "wrong count"
  withLocalDeclD `y (mkConst ``Nat) fun y => do
    unless reads x.fvarId! (mkApp2 (mkConst ``Nat.add) x (double y)) == 1 do throwError "wrong count"

-- `let`s that share their parts: 2^40 as a tree
run_meta do
  let t := (List.range 40).foldl (fun t _ => .letE `u (mkConst ``Nat) t t false) (mkNatLit 0)
  try discard <| rewrite rules t; throwError "rewritten"
  catch e => unless (← e.toMessageData.toString) == "the function is too large" do throw e

/-- The refuted mutant: stages in the wrong order. Both sides have the type of an equation; only the proof fails. -/
def mutant (f : Nat → Nat) (p : Nat → Bool) (a : Array Nat) : Nat := a.foldl (fun s x => if p x then s + f x else s) 0
def right (f : Nat → Nat) (p : Nat → Bool) (a : Array Nat) : Nat := ((a.map f).filter p).foldl (· + ·) 0
#guard mutant (· + 1) (· % 2 == 0) #[1, 2] != right (· + 1) (· % 2 == 0) #[1, 2]
run_meta checked do
  let d ← getConstInfoDefn ``right
  lambdaTelescope d.value fun xs body => do
    let { proof, .. } ← rewrite rules body
    let env ← getEnv
    let accepted ← try
        addDecl <| .thmDecl {
          name := `mutant_eq, levelParams := [], type := ← mkForallFVars xs (← mkEq body (mkAppN (.const ``mutant []) xs))
          value := ← instantiateMVars (← mkLambdaFVars xs proof) }
        pure true
      catch _ => pure false
    setEnv env
    if accepted then throwError "the kernel accepts a wrong join"

end LeanNative.Tests.FoldFusion
