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
def bare (a : Array Nat) : Nat := a.foldl (· + ·) 0

/-- Under `Elab.async` a refusal of the kernel would only be logged. -/
def checked {α : Type} (act : MetaM α) : MetaM α := withOptions (Elab.async.set · false) act

def own (n : Name) : Bool := (`LeanNative.Tests.FoldFusion).isPrefixOf n

/-- The stages found in `f`, after the kernel has accepted the equation. -/
def joined (f : Name) : MetaM (List (List Stage)) := checked do
  let d ← getConstInfoDefn f
  lambdaTelescope d.value fun xs body => do
    let some (folds, new, proof) ← rewrite? own body | return []
    let type ← mkForallFVars xs (← mkEq body new)
    let env ← getEnv
    addDecl <| .thmDecl {
      name := f ++ `joined, levelParams := d.levelParams, type, value := ← instantiateMVars (← mkLambdaFVars xs proof) }
    setEnv env
    -- no producer is left, or the fold still reads an intermediate array
    let left := new.getUsedConstants.filter [``Array.map, ``Array.filter, ``Array.filterMap, ``List.map, ``List.filter, ``List.filterMap, ``prepare].contains
    unless left.isEmpty do throwError "{f}: {left} left"
    return folds

run_meta
  for (f, want) in [(``four, [[.map, .filter, .map]]), (``helper, [[.filterMap, .map]]), (``steps, [[.map, .filter]]),
      (``lists, [[.filter, .map]]), (``anyType, [[.filter, .map]]), (``rows, [[.map], [.map]]),
      (``part, []), (``partOfFilter, []), (``twice, []), (``inLambda, []), (``bare, [])] do
    let got ← joined f
    unless got == want do throwError "{f}: {repr got}"

/-- A mapped element is computed once, also where the operator reads it twice. -/
def square (f : Nat → Nat) (a : Array Nat) : Nat := (a.map f).foldl (fun s x => s + x * x) 0
run_meta
  let d ← getConstInfoDefn ``square
  lambdaTelescope d.value fun xs body => do
    let some (_, new, _) ← rewrite? own body | throwError "not joined"
    let count ← IO.mkRef (0 : Nat)
    new.forEach' fun e => do
      if e.isApp && e.appFn! == xs[0]! then count.modify (· + 1)
      return true
    let n ← count.get
    unless n == 1 do throwError "{n} calls of f in {new}"

/-- The refuted mutant: stages in the wrong order. Both sides have the type of an equation; only the proof fails. -/
def mutant (f : Nat → Nat) (p : Nat → Bool) (a : Array Nat) : Nat := a.foldl (fun s x => if p x then s + f x else s) 0
def right (f : Nat → Nat) (p : Nat → Bool) (a : Array Nat) : Nat := ((a.map f).filter p).foldl (· + ·) 0
#guard mutant (· + 1) (· % 2 == 0) #[1, 2] != right (· + 1) (· % 2 == 0) #[1, 2]
run_meta checked do
  let d ← getConstInfoDefn ``right
  lambdaTelescope d.value fun xs body => do
    let some (_, _, proof) ← rewrite? own body | throwError "not joined"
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
