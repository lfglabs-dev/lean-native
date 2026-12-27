module
public import Lean.Environment
public section
namespace LeanNative.Replace.Gate
open Lean

/-- Every constant that `c` mentions, in types, values, proofs, constructors and recursor rules. The `all`
of a definition or theorem only says what was written in the same `mutual` block, so it is left out. -/
def mentions (c : ConstantInfo) : Array Name :=
  let r := c.type.getUsedConstants
  let r := match c.value? (allowOpaque := true) with
    | some v => r ++ v.getUsedConstants
    | none => r
  match c with
  | .inductInfo v => r ++ v.all.toArray ++ v.ctors.toArray
  | .ctorInfo v => r.push v.induct
  | .recInfo v => v.rules.foldl (fun r x => r.push x.ctor ++ x.rhs.getUsedConstants) (r ++ v.all.toArray)
  | _ => r

/-- `start` and everything it depends on; second, the names that do not exist and who asks for them. -/
def closureUntil (leaf : Name → Bool) (find : Name → Option ConstantInfo) (start : Name) :
    Std.HashMap Name ConstantInfo × Array (Name × Name) := Id.run do
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut missing := #[]
  let mut todo := #[(start, start)]
  while h : todo.size > 0 do
    let (n, by_) := todo.back
    todo := todo.pop
    if seen.contains n then continue
    match find n with
    | none => missing := missing.push (n, by_)
    | some c =>
      seen := seen.insert n c
      if leaf n then continue
      for m in mentions c do
        unless seen.contains m do todo := todo.push (m, n)
  return (seen, missing)

/-- Unbounded dependency graph, including imported definitions. -/
def closure := closureUntil (fun _ => false)

end LeanNative.Replace.Gate
