import Lean

/-! `lean --run Plant.lean OLEAN IMPORT...` gives a compiled module other imports: an IMPORT with `/` is one component
of a name, as it is. Instead of an IMPORT, `code:OTHER` gives it the compiled code of the module in the file OTHER, and `borrow:NAME` or
`borrow_join:NAME` changes in its compiled code who frees the parameters of the function NAME, or those of the join points in it. -/

open Lean

def other (p : IR.Param) : IR.Param := { p with borrow := !p.borrow }

partial def joins : IR.FnBody → IR.FnBody
  | .jdecl j xs v b => .jdecl j (xs.map other) v (joins b)
  | b => if b.isTerminal then b else b.setBody (joins b.body)

unsafe def main (args : List String) : IO Unit := do
  let path :: imports := args | throw (.userError "Plant.lean OLEAN IMPORT... [code:OTHER] [borrow:NAME] [borrow_join:NAME]")
  let (module, _) ← readModuleData path
  let (others, imports) := imports.partition (·.startsWith "code:")
  let mut entries := module.entries
  for other in others do
    let (other, _) ← readModuleData (other.drop 5).copy
    let some code := other.entries.find? (·.1 == IR.declMapExt.name) | throw (.userError "no compiled code")
    entries := entries.map fun e => if e.1 == code.1 then code else e
  let (changes, imports) := imports.partition (·.startsWith "borrow")
  for change in changes do
    let [what, name] := change.splitOn ":" | throw (.userError "borrow:NAME")
    let some (_, code) := entries.find? (·.1 == IR.declMapExt.name) | throw (.userError "no compiled code")
    let code : Array IR.Decl := unsafeCast code
    let new : Array IR.Decl := code.map fun (d : IR.Decl) => match d with
      | .fdecl f xs t b i => if f != name.toName then .fdecl f xs t b i else
        if what == "borrow" then .fdecl f (xs.map other) t b i else .fdecl f xs t (joins b) i
      | d => d
    if toString new == toString code then throw (.userError "nothing to change")
    entries := entries.map fun e => if e.1 == IR.declMapExt.name then (e.1, unsafeCast new) else e
  -- the file is mapped into memory, so the new one must not be written into it
  let new := path ++ ".new"
  saveModuleData new `Main { module with entries, imports := imports.toArray.map fun i => { module := if i.contains '/' then .str .anonymous i else i.toName } }
  IO.FS.rename new path
