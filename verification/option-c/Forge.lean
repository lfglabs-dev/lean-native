import Lean

/-! `forge HOW PROOF.olean OUT.olean`: false inputs for the reader. `byte`: another byte in the statement. `meaning`: a trivial `Computes`, with a
proof that the kernel accepts only if nothing else uses the true one. `trivial`: the same, with nothing else in the file. `model`: another load address rule in the model (`Image.down`), proofs unchanged. `axiom`: the proof is an axiom. -/

open Lean

unsafe def main : List String → IO UInt32
  | [how, from_, out] => do
    let (d, _) ← readModuleData from_
    let thm := `f_bytes
    let mut hit := false
    let mut cs := #[]
    for c in d.constants do
      let c' ← match how, c with
        | "byte", .thmInfo t =>
          if c.name != thm then pure c else
          pure (.thmInfo { t with type := t.type.replace fun
            | .lit (.natVal n) => if n > 1000 then some (.lit (.natVal (n ^^^ 1))) else none
            | _ => none })
        | "axiom", .thmInfo t => pure (if c.name == thm then .axiomInfo { name := thm, levelParams := [], type := t.type, isUnsafe := false } else c)
        | "meaning", .defnInfo i =>
          if c.name != `OptionC.Computes then pure c else
          pure (.defnInfo { i with value := main.replaceFn i.type })
        | "meaning", .thmInfo t => pure (if c.name == thm then .thmInfo { t with value := .const ``True.intro [] } else c)
        | "model", .defnInfo i =>
          if c.name != `Image.down then pure c else pure (.defnInfo { i with value := .lam `P (.const ``Nat []) (.lam `a (.const ``Nat []) (.bvar 0) .default) .default })
        | _, _ => pure c
      hit := hit || ptrAddrUnsafe c != ptrAddrUnsafe c'
      cs := cs.push c'
    if how == "trivial" then
      hit := true
      cs := d.constants.filterMap fun
        | .defnInfo i => if i.name == `OptionC.Computes then some (.defnInfo { i with value := main.replaceFn i.type }) else none
        | .thmInfo t => if t.name == thm then some (.thmInfo { t with value := .const ``True.intro [] }) else none
        | _ => none
    unless hit do throw (.userError "nothing changed")
    let names := cs.map (·.name)
    let trie := ConstTrie.ofArrays names cs
    saveModuleData out `Proof { d with constNames := names, constants := cs, constTrie? := some trie }
    return 0
  | _ => return 2
where
  replaceFn : Expr → Expr
    | .forallE n t b i => .lam n t (replaceFn b) i
    | _ => .const ``True []
