import Lean

/-! `lean --run Forge.lean metadata|proof IN OUT`: writes the compiled module `Proof` again, with another theorem `t` that no
compiler would write: metadata around the right side of its statement, or `True.intro` as its proof. For `check.py` only. -/

open Lean

unsafe def main : List String → IO UInt32
  | [what, src, dst] => do
    let (d, _) ← readModuleData src
    let constants ← d.constants.mapM fun
      | .thmInfo t =>
        if t.name != `t then return .thmInfo t else
        match what, t.type with
        | "metadata", .app e s => return .thmInfo { t with type := .app e (.mdata (KVMap.empty.insert `a true) s) }
        | "proof", _ => return .thmInfo { t with value := mkConst ``True.intro }
        | _, _ => throw <| IO.userError "nothing to change"
      | c => return c
    saveModuleData dst `Proof { d with constants, constTrie? := some (.ofArrays d.constNames constants) }
    return 0
  | _ => return 2
