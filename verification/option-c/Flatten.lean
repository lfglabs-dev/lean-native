import LeanNative.Driver.ReplaceGate

/-! `flatten MODULE THEOREM USERMODULE OUT.olean`: the producer's side. Writes the theorem and every constant that it needs, and that is neither
in the base of the gate nor in the user's module, into one ordinary module that imports only the base and the user's module. It decides
nothing: whoever reads the file checks every constant again. -/

open Lean LeanNative.Replace

unsafe def main : List String → IO UInt32
  | [mod, thm, user, out] => do
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := mod.toName }] {} (trustLevel := 0) (loadExts := false)
    let names := env.header.moduleNames
    let outside (n : Name) : Bool := match env.getModuleIdxFor? n with
      | some i => let m := names[i.toNat]!; [`Init, `Std].contains m.getRoot || m == Gate.kernelMod || m == user.toName
      | none => true
    let mut seen : Std.HashMap Name ConstantInfo := {}
    let mut todo := #[thm.toName]
    while h : todo.size > 0 do
      let n := todo.back
      todo := todo.pop
      if seen.contains n || outside n then continue
      let some c := env.find? n | throw (.userError s!"no {n}")
      seen := seen.insert n c
      todo := todo ++ Gate.mentions c
      -- a type is stored with all of its recursors
      if let .inductInfo i := c then
        for t in i.all do
          todo := todo.push (.str t "rec")
          let mut k := 1
          while env.contains (.str t s!"rec_{k}") do
            todo := todo.push (.str t s!"rec_{k}")
            k := k + 1
    let constants := (seen.toArray.map (·.2)).qsort fun a b => a.name.lt b.name
    let constNames := constants.map (·.name)
    let imports : Array Import := #[{ module := `Init }, { module := `Std }, { module := user.toName }]
    let trie := ConstTrie.ofArrays constNames constants
    let data : ModuleData :=
      { isModule := false, imports := imports, constNames := constNames, constants := constants, extraConstNames := #[], entries := #[],
        constTrie? := some trie, extraConstTrie? := some (.ofNames #[]) }
    saveModuleData out `Proof data
    IO.println s!"{constants.size} constants, {(← System.FilePath.metadata out).byteSize} bytes"
    return 0
  | _ => return 2
