import Lean
import ImageGate

/-!
`merge CASES THEOREM PREFIX OUT.olean [flip|flip-type|drop=NAME|library=OUT2.olean]`: the producer. It writes a plain module `Proof` with THEOREM and all constants
that it needs, except those of `Init`, `Std` and `LeanNative.Transform.Replace.Kernel` and those of `Main`. A constant `PREFIX.n` gets the name `n`: this is how a forger gives
the name of a constant of ours to one of theirs. Nothing here decides.
With `library=`, what the theorems for the class need goes into a module `ImageLibrary` of its own; `BaseMain.lean` puts it into the base of the gate.

`merge --record`: the digests of the real constants, from the compiled modules.
-/

open Lean LeanNative.Replace

def inBase (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => let m := env.header.moduleNames[i]!; [`Init, `Std].contains m.getRoot || m == Gate.kernelMod
  | none => false

/-- `p.n` becomes `n`; the real constant of that name, if it is in `clash`, becomes `Real.n`, so that proofs about it stay true. -/
def strip (p : Name) (clash : NameSet) (n : Name) : Name :=
  if p != .anonymous && p.isPrefixOf n && n != p then n.replacePrefix p .anonymous
  else if clash.contains n then `Real ++ n else n

/-- Only definitions and theorems are forged, so no projection needs a new name. -/
def renameIn (new : Name → Name) (e : Expr) : Expr := e.replace fun
  | .const n us => if new n != n then some (.const (new n) us) else none
  | _ => none

def renamed (new : Name → Name) : ConstantInfo → ConstantInfo
  | .defnInfo v => .defnInfo { v with name := new v.name, type := renameIn new v.type, value := renameIn new v.value, all := v.all.map new }
  | .thmInfo v => .thmInfo { v with name := new v.name, type := renameIn new v.type, value := renameIn new v.value, all := v.all.map new }
  | c => c

/-- The recursors too, which nothing may mention. -/
def needed (env : Environment) (c : ConstantInfo) : Array Name := Gate.mentions c ++ match c with
  | .inductInfo v => #[v.name.str "rec"] ++ (Array.range v.numNested).map fun i => (v.all.headD v.name).str s!"rec_{i + 1}"
  | _ => #[]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args == ["--record"] then
    let env ← importModules #[{ module := `Plans.Computes }] {}
    for n in [ImageGate.statementName, ImageGate.checkName] do
      let (cs, missing) := ImageGate.meaningOf env.find? (inBase env) n
      unless missing.isEmpty do throw (.userError s!"missing {missing}")
      let file : System.FilePath := s!"{← IO.Process.getPID}.meaning"
      IO.FS.writeFile file (ImageGate.meaningText cs)
      IO.println s!"{n} {(← Gate.digests #[file])[0]!} {cs.size}"
      IO.eprintln s!"{n}: {cs.size} constants, {(← file.metadata).byteSize} bytes of text"
      IO.FS.removeFile file
    return
  let module :: thm :: pre :: out :: more := args | throw (.userError "usage")
  let env ← importModules #[{ module := module.toName }] {}
  let pre := if pre == "-" then .anonymous else pre.toName
  let inMain (n : Name) := (env.getModuleIdxFor? n).any fun i => env.header.moduleNames[i]! == `Main
  let drop := more.filterMap fun m => if m.startsWith "drop=" then some (m.drop 5).copy.toName else none
  let mut seen : NameSet := {}
  let mut all := #[]
  let mut todo := #[thm.toName]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n || inBase env n || inMain n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    unless drop.contains n do all := all.push c
    for m in needed env c do unless seen.contains m do todo := todo.push m
  let write (mod : Name) (imports : Array Name) (cs : Array ConstantInfo) (out : System.FilePath) : IO Unit := do
    let names := cs.map (·.name)
    saveModuleDataParts mod #[(out, { isModule := false, imports := imports.map fun m => { module := m }, constNames := names, constants := cs
                                      constTrie? := some (.ofArrays names cs), extraConstTrie? := some (.ofNames #[])
                                      extraConstNames := #[], entries := #[] })]
  let library := more.findSome? fun m => if m.startsWith "library=" then some (m.drop 8).copy else none
  if let some lib := library then
    let mut inLib : NameSet := {}
    let mut rest := #[ImageGate.statementName, `Entry.computes_array, `Entry.computes_multiplesOf3, `Entry.ComputesArray.mono]
    while h : rest.size > 0 do
      let n := rest.back
      rest := rest.pop
      if inLib.contains n || inBase env n then continue
      inLib := inLib.insert n
      let some c := env.find? n | continue
      for m in needed env c do unless inLib.contains m do rest := rest.push m
    let ours := inLib.toArray.filterMap env.find?
    write `ImageLibrary #[`Init, `Std] ours lib
    IO.println s!"ImageLibrary: {ours.size} constants, {(← (lib : System.FilePath).metadata).byteSize} bytes"
    all := all.filter fun c => !inLib.contains c.name
  let forged := all.filterMap fun c => if pre != .anonymous && pre.isPrefixOf c.name then some (strip pre {} c.name) else none
  let new := strip pre (forged.foldl (init := {}) fun s n => if all.any (·.name == n) then s.insert n else s)
  let mut cs := if pre == .anonymous then all else all.map (renamed new)
  -- One bit of the code is another one. `flip`: wherever the number stands, so the proof breaks at its certificate. `flip-type`: only in
  -- the theorem, so the kernel has to find out that two statements with other numbers are not the same.
  let number := match (env.find? thm.toName).map (·.type) with
    | some (.app (.app (.app _ (.lit (.natVal n))) _) _) => n
    | _ => 0
  let flip (e : Expr) : Expr := e.replace fun | .lit (.natVal n) => if n == number && n > 2 ^ 64 then some (.lit (.natVal (n ^^^ 2 ^ 77))) else none | _ => none
  if more.contains "flip" then cs := cs.map fun
    | .thmInfo v => .thmInfo { v with type := flip v.type, value := flip v.value }
    | .defnInfo v => .defnInfo { v with type := flip v.type, value := flip v.value }
    | c => c
  if more.contains "flip-type" then cs := cs.map fun
    | .thmInfo v => .thmInfo { v with type := if v.name == new thm.toName then flip v.type else v.type }
    | c => c
  write `Proof (#[`Init, `Std, `Main] ++ if library.isSome then #[`ImageLibrary] else #[]) cs out
  IO.println s!"{new thm.toName}: {cs.size} constants, {(← (out : System.FilePath).metadata).byteSize} bytes"
