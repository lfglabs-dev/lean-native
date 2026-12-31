import Lean
import Main
/-! Only a measurement, no part of the clean compile. `LEAN_PATH=<directory with a Main.olean> lean scripts/ends.lean`: for each group of
`f._unsafe_rec`, does Lean's own structural or well-founded recursion take the bodies again, under new names and without any hint of the
source? Then every call in the code is on a smaller argument. Prints: functions, what the file says they are, the outcome. -/
open Lean Meta Elab

abbrev E := Lean.Expr
def suffix (n : Name) : Name := `_ends ++ n

/-- What the file says: a claim of its extension entries, and whether the value has the constant that belongs to it. -/
def claimed (env : Environment) (f : Name) : String :=
  let has (n : Name) (c : Name) := ((env.find? n).bind (·.value?)).any fun v => v.getUsedConstants.any fun u => u == c || c == .anonymous && u.isStr && u.getString! == "brecOn"
  if (env.find? f).any (· matches .opaqueInfo _) then "opaque"
  else if (Structural.eqnInfoExt.find? env f).isSome then s!"structural{if has f .anonymous then "" else ", no brecOn in the value"}"
  else if let some i := WF.eqnInfoExt.find? env f then
    s!"well-founded{if has i.declNameNonRec ``WellFounded.fix || has i.declNameNonRec ``WellFounded.Nat.fix then "" else ", no fix in the value"}"
  else if (PartialFixpoint.eqnInfoExt.find? env f).isSome then "partial_fixpoint"
  else "nothing"

def tryGroup (group : List (Name × DefinitionVal)) : TermElabM String := do
  let fs := group.map (·.1)
  let new (e : E) : E := e.replace fun
    | .const m us => match Compiler.isUnsafeRecName? m with
      | some f => if fs.contains f then some (mkConst (suffix f) us) else some (mkConst f us)
      | none => none
    | _ => none
  let preDefs : Array PreDefinition := group.toArray.map fun (f, d) => {
    ref := .missing, kind := .def, levelParams := d.levelParams, modifiers := { computeKind := .noncomputable }, declName := suffix f
    binders := .missing, type := d.type, value := new d.value, termination := .none }
  let attempt (what : String) (act : TermElabM Unit) : TermElabM (Except String String) := do
    let s ← saveState
    try
      Term.withoutErrToSorry <| withOptions (Elab.async.set · false) act
      let bad := (← Core.getMessageLog).hasErrors
      let axs ← fs.toArray.flatMapM fun f => collectAxioms (suffix f)
      s.restore
      if bad || axs.contains ``sorryAx then return .error s!"{what}: an error was logged" else return .ok what
    catch e =>
      let m ← e.toMessageData.toString
      s.restore
      return .error s!"{what}: {((m.splitOn "\n").filter (·.trimAscii.toString != "")).take 3 |> " / ".intercalate}"
  let none' := preDefs.map fun _ => none
  match ← attempt "structural" (structuralRecursion ({}, {}) preDefs none') with
  | .ok w => return w
  | .error a =>
    match ← attempt "well-founded" (wfRecursion ({}, {}) preDefs none') with
    | .ok w => return w
    | .error b => return s!"LOST {(a.take 160).copy} | {(b.take 260).copy}"

run_cmd Command.liftTermElabM do
  let env ← getEnv
  let some i := env.getModuleIdx? `Main | throwError "no Main"
  let mut seen : NameSet := {}
  -- `env.find?` does not find a constant that was added to the file without its other parts
  let constants := env.header.moduleData[i.toNat]!.constants
  let find (n : Name) := constants.find? (·.name == n)
  for n in constants.map (·.name) do
    if seen.contains n || (Compiler.isUnsafeRecName? n).isNone then continue
    let some (.defnInfo d) := find n | continue
    let group := d.all.filterMap fun m => match find m, Compiler.isUnsafeRecName? m with
      | some (.defnInfo d), some f => some (f, d)
      | _, _ => none
    seen := d.all.foldl (·.insert ·) seen
    let kind := " + ".intercalate (group.map fun (f, _) => claimed env f).eraseDups
    let out ← tryGroup group
    IO.println s!"{", ".intercalate (group.map (toString ·.1))} | {kind} | {(out.replace "\n" " ")}"
