import Lean

/-! The modules whose definitions decide the cases of a hardware test and the list of forms: all constants that the module
of the test, named by the variable `TEST`, reaches through types and values, without the proofs. `evidence.sh` binds a hardware log to these files, so that a changed
proof does not call for a new run and a changed instruction does. -/

open Lean

partial def reach (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then reach env rest seen else
    match env.find? n with
    | none | some (.thmInfo _) => reach env rest (seen.insert n)
    | some c =>
      let used := c.type.getUsedConstants ++ (c.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
      let more := match c with
        | .inductInfo i => i.ctors
        -- the body of a `partial` definition
        | .opaqueInfo _ => [Compiler.mkUnsafeRecName n]
        | _ => []
      reach env (used.toList ++ more ++ rest) (seen.insert n)

run_cmd
  let some name := (← IO.getEnv "TEST").map (·.toName) | throwError "TEST is not set"
  let env ← importModules #[{ module := name }] {}
  let some test := env.getModuleIdx? name | throwError "{name} is not imported"
  let reached := reach env (env.header.moduleData[test.toNat]!.constNames.toList) {}
  let mut modules : NameSet := {}
  for n in reached do
    if let some i := env.getModuleIdxFor? n then modules := modules.insert env.header.moduleNames[i.toNat]!
  for m in modules do
    unless [`Init, `Std, `Lean, name].contains m.getRoot do IO.println m
