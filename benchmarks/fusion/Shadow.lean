import LeanNative.Rewrite.OrderedOffers

/-! Offline shadow discovery for trusted open workloads. Import the already compiled
module as data, not by inserting imports into the user's source. No installation.
Only full applications of Array.foldl in definition bodies are visited. The replay
checks local equations, not context replacement, effect safety or emitted code. -/
open Lean Meta LeanNative.Rewrite.OrderedOffers

private def visit (decl : DefinitionVal) (xs : Array Expr) (path : String) (e : Expr)
    (fuel : Nat) : MetaM Unit := do
  let fuel + 1 := fuel | throwError "expression depth limit in {decl.name}"
  if e.isAppOfArity ``Array.foldl 7 then
    let (offers, beats) ← withHeartbeats (enumerate e)
    for o in offers do
      let equation ← mkForallFVars xs (← mkEq e o.result) (generalizeNondepLet := false)
      let proof ← mkLambdaFVars xs o.proof (generalizeNondepLet := false)
      let thm := Declaration.thmDecl { name := `shadowReplay, levelParams := decl.levelParams,
                                       type := equation, value := proof }
      match (← getEnv).addDeclCore 10000000 defaultMaxRecDepth.toUSize thm none with
      | .ok _ => pure ()
      | .error _ => throwError "kernel rejected {decl.name} at {path}: {o.rules}"
    let (_, decision) := rank ⟨"unmeasured", none, fun _ => none⟩ offers
    IO.println (Json.mkObj [("declaration", toJson decl.name), ("path", toJson path),
      ("discoveryHeartbeats", toJson beats), ("localEquationsReplayed", toJson offers.size),
      ("decision", toJson decision), ("installed", toJson false)]).compress
  match e with
  | .lam n t b bi =>
    withLocalDecl n bi t fun x =>
      visit decl (xs.push x) (path ++ ".body") (b.instantiate1 x) fuel
  | .letE n t v b nd =>
    visit decl xs (path ++ ".value") v fuel
    withLetDecl n t v (nondep := nd) fun x =>
      visit decl (xs.push x) (path ++ ".in") (b.instantiate1 x) fuel
  | .app f a =>
    visit decl xs (path ++ ".fn") f fuel
    visit decl xs (path ++ ".arg") a fuel
  | .mdata _ b | .proj _ _ b => visit decl xs (path ++ ".inner") b fuel
  | _ => pure ()

def main (args : List String) : IO Unit := do
  let [mod] := args | throw (IO.userError "expected compiled module name")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod.toName}, {module := `LeanNative.Rewrite.OrderedOffers}] {}
  let some idx := env.getModuleIdx? mod.toName | throw (IO.userError "module not found")
  let scan : MetaM Unit := do
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let some (.defnInfo d) := env.find? n | continue
      if (d.value.find? (·.isAppOfArity ``Array.foldl 7)).isSome then visit d #[] "root" d.value 512
  discard <| scan.toIO { fileName := mod, fileMap := default } { env }
