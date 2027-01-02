import Lean

namespace LeanNative.Certs.KernelReplayGate

def defaultAllowedAxioms : List Lean.Name :=
  [`propext, `Classical.choice, `Quot.sound]

def forbiddenPlaceholderConst : Lean.Name :=
  .str .anonymous (String.ofList ['s', 'o', 'r', 'r', 'y', 'A', 'x'])

def isAllowedAxiomName (allowed : List Lean.Name) (ax : Lean.Name) : Bool :=
  ax != forbiddenPlaceholderConst && allowed.contains ax

def checkCleanLevel (fuel : Nat) (l : Lean.Level) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
    match l with
    | .zero => true
    | .param _ => true
    | .mvar _ => false
    | .succ u => checkCleanLevel f u
    | .max u v => checkCleanLevel f u && checkCleanLevel f v
    | .imax u v => checkCleanLevel f u && checkCleanLevel f v

def checkCleanExprAt (fuel : Nat) (depth : Nat) (e : Lean.Expr) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
    match e with
    | .bvar idx => idx < depth
    | .fvar _ => false
    | .mvar _ => false
    | .sort lvl => checkCleanLevel f lvl
    | .const nm lvls => nm != forbiddenPlaceholderConst && lvls.all (checkCleanLevel f)
    | .app fn arg => checkCleanExprAt f depth fn && checkCleanExprAt f depth arg
    | .lam _ dom body _ => checkCleanExprAt f depth dom && checkCleanExprAt f (depth + 1) body
    | .forallE _ dom body _ => checkCleanExprAt f depth dom && checkCleanExprAt f (depth + 1) body
    | .letE _ ty val body _ =>
      checkCleanExprAt f depth ty &&
      checkCleanExprAt f depth val &&
      checkCleanExprAt f (depth + 1) body
    | .lit _ => true
    | .mdata _ inner => checkCleanExprAt f depth inner
    | .proj _ _ structExpr => checkCleanExprAt f depth structExpr

def checkCleanClosedExpr (fuel : Nat) (e : Lean.Expr) : Bool :=
  checkCleanExprAt fuel 0 e

private def pushNewConsts (consts : Array Lean.Name) (visited : Std.HashSet Lean.Name)
    (wl : Array Lean.Name) : Array Lean.Name :=
  consts.foldl (init := wl) fun acc c =>
    if visited.contains c then acc else acc.push c

private def pushNewList (consts : List Lean.Name) (visited : Std.HashSet Lean.Name)
    (wl : Array Lean.Name) : Array Lean.Name :=
  consts.foldl (init := wl) fun acc c =>
    if visited.contains c then acc else acc.push c

private def auditConeFuel (env : Lean.Environment) (allowed : List Lean.Name) :
    Nat → Array Lean.Name → Std.HashSet Lean.Name → Except String Unit
  | 0, wl, _ => if wl.isEmpty then .ok () else .error "cone_budget_exhausted"
  | f + 1, wl, visited =>
    match wl.back? with
    | none => .ok ()
    | some nm =>
      let wl := wl.pop
      if visited.contains nm then
        auditConeFuel env allowed f wl visited
      else if nm == forbiddenPlaceholderConst then
        .error s!"disallowed_const:{nm}"
      else
        let visited := visited.insert nm
        match env.find? nm with
        | none => auditConeFuel env allowed f wl visited
        | some (.axiomInfo val) =>
          if !isAllowedAxiomName allowed nm then
            .error s!"disallowed_const:{nm}"
          else
            auditConeFuel env allowed f (pushNewConsts val.type.getUsedConstants visited wl) visited
        | some ci =>
          let wl := pushNewConsts ci.type.getUsedConstants visited wl
          let wl := match ci.value? true with
            | some v => pushNewConsts v.getUsedConstants visited wl
            | none => wl
          let wl := match ci with
            | .inductInfo val => pushNewList val.ctors visited wl
            | .ctorInfo val => pushNewList [val.induct] visited wl
            | .recInfo val =>
              let wl := pushNewList val.all visited wl
              val.rules.foldl (init := wl) fun acc r =>
                pushNewConsts r.rhs.getUsedConstants visited acc
            | _ => wl
          auditConeFuel env allowed f wl visited

def auditAxiomCone (env : Lean.Environment) (allowed : List Lean.Name)
    (fuel : Nat) (roots : Array Lean.Name) : Except String Unit :=
  auditConeFuel env allowed fuel roots {}

private def formatKernelException : Lean.Kernel.Exception → String
  | .unknownConstant _ nm => s!"kernel_error:unknownConstant:{nm}"
  | .alreadyDeclared _ nm => s!"kernel_error:alreadyDeclared:{nm}"
  | .declTypeMismatch _ decl ty => s!"kernel_error:declTypeMismatch:{decl.getTopLevelNames}:{ty}"
  | .declHasMVars _ nm e => s!"kernel_error:declHasMVars:{nm}:{e}"
  | .declHasFVars _ nm e => s!"kernel_error:declHasFVars:{nm}:{e}"
  | .funExpected _ _ e => s!"kernel_error:funExpected:{e}"
  | .typeExpected _ _ e => s!"kernel_error:typeExpected:{e}"
  | .letTypeMismatch _ _ nm v ty => s!"kernel_error:letTypeMismatch:{nm}:{v}:{ty}"
  | .exprTypeMismatch _ _ e ty => s!"kernel_error:exprTypeMismatch:{e}:{ty}"
  | .appTypeMismatch _ _ fn arg _ => s!"kernel_error:appTypeMismatch:{fn}:{arg}"
  | .invalidProj _ _ e => s!"kernel_error:invalidProj:{e}"
  | .thmTypeIsNotProp _ nm ty => s!"kernel_error:thmTypeIsNotProp:{nm}:{ty}"
  | .other msg => s!"kernel_error:other:{msg}"
  | .deterministicTimeout => "kernel_error:deterministicTimeout"
  | .excessiveMemory => "kernel_error:excessiveMemory"
  | .deepRecursion => "kernel_error:deepRecursion"
  | .interrupted => "kernel_error:interrupted"

def replayKernelTheorem
    (env : Lean.Environment)
    (thmName : Lean.Name)
    (levelParams : List Lean.Name)
    (typeExpr proofExpr : Lean.Expr)
    (allowed : List Lean.Name := defaultAllowedAxioms)
    (exprFuel : Nat := 100000)
    (coneFuel : Nat := 1000000) : Except String Lean.Environment := do
  if !checkCleanClosedExpr exprFuel typeExpr then
    throw "unclean_type_expr"
  if !checkCleanClosedExpr exprFuel proofExpr then
    throw "unclean_proof_expr"
  let roots :=
    pushNewConsts typeExpr.getUsedConstants {} (pushNewConsts proofExpr.getUsedConstants {} #[])
  auditAxiomCone (env.setExporting false) allowed coneFuel roots
  let decl := Lean.Declaration.thmDecl {
    name := thmName
    levelParams := levelParams
    type := typeExpr
    value := proofExpr
  }
  match env.addDeclCore 0 4096 decl Option.none true with
  | .ok newEnv => .ok newEnv
  | .error ex => .error (formatKernelException ex)

theorem checkCleanClosedExpr_valid_term :
    checkCleanClosedExpr 16
      (.lam `n (.const `Nat [])
        (.app (.app (.const `Eq.refl [.succ .zero]) (.const `Nat [])) (.bvar 0))
        .default) = true := by
  decide

theorem checkCleanClosedExpr_rejects_unsound_mutants :
    checkCleanClosedExpr 16 (.const forbiddenPlaceholderConst [.zero]) = false ∧
    checkCleanClosedExpr 16 (.mvar ⟨`m⟩) = false ∧
    checkCleanClosedExpr 16 (.fvar ⟨`f⟩) = false ∧
    checkCleanClosedExpr 16 (.bvar 0) = false ∧
    checkCleanClosedExpr 16 (.sort (.mvar ⟨`u⟩)) = false ∧
    checkCleanClosedExpr 0 (.lit (.natVal 0)) = false := by
  decide

theorem isAllowedAxiomName_allows_standard_rejects_sorry_and_custom :
    isAllowedAxiomName defaultAllowedAxioms `propext = true ∧
    isAllowedAxiomName defaultAllowedAxioms `Classical.choice = true ∧
    isAllowedAxiomName defaultAllowedAxioms `Quot.sound = true ∧
    isAllowedAxiomName defaultAllowedAxioms forbiddenPlaceholderConst = false ∧
    isAllowedAxiomName [forbiddenPlaceholderConst] forbiddenPlaceholderConst = false ∧
    isAllowedAxiomName defaultAllowedAxioms `Custom.UnprovenAxiom = false := by
  decide

end LeanNative.Certs.KernelReplayGate
