import Lean
import Entry.Filter
import Entry.Spec

/-!
# Which functions of a program get an entry

`build-exe` hands over the module of the program as an `.olean` file and the names of functions on `Array UInt32`. A function `f`
is accepted if the kernel accepts a theorem `f = Entry.multiplesOf3`, or the same for another function that has a plan. Names are not
looked at. How the proof is found does not matter: the search may fail, but it cannot make the kernel accept anything.

The definitions of the program are read from the file as data and given to the kernel again, on top of the toolchain's modules and
`Entry.Spec`. Nothing of the program is run here, and no theorem of the program is believed. The initializers that run are those of the
toolchain's modules that the program imports.
-/

namespace Entry.Gate

open Lean Meta

/-- A function that has a plan, and the plan. That the plan computes it is a theorem: `multiplesOf3_correct`. -/
structure Known where
  spec : Name
  plan : Plan

def known : List Known := [{ spec := ``Entry.multiplesOf3, plan := filterPlan }]

/-- The function of the program and its proof. -/
structure Accepted where
  plan : Plan
  statement : String
  axioms : List Name

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Adds the definition or theorem `n` of `source` and, before it, those that it uses. The kernel checks each. A name that `start` has
too is refused: it would be read as the other function. -/
def addAgain (source : Name → Option ConstantInfo) (start : Environment) (n : Name) : (depth : Nat := 256) → CoreM Unit
  | 0 => throwError "{n}: too many definitions deep"
  | depth + 1 => do
    let some c := source n | unless (← getEnv).contains n do throwError "{n} is not in the program"
    if start.contains n then throwError "{n} has the name of another function"
    if (← getEnv).contains n then return
    let decl ← match c with
      | .defnInfo d => if d.safety == .safe then pure (Declaration.defnDecl d) else throwError "{n} is unsafe or partial"
      | .thmInfo t => pure (.thmDecl t)
      | _ => throwError "{n} is not a definition"
    for u in c.type.getUsedConstants ++ (c.value? (allowOpaque := true)).elim #[] (·.getUsedConstants) do addAgain source start u depth
    add decl
where add (decl : Declaration) : CoreM Unit := do
  setEnv (← ofExceptKernelException ((← getEnv).addDeclCore (Core.getMaxHeartbeats {}).toUSize defaultMaxRecDepth.toUSize decl none))

/-- Tries to prove that two tests of a word are the same. -/
def sameTest (goal : MVarId) : MetaM Unit := do
  let script ← `(tactic| first
    | rfl
    | (rw [Bool.eq_iff_iff]
       simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false,
         Bool.not_not, bne, beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not, beq_eq_false_iff_ne, bne_eq_false_iff_eq,
         bne_iff_ne, ne_eq, gt_iff_lt, ge_iff_le, ← UInt32.toNat_inj, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le,
         UInt32.toNat_mod, UInt32.toNat_div, UInt32.toNat_mul, UInt32.toNat_add, UInt32.toNat_sub, UInt32.toNat_and,
         UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
       omega)
    | grind)
  let (left, _) ← Elab.runTactic goal script
  unless left.isEmpty do throwError "goals are left"

/-- The body of a definition, without the definitions of the program, if it is `xs.filter p` over the whole array `xs`: the test `p`. -/
def filterOf? (own : Name → Bool) (body xs : Expr) : MetaM (Option Expr) := do
  let body := (← zetaReduce (← instantiateMVars (← deltaExpand body own))).headBeta.consumeMData
  let (``Array.filter, #[elem, p, ys, start, stop]) := body.getAppFnArgs | return none
  unless elem.isConstOf ``UInt32 && ys.consumeMData == xs do return none
  unless ← withReducibleAndInstances (isDefEq start (mkNatLit 0) <&&> isDefEq stop (← mkAppM ``Array.size #[xs])) do return none
  return some p

/-- A proof of `f = k.spec`, from a proof that the tests are the same. -/
def equation? (own : Name → Bool) (f : Name) (k : Known) : MetaM (Except String (Expr × Expr)) := do
  let statement ← mkEq (mkConst f) (mkConst k.spec)
  let words := mkApp (mkConst ``Array [0]) (mkConst ``UInt32)
  withLocalDeclD `xs words fun xs => do
    let some p ← filterOf? own (mkApp (mkConst f) xs) xs | return .error "not a filter"
    let some q ← filterOf? (· == k.spec) (mkApp (mkConst k.spec) xs) xs | throwError "{k.spec} is no filter"
    let test? ← withLocalDeclD `x (mkConst ``UInt32) fun x => do
      let goal ← mkFreshExprMVar (← mkEq (mkApp p x).headBeta (mkApp q x).headBeta)
      try
        sameTest goal.mvarId!
        return some (← mkFunExt (← mkLambdaFVars #[x] (← instantiateMVars goal)))
      catch _ => return none
    let some test := test? | return .error "a filter with a test that no entry has"
    let filter ← withLocalDeclD `p (← inferType q) fun p => do
      mkLambdaFVars #[p] (← mkAppM ``Array.filter #[p, xs, mkNatLit 0, ← mkAppM ``Array.size #[xs]])
    return .ok (statement, ← mkFunExt (← mkLambdaFVars #[xs] (← mkCongrArg filter test)))

/-- Decides about one function. An error is the reason for the receipt. -/
def accept (program : NameMap ConstantInfo) (f : Name) : CoreM (Except String Accepted) := do
  let start ← getEnv
  try
    addAgain program.find? start f
    let before ← getEnv
    let mut why := "no entry"
    for k in known do
      match ← (equation? (fun n => program.contains n && !start.contains n) f k).run' with
      | .error e => why := e
      | .ok (statement, proof) =>
        -- the lemmas that the search has made are checked again too
        let made ← getEnv
        setEnv before
        for u in proof.getUsedConstants do
          addAgain (fun n => if before.contains n then none else made.find? n) before u
        let name := `Entry.Gate.equation
        addAgain.add (.thmDecl { name, levelParams := [], type := statement, value := proof })
        let axioms ← collectAxioms name
        unless axioms.all (allowed.contains ·) do return .error s!"the proof uses {axioms.toList}"
        return .ok { plan := k.plan, statement := s!"{f} = {k.spec}", axioms := axioms.toList }
    return .error why
  catch e => return .error (← e.toMessageData.toString)
  finally setEnv start

/-- Decides about functions of the module in the file `main`. `sysroot` is the toolchain, `spec` the compiled `Entry.Spec`. -/
unsafe def acceptAll (sysroot spec main : System.FilePath) (fs : List Name) : IO (List (Except String Accepted)) := do
  searchPathRef.set [sysroot / "lib" / "lean"]
  let (module, _) ← readModuleData main
  let program : NameMap ConstantInfo := module.constants.foldl (fun m c => m.insert c.name c) {}
  let arts : NameMap ImportArtifacts := NameMap.insert {} `Entry.Spec (.ofArrays #[#[spec]])
  for i in module.imports do
    unless ← (sysroot / "lib" / "lean" / (System.mkFilePath (i.module.components.map toString))).addExtension "olean" |>.pathExists do
      throw (.userError s!"{i.module} is not a module of the toolchain")
  enableInitializersExecution
  let env ← importModules (arts := arts) (loadExts := true) (module.imports.push { module := `Entry.Spec }) {}
  let (answers, _) ← (fs.mapM (accept program)).toIO { fileName := "", fileMap := "".toFileMap, maxHeartbeats := Core.getMaxHeartbeats {} } { env }
  return answers

end Entry.Gate
