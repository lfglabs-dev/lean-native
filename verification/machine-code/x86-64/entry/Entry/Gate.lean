import Lean
import Entry.Plans
import Entry.Spec
import LeanNative.Driver.ReplaceGate

/-!
# Which functions of a program get an entry

`build-exe` hands over the module of the program as an `.olean` file and the names of functions on `Array UInt32`. This file looks for
a proof of `f = PlanName.denote p` for the name `p` of a plan, and writes it as the module `EntryProof`, an `.olean` file. Names are not looked at. Nothing here decides: `Accept.lean` gives the file to the replacement gate of the root
package in another process.

The search runs tactics, with the initializers of the toolchain's modules that the program imports. The definitions of the program are
read from the file as data and given to the kernel again; nothing of the program is run.
-/

namespace Entry.Gate

open Lean Meta

deriving instance ToExpr for PlanName

/-- `PlanName.denote p` as an expression. -/
def denoteExpr (p : PlanName) : Expr := mkApp (mkConst ``PlanName.denote) (toExpr p)

/-- A function of the program, the module that proves `f = PlanName.denote p`, and that theorem. -/
structure Found where
  fn : String
  file : String
  sha256 : String
  thm : String
  deriving ToJson, FromJson

def proofModule : Name := `EntryProof
def theoremName : Name := `EntryProof.equation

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

/-- A proof of `f = PlanName.denote plan`, from a proof that the tests are the same. -/
def equation? (own : Name → Bool) (f : Name) (plan : PlanName) : MetaM (Except String (Expr × Expr)) := do
  let statement ← mkEq (mkConst f) (denoteExpr plan)
  let words := mkApp (mkConst ``Array [0]) (mkConst ``UInt32)
  withLocalDeclD `xs words fun xs => do
    let some p ← filterOf? own (mkApp (mkConst f) xs) xs | return .error "not a filter"
    let some right ← whnfUntil (mkApp (denoteExpr plan) xs) ``Array.filter | throwError "{denoteExpr plan} is no filter"
    let some q ← filterOf? (fun _ => false) right xs | throwError "{denoteExpr plan} is no filter of the whole array"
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

/-- Looks for a plan whose function `f` equals, and writes the proof in `dir`, on top of `fresh`: the program and `Entry.Spec`
as they were compiled. An error is the reason for the receipt. -/
def find (program : NameMap ConstantInfo) (fresh : Environment) (dir : System.FilePath) (f : Name) :
    CoreM (Except String Found) := do
  let start ← getEnv
  try
    addAgain program.find? start f
    let words := mkApp (mkConst ``Array [0]) (mkConst ``UInt32)
    unless ← (isDefEq (← getConstInfo f).type (← mkArrow words words)).run' do return .error "not a function from one array of words to another"
    let mut why := "no entry"
    for p in PlanName.all do
      match ← (equation? (fun n => program.contains n && !start.contains n) f p).run' with
      | .error e => why := e
      | .ok (statement, proof) =>
        -- the lemmas that the search has made
        let made ← getEnv
        setEnv fresh
        for u in proof.getUsedConstants do
          addAgain (fun n => if fresh.contains n then none else made.find? n) fresh u
        addAgain.add (.thmDecl { name := theoremName, levelParams := [], type := statement, value := proof })
        IO.FS.createDirAll dir
        let file := dir / "EntryProof.olean"
        writeModule ((← getEnv).setMainModule proofModule) file
        let some sha256 := (← LeanNative.Replace.Gate.digests #[file])[0]? | throwError "no digest"
        return .ok { fn := toString f, file := file.toString, sha256, thm := toString theoremName }
    return .error why
  catch e => return .error (← e.toMessageData.toString)
  finally setEnv start

/-- Looks at functions of the module in the file `main`. `sysroot` is the toolchain, `spec` the compiled `Entry.Spec`. The proofs go
to directories in `dir`. -/
unsafe def findAll (sysroot spec main dir : System.FilePath) (fs : List Name) : IO (List (Except String Found)) := do
  searchPathRef.set [sysroot / "lib" / "lean"]
  let (module, _) ← readModuleData main
  let program : NameMap ConstantInfo := module.constants.foldl (fun m c => m.insert c.name c) {}
  let arts : NameMap ImportArtifacts := ({} : NameMap ImportArtifacts).insert `Entry.Spec (.ofArrays #[#[spec]])
  for i in module.imports do
    unless ← (sysroot / "lib" / "lean" / (System.mkFilePath (i.module.components.map toString))).addExtension "olean" |>.pathExists do
      throw (.userError s!"{i.module} is not a module of the toolchain")
  -- fails when the program has a name of `Entry.Spec`
  let both ← (importModules (arts := arts.insert `Main (.ofArrays #[#[main]])) (loadExts := false)
    #[{ module := `Main }, { module := `Entry.Spec }] {}).toBaseIO
  let fresh ← match both with
    | .ok env => pure env
    | .error e => return fs.map fun _ => .error (toString e)
  enableInitializersExecution
  let env ← importModules (arts := arts) (loadExts := true) (module.imports.push { module := `Entry.Spec }) {}
  let ctx : Core.Context := { fileName := "", fileMap := "".toFileMap, maxHeartbeats := Core.getMaxHeartbeats {} }
  let search : CoreM (List (Except String Found)) :=
    fs.zipIdx.mapM fun ((f, i) : Name × Nat) => find program fresh (dir / s!"proof{i}") f
  let (answers, _) ← search.toIO ctx { env }
  return answers

end Entry.Gate
