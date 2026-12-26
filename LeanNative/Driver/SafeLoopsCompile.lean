import Lean
import Lean.Compiler.LCNF.EmitC
import LeanNative.Driver.SafeLoopsPin

/-!
# The safe loops, in a program that is elaborated already (`LeanNative/Driver/SafeLoopsCompile.lean`)

Lean elaborates and compiles the user's file as it stands. Nothing is added to it, so its names, its messages, its
effects and whether it is accepted are Lean's own. Only afterwards the compiler, not the elaborator, runs again:

1. the declarations of the program are compiled once more as they are, and this must give the statements of stock's C text.
   A program for which it does not (an attribute, an option or a compiler pass that was there only for a while) keeps
   stock's code;
2. the definitions that the `@[csimp]` theorems of `Transform/SafeLoops.lean` put in are added, each checked by Lean's
   kernel here, and compiled; the entries of the theorems were recorded from the pinned module and are added as an import adds them; and
   the same declarations of the program are compiled the same way.

So the two results differ by the `@[csimp]` theorems alone. A program that brings its own compiler pass or constant
folder is not compiled again, so none of its code runs in either step.
-/
namespace LeanNative.Driver.SafeLoops
open Lean Compiler

private def groundExt : EnvExtension LCNF.SimpleGroundExtState :=
  private_of% Lean.Compiler.LCNF.SimpleGroundExpr Lean.Compiler.LCNF.simpleGroundDeclExt

private def specCacheExt : SimplePersistentEnvExtension LCNF.Specialize.CacheEntry LCNF.Specialize.Cache :=
  private_of% Lean.Compiler.LCNF.Specialize Lean.Compiler.LCNF.Specialize.specCacheExt

/-- Takes back what compiling the declarations of this file has recorded. What is missing here shows in step 1. -/
private def forgetCode (env : Environment) : Environment :=
  let env := LCNF.baseExt.setState env {}
  let env := LCNF.monoExt.setState env {}
  let env := LCNF.impureExt.setState env {}
  let env := LCNF.impureSigExt.setState env {}
  let env := LCNF.declOrderExt.setState env ([], {})
  let env := LCNF.auxDeclCacheExt.setState env ([], {})
  let env := closedTermCacheExt.setState env {}
  let env := groundExt.setState env {}
  let env := IR.declMapExt.toEnvExtension.modifyState env fun s => { s with state := ([], {}) }
  let env := LCNF.specExtension.toEnvExtension.modifyState env fun s => { s with state := ([], {}) }
  let env := LCNF.UnreachableBranches.functionSummariesExt.toEnvExtension.modifyState env fun s => { s with state := ([], {}) }
  specCacheExt.toEnvExtension.modifyState env fun s =>
    { s with state := ([], { s.state.2 with map₂ := {} }) }

/-- The groups of declarations of this file that were compiled together, in their order. -/
private def compiledGroups (env : Environment) : Array (Array Name) := Id.run do
  let mut seen : NameSet := {}
  let mut groups := #[]
  for d in (IR.getDecls env).reverse do
    if seen.contains d.name || (env.getModuleIdxFor? d.name).isSome then continue
    let some info := env.find? d.name | continue
    let group := match info with
      | .defnInfo v => v.all.toArray
      | .opaqueInfo v => v.all.toArray
      | _ => #[d.name]
    let group := if group.contains d.name then group else #[d.name]
    seen := group.foldl (·.insert ·) seen
    groups := groups.push group
  return groups

private def compileAll (groups : Array (Array Name)) : CoreM Unit :=
  groups.forM (LCNF.main · {})

/-- `add` and then the declarations of the program, compiled from nothing; and the functions that `add` compiled. A
    declaration to which `add` gives another is not compiled: the other one is, in its place. -/
private def compiledAgain (env : Environment) (add : CoreM (NameMap Name)) : IO (Environment × NameSet) := do
  let act : CoreM NameSet := do
    let other ← add
    let own := (LCNF.impureExt.getState (← getEnv)).foldl (fun s n _ => s.insert n) {}
    compileAll ((compiledGroups env).map (·.map fun n => (other.find? n).getD n))
    return own
  let (own, s) ← act.toIO { fileName := "", fileMap := "".toFileMap } { env := forgetCode env }
  if s.messages.hasErrors then throw <| .userError "a message of the compiler"
  return (s.env, own)

/-- `n` and what it needs of `own`, every constant after those it mentions. A path from one constant to another meets
    each at most once, so the number of constants is enough for `depth`. -/
private def visit (own : NameMap ConstantInfo) (depth : Nat) (n : Name) :
    StateM (NameSet × Array ConstantInfo) Unit := do
  let depth + 1 := depth | return
  let some info := own.find? n | return
  if (← get).1.contains n then return
  modify fun s => (s.1.insert n, s.2)
  -- the code of a recursive definition is that of this partner
  visit own depth (mkUnsafeRecName n)
  for m in info.getUsedConstantsAsSet do visit own depth m
  modify fun s => (s.1, s.2.push info)

private def toDeclaration : ConstantInfo → CoreM Declaration
  | .defnInfo v => return if v.safety matches .safe then .defnDecl v else .mutualDefnDecl [v]
  | .thmInfo v => return .thmDecl v
  | .opaqueInfo v => return .opaqueDecl v
  | c => throwError "unexpected kind of declaration: {c.name}"

/-- What `own` declares privately, under a name that no file can declare. Lean gives the helpers of a proof the same private
    name in every module, and an environment has room for one such name in all that is not imported. -/
private def unlikeAny (own : NameMap ConstantInfo) (n : Name) : Name :=
  if isPrivateName n && own.contains n then .num `LeanNative._pinned 0 ++ n else n

private def renamed (f : Name → Name) (info : ConstantInfo) : ConstantInfo :=
  let on (e : Expr) := e.replace fun | .const n us => some (.const (f n) us) | _ => none
  match info with
  | .defnInfo v => .defnInfo { v with name := f v.name, type := on v.type, value := on v.value, all := v.all.map f }
  | .thmInfo v => .thmInfo { v with name := f v.name, type := on v.type, value := on v.value, all := v.all.map f }
  | .opaqueInfo v => .opaqueInfo { v with name := f v.name, type := on v.type, value := on v.value, all := v.all.map f }
  | c => c

/-- Whether Lean's own library declares `n`. -/
private def ofLibrary (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i => [`Init, `Std, `Lean].contains env.header.moduleNames[i]!.getRoot

/-- Adds `roots` and what they need of `d`, each checked by the kernel, and compiles them. -/
def addPinned (d : ModuleData) (notes : Notes) (roots : Array Name) : CoreM Unit := do
  let own : NameMap ConstantInfo := d.constants.foldl (fun m c => m.insert c.name c) {}
  let (_, needed, infos) := (roots.forM (visit own (d.constants.size + 1))).run ({}, #[])
  -- helpers that Lean made here for a definition of the library, and made there too
  let there (info : ConstantInfo) : CoreM Bool := do
    let some old := (← getEnv).find? info.name | return false
    unless ofLibrary (← getEnv) info.name && old.type == info.type && old.value? == info.value? do
      throwError "{info.name} is declared already"
    return true
  let infos ← infos.filterM fun info => return !(← there info)
  let name := unlikeAny own
  let infos := infos.map (renamed name)
  for info in infos do
    let decl ← toDeclaration info
    match (← getEnv).addDeclCore 0 defaultMaxRecDepth.toUSize decl none with
    | .ok env => setEnv env
    | .error e => throwKernelException e
  let mut env ← getEnv
  for (n, numParams, numDiscrs, altInfos, uElimPos?, discrInfos) in notes.matchers do
    if needed.contains n then
      env := Meta.Match.Extension.addMatcherInfo env (name n) { numParams, numDiscrs, altInfos, uElimPos?, discrInfos, overlaps := {} }
  for (n, kind) in notes.inlined do
    if needed.contains n then env := inlineAttrs.ext.addEntry (asyncDecl := name n) env (name n, kind)
  for (n, args) in notes.specialized do
    if needed.contains n then env ← ofExcept (specializeAttr.setParam env (name n) args)
  setEnv env
  for info in infos do
    if (info matches .defnInfo _ && (isUnsafeRecName? info.name).isNone) || infos.any (·.name == mkUnsafeRecName info.name) then
      LCNF.main #[info.name] {}

/-- Adds the definitions that the `@[csimp]` theorems of `d` put in, and switches the theorems on. -/
def addLoops (d : ModuleData) : CoreM Unit := do
  addPinned d safePin.notes (safePin.notes.rules.map (·.toDeclName))
  for r in safePin.notes.rules do
    if let some e := (CSimp.ext.getState (← getEnv)).map.find? r.fromDeclName then
      unless ofLibrary (← getEnv) e.thmName do throwError "{r.fromDeclName} has a replacement"
    modifyEnv (CSimp.ext.addEntry · r)

/-- The statements of a C text, in any order and without the numbers of the variables: a second run of the compiler
    numbers the variables another way, and it orders the parameters of a join point by the hash of their numbers. -/
private def tally (c : String) : UInt64 := Id.run do
  let mut sum := 0
  let mut word : UInt64 := 7
  let mut digits := false
  for b in c.toUTF8 do
    if b == 59 || b == 10 || b == 44 || b == 40 || b == 32 then
      sum := sum + mixHash word 11
      word := 7
      digits := false
    else if 48 ≤ b && b ≤ 57 && digits then pure ()
    else
      digits := b == 95
      word := mixHash word b.toUInt64
  return sum + mixHash word 11

/-- The functions that `c` calls or makes closures of. -/
private def callees (c : LCNF.Code .impure) (s : Array Name) : Array Name := Id.run do
  let mut s := s
  let mut todo := #[c]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    match c with
    | .let d k =>
      match d.value with
      | .fap g _ _ | .pap g _ _ => s := s.push g
      | _ => pure ()
      todo := todo.push k
    | .jp d k => todo := (todo.push d.value).push k
    | .cases cs => todo := todo ++ cs.alts.map (·.getCode)
    | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) .. | .inc (k := k) .. | .dec (k := k) ..
    | .del (k := k) .. => todo := todo.push k
    | .jmp .. | .return .. | .unreach .. => pure ()
  return s

/-- `env` without the functions in `own` that nothing else in it reaches. -/
private def withoutUnused (env : Environment) (own : NameSet) : Environment := Id.run do
  let decls := LCNF.impureExt.getState env
  let mut todo := decls.foldl (fun s n _ => if own.contains n then s else s.push n) #[]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some { value := .code c, .. } := decls.find? n then todo := callees c todo
  let unused := own.toList.filter (!seen.contains ·)
  let env := LCNF.impureExt.modifyState env fun s => unused.foldl (·.erase ·) s
  let gone := NameSet.ofList unused
  LCNF.declOrderExt.modifyState env fun (l, _) =>
    let l := l.filter (!gone.contains ·)
    (l, NameSet.ofList l)

/-- Whether the program brings code that the compiler would run. -/
private def extendsCompiler (env : Environment) : Bool :=
  let names (m : LCNF.PassManager) := #[m.basePasses, m.monoPasses, m.monoPassesNoLambda, m.impurePasses].map (·.map (·.name))
  let count (m : SMap Name LCNF.Simp.ConstantFold.Folder) : Nat := m.fold (fun n _ _ => n + 1) 0
  let (passes, manager) := LCNF.passManagerExt.getState env
  let (folders, all) := LCNF.Simp.ConstantFold.folderExt.getState env
  !passes.isEmpty || names manager != names LCNF.builtinPassManager || !folders.isEmpty ||
    count all != count LCNF.Simp.ConstantFold.builtinFolders ||
    (Array.range env.header.moduleNames.size).any fun i =>
      !(LCNF.passManagerExt.getModuleEntries env i).isEmpty ||
        !(LCNF.Simp.ConstantFold.folderExt.getModuleEntries env i).isEmpty

/-- The declarations of the safe loops, unless the program has one of their names. -/
def loadFor (env : Environment) (stockC : String) : IO (Except String ModuleData) := do
  let d ← match ← safePin.load with
    | .ok d => pure d
    | why => return why
  if (stockC.splitOn "LeanNative_SafeLoops").length > 1 ||
      d.constNames.any fun n => n.getRoot == `LeanNative && env.contains n then
    return .error "the program has names of the safe loops"
  return .ok d

/-- The reasons of `withLoops` that have nothing to do with the loops that are added. -/
def general : List String := ["a file of the module system", "Init is not imported", "the program extends the compiler",
  "compiled again, the program differs", "no loop to replace"]

/-- What `build-exe` compiles: the program of `env`, whose C text by stock Lean is `stockC`, with the loops of `d?` and with
    what `more` adds (`FlatLoops.addFlat`); or the reason why it stays as it is. `env` itself is not changed. -/
def withLoops (env : Environment) (stockC : String) (d? : Option ModuleData)
    (more : CoreM (NameMap Name) := pure {}) : IO (Except String Environment) := do
  if env.header.isModule then return .error "a file of the module system"
  unless env.header.moduleNames.contains `Init do return .error "Init is not imported"
  if extendsCompiler env then return .error "the program extends the compiler"
  let text (env : Environment) : IO String :=
    Prod.fst <$> (LCNF.emitC env.mainModule).toIO { fileName := "", fileMap := "".toFileMap } { env }
  try
    let (again, _) ← compiledAgain env (pure {})
    -- Lean marks some helpers of an inductive type as not to be compiled after it has compiled them
    let kept := LCNF.impureExt.getState again
    let gone := (LCNF.impureExt.getState env).foldl (init := NameSet.empty) fun s n _ =>
      if kept.contains n || isExport env n then s else s.insert n
    let want := tally (← if gone.isEmpty then pure stockC else text (withoutUnused env gone))
    unless tally (← text again) == want do return .error "compiled again, the program differs"
    let (new, own) ← compiledAgain env ((d?.forM addLoops) *> more)
    let new := withoutUnused new own
    if tally (← text new) == want then return .error "no loop to replace"
    return .ok new
  catch e => return .error s!"{e}"

end LeanNative.Driver.SafeLoops
