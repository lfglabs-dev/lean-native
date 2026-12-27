import Entry.Gate

/-!
# The compiled code of an accepted function

The gate's theorem is about the value of `f`. A value does not show that the code prints (`dbgTrace`) or reports a panic. So the code is
looked at here, with the two checks of the root package, `Gate.loudCall?` and `Gate.followsStock`.

Both read the last phase of the compiler, which an `.olean` file does not have. It has the phase before, `mono`, of `f` and of all functions
compiled with it. `code` puts these into an environment with the toolchain's modules only, and lets the compiler do its last steps again.
Nothing of the program is run: no extension, attribute or compiler pass of the program is loaded. The file does not
show what an option or a pass of the program did after `mono` (`compiler.extract_closed`, `compiler.reuse`), nor whether stock's C text
belongs to the file: `build-exe`, which has the last phase itself, has to look at that.
-/

namespace Entry.Gate

open Lean LeanNative.Replace LeanNative.Driver Compiler

/-- What the code of `xs.filter p` may call besides `Gate.quiet`: arithmetic, comparisons and the array accesses of the loop. None prints
or reports a panic. Two things can still end the program: a capacity of `Array.mkEmpty` that is no small number, for which see `emptyArrays`,
and a lack of memory, at which nobody looks. -/
def quietHere (n : Name) : Bool :=
  [``UInt32.add, ``UInt32.sub, ``UInt32.mul, ``UInt32.div, ``UInt32.mod, ``UInt32.land, ``UInt32.lor, ``UInt32.xor,
    ``UInt32.decEq, ``UInt32.decLt, ``UInt32.decLe, ``UInt32.toNat, ``Nat.mod, ``USize.ofNat, ``USize.add, ``USize.decEq,
    ``USize.decLt, ``Array.size, ``Array.usize, ``Array.ugetBorrowed, ``Array.push, ``Array.mkEmpty].contains n

/-- The functions of the program whose stored code `f` reaches, `f` first. One that is not Lean code is left out, so it counts as
called, not as code. -/
partial def stored (program : Environment) (own : Name → Bool) (f : Name) : Array (LCNF.Decl .pure) :=
  go 0 #[f]
where
  go (i : Nat) (names : Array Name) : Array (LCNF.Decl .pure) :=
    let decls := names.filterMap decl?
    if i < names.size then
      let next := ((names[i]?.bind decl?).map callees).getD #[]
      go (i + 1) (next.foldl (fun ns n => if ns.contains n || !own n then ns else ns.push n) names)
    else decls
  decl? (n : Name) : Option (LCNF.Decl .pure) := do
    let d ← LCNF.getDeclCore? program LCNF.monoExt n
    guard (d.value matches .code _)
    return d
  callees (d : LCNF.Decl .pure) : Array Name :=
    let (_, ns) := (d.value.forCodeM fun c => c.forM fun c => do
      if let .let { value := .const g .., .. } _ := c then modify (·.push g) : StateM (Array Name) Unit).run #[]
    ns

/-- Each `Array.mkEmpty` in the code gets the literal 0. -/
def emptyArrays (d : LCNF.Decl .pure) : Bool :=
  let lets : Array (LCNF.LetDecl .pure) := ((d.value.forCodeM fun c => c.forM fun c => do
    if let .let l _ := c then modify (·.push l) : StateM _ Unit).run #[]).2
  lets.all fun l => match l.value with
    | .const n _ args _ => n != ``Array.mkEmpty || args.back?.any fun
      | .fvar x => lets.any fun l => l.fvarId == x && (l.value matches .lit (.nat 0))
      | _ => false
    | _ => true

/-- Runs passes of the compiler one after the other, as the compiler does. -/
def passes (ps : Array LCNF.Pass) (decls : Array (LCNF.Decl .pure)) : LCNF.CompilerM Unit :=
  have : Inhabited (LCNF.CompilerM ((pu : LCNF.Purity) × Array (LCNF.Decl pu))) := ⟨throwError "a pass out of order"⟩
  discard <| ps.foldlM (init := (⟨.pure, decls⟩ : (pu : LCNF.Purity) × Array (LCNF.Decl pu))) fun state pass => LCNF.withPhase pass.phase do
    state.1.withAssertPurity pass.phase.toPurity fun h => return ⟨_, ← pass.run (h ▸ state.2)⟩

/-- The steps of the compiler after `saveMono`, for functions whose code calls nothing later in the list. -/
def finish (decls : Array (LCNF.Decl .pure)) : LCNF.CompilerM Unit := do
  let manager ← LCNF.getPassManager
  let some i := manager.monoPassesNoLambda.findIdx? (·.name == `saveMono) | throwError "the compiler has no pass saveMono"
  for group in ← LCNF.splitScc decls do
    group.forM (·.saveMono)
    -- the passes look up the variables of the code in the compiler's state
    let group ← group.mapM (·.internalize)
    passes (manager.monoPassesNoLambda.extract (i + 1) ++ manager.impurePasses) group

/-- Puts the definition of `f` and its compiled code into the current environment, which has the toolchain's modules. -/
def code (program : Environment) (own : Name → Bool) (f : Name) : CoreM (Array (LCNF.Decl .pure)) := do
  let start ← getEnv
  addAgain (fun n => if own n then program.find? n else none) start f
  for (n, _) in (← getEnv).constants.map₂.toList do
    if let some k := getInlineAttribute? program n then
      setEnv (← ofExcept (setInlineAttribute (← getEnv) n k))
  let decls := stored program own f
  (finish decls).run
  return decls

/-- The definition is written as a function of one parameter. Its type and the theorem say that this is an array of words, and give an
array of words. The compiler would make a function of `def f := mkF 3` too; such definitions are refused, like constants. -/
def oneParameter (value : Expr) : Bool :=
  match value.consumeMData with
  | .lam _ _ body _ => !body.consumeMData.isLambda
  | _ => false

/-- Why the compiled code of `f` cannot be replaced: it is not a function of one parameter, it calls something that may have an effect,
or it is not what the toolchain alone makes of the definition. -/
def refusal? (f : Name) (symbol : String) (stored : Array (LCNF.Decl .pure)) : CoreM (Option String) := do
  unless oneParameter ((← getConstInfo f).value?.getD (mkConst f)) do return some s!"code: {f} is not written with one parameter"
  let some d ← LCNF.getLocalImpureDecl? f | return some s!"code: {f} has none"
  if d.params.size != 1 then return some s!"code: {f} has {d.params.size} parameters, not one"
  if let some c ← Gate.loudCall? f quietHere then return some s!"code: reaches {c}"
  unless stored.all emptyArrays do return some "code: reaches Array.mkEmpty with a capacity"
  unless (← Gate.followsStock [symbol]).contains symbol do return some "code: not what the toolchain makes of the definition"
  return none

/-- Where the compiler notes the functions that it has not compiled yet. -/
def postponed : Name := `Lean.Compiler.LCNF.postponedCompileDeclsExt

unsafe def codeRefusalUnsafe (sysroot main : System.FilePath) (f : Name) (symbol : String) : IO (Option String) := do
  let lib ← IO.FS.realPath (sysroot / "lib" / "lean")
  searchPathRef.set [lib]
  LeanNative.IR.toolchainLibCache.set (some lib)
  let (module, _) ← readModuleData main
  for i in module.imports do
    -- their initializers run below
    unless [`Init, `Std].contains i.module.getRoot && (← LeanNative.IR.isToolchainModule i.module) do
      return some s!"code: {i.module} is not a module of Init or Std"
  -- a file with `module` is spread over several files, and the compiler can leave its functions for later (`compiler.postponeCompile`)
  if module.isModule || module.entries.any fun (n, es) => n == postponed && !es.isEmpty then return some "code: written with `module`"
  let arts := ({} : NameMap ImportArtifacts).insert `Main (.ofArrays #[#[main]])
  let program ← importModules (arts := arts) (loadExts := false) #[{ module := `Main }] {}
  -- `getDeclCore?` searches the code by name, `build-exe` reads all of it in order: they agree if each name has one entry, sorted as the compiler does
  let some at_ := program.getModuleIdx? `Main | return some "code: the program has no module"
  let kept := LCNF.monoExt.getModuleEntries program at_
  unless (List.range kept.size).all fun i => match kept[i]?, kept[i + 1]? with
      | some a, some b => a.name.quickLt b.name
      | _, _ => true do
    return some "code: a function has two compiled codes, or they are not in the compiler's order"
  let names : NameSet := (module.constNames ++ module.extraConstNames).foldl (·.insert ·) {}
  enableInitializersExecution
  let env ← importModules (loadExts := true) module.imports {}
  let ctx : Core.Context := { fileName := "", fileMap := "".toFileMap, maxHeartbeats := Core.getMaxHeartbeats {} }
  try
    let (why, _) ← (do refusal? f symbol (← code program names.contains f) : CoreM _).toIO ctx { env }
    return why
  catch e => return some s!"code: {e}"

/-- Looks at the code of `f` in the module of the program, the file `main`. An error is a refusal. The file must be one that Lean's compiler
wrote. One made by other means can end the process while its code is read; then nothing is accepted. But it can also say about its code what
`build-exe` reads in another way. The known case, two codes for one name, is refused; no claim is made for other cases. -/
@[implemented_by codeRefusalUnsafe]
opaque codeRefusal? (sysroot main : System.FilePath) (f : Name) (symbol : String) : IO (Option String)

end Entry.Gate
