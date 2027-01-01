import LeanNativeProofs

/-!
# What each pass changes, which functions are kernels, and what `main` reaches

  lake env lean --run verification/continuity/MeasureLevels.lean FILE.lean

`levels.py` runs this for each program beside `Measure.lean` and `MeasureRuntimeCalls.lean`, and joins the rows by name. It prints one
line of JSON about the module that the hybrid route of `build-exe` makes. It proves nothing and changes no build.

There are two graphs, and both are syntax; neither says what a run does.
- Source: an edge from a function of the program to each one that its LCNF body calls (`fap`) or makes a closure of (`pap`), as
  `collectCalleeNames` finds them. A *kernel* is a function on a cycle of this graph. What a called function outside the program does, such
  as a loop in Lean's library or a call of a closure that it was given, makes no edge.
- Optimized module, before `closeNativeCone` chooses the native functions: an edge for each `.call` (`calleesC`). A function whose
  address is taken, and what `lean_native_rt_apply_*` runs, make no edge.
-/

open Lean (CoreM Json ToJson toJson)
open LeanNative LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest
open LeanNative.Transform LeanNative.Proofs.Continuity LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Backend.TargetIR

abbrev Source := Lean.Compiler.LCNF.Decl .impure

/-- The declarations of the program that `todo` reaches in the graph of `fap` and `pap`. -/
partial def reached (ds : List Source) (todo : List Lean.Name) (seen : List Lean.Name := []) : List Lean.Name :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then reached ds rest seen else
      match ds.find? (·.name == n) with
      | some d => reached ds (calls d ++ rest) (n :: seen)
      | none => reached ds rest seen
where calls (d : Source) : List Lean.Name := match d.value with
  | .code c => collectCalleeNames 16384 c
  | .extern _ => []

/-- What a pass did: the declarations that it changed, added or removed. `module` stands for a change of anything else. -/
def changes (m m' : Module) : List String :=
  let differs := (m'.decls.filter fun d => !(m.decls.any (·.exactEq d))).map (·.name)
  let gone := (m.decls.filter fun d => (m'.findDecl? d.name).isNone).map (·.name)
  let rest := m.externSigs == m'.externSigs && m.constReads == m'.constReads
  differs ++ gone ++ if rest then [] else ["module"]

/-- The constructs of a body that the theorem of `lower` about words has no rule for, by syntax. -/
partial def objects (m : Module) : Code → List String
  | .letLit _ _ _ k | .letOp _ _ _ _ k => objects m k
  | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k => "allocation" :: objects m k
  | .rcInc _ _ k | .rcDec _ _ k => "reference count" :: objects m k
  | .call _ _ f _ k =>
    (if (m.findDecl? f).isSome then [] else
      [if m.constReads.any (·.1 == f) then "constant of the module"
       else if f.startsWith "lean_native_rt_apply_" then "call of a closure"
       else if f.startsWith "lean_native_rt_" then "call of the runtime"
       else "call of a function that is not in the module"]) ++ objects m k
  | .cases _ alts d => alts.flatMap (fun | .litAlt _ b => objects m b | .ctorAlt _ _ _ b => "cases on an object" :: objects m b) ++
      (match d with | some c => objects m c | none => [])
  | .jp _ _ b k => objects m b ++ objects m k
  | .guard _ f r => objects m f ++ objects m r
  | .ret _ | .jmp _ _ | .unreachable => []

structure Row where
  name : String
  /-- Whether the function is on a cycle, in the source graph and in that of the optimized module. -/
  kernel : Bool
  kernelOptimized : Bool
  /-- Whether `main` reaches it in the source graph, and by direct calls in the optimized module. -/
  source : Bool
  optimized : Bool
  native : Bool
  objects : List String
  /-- Why functions that it reaches in the source, or itself, stay in stock C. -/
  stock : List String
  deriving ToJson

structure Answer where
  file : String
  /-- The entries of the receipt for functions that `SourceRewrite` replaced, and for those that it refused to replace. -/
  rewrites : List String
  rewritesRefused : List String
  /-- The declarations that `foldDecls` changed: its input against its output. -/
  folded : List String
  passes : List (String × List String)
  /-- Why a function stays in stock C, as the receipt says. -/
  fallbacks : List (String × String)
  functions : List Row
  /-- The functions on a cycle of direct calls in the optimized module, also those that a pass added, and whether `main` reaches them there. -/
  loops : List (String × Bool)
  deriving ToJson

/-- Whether `f` reaches itself in `m` by direct calls. -/
def loops (m : Module) (f : String) : Bool :=
  ((m.findDecl? f).map fun d => calleesC d.body).getD [] |>.any fun g => (closeOver g m).contains f

def ofFile (file : String) : CoreM Answer := do
  let copies ← Driver.BuildExe.acceptedCopies
  let (ingested, refused) ← Driver.BuildExe.ingestValidatedForMode file .hybrid (loops := copies)
  let (ds, _) ← IngestValidate.localImpureSources "" copies
  -- What `localImpureDecls` gives to `foldDecls`, and what it returns. `policyDecls` changes the mark `safe` afterwards.
  let env := (← Lean.getEnv).setExporting false
  let before := (Lean.Compiler.LCNF.impureExt.getState env).toList.filterMap fun (k, d) => if k == d.name then some d else none
  let after := ConstFold.localImpureDecls env
  if before.map (·.name) != after.map (·.name) then throwError "foldDecls does not keep the list of declarations"
  let raw := unpackLoops ingested
  let mut passes := [("unpack-loops", changes ingested raw)]
  let mut opt := raw
  for p in defaultPasses do
    let next := p.runModule opt
    passes := passes ++ [(p.name, changes opt next)]
    opt := next
  let arch := TargetArch.x86_64
  let (kept, fallbacks) := Driver.BuildExe.closeNativeCone arch opt.externSigs
    (fun m => (Backend.LLVMLower.lowerModuleChecked m arch).isSome) (opt.decls.length + 1) opt.decls refused
  let inSource := reached ds [`main]
  let inOpt := closeOver (mangleDeclName "" `main) opt
  let functions := ds.filterMap fun d => match d.value with
    | .extern _ => none
    | .code _ => if d.params.isEmpty then none else
      let sym := mangleDeclName "" d.name
      let body := (opt.findDecl? sym).map (·.body)
      some { name := sym, source := inSource.contains d.name, optimized := inOpt.contains sym, native := kept.any (·.name == sym)
             kernel := (reached ds (reached.calls d)).contains d.name
             kernelOptimized := loops opt sym
             objects := ((body.map (objects opt)).getD []).eraseDups
             stock := ((reached ds [d.name]).filterMap fun n => fallbacks.lookup (mangleDeclName "" n)).eraseDups }
  return {
    file, rewrites := [], rewritesRefused := [], fallbacks, functions
    passes := passes ++ [("closeNativeCone", (opt.decls.map (·.name)).filter fun f => !kept.any (·.name == f))]
    folded := ((before.zip after).filter fun (b, a) => !(b == a)).map (·.2.name.toString)
    loops := ((opt.decls.map (·.name)).filter (loops opt)).map fun f => (f, inOpt.contains f) }

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "MeasureLevels.lean FILE.lean"; return 2
  let rewrites ← IO.mkRef []
  let a ← Driver.BuildExe.withElaboratedFile file `Main (ofFile file) (rewrites := some rewrites)
  let (done, refused) ← (← rewrites.get).partitionM fun e => IO.ofExcept do (← Json.parse e).getObjValAs? Bool "installed"
  IO.println (toJson { a with rewrites := done, rewritesRefused := refused }).compress
  return 0
