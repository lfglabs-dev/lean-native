import LeanNativeProofs

/-!
# How much of one program is under the theorems of the map

  lake env lean --run verification/continuity/Measure.lean FILE.lean

For each function of the program this evaluates the conditions of the theorems on the edges `ingest`, `opt`, `lower`, `print` and `heap`
of `map.json`, on the module that the hybrid route of `build-exe` makes from the source. It prints JSON. It proves nothing and
changes no build. The laws of the runtime and the conditions at entry stay open; the map lists them.

The definitions below join conditions of theorems. The `example` after each one shows that nothing is left out.
-/

open Lean (CoreM Json ToJson toJson)
open LeanNative LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest
open LeanNative.Transform LeanNative.Proofs.Ingest LeanNative.Proofs.Continuity
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Passes.ExtOn LeanNative.Proofs.Passes.Own LeanNative.Proofs.Passes.InlineDupReject
open LeanNative.Proofs.Passes.InlFoldRc LeanNative.Proofs.Passes
open LeanNative.Proofs.Passes.InlineFold (inlineModule)
open LeanNative.Proofs.Passes.UnpackLoopsPass (UnpackLawful)

abbrev Source := Lean.Compiler.LCNF.Decl .impure
abbrev Callees := List (Lean.Name × CalleeInfo)

/-- Functions of the table `RuntimeAbi` that look at addresses. The first four are known counterexamples to `ext-rename-from` or
`ext-dead-from`. The last two compare the pointers before they read the objects (`lean.h`). They are excluded as a precaution: no
counterexample is known, and with a freed argument the law depends on when the call is defined.
The names are from `SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md`. That the list is complete is not proved. -/
def looksAtAddresses : List String :=
  ["lean_native_rt_unbox", "lean_native_rt_unbox_uint32", "lean_native_rt_ptr_eq", "lean_native_rt_st_ref_ptr_eq",
    "lean_native_rt_string_dec_eq", "lean_native_rt_sarray_dec_eq"]

/-- These return the address of an object that the runtime holds. That is a counterexample to `ext-dead`, not to
`ext-dead-from`, whose renamings keep that address. -/
def returnsHeldObject : List String := ["lean_native_rt_get_stdout", "lean_native_rt_get_stderr", "lean_native_rt_get_stdin"]

/-- `lean_native_rt_apply_*`: they run the function in a closure. -/
def runsClosure : List String := (List.range 16).map fun i => s!"lean_native_rt_apply_{i + 1}"

/-- The functions of the table `RuntimeAbi` outside of the three lists. A function that is not in the table is refused, for
example `lean_native_rt_get_set_stdout`, which keeps its argument in the runtime, and `lean_native_rt_ptr_addr`. -/
def plainRuntime (fn : String) : Bool :=
  (Backend.RuntimeAbi.lookupRuntimeShim? fn).isSome && !(looksAtAddresses ++ returnsHeldObject ++ runsClosure).contains fn

/-- The constants of `m` whose object exists before the run: a global that the initializer sets, or static data (the first and the
last form of `LCNFIngest.constReadOf?`). The form in between, `lean_obj_once`, builds the object at the first read, after the
start, and keeps it in a C global. Then `ext-rename-from` and `ext-dead-from` fail for every `N`. -/
def constantsBeforeStart (m : Module) : List String :=
  m.constReads.filterMap fun (wrapper, _, expr) =>
    let sym := (wrapper.drop (constReadSym "").length).toString
    if wrapper == constReadSym sym && (expr == sym || expr == s!"((lean_object*)({sym}))") then some wrapper else none

/-- Compiled Lean functions outside of the module: of the library, or left to stock C. Only a name that starts with `l_` counts,
so no function of the runtime gets in here, whatever the module says about it. Nobody looks at their code here. One that
returns an object built by `lean_obj_once` breaks the laws like the constant does. -/
def compiledElsewhere (m : Module) (callees : Callees) : List String :=
  (m.externSigs.map (·.1)).filter fun fn =>
    fn.startsWith "l_" && !(m.constReads.any (·.1 == fn)) && !(callees.any fun (_, i) => i.sym == fn && i.isExtern)

/-- The functions for which `ext-rename` and `ext-dead` are assumed. -/
def allowed (fn : String) : Bool := plainRuntime fn

/-- Functions for which `ext-rename-from` and `ext-dead-from` are assumed: no closure call, no compiled function. -/
def allowedFromStrict (m : Module) (fn : String) : Bool :=
  plainRuntime fn || returnsHeldObject.contains fn || (constantsBeforeStart m).contains fn

/-- The same, and also `lean_native_rt_apply_*` and `compiledElsewhere`. For these the laws are assumed without a look at the code. -/
def allowedFrom (m : Module) (callees : Callees) (fn : String) : Bool :=
  allowedFromStrict m fn || runsClosure.contains fn || (compiledElsewhere m callees).contains fn

-- A name of the runtime stays refused if the module only has its signature and `callees` says nothing.
#guard
  let bad := looksAtAddresses ++ ["ptr_addr", "get_set_stdout", "get_set_stderr", "get_set_stdin"].map ("lean_native_rt_" ++ ·)
  let m : Module := { (default : Module) with externSigs := ("l_f", default) :: bad.map (·, default) }
  allowedFrom m [] "l_f" && !bad.any (allowedFrom m [])

/-- The condition of `optimizeModule_refinesUp` and of the theorems with `_from` about the module: at entry or after the
first two stages it calls only functions of the set `A`. -/
def optOK (A : String → Bool) (m : Module) : Bool :=
  extCallsIn A m || extCallsIn A (CopyForward.runModule (InlineGuard.runModule m))

example {A : String → Bool} {m : Module} (h : optOK A m = true) : LeanNative.Proofs.Passes.PipelineUp.callsLawful A m := by
  rwa [optOK, Bool.or_eq_true] at h

def sameDecls : List LNIR0.Decl → List LNIR0.Decl → Bool
  | [], [] => true
  | a :: as, b :: bs => a.exactEq b && sameDecls as bs
  | _, _ => false

theorem sameDecls_eq : ∀ {as bs : List LNIR0.Decl}, sameDecls as bs = true → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [sameDecls] at h
  | a :: as, b :: bs, h => by
    simp only [sameDecls, Bool.and_eq_true] at h
    rw [Decl.exactEq_sound h.1, sameDecls_eq h.2]

/-- Whether the stage `unpackLoops` leaves the module as it is. -/
def unchanged (m : Module) : Bool :=
  let m' := unpackLoops m
  m'.moduleName == m.moduleName && sameDecls m'.decls m.decls && m'.externSigs == m.externSigs && m'.constReads == m.constReads

theorem unchanged_eq {m : Module} (h : unchanged m = true) : unpackLoops m = m := by
  simp only [unchanged, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e : ∀ a b : Module, a.moduleName = b.moduleName → a.decls = b.decls → a.externSigs = b.externSigs →
      a.constReads = b.constReads → a = b := by rintro ⟨⟩ ⟨⟩ rfl rfl rfl rfl; rfl
  exact e _ _ h1 (sameDecls_eq h2) h3 h4

/-- The premise `UnpackLawful` of `optimizeAll_refinesUp`, without the contracts of the runtime's functions. -/
def unpackOK (A : String → Bool) (m : Module) : Bool := unchanged m || UnpackLoops.reserved.all A && extCallsIn A m

example {A : String → Bool} {ext : _} {m : Module} (hs : LeanNative.Proofs.Passes.UnpackExt.UnpackShims ext)
    (h : unpackOK A m = true) : UnpackLawful A ext m := by
  simp only [unpackOK, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  exact h.imp unchanged_eq fun h => ⟨hs, h⟩

/-- The conditions of `lower_sim_callJ_closed` and `superset_execFn_eq` for the functions `T` that a function reaches.
`opt` is the optimized module, `sel` the part of it that becomes native. -/
def wordsOK (opt sel : Module) (T : List String) : Bool :=
  decide (opt.decls.map LNIR0.Decl.name).Nodup && nativeGuard sel T && closedBJ T opt && callModJOK (subOf opt T) &&
    (lowerModuleFrag (subOf opt T)).isSome

example {file : String} {raw : Module} {fb : List (String × String)} {arch : TargetArch} {T : List String}
    (h : wordsOK (optimizeModuleCore raw) (selected file raw fb arch) T = true) :
    reachableGuard file raw fb T arch = true ∧ closedBJ T (optimizeModule raw).1 = true ∧
      callModJOK (subOf (optimizeModule raw).1 T) = true ∧ ∃ ll, lowerModuleFrag (subOf (optimizeModule raw).1 T) = some ll := by
  simp only [wordsOK, Bool.and_eq_true, optimizeModuleCore_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨by simp only [reachableGuard, optimizeModuleCore_eq, h1, h2, Bool.and_self], h3, h4, Option.isSome_iff_exists.1 h5⟩

/-- The condition of `pipeline_emit_llvm_sim_fn_from` about the function `fn`; `emits` says that the module is emitted.
There is no ownership check in it. -/
def emissionOK (emits : Bool) (opt sel : Module) (fn : String) : Bool :=
  emits && (closeOver fn opt).contains fn && wordsOK opt sel (closeOver fn opt)

/-- With `optOK` these are all premises of that theorem that a program decides. -/
example {file : String} {raw : Module} {fb : List (String × String)} {arch : TargetArch} {fn : String}
    (h : emissionOK (Backend.ExtAttrs.emitModuleLLVMExtAttr? (selected file raw fb arch) arch).isSome
      (optimizeModuleCore raw) (selected file raw fb arch) fn = true) : optEmitFnOK file raw fb fn arch = true := by
  simp only [emissionOK, wordsOK, Bool.and_eq_true, optimizeModuleCore_eq] at h
  obtain ⟨⟨hE, hT⟩, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [optEmitFnOK, optEmitDeclOK, optLowerDeclJOK, reachableGuard, optimizeModuleCore_eq, hT, h1, h2, h3, h4, h5, hE,
    Bool.and_self]

/-- The source declarations that `todo` reaches. If the steps end too early, a callee is missing and
`closedPartOKW` fails. -/
def reached (ds : List Source) : Nat → List Lean.Name → (seen : List Lean.Name := []) → List Lean.Name
  | 0, _, seen | _, [], seen => seen
  | steps + 1, n :: rest, seen =>
    if seen.contains n then reached ds steps rest seen else
      match ds.find? (·.name == n) with
      | some { value := .code c, .. } => reached ds steps (collectCalleeNames 16384 c ++ rest) (n :: seen)
      | some _ => reached ds steps rest (n :: seen)
      | none => reached ds steps rest seen

structure Row where
  name : String
  /-- Size of the source body in LCNF: the unit in which functions are weighed. -/
  size : Nat
  /-- Conditions that fail. `ingest`: `closedPartOKW` of `ingest_sound_closed_world`, for the functions that this one reaches. -/
  missing : List String
  /-- Why the ingestion theorem does not apply: conditions that this body alone fails. Empty when only a callee fails. -/
  body : List String
  /-- The same conditions, where this body or that of a function that it reaches fails them. -/
  reached : List String
  /-- Whether `main` reaches this function by direct calls in the optimized module. -/
  reachedFromMain : Bool
  deriving ToJson

def Row.has (r : Row) (name : String) : Bool := !r.missing.contains name

/-- `opt` speaks about the whole module: the theorem does. -/
structure Answer where
  file : String
  /-- The declarations that the stage `unpackLoops` changes or adds. -/
  unpacked : List String
  opt : List String
  /-- The same condition with the weaker laws, which `get_stdout` can meet (`allowedFrom`). -/
  optFrom : List String
  /-- The same without `apply_*` and compiled functions (`allowedFromStrict`). -/
  optFromStrict : List String
  /-- The functions outside `allowedFrom` that the module calls at entry. For the reader; `optFrom` does not use it. -/
  refused : List String
  /-- Whether the first stage may inline (`InlineGuard.inlineForwardOK`). No condition: if not, the stage does nothing. -/
  inlines : Bool
  /-- The conditions of the ownership check that are about the whole module and fail. -/
  own : List String
  functions : List Row

def failing (conditions : List (String × Bool)) : List String := (conditions.filter (!·.2)).map (·.1)

/-- The conditions of `ProgInFragment` and `progSimFragW` about one declaration of `ds`. -/
def ownFailures (callees : Callees) (ds : List Source) (d : Source) : List String :=
  let sim := match d.value with
    | .code c => simFragW ds callees 16384 c
    | .extern _ => true
  failing [
    ("simFragW", sim), ("declInFragB", Semantics.LCNFImpure.declInFragB d), ("CalleesCovered", CalleesCovered ds callees d),
    ("declCallsOK", declCallsOK ds callees d), ("refusedUnsafe", !refusedUnsafe callees d)]

/-- `ownership.json`. Each row is an assumption about the runtime; nothing here proves one. -/
def readTable (text : String) : Except String (List OwnRow) := do
  let rows ← (← (← Json.parse text).getObjVal? "rows").getArr?
  rows.toList.mapM fun r => do
    let ps ← (← r.getObjVal? "params").getArr?
    let ps ← ps.toList.mapM fun p => do
      return ({ id := 0, ty := if ← p.getObjValAs? Bool "object" then .obj else .scalar .i64,
                borrow := ← p.getObjValAs? Bool "borrowed" } : Param)
    return (← r.getObjValAs? String "symbol", ps, !(← r.getObjValAs? Bool "result_object"))

/-- The conditions of `pipeOwnOK` that are about the whole module. -/
def ownFailuresOfModule (m : Module) : List String :=
  let mid := Proofs.Passes.PipelineRefines.beforeCountdown m
  failing [("NamesNodup", decide (NamesNodup m)), ("ReuseFree", decide (ReuseFree (inlineModule m))),
    ("range-spec idle", RangeSpecRules.idle LeanNative.Analysis.RangePlan.plan mid)]

def ofFile (table : List OwnRow) (file pkgPfx : String) : CoreM Answer := do
  let loops ← Driver.BuildExe.acceptedCopies
  let (raw, fallbacks) ← Driver.BuildExe.ingestValidatedForMode file .hybrid (loops := loops)
  let (ds, callees) ← IngestValidate.localImpureSources pkgPfx loops
  let arch := TargetArch.x86_64
  -- Behind the stage `unpackLoops`. The ownership theorems about the build check the module that the stage returns. Those
  -- about the emitted text ("objects") have no form that starts before the stage, so they count only where it changes nothing.
  let mid := unpackLoops raw
  let same := unchanged raw
  let opt := optimizeModuleCore mid
  let sel := selected file mid fallbacks arch
  let emits := (Backend.ExtAttrs.emitModuleLLVMExtAttr? sel arch).isSome
  let fromMain := closeOver (mangleDeclName pkgPfx `main) opt
  let sig := tableSig table
  let own := ds.map fun d => (d.name, ownFailures callees ds d)
  let functions := ds.filterMap fun d => match d.value with
    | .extern _ => none
    | .code c =>
      if d.params.isEmpty then none else
      let sym := mangleDeclName pkgPfx d.name
      let names := reached ds 1000000 [d.name]
      let S := closeOver sym mid
      let T := closeOver sym opt
      let words := wordsOK opt sel T
      some {
        name := sym
        size := c.size
        body := (own.lookup d.name).getD []
        reached := (names.flatMap fun n => (own.lookup n).getD []).eraseDups
        reachedFromMain := fromMain.contains sym
        missing := failing [
          ("native", (sel.findDecl? sym).isSome), ("ingest", closedPartOKW pkgPfx callees ds names raw.decls), ("words", words),
          ("emission", emissionOK emits opt sel sym),
          ("objects", !words && same && (pipeLowerFnObjOK sig mid S sym ||
            pipeLowerFnObjCallsOK sig mid S sym (T.filter (· != sym)) arch)),
          ("ownership", pipeOwnOK sig mid S), ("ownership, empty table", pipeOwnOK (tableSig []) mid S),
          ("ownership, loop passes may act", pipeOwnFrontOK sig mid S),
          ("ownership, loop passes may act, empty table", pipeOwnFrontOK (tableSig []) mid S),
          ("ownership at entry", ownClosed sig mid S), ("ownership at entry, empty table", ownClosed (tableSig []) mid S)] }
  return {
    file, functions
    own := failing [("UnpackLawful", unpackOK allowed raw)] ++ ownFailuresOfModule mid
    unpacked := (mid.decls.filter fun d => !(raw.decls.any (·.exactEq d))).map (·.name)
    opt := failing [("callsLawful", optOK allowed mid), ("UnpackLawful", unpackOK allowed raw)]
    optFrom := failing [("callsLawful", optOK (allowedFrom raw callees) mid), ("UnpackLawful", unpackOK (allowedFrom raw callees) raw)]
    optFromStrict := failing [("callsLawful", optOK (allowedFromStrict raw) mid), ("UnpackLawful", unpackOK (allowedFromStrict raw) raw)]
    refused := ((raw.decls.flatMap (calleesC ·.body)).eraseDups).filter fun fn => !declOr (allowedFrom raw callees) raw fn
    inlines := InlineGuard.inlineForwardOK mid }

def share (rows : List Row) (p : Row → Bool) : Json :=
  let rows := rows.filter p
  let size : Nat := rows.foldl (fun n r => n + r.size) 0
  Json.mkObj [("functions", toJson rows.length), ("size", toJson size)]

def Answer.json (a : Answer) : Json :=
  let share := share a.functions
  let native := fun r : Row => r.has "native"
  let emission := fun r : Row => a.optFrom.isEmpty && native r && r.has "emission"
  Json.mkObj [("schema", "continuity.measure.v1"), ("file", a.file),
    ("fails_for_module", Json.mkObj [("opt", toJson a.opt), ("opt_from", toJson a.optFrom),
      ("opt_from_strict", toJson a.optFromStrict), ("ownership", toJson a.own)]), ("inlines", a.inlines), ("unpacked", toJson a.unpacked), ("refused_calls", toJson a.refused),
    ("total", share fun _ => true), ("native", share native),
    ("ingest", share fun r => native r && r.has "ingest"), ("words", share fun r => native r && r.has "words"),
    ("objects", share fun r => native r && r.has "objects"),
    ("ownership", share fun r => native r && r.has "ownership"),
    ("ownership_empty_table", share fun r => native r && r.has "ownership, empty table"),
    ("ownership_ranges", share fun r => native r && r.has "ownership, loop passes may act"),
    ("ownership_ranges_empty_table", share fun r => native r && r.has "ownership, loop passes may act, empty table"),
    ("ownership_at_entry", share fun r => native r && r.has "ownership at entry"),
    ("ownership_at_entry_empty_table", share fun r => native r && r.has "ownership at entry, empty table"),
    ("covered", share fun r => a.opt.isEmpty && native r && r.has "ingest" && r.has "words"),
    ("emission_from", share emission), ("emission_from_and_ingest", share fun r => emission r && r.has "ingest"),
    ("emission_from_reached_from_main", share fun r => emission r && r.reachedFromMain),
    ("functions", toJson a.functions)]

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "Measure.lean FILE.lean"; return 2
  let table ← IO.ofExcept (readTable (← IO.FS.readFile "verification/continuity/ownership.json"))
  let a ← Driver.BuildExe.withElaboratedFile file `Main (ofFile table file "") (rewrites := some (← IO.mkRef []))
  IO.println a.json.pretty
  return 0
