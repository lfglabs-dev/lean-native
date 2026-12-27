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

abbrev Source := Lean.Compiler.LCNF.Decl .impure
abbrev Callees := List (Lean.Name × CalleeInfo)

/-- Known counterexamples to the laws `ext-dead` and `ext-dead-from`: these functions look at addresses.
The names are from `SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md`. That the list is complete is not proved. -/
def looksAtAddresses : List String :=
  ["lean_native_rt_unbox", "lean_native_rt_unbox_uint32", "lean_native_rt_ptr_eq", "lean_native_rt_st_ref_ptr_eq"]

/-- These return the address of an object that the runtime holds. That is a counterexample to `ext-dead`, not to
`ext-dead-from`, whose renamings keep that address. -/
def returnsHeldObject : List String := ["lean_native_rt_get_stdout", "lean_native_rt_get_stderr"]

/-- The functions for which `ext-rename-from` and `ext-dead-from` are assumed. `lean_native_rt_apply_*` is among them. -/
def allowedFrom (fn : String) : Bool := !looksAtAddresses.contains fn

/-- The functions for which `ext-rename` and `ext-dead` are assumed. -/
def allowed (fn : String) : Bool := allowedFrom fn && !returnsHeldObject.contains fn

/-- The condition of `optimizeModule_refinesUp` and of the theorems with `_from` about the module: at entry or after the
first two stages it calls only functions of the set `A`. -/
def optOK (A : String → Bool) (m : Module) : Bool :=
  extCallsIn A m || extCallsIn A (CopyForward.runModule (InlineGuard.runModule m))

example {A : String → Bool} {m : Module} (h : optOK A m = true) : LeanNative.Proofs.Passes.PipelineUp.callsLawful A m := by
  rwa [optOK, Bool.or_eq_true] at h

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
`closedPartOK` fails. -/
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
  /-- Conditions that fail. `ingest`: `closedPartOK` of `ingest_sound_closed`, for the functions that this one reaches. -/
  missing : List String
  /-- Why the ingestion theorem does not apply: conditions that this body alone fails. Empty when only a callee fails. -/
  body : List String
  /-- Whether the optimized code of `main` reaches this function. -/
  reachedFromMain : Bool
  deriving ToJson

def Row.has (r : Row) (name : String) : Bool := !r.missing.contains name

/-- `opt` speaks about the whole module: the theorem does. -/
structure Answer where
  file : String
  opt : List String
  /-- The same condition with the weaker laws, which `get_stdout` can meet. -/
  optFrom : List String
  /-- Whether the first stage may inline (`InlineGuard.inlineForwardOK`). No condition: if not, the stage does nothing. -/
  inlines : Bool
  /-- The conditions of the ownership check that are about the whole module and fail. -/
  own : List String
  functions : List Row

def failing (conditions : List (String × Bool)) : List String := (conditions.filter (!·.2)).map (·.1)

/-- The conditions of `ProgInFragment` and `progSimFrag` about one declaration of `ds`. -/
def ownFailures (callees : Callees) (ds : List Source) (d : Source) : List String :=
  let sim := match d.value with
    | .code c => simFrag ds callees 16384 c
    | .extern _ => true
  failing [
    ("world parameter", d.params.toList.all fun p => notVoidTy p.type), ("simFrag", sim),
    ("declInFragB", Semantics.LCNFImpure.declInFragB d), ("CalleesCovered", CalleesCovered ds callees d),
    ("declCallsOK", declCallsOK ds callees d)]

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
    ("nat-countdown-spec idle", !NatCountdownSpec.enabled mid),
    ("range-spec idle", RangeSpecRules.idle LeanNative.Analysis.RangePlan.plan mid)]

def ofFile (table : List OwnRow) (file pkgPfx : String) : CoreM Answer := do
  let (raw, fallbacks) ← Driver.BuildExe.ingestValidatedForMode file .hybrid
  let (ds, callees) ← IngestValidate.localImpureSources pkgPfx
  let arch := TargetArch.x86_64
  let opt := optimizeModuleCore raw
  let sel := selected file raw fallbacks arch
  let emits := (Backend.ExtAttrs.emitModuleLLVMExtAttr? sel arch).isSome
  let fromMain := closeOver (mangleDeclName pkgPfx `main) opt
  let sig := tableSig table
  let functions := ds.filterMap fun d => match d.value with
    | .extern _ => none
    | .code c =>
      if d.params.isEmpty then none else
      let sym := mangleDeclName pkgPfx d.name
      let names := reached ds 1000000 [d.name]
      let S := closeOver sym raw
      let T := closeOver sym opt
      let words := wordsOK opt sel T
      some {
        name := sym
        size := c.size
        body := ownFailures callees ds d
        reachedFromMain := fromMain.contains sym
        missing := failing [
          ("native", (sel.findDecl? sym).isSome), ("ingest", closedPartOK pkgPfx callees ds names raw.decls), ("words", words),
          ("emission", emissionOK emits opt sel sym),
          ("objects", !words && (pipeLowerFnObjOK sig raw S sym ||
            pipeLowerFnObjCallsOK sig raw S sym (T.filter (· != sym)) arch)),
          ("ownership", pipeOwnOK sig raw S), ("ownership, empty table", pipeOwnOK (tableSig []) raw S),
          ("ownership at entry", ownClosed sig raw S), ("ownership at entry, empty table", ownClosed (tableSig []) raw S)] }
  return {
    file, functions
    own := ownFailuresOfModule raw
    opt := failing [("callsLawful", optOK allowed raw)]
    optFrom := failing [("callsLawful", optOK allowedFrom raw)]
    inlines := InlineGuard.inlineForwardOK raw }

def share (rows : List Row) (p : Row → Bool) : Json :=
  let rows := rows.filter p
  let size : Nat := rows.foldl (fun n r => n + r.size) 0
  Json.mkObj [("functions", toJson rows.length), ("size", toJson size)]

def Answer.json (a : Answer) : Json :=
  let share := share a.functions
  let native := fun r : Row => r.has "native"
  let emission := fun r : Row => a.optFrom.isEmpty && native r && r.has "emission"
  Json.mkObj [("schema", "continuity.measure.v1"), ("file", a.file),
    ("fails_for_module", Json.mkObj [("opt", toJson a.opt), ("opt_from", toJson a.optFrom), ("ownership", toJson a.own)]), ("inlines", a.inlines),
    ("total", share fun _ => true), ("native", share native),
    ("ingest", share fun r => native r && r.has "ingest"), ("words", share fun r => native r && r.has "words"),
    ("objects", share fun r => native r && r.has "objects"),
    ("ownership", share fun r => native r && r.has "ownership"),
    ("ownership_empty_table", share fun r => native r && r.has "ownership, empty table"),
    ("ownership_at_entry", share fun r => native r && r.has "ownership at entry"),
    ("ownership_at_entry_empty_table", share fun r => native r && r.has "ownership at entry, empty table"),
    ("covered", share fun r => a.opt.isEmpty && native r && r.has "ingest" && r.has "words"),
    ("emission_from", share emission), ("emission_from_and_ingest", share fun r => emission r && r.has "ingest"),
    ("emission_from_reached_from_main", share fun r => emission r && r.reachedFromMain),
    ("functions", toJson a.functions)]

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "Measure.lean FILE.lean"; return 2
  let table ← IO.ofExcept (readTable (← IO.FS.readFile "verification/continuity/ownership.json"))
  let a ← Driver.BuildExe.withElaboratedFile file `Main (ofFile table file "")
  IO.println a.json.pretty
  return 0
