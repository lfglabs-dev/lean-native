import LeanNativeProofs

/-!
# How much of one program is under the theorems of the map

  lake env lean --run verification/continuity/Measure.lean FILE.lean

For each function of the program this evaluates the conditions of the theorems on the edges `ingest`, `opt`, `lower` and `heap`
of `map.json`, on the module that the hybrid route of `build-exe` makes from the source. It prints JSON. It proves nothing and
changes no build. The laws of the runtime and the conditions at entry stay open; the map lists them.

The definitions below join conditions of theorems. The `example` after each one shows that nothing is left out.
-/

open Lean (CoreM Json ToJson toJson)
open LeanNative LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest
open LeanNative.Transform LeanNative.Proofs.Ingest LeanNative.Proofs.Continuity
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Passes.ExtOn LeanNative.Proofs.Passes.InlineForward

abbrev Source := Lean.Compiler.LCNF.Decl .impure
abbrev Callees := List (Lean.Name × CalleeInfo)

/-- Known counterexamples to the law `ext-dead`: these functions look at addresses. -/
def looksAtAddresses : List String :=
  ["lean_native_rt_unbox", "lean_native_rt_ptr_eq", "lean_native_rt_st_ref_ptr_eq"]

def allowed (fn : String) : Bool := !looksAtAddresses.contains fn

/-- The conditions of `ingest_sound_final` about the program `ds` and the module `out`. -/
def ingestOK (pkgPfx : String) (callees : Callees) (ds : List Source) (out : List LNIR0.Decl) : Bool :=
  let lp := { decls := ds, extCall := fun _ _ _ _ => False }
  ProgInFragment lp callees && progSimFrag lp callees && MangleInjective pkgPfx (ds.map (·.name)) callees &&
    match ingestDecls pkgPfx callees ds with
    | .ok made => made == out
    | .error _ => false

/-- The conditions of `optimizeModule_refinesUp_checked` about the module. -/
def optOK (m : Module) : Bool := inlineForwardOK m && extCallsIn allowed (inlineForward m)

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

/-- The source declarations that `todo` reaches. If the steps end too early, a callee is missing and `CalleesCovered` fails. -/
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
  /-- Conditions that fail. `ingest`: for the functions that this one reaches, taken as a program of their own. -/
  missing : List String
  /-- Why the ingestion theorem does not apply: conditions that this body alone fails. Empty when only a callee fails. -/
  body : List String
  deriving ToJson

def Row.has (r : Row) (name : String) : Bool := !r.missing.contains name

/-- `ingestAll` and `opt` speak about the whole module: the theorems do. -/
structure Answer where
  file : String
  ingestAll : List String
  opt : List String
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

def ofFile (file pkgPfx : String) : CoreM Answer := do
  let (raw, fallbacks) ← Driver.BuildExe.ingestValidatedForMode file .hybrid
  let (ds, callees) ← IngestValidate.localImpureSources pkgPfx
  let arch := TargetArch.x86_64
  let opt := optimizeModuleCore raw
  let sel := selected file raw fallbacks arch
  let noTable : Proofs.Passes.Own.Sig := fun _ _ => ([], false)
  let functions := ds.filterMap fun d => match d.value with
    | .extern _ => none
    | .code c =>
      if d.params.isEmpty then none else
      let sym := mangleDeclName pkgPfx d.name
      let names := reached ds 1000000 [d.name]
      let cone := ds.filter fun d => names.contains d.name
      let symbols := cone.map (mangleDeclName pkgPfx ·.name)
      let made := raw.decls.filter (symbols.contains ·.name)
      let S := closeOver sym raw
      let T := closeOver sym opt
      let words := wordsOK opt sel T
      some {
        name := sym
        size := c.size
        body := ownFailures callees ds d
        missing := failing [
          ("native", (sel.findDecl? sym).isSome), ("ingest", ingestOK pkgPfx callees cone made), ("words", words),
          ("objects", !words && (pipeLowerFnObjOK noTable raw S sym ||
            pipeLowerFnObjCallsOK noTable raw S sym (T.filter (· != sym)) arch))] }
  let program : Semantics.LCNFImpure.LProg := { decls := ds, extCall := fun _ _ _ _ => False }
  return {
    file, functions
    ingestAll := failing [
      ("ProgInFragment", ProgInFragment program callees), ("progSimFrag", progSimFrag program callees),
      ("MangleInjective", MangleInjective pkgPfx (ds.map (·.name)) callees), ("all", ingestOK pkgPfx callees ds raw.decls)]
    opt := failing [("inlineForwardOK", inlineForwardOK raw), ("addresses", extCallsIn allowed (inlineForward raw))] }

def share (rows : List Row) (p : Row → Bool) : Json :=
  let rows := rows.filter p
  let size : Nat := rows.foldl (fun n r => n + r.size) 0
  Json.mkObj [("functions", toJson rows.length), ("size", toJson size)]

def Answer.json (a : Answer) : Json :=
  let share := share a.functions
  let native := fun r : Row => r.has "native"
  Json.mkObj [("schema", "continuity.measure.v1"), ("file", a.file),
    ("fails_for_module", Json.mkObj [("ingest", toJson a.ingestAll), ("opt", toJson a.opt)]),
    ("total", share fun _ => true), ("native", share native),
    ("ingest_alone", share fun r => native r && r.has "ingest"), ("words", share fun r => native r && r.has "words"),
    ("objects_alone", share fun r => native r && r.has "objects"),
    ("covered", share fun r => a.ingestAll.isEmpty && a.opt.isEmpty && native r && r.has "words"),
    ("covered_if_alone", share fun r => a.opt.isEmpty && native r && r.has "ingest" && r.has "words"),
    ("functions", toJson a.functions)]

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "Measure.lean FILE.lean"; return 2
  let a ← Driver.BuildExe.withElaboratedFile file `Main (ofFile file "")
  IO.println a.json.pretty
  return 0
