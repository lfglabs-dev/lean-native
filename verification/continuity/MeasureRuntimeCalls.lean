import LeanNativeProofs

/-!
# Which functions of a program the theorem of runtime calls covers

  lake env lean --run verification/continuity/MeasureRuntimeCalls.lean FILE.lean ...

For every native function of the program this evaluates `rtEmitOK`, the decided premise of `pipeline_emit_llvm_rt_from`, for the
function and all functions of the module that it reaches, on the module that the hybrid route of `build-exe` makes. It prints
one line of JSON for each function and a summary at the end. It proves nothing, and the laws of the runtime stay open.

The functions are those that `Measure.lean` calls native: each declaration of the program with an LCNF body and at least one
parameter that is in the selected module, so it is emitted. The count `native` has all of them. Three counts have a part of them:
- `source`: `main` reaches the function by calls in Lean's LCNF.
- `raw`: `main` reaches it by calls in the module before optimization, but after `unpackLoops`.
- `optimized`: `main` reaches it by calls in the optimized module.
A function that two programs contain counts twice.
-/

open Lean (CoreM Json ToJson toJson)
open LeanNative LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest
open LeanNative.Transform LeanNative.Proofs.Ingest LeanNative.Proofs.Continuity
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering.ObjRel LeanNative.Proofs.Lowering.RtSim
open LeanNative.Proofs.Passes LeanNative.Proofs.Passes.InlOwn LeanNative.Proofs.Passes.ExtOn
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMLower

abbrev Source := Lean.Compiler.LCNF.Decl .impure

/-- The calls of functions outside the module, with the types at the call. `rtEmitOK` checks each call against the table, so
a function that is called at two signatures makes the check fail. -/
partial def outside (m : Module) (Γ : TyEnv) : Code → RtTable
  | .letLit d ty _ k | .letOp d ty _ _ k => outside m ((d, ty) :: Γ) k
  | .alloc d _ _ _ k | .reuse d _ _ _ _ k => outside m ((d, .obj) :: Γ) k
  | .rcInc _ _ k | .rcDec _ _ k => outside m Γ k
  | .call d ty f args k =>
    (if (m.findDecl? f).isSome then [] else
      [(f, args.map fun a => ((tyOf Γ a).map llvmTypeOfLNIR).getD (.ptr 0), ty)]) ++ outside m ((d, ty) :: Γ) k
  | .cases _ alts d => (alts.flatMap fun | .litAlt _ b | .ctorAlt _ _ _ b => outside m Γ b) ++
      (match d with | some c => outside m Γ c | none => [])
  | .jp _ ps b k => outside m (ps.foldl (fun g p => (p.id, p.ty) :: g) Γ) b ++ outside m Γ k
  | .guard _ f r => outside m Γ f ++ outside m Γ r
  | .ret _ | .jmp _ _ | .unreachable => []

/-- Why `rtCode` refuses a body. Empty exactly when it accepts; `main` stops if the two disagree. -/
partial def reasons (S : Sigs) (ret : LNIRType) (Γ : TyEnv) (Δ : JPTys) : Code → List String
  | .ret x => if tyOf Γ x = some ret then [] else ["type at return"]
  | .unreachable => []
  | .letLit d ty _ k => reasons S ret ((d, ty) :: Γ) Δ k
  | .letOp d ty op args k => (if opOK op args || objOpOK op args then [] else [s!"operation {repr op}"]) ++
      reasons S ret ((d, ty) :: Γ) Δ k
  | .alloc d tag os ss k | .reuse d _ tag os ss k =>
      (if tag < 244 then [] else ["tag of no constructor"]) ++ (if ss.foldl (fun acc x => acc + x.2.byteSize) 0 < 1024 && scAligned (os.length * 8) (ss.map (·.2)) then []
        else ["scalar fields: padding or size"]) ++ reasons S ret ((d, .obj) :: Γ) Δ k
  | .rcInc _ _ k | .rcDec _ _ k => reasons S ret Γ Δ k
  | .call d ty f args k => (if callOK S f (args.map (tyOf Γ)) ty then [] else [s!"call {f}"]) ++
      reasons S ret ((d, ty) :: Γ) Δ k
  | .cases x alts d =>
      let bodies := alts.flatMap (fun | .litAlt _ b | .ctorAlt _ _ _ b => reasons S ret Γ Δ b) ++
        (match d with | some c => reasons S ret Γ Δ c | none => [])
      let word := alts.all fun | .litAlt (.word ..) _ => true | _ => false
      let tag := alts.all fun | .ctorAlt _ [] [] _ => true | _ => false
      (match tyOf Γ x with
        | some (.scalar _) => if word then [] else ["cases on a word: other alternative"]
        | some .obj => (if tag then [] else ["cases on an object: literal or binders"]) ++
            (if d.isSome then ["cases on an object: default"] else []) ++ (if alts.isEmpty then ["cases without branch"] else [])
        | _ => ["cases on another type"]) ++ bodies
  | .jp id ps b k =>
      let Δ' := (id, ps.map (·.ty)) :: Δ.filter (·.1 != id)
      reasons S ret (ps.foldl (fun g p => (p.id, p.ty) :: g) Γ) Δ' b ++ reasons S ret Γ Δ' k
  | .jmp id args => match Δ.find? (·.1 == id) with
      | some (_, ptys) => if args.map (tyOf Γ) = ptys.map some then [] else ["type at jump"]
      | none => ["jump without target"]
  | .guard .. => ["guard"]

/-- The source declarations that `todo` reaches. -/
def reached (ds : List Source) : Nat → List Lean.Name → (seen : List Lean.Name := []) → List Lean.Name
  | 0, _, seen | _, [], seen => seen
  | steps + 1, n :: rest, seen =>
    if seen.contains n then reached ds steps rest seen else
      match ds.find? (·.name == n) with
      | some { value := .code c, .. } => reached ds steps (collectCalleeNames 16384 c ++ rest) (n :: seen)
      | some _ => reached ds steps rest (n :: seen)
      | none => reached ds steps rest seen

/-- Functions for which the law about addresses (`ExtRenameFrom`) or about dead cells (`ExtDeadOnFrom`) is false: they look at
addresses. `get_stdout` and `get_stderr` are not here, since these laws let the start heap hold the streams. The names are
from `SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md`; that the list is complete is not proved. -/
def looksAtAddresses : List String :=
  ["lean_native_rt_unbox", "lean_native_rt_unbox_uint32", "lean_native_rt_ptr_eq", "lean_native_rt_st_ref_ptr_eq"]

/-- How often a declared function raises the count of one object, for `ExtRaises`: read in `lean.h` and in `object.cpp` of Lean
4.37.1 for every argument, not proved. `nat_mod` returns a large first argument again for the divisor 0, and `array_fget`
returns an element with a new reference (out of bounds is undefined in C). Some of them can end the process instead: a shift
by a count that is too large, or no memory left. `string_append`, `string_push` and `string_to_utf8` can free a string, which runs
no other code. Not here:
- `array_get` and `array_get_borrowed`: out of bounds, `lean_array_get_panic` returns the default value after calling
  `io_eprintln` on the current `stderr` stream (`lean_apply_2`), which `IO.setStderr` can set to any closure.
- `array_push`, `array_set`, `array_pop` and the like: a copy of a shared array takes a reference for each place where an
  object stands in it, so there is no bound for all arrays. `mk_array` takes as many as the array is long.
- `apply_*` and the functions that stock Lean compiles (`l_*`): not read.
- `get_stdout` and `get_stderr`: they return the current stream of the thread with a new reference. The default streams are
  persistent objects, so a bound is right only for heaps in which these have the mark `pers`. A constant (`__lnir_const_*`) can
  be one too. -/
def readBounds : Bounds :=
  (["nat_add", "nat_sub", "nat_mul", "nat_div", "nat_shiftr", "nat_log2", "nat_dec_eq", "nat_dec_lt", "nat_dec_le",
    "uint32_to_nat", "uint64_to_nat", "uint64_of_nat", "usize_of_nat", "box", "unbox", "is_scalar",
    "ctor_set", "ctor_set_uint8", "ctor_set_uint32", "ctor_set_uint64", "array_size", "array_get_size",
    "array_fget_borrowed", "array_uget_borrowed", "mk_empty_array_with_capacity", "sarray_size", "byte_array_size",
    "byte_array_fget", "string_append", "string_push", "string_length", "string_utf8_byte_size", "string_hash",
    "string_dec_eq", "string_to_utf8"].map (s!"lean_native_rt_{·}", 0)) ++
  (["nat_mod", "array_fget"].map (s!"lean_native_rt_{·}", 1))

structure Row where
  file : String
  name : String
  /-- The ways of counting that contain the function. -/
  counted : List String
  /-- `rtEmitOK` for the function and what it reaches. -/
  ok : Bool
  /-- Why the body of the function itself is refused. -/
  body : List String
  /-- Functions of the module that it reaches and whose bodies are refused. -/
  callees : List String
  /-- The function or one that it reaches has a `cases` on an object with a default branch. -/
  defaults : Bool
  /-- Functions of the module that it reaches and that are not emitted. -/
  notEmitted : List String
  /-- Functions outside the module that it reaches. The law `RtLaws.ext` is assumed for each. -/
  declared : List String
  /-- `callsLawful` for the whole module and all functions but `looksAtAddresses`. -/
  addresses : Bool
  /-- The bound of `countsOK` for the function, if it passes without a declared function. -/
  boundAlone : Option Nat
  /-- The same with `readBounds`: then `ExtRaises` is assumed for them. -/
  boundRead : Option Nat
  /-- The same if every declared function that it reaches had the bound 0. `none` means that the bound search fails even then. The
  check is conservative: it also fails for a loop that takes a reference and gives it back in each round. -/
  boundIfFree : Option Nat
  /-- `readsOK` for the function and what it reaches: then `ExtTags` is assumed for the declared functions. -/
  reads : Bool
  /-- `countsOK` and `readsOK` for the same `grow` and the same `W`, as `pipeline_emit_llvm_rt_counts` asks: `grow` is `readBounds`, `W`
  is what `findBounds` finds with it, and `W` has a bound for the function. Then `ExtRaises` and `ExtTags` are assumed for `readBounds`. -/
  countsAndReads : Bool
  deriving ToJson

/-- The bound of `f` that `countsOK` accepts, if there is one. -/
def boundOf (m : Module) (grow : Bounds) (T : List String) (f : String) : Option Nat :=
  let W := findBounds m grow T
  if countsOK m grow W then W.lookup f else none

/-- The premises `hc` and `hf` of `pipeline_emit_llvm_rt_counts` for `readBounds` and one `W`, and its condition on `W` for `f`. -/
def countsAndReadsOK (m : Module) (T : List String) (f : String) : Bool :=
  let W := findBounds m readBounds T
  countsOK m readBounds W && readsOK m readBounds W && (W.lookup f).isSome

example {m : Module} {T : List String} {f : String} (h : countsAndReadsOK m T f = true) :
    ∃ W w, countsOK m readBounds W = true ∧ readsOK m readBounds W = true ∧ W.lookup f = some w := by
  simp only [countsAndReadsOK, Bool.and_eq_true, Option.isSome_iff_exists] at h
  exact ⟨_, h.2.choose, h.1.1, h.1.2, h.2.choose_spec⟩

def ofFile (file : String) : CoreM (List Row) := do
  let loops ← Driver.BuildExe.acceptedCopies
  let (ingested, fallbacks) ← Driver.BuildExe.ingestValidatedForMode file .hybrid (loops := loops)
  let (ds, _) ← IngestValidate.localImpureSources "" loops
  let arch := TargetArch.x86_64
  -- The theorem starts behind the stage `unpackLoops`; `build_emit_llvm_rt_from` joins the two.
  let raw := unpackLoops ingested
  let opt := optimizeModuleCore raw
  let sel := selected file raw fallbacks arch
  let some mainD := ds.find? (·.name == `main) | throwError "no main in {file}"
  let main := mangleDeclName "" mainD.name
  let native := (ds.filterMap fun d => match d.value with
    | .extern _ => none
    | .code _ => if d.params.isEmpty then none else some (mangleDeclName "" d.name)).filter fun f => (sel.findDecl? f).isSome
  let source := (reached ds 1000000 [`main]).map (mangleDeclName "")
  let inOpt := closeOver main opt
  let inRaw := closeOver main raw
  let allowed := fun f => !looksAtAddresses.contains f
  -- `UnpackLawful`, without the laws themselves.
  let unpack := raw == ingested || (UnpackLoops.reserved.all allowed && extCallsIn allowed ingested)
  let addresses := unpack && (extCallsIn allowed raw || extCallsIn allowed (CopyForward.runModule (InlineGuard.runModule raw)))
  -- A worker that `unpackLoops` adds is no function of the source. It is measured as a part of each function that reaches it.
  let added := (raw.decls.map (·.name)).filter fun f => (ingested.findDecl? f).isNone
  for f in inOpt ++ inRaw do
    if (sel.findDecl? f).isSome && !(native ++ added).contains f then throwError "{f} is emitted and reached, but not counted"
  let why := fun (sig : RtTable) (T : List String) (f : String) => match opt.findDecl? f with
    | some d => (reasons (rtSigs opt T sig) d.retTy (paramTys d) [] d.body).eraseDups
    | none => ["absent"]
  native.mapM fun f => do
    let T := (closeOver f opt).filter fun g => (opt.findDecl? g).isSome
    let sig := (T.flatMap fun g => ((opt.findDecl? g).map fun d => outside opt (paramTys d) d.body).getD []).eraseDups
    for g in T do
      if let some d := opt.findDecl? g then
        if rtCode (rtSigs opt T sig) d.retTy (paramTys d) [] d.body != (why sig T g).isEmpty then
          throwError "reasons and rtCode disagree on {g}"
    return {
      file, name := f, addresses
      counted := "native" :: (if inOpt.contains f then ["optimized"] else []) ++ (if inRaw.contains f then ["raw"] else []) ++
        (if source.contains f then ["source"] else [])
      ok := rtEmitOK file raw fallbacks T sig arch
      body := why sig T f
      callees := T.filter fun g => g != f && !(why sig T g).isEmpty
      defaults := T.any fun g => (why sig T g).contains "cases on an object: default"
      notEmitted := T.filter fun g => (sel.findDecl? g).isNone
      declared := (sig.map (·.1)).eraseDups
      boundAlone := boundOf opt [] T f
      boundRead := boundOf opt readBounds T f
      boundIfFree := boundOf opt ((sig.map (·.1)).eraseDups.map (·, 0)) T f
      reads := readsOK opt ((sig.map (·.1)).eraseDups.map (·, 0)) (T.map (·, 0))
      countsAndReads := countsAndReadsOK opt T f }

/-- The entries of `xs`, most frequent first. -/
def ranked (xs : List String) : Json :=
  let counts := xs.eraseDups.map fun x => (x, xs.count x)
  toJson ((counts.toArray.qsort fun a b => a.2 > b.2).toList.map fun (x, n) => s!"{n} {x}")

def summary (rows : List Row) (way : String) : Json :=
  let rows := rows.filter (·.counted.contains way)
  let count := fun (p : Row → Bool) => toJson (rows.countP p)
  Json.mkObj [("counted", way), ("functions", toJson rows.length), ("rtEmitOK", count (·.ok)),
    ("body in the fragment", count (·.body.isEmpty)),
    ("rtEmitOK and callsLawful", count fun r => r.ok && r.addresses),
    ("rtEmitOK, and calls a declared function", count fun r => r.ok && !r.declared.isEmpty),
    ("refused only for what it reaches", count fun r => !r.ok && r.body.isEmpty),
    ("has or reaches an object cases with a default", count (·.defaults)),
    ("reaches a function that is not emitted", count fun r => !r.notEmitted.isEmpty),
    ("countsOK", count (·.boundAlone.isSome)), ("countsOK with readBounds", count (·.boundRead.isSome)),
    ("rtEmitOK and countsOK", count fun r => r.ok && r.boundAlone.isSome),
    ("rtEmitOK and countsOK with readBounds", count fun r => r.ok && r.boundRead.isSome),
    ("rtEmitOK and readsOK", count fun r => r.ok && r.reads),
    ("rtEmitOK, and countsOK and readsOK with readBounds and the same W", count fun r => r.ok && r.countsAndReads),
    ("bound search fails when declared calls cost zero", count (·.boundIfFree.isNone)),
    ("rtEmitOK, and bound search fails when declared calls cost zero", count fun r => r.ok && r.boundIfFree.isNone),
    ("declared functions without a bound", ranked (rows.flatMap fun r => r.declared.filter fun f => (List.lookup f readBounds).isNone)),
    ("reasons in the body", ranked (rows.flatMap (·.body))),
    ("functions reached and not emitted", ranked (rows.flatMap (·.notEmitted))),
    ("declared functions of accepted functions", ranked ((rows.filter (·.ok)).flatMap (·.declared)))]

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then IO.eprintln "MeasureRuntimeCalls.lean FILE.lean ..."; return 2
  let mut rows := []
  for file in args do
    rows := rows ++ (← Driver.BuildExe.withElaboratedFile file `Main (ofFile file) (rewrites := some (← IO.mkRef [])))
  for r in rows do IO.println (toJson r).compress
  for way in ["native", "source", "raw", "optimized"] do IO.println (summary rows way).pretty
  return 0
