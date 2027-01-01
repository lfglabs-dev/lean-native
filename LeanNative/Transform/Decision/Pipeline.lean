import LeanNative.Transform.Pipeline
import LeanNative.Transform.Decision.CopyForward
import LeanNative.Transform.Decision.FoldScalarInit
import LeanNative.Transform.Decision.InlineCases
import LeanNative.Transform.Decision.KWayLoopReassoc
import LeanNative.Transform.Decision.NatCountdownSpec
import LeanNative.Transform.Decision.PerceusReuse
import LeanNative.Transform.Decision.RangeSpec
import LeanNative.Transform.Decision.ScalarJoinArgs
import LeanNative.Transform.Decision.SelectConvert
import LeanNative.Transform.Decision.SignedDivBranch
import LeanNative.Transform.Decision.SimdLoopSpecialize
import LeanNative.Transform.Decision.UnboxScalarTuple
import LeanNative.Transform.Decision.UnboxScalarArray
import LeanNative.Transform.Decision.BitpackArray
import LeanNative.Transform.Decision.WordPeephole

/-!
# The Recorded Pipeline (`LeanNative.Transform.Decision.Pipeline`)

The default passes with their decision records. `optimizeRecorded_fst`: the program is that of
`optimizeModuleCore`, whatever is recorded.
-/

namespace LeanNative.Transform.Decision
open LeanNative.IR LeanNative.IR.LNIR0

/-- Every reason in the records is on the list. -/
def Listed (reasons : List String) (rs : List Record) : Prop :=
  ∀ r ∈ rs, ∀ w, r.why? = some w → w.1 ∈ reasons

theorem listed_record {ρ : Type} [Explains ρ] (decl : String) (d : Decision ρ) :
    ∀ w, (record decl d).why? = some w → w.1 ∈ Explains.codes ρ := by
  intro w h
  simp only [record, Option.map_eq_some_iff] at h
  obtain ⟨r, _, rfl⟩ := h
  exact Explains.code_mem r

theorem listed_overDecls {ρ : Type} [Explains ρ] (f : Decl → Decl × Log ρ) (m : Module) :
    Listed (Explains.codes ρ) (overDecls f m).2 := by
  intro r hr
  simp only [overDecls, List.mem_flatMap, List.mem_map] at hr
  obtain ⟨_, _, d, _, rfl⟩ := hr
  exact listed_record _ d

/-- A pass, its recording version, and the proof that recording changes nothing. -/
structure RecordedPass where
  pass : LNIRPass
  reasons : List String
  trace : Module → Module × List Record
  same : ∀ m, (trace m).1 = pass.runModule m
  listed : ∀ m, Listed reasons (trace m).2

def inlineCases : RecordedPass where
  pass := { name := "inline-cases", runModule := InlineGuard.runModule }
  reasons := Explains.codes InlineCases.Reason
  trace := InlineCases.traceModule
  same := InlineCases.traceModule_fst
  listed _ := listed_overDecls _ _

def copyForward : RecordedPass where
  pass := { name := "copy-forward", runModule := CopyForward.runModule }
  reasons := Explains.codes Transform.CopyForward.Kept
  trace := overDecls CopyForward.traceDecl
  same := overDecls_fst CopyForward.traceDecl_fst
  listed _ := listed_overDecls _ _

def foldScalarInit : RecordedPass where
  pass := { name := "fold-scalar-init", runModule := FoldScalarInit.runModule }
  reasons := Explains.codes Transform.FoldScalarInit.Kept
  trace m := overDecls (FoldScalarInit.traceDecl (Transform.FoldScalarInit.runtimeSetters m.decls)) m
  same m := overDecls_fst (FoldScalarInit.traceDecl_fst (Transform.FoldScalarInit.runtimeSetters m.decls)) m
  listed _ := listed_overDecls _ _

def scalarJoinArgs : RecordedPass where
  pass := { name := "scalar-join-args", runModule := ScalarJoinArgs.factorModule }
  reasons := (Explains.codes Transform.ScalarJoinArgs.Kept ++ Explains.codes Transform.FoldScalarInit.Kept).eraseDups
  trace := ScalarJoinArgs.traceModule
  same := ScalarJoinArgs.traceModule_fst
  listed m r hr w hw := by
    simp only [List.mem_eraseDups, List.mem_append]
    rcases List.mem_append.mp hr with h | h
    · exact .inl (listed_overDecls _ _ r h w hw)
    · exact .inr (listed_overDecls _ _ r h w hw)

def unboxScalarTuple : RecordedPass where
  pass := { name := "unbox-scalar-tuple", runModule := UnboxScalarTuple.runModule }
  reasons := Explains.codes UnboxScalarTuple.Reason
  trace := overDecls UnboxScalarTuple.traceDecl
  same := overDecls_fst UnboxScalarTuple.traceDecl_fst
  listed _ := listed_overDecls _ _

def unboxScalarArray : RecordedPass where
  pass := { name := "unbox-scalar-array", runModule := Transform.UnboxScalarArray.runModule }
  reasons := Explains.codes Transform.UnboxScalarArray.Reason
  trace m := overDecls (UnboxScalarArray.traceDecl (Transform.UnboxScalarArray.shimsClear m.decls)) m
  same m := overDecls_fst (UnboxScalarArray.traceDecl_fst (Transform.UnboxScalarArray.shimsClear m.decls)) m
  listed _ := listed_overDecls _ _

def bitpackArray : RecordedPass where
  pass := { name := "bitpack-array", runModule := Transform.BitpackArray.runModule }
  reasons := Explains.codes Transform.BitpackArray.Reason
  trace m := overDecls (BitpackArray.traceDecl (Transform.BitpackArray.shimsClear m.decls)) m
  same m := overDecls_fst (BitpackArray.traceDecl_fst (Transform.BitpackArray.shimsClear m.decls)) m
  listed _ := listed_overDecls _ _

def perceusReuse : RecordedPass where
  pass := { name := "perceus-reuse", runModule := PerceusReuse.runModule }
  reasons := Explains.codes PerceusReuse.Reason
  trace := overDecls PerceusReuse.traceDecl
  same := PerceusReuse.traceModule_fst
  listed _ := listed_overDecls _ _

def kWayLoopReassoc : RecordedPass where
  pass := { name := "kway-loop-reassoc", runModule := KWayLoopReassoc.runModule }
  reasons := Explains.codes KWayLoopReassoc.Reason
  trace := overDecls KWayLoopReassoc.traceDecl
  same := overDecls_fst KWayLoopReassoc.traceDecl_fst
  listed _ := listed_overDecls _ _

def simdLoopSpecialize : RecordedPass where
  pass := { name := "simd-loop-specialize", runModule := SimdLoopSpecialize.runModule }
  reasons := Explains.codes SimdLoopSpecialize.Reason
  trace := overDecls SimdLoopSpecialize.traceDecl
  same := overDecls_fst SimdLoopSpecialize.traceDecl_fst
  listed _ := listed_overDecls _ _

def selectConvert : RecordedPass where
  pass := { name := "select-convert", runModule := SelectConvert.runModule }
  reasons := Explains.codes SelectConvert.Reason
  trace := overDecls SelectConvert.traceDecl
  same := overDecls_fst SelectConvert.traceDecl_fst
  listed _ := listed_overDecls _ _

def wordPeephole : RecordedPass where
  pass := { name := "word-peephole", runModule := WordPeephole.runModule }
  reasons := Explains.codes WordPeephole.Reason
  trace := overDecls WordPeephole.traceDecl
  same := overDecls_fst WordPeephole.traceDecl_fst
  listed _ := listed_overDecls _ _

def natCountdownSpec : RecordedPass where
  pass := { name := "nat-countdown-spec", runModule := NatCountdownSpec.runModule }
  reasons := Explains.codes NatCountdownSpec.Reason
  trace := NatCountdownSpec.trace
  same _ := rfl
  listed m := by
    intro r hr
    simp only [NatCountdownSpec.trace, List.mem_map] at hr
    obtain ⟨d, _, rfl⟩ := hr
    exact listed_record _ _

def rangeSpec : RecordedPass where
  pass := { name := "range-spec", runModule := Transform.RangeSpec.runModule Analysis.RangePlan.plan }
  reasons := Explains.codes RangeSpec.Reason
  trace := RangeSpec.trace
  same := RangeSpec.trace_fst
  listed m := by
    intro r hr
    unfold RangeSpec.trace at hr
    split at hr <;> simp only [List.mem_map] at hr
    · obtain ⟨_, _, rfl⟩ := hr; exact listed_record _ _
    · obtain ⟨_, _, rfl⟩ := hr; exact listed_record _ _

def signedDivBranch : RecordedPass where
  pass := { name := "signed-div-branch", runModule := Transform.SignedDivBranch.runModule }
  reasons := Explains.codes SignedDivBranch.Reason
  trace := overDecls SignedDivBranch.traceDecl
  same := overDecls_fst SignedDivBranch.traceDecl_fst
  listed _ := listed_overDecls _ _

/-- The passes of `defaultPasses`, in their order. -/
def recordedPasses : List RecordedPass :=
  [ inlineCases, copyForward, foldScalarInit, scalarJoinArgs, unboxScalarTuple
  , unboxScalarArray, bitpackArray, copyForward, unboxScalarTuple, perceusReuse
  , rangeSpec, kWayLoopReassoc, simdLoopSpecialize, selectConvert, wordPeephole
  , signedDivBranch ]

/-- A pass that is added, removed or moved in `defaultPasses` breaks this. -/
theorem recordedPasses_eq : recordedPasses.map (·.pass) = defaultPasses := rfl

/-- The records of one stage of the pipeline. -/
structure Stage where
  pass : String
  reasons : List String
  sites : List Record

def runRecorded : List RecordedPass → Module → Module × List Stage
  | [], m => (m, [])
  | p :: ps, m =>
    let r := p.trace m
    let rest := runRecorded ps r.1
    (rest.1, ⟨p.pass.name, p.reasons, r.2⟩ :: rest.2)

theorem runRecorded_fst (ps : List RecordedPass) (m : Module) :
    (runRecorded ps m).1 = (ps.map (·.pass)).foldl (fun cur p => p.runModule cur) m := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih => simp only [runRecorded, ih, p.same, List.map_cons, List.foldl_cons]

theorem runRecorded_listed (ps : List RecordedPass) (m : Module) :
    ∀ s ∈ (runRecorded ps m).2, Listed s.reasons s.sites := by
  induction ps generalizing m with
  | nil => intro s h; cases h
  | cons p ps ih =>
    intro s h
    rcases List.mem_cons.mp h with rfl | h
    · exact p.listed m
    · exact ih _ s h

/-- `optimizeModuleCore` with the decision records of every stage. -/
def optimizeRecorded (m : Module) : Module × List Stage := runRecorded recordedPasses m

/-- The program is the same with and without records. -/
theorem optimizeRecorded_fst (m : Module) : (optimizeRecorded m).1 = optimizeModuleCore m := by
  rw [optimizeRecorded, runRecorded_fst, recordedPasses_eq]; rfl

/-- What the driver calls. Without `record` no recording code runs. -/
def optimizeWith (record : Bool) (m : Module) : Module × List Stage :=
  if record then optimizeRecorded m else (optimizeModuleCore m, [])

theorem optimizeWith_fst (record : Bool) (m : Module) : (optimizeWith record m).1 = optimizeModuleCore m := by
  cases record
  · rfl
  · exact optimizeRecorded_fst m

/-- Every default pass once more on an optimized module: the declarations it still changes are missed optimizations. A pass
that runs twice in the pipeline is tried once. `signed-div-branch` is left out: it finds its own division again behind its
branch, so a change by it means nothing. -/
def onceMore (m : Module) : List (String × List String) :=
  defaultPasses.zipIdx.filterMap fun (p, i) =>
    if p.name == signedDivBranch.pass.name || (defaultPasses.take i).any (·.name == p.name) then none
    else some (p.name, ((m.decls.zip (p.runModule m).decls).filter fun (d, d') => !d.exactEq d').map (·.1.name))

end LeanNative.Transform.Decision
