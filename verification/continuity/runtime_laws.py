"""The register of runtime laws: `runtime-laws.json` is the source, `docs/runtime-laws.md` is made from it.

One row for each statement about code outside the module that a theorem of the main package takes as a premise. A row is an ASSUMPTION.
The commands are those of `proof_map.py`:

  --check            no compiler: each law has its row, the Lean text is the one that was read, the page
  --check-premises   with Lean: the elaborated statements, the definitions behind them, who uses each law, and that each find of the
                     extractor in the premises of the package `main` has a row or a reason (a search by the form of types, which can miss some: `LIMITS`)
  --write            writes the page again
  --write-uses       with Lean: writes again who uses each law, then the page

`statement` and `source` are the SHA-256 of the statement as Lean prints it with all types, and of its text without comments.
`definitions` has a hash of each project definition behind a statement. No command writes these three: read what changed, correct the
rows, then copy the value from the message."""
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
TABLE = HERE / 'runtime-laws.json'
PAGE = 'docs/runtime-laws.md'
SCHEMA = 'continuity.runtime-laws.v1'
PREFIX = 'lean_native_rt_'
ANSWER = 'runtime laws'  # the name of the line that `LEAN` prints
# The structures, each field of which is a law, and the definitions that are one law. The list is here and not in the JSON file:
# otherwise a structure could leave the register by a change of the data alone.
STRUCTURES = {
    'LeanNative.Proofs.Ingest.ShimAgreeOn': 'LeanNative/Proofs/Ingest/IngestSimHeap.lean',
    'LeanNative.Proofs.Passes.ArrayShim.ArrayShimSpec': 'LeanNative/Proofs/Passes/ArrayShim.lean',
    'LeanNative.Proofs.Passes.RangeSpecRules.RangeShimSpec': 'LeanNative/Proofs/Passes/RangeSpecRules.lean',
    'LeanNative.Proofs.Passes.NatCountdownSpecProofs.NatShimSpec': 'LeanNative/Proofs/Passes/NatCountdownSpecProofs.lean',
    'LeanNative.Proofs.Lowering.RtSim.RtLawsOn': 'LeanNative/Proofs/Lowering/RtLaws.lean',
    'ThreadRules.LL.Runtime': 'LeanNative/Proofs/Par/LL/Model.lean',
    'ThreadRules.LL.Threads': 'LeanNative/Proofs/Par/LL/Threads.lean',
    'LeanNative.Replace.Contracts': 'LeanNative/Proofs/Replace/ArrayWrapperProof.lean',
}
# The fields that are no assumption, but what the others speak about.
DATA = {'ThreadRules.LL.Runtime.Room', 'ThreadRules.LL.Runtime.Own', 'ThreadRules.LL.Threads.Live', 'ThreadRules.LL.Threads.cost'}
DEFINITIONS = {
    'LeanNative.Proofs.Passes.RangeSpecBack.SumLaw': 'LeanNative/Proofs/Passes/RangeSpecBack.lean',
    'LeanNative.Proofs.Passes.ScalarSetter.SetterSpec': 'LeanNative/Proofs/Passes/ScalarSetter.lean',
    'LeanNative.Proofs.Passes.UnpackExt.ObjSetterSpec': 'LeanNative/Proofs/Passes/UnpackExt.lean',
    'LeanNative.Proofs.Passes.UnpackExt.ObjDeleteSpec': 'LeanNative/Proofs/Passes/UnpackExt.lean',
    'LeanNative.Proofs.Passes.UnpackExt.NatWordSpec': 'LeanNative/Proofs/Passes/UnpackExt.lean',
    'LeanNative.Proofs.Passes.UnpackLoopsPass.UnpackLawful': 'LeanNative/Proofs/Passes/UnpackWitness.lean',
    'LeanNative.Proofs.Passes.PipelineUp.callsLawful': 'LeanNative/Proofs/Passes/PipelineUp.lean',
    'LeanNative.Proofs.Passes.HeapRename.ExtRename': 'LeanNative/Proofs/Passes/OmniEvalRename.lean',
    'LeanNative.Proofs.Passes.ExtOn.ExtRenameOn': 'LeanNative/Proofs/Passes/ExtOn.lean',
    'LeanNative.Proofs.Passes.DeadRel.ExtRenameFrom': 'LeanNative/Proofs/Passes/DeadPass.lean',
    'LeanNative.Proofs.Passes.DeadRel.ExtDeadOn': 'LeanNative/Proofs/Passes/DeadPass.lean',
    'LeanNative.Proofs.Passes.DeadRel.ExtDeadOnFrom': 'LeanNative/Proofs/Passes/DeadPass.lean',
    'LeanNative.Proofs.Passes.DeadRel.ExtDeadFrom': 'LeanNative/Proofs/Passes/DeadSim.lean',
    'LeanNative.Proofs.Passes.ValNorm.ExtNorm': 'LeanNative/Proofs/Passes/ValNormPost.lean',
    'LeanNative.Proofs.Passes.ObjTypes.ObjExt': 'LeanNative/Proofs/Passes/ObjTypesProofs.lean',
    'LeanNative.Semantics.ExternDet': 'LeanNative/Semantics/Equiv.lean',
    'LeanNative.Semantics.ExternSerial': 'LeanNative/Semantics/Equiv.lean',
    'LeanNative.Proofs.Passes.Own.ExtOwnSig': 'LeanNative/Proofs/Passes/OwnPass.lean',
    'LeanNative.Proofs.Passes.Own.RowLaw': 'LeanNative/Proofs/Passes/OwnTable.lean',
    'LeanNative.Proofs.Ingest.OracleAgree': 'LeanNative/Proofs/Ingest/IngestRel.lean',
    'LeanNative.Proofs.Ingest.ApplyAgree': 'LeanNative/Proofs/Ingest/IngestRel.lean',
    'LeanNative.Proofs.Ingest.ExtResultsConform': 'LeanNative/Proofs/Ingest/LCNFConform.lean',
    'LeanNative.Proofs.Ingest.ApplyResultsConform': 'LeanNative/Proofs/Ingest/LCNFConform.lean',
    'LeanNative.Proofs.Lowering.RtSim.ExtRaises': 'LeanNative/Proofs/Lowering/RtCounts.lean',
    'LeanNative.Proofs.Lowering.RtSim.ExtTags': 'LeanNative/Proofs/Lowering/RtReads.lean',
    'LeanNative.Proofs.Lowering.ObjRel.ShimOwn': 'LeanNative/Proofs/Lowering/ObjMono.lean',
    'LeanNative.Proofs.Lowering.ObjRel.ShimBox64': 'LeanNative/Proofs/Lowering/ObjRel.lean',
    'LeanNative.Proofs.Lowering.ObjRel.ShimProj': 'LeanNative/Proofs/Lowering/ObjShim.lean',
    'LeanNative.Proofs.Lowering.ObjRel.ShimSGet': 'LeanNative/Proofs/Lowering/ObjScalar.lean',
    'LeanNative.Proofs.Lowering.ObjRel.ShimBox32': 'LeanNative/Proofs/Lowering/ObjMono.lean',
    'LeanNative.Proofs.Lowering.ObjRel.ShimAllocS': 'LeanNative/Proofs/Lowering/ObjAllocS.lean',
    'LeanNative.Proofs.Lowering.ObjRel.ShimCSet': 'LeanNative/Proofs/Lowering/ObjInit.lean',
    'LeanNative.Proofs.Lowering.ObjRel.ShimSSet': 'LeanNative/Proofs/Lowering/ObjScalarSet.lean',
    'ThreadRules.Ordinary': 'LeanNative/Proofs/Par/Refine.lean',
    'LeanNative.Replace.OutsideOK': 'LeanNative/Proofs/Replace/CallersProof.lean',
}
# Passes that a law applies to a module. Their names, types and bodies are hashed; what only their bodies name is not followed. A change
# inside a pass can change when `UnpackLawful` or `callsLawful` asks for something, not what it then says about C. So the hashes stop here: with the code of the passes, 91 of 645 commits (2026-11-27 to 2026-12-31) would have changed a hash, without it 35.
PASSES = ['LeanNative.Transform.unpackLoops', 'LeanNative.Transform.InlineGuard.runModule', 'LeanNative.Transform.CopyForward.runModule']
LIBRARY = {'pthread_create', 'pthread_join'}  # C functions that a law names and that are not in lean_native_rt.c
# The packages of the map whose premises are not read: their build is not at hand where the check runs. The laws are those of `main`.
UNSCANNED = {
    'image': 'verification/machine-code/image',
    'arm64': 'verification/machine-code/arm64/entry',
    'x86': 'verification/machine-code/x86-64/entry',
    'arm64-plans': 'verification/machine-code/arm64/plans',
}
# The form that the extractor searches for, and the known limits of the search. On the page.
LIMITS = [
    'The form: a function of three arguments or more, of which some argument is followed by a list, with at least one more behind it. The type is read whole: '
    'with the arguments that a definition hides, and with those that are written out. An argument, a variable or a field counts if the form begins at its first '
    'argument, whatever the function gives, or if the end has the form too: a `Prop` whose last argument is a function (a condition on the results), or an '
    '`Option` of results with a field of the type of the last argument (the state), which stands directly behind the list. Data counts if a constructor of its type holds such a function, at any depth, '
    'with the parameters of the type put in.',
    'A constant is reported if it takes such a function or such data, or gives one; `Settled.speaks` and `Settled.gives` in `proof_map.py` decide it. What a constant '
    'gives is read more narrowly than what it takes. Among those that take no such function and no such data, two kinds are known to be missed: an ordinary definition '
    'with all arguments written out whose result is something else, such as a number, and one that gives a `Prop` but whose last argument is no function.',
    'A theorem is not reported. Nor is a field that is a number, stored in data beside outside functions; an ordinary definition that takes such data and gives a number is.',
    'A relation of another form is not recognised, such as a call trace of the interpreter, a law without the list of arguments, or a relation whose state or condition stands '
    'before the list.',
    'A polymorphic constant is judged by its own type, without what a premise puts in for the parameter; the premise that uses it is judged with it.',
    'A definition that only speaks about all outside functions inside its body is not reported. What Lean makes for a declaration, such as a case split, is reported '
    'under no name; the declaration itself is judged.',
    'What a law says with outside functions stands in its row and is not reported apart.',
    'A reason for a name holds in every premise in which the name stands.',
]
# What a premise says with outside functions without being a law about them. What `--check-premises` finds in the premises of the map must
# have a row or stand here.
RUN = 'a run of the program, with the outside functions as a parameter; it says what is evaluated, not what C does'
FIELD = 'the field of a program that holds the outside functions'
CONDITION = 'a condition on the run of the program, which the theorem asks of the caller'
PROGRAM = 'puts a program together from its functions and the outside functions'
START = 'a condition on the start of a function; it only has the form of outside functions'
PLAN = ('makes or reads a plan of the compiler (`UnpackLoops.Plan`). Two of its fields, `keep` and `share`, have the form of outside functions, but they are decisions '
        'of the compiler that give a `Bool`')
FRAGMENT = 'a decided check of the functions of the source program (`decls`); it does not look at the outside functions that the program holds'
RULES = 'one of the rules, written in Lean, of `ThreadRules.ext`'
NO_ROW = {
    'LeanNative.Semantics.OmniEval': RUN,
    'LeanNative.Semantics.LCNFImpure.LCNFEvalOn': RUN,
    'LeanNative.Semantics.LCNFImpure.LCNFEval': RUN,
    'ThreadRules.LL.Calls': RUN,
    'ThreadRules.LL.Gives': RUN,
    'LeanNative.Proofs.Ingest.srcRunsOn': RUN,
    'LeanNative.Proofs.Ingest.tgtRuns': RUN,
    'LeanNative.Proofs.Ingest.srcOutOn': 'the outside functions of the source, together with the functions of the program that were not chosen',
    'LeanNative.Semantics.ProgEnv.extCall': FIELD,
    'LeanNative.Semantics.LCNFImpure.LProg.extCall': FIELD,
    'LeanNative.Semantics.LCNFImpure.LProg.applyCall': 'the field of a source program that holds the calls of closures',
    'LeanNative.Proofs.Lowering.RtSim.Inv': CONDITION,
    'LeanNative.Proofs.Lowering.RtSim.Keeps': CONDITION,
    'LeanNative.Proofs.Lowering.RtSim.ReadsIn': CONDITION,
    'LeanNative.Proofs.Lowering.RtSim.ReadsCtors': CONDITION,
    'LeanNative.Proofs.Lowering.ObjRel.ObjShims': 'the conjunction of the eight laws `Shim…`, each of which has a row',
    'LeanNative.Proofs.Passes.PipelineRefines.InitOK': '`SetterSpec`, which has a row, or two stages leave the module as it is',
    'LeanNative.Proofs.Passes.ModRefines.ModRefines': 'what a stage of the compiler does to a module, for the same outside functions',
    'LeanNative.Semantics.RefinesOn': 'the same, for one function',
    'LeanNative.Replace.Computes': 'what a function of the program computes',
    'LeanNative.Proofs.Passes.Own.ExtOwnSig.a': 'the call that the law `ExtOwnSig` speaks about',
    'LeanNative.Proofs.Passes.Own.RowLaw.a': 'the call that the law `RowLaw` speaks about',
    'LeanNative.Proofs.Passes.ObjTypes.ObjExt.a': 'the call that the law `ObjExt` speaks about',
    'LeanNative.Semantics.RefinesOn.a': 'a condition `Adm` at the start of a function that the theorem leaves free; it only has the form of outside functions',
    'LeanNative.Proofs.Ingest.ConstFoldSound.ofNatExt': 'outside functions of the source, in which `IntN.ofNat` is the function of Lean; every other call is one of `ext`',
    'LeanNative.Proofs.Ingest.ConstFoldSound.constExt': 'the same, and a constant without arguments runs its body, at most `n` of them one inside another',
    'LeanNative.Proofs.Ingest.ConstFoldSound.srcExt': '`constExt` for a constant of the table without arguments, and `ext` for every other call; `fold_sound` takes a run with it',
    'LeanNative.Proofs.Passes.Own.extConst': 'a model made in Lean, in which each call gives the immediate 0 and leaves the heap; it says nothing about C',
    'LeanNative.Proofs.Passes.PipelineRefines.model\'': 'a model made in Lean for the examples `joint_firing`, `range_firing`, `projModule_run` and `typeModule_run`; it says nothing about C',
    'LeanNative.Proofs.Passes.UnpackLoopsPass.model2': 'a model made in Lean for the examples `loop_firing`, `loop_build`, `loop_own` and `sink_firing`: the store of an object field, and otherwise `model\'`; it says nothing about C',
    'LeanNative.Semantics.LCNFImpure.LProg.mk': PROGRAM,
    'LeanNative.Semantics.ProgEnv.mk': PROGRAM,
    'LeanNative.Proofs.Passes.ModRefines.progOf': PROGRAM,
    'LeanNative.Replace.sourceProg': 'the program without `f`, with a call of `f` as an outside function that computes `g`; its other outside functions are those of the program',
    'LeanNative.Proofs.Passes.PipelineRefines.pipelineAdm': START,
    'LeanNative.Proofs.Passes.ModRefines.startsFrom': START,
    'LeanNative.Transform.UnpackLoops.Plan.mk': PLAN,
    'LeanNative.Transform.UnpackLoops.Plan.start': PLAN,
    'LeanNative.Analysis.UnpackPlan.prune': PLAN,
    'LeanNative.Proofs.Ingest.ingest_sound_final.hP': 'the premise that `ProgInFragment` answers `true`; ' + FRAGMENT,
    'LeanNative.Proofs.Ingest.ingest_sound_final.hPF': 'the premise that `progSimFrag` answers `true`; ' + FRAGMENT,
    'LeanNative.Proofs.Ingest.ConstFoldSound.ingest_sound_folded.hP': 'the premise that `ProgInFragment` answers `true`; ' + FRAGMENT,
    'LeanNative.Proofs.Ingest.ConstFoldSound.ingest_sound_folded.hPF': 'the premise that `progSimFrag` answers `true`; ' + FRAGMENT,
    'LeanNative.Proofs.Continuity.lcnf_pipeline_emit_llvm_sim_fn.hP': 'the premise that `ProgInFragment` answers `true`; ' + FRAGMENT,
    'LeanNative.Proofs.Continuity.lcnf_pipeline_emit_llvm_sim_fn.hPF': 'the premise that `progSimFrag` answers `true`; ' + FRAGMENT,
    'LeanNative.Proofs.Continuity.lcnf_pipeline_emit_llvm_sim_fn_from.hP': 'the premise that `ProgInFragment` answers `true`; ' + FRAGMENT,
    'LeanNative.Proofs.Continuity.lcnf_pipeline_emit_llvm_sim_fn_from.hPF': 'the premise that `progSimFrag` answers `true`; ' + FRAGMENT,
    'LeanNative.Proofs.Continuity.lcnf_build_emit_llvm_sim_fn_from.hP': 'the premise that `ProgInFragment` answers `true`; ' + FRAGMENT,
    'LeanNative.Proofs.Continuity.lcnf_build_emit_llvm_sim_fn_from.hPF': 'the premise that `progSimFrag` answers `true`; ' + FRAGMENT,
    'LeanNative.Proofs.Ingest.ProgInFragment': FRAGMENT,
    'LeanNative.Proofs.Ingest.progSimFrag': FRAGMENT,
    'LeanNative.Proofs.Ingest.progSimFragW': FRAGMENT,
    'LeanNative.Semantics.LCNFImpure.findLocal': 'looks up a function of the source program by its name; it does not look at the outside functions that the program holds',
    'LeanNative.Backend.LLVMAst.runCallWith': RUN + '. Here it is a call in LLVM IR',
    'LeanNative.Backend.LLVMAst.extOracle': 'outside functions of LLVM IR of which none has a result; `runCallWith` takes them if no others are given',
    'ThreadRules.ext': 'outside functions written in Lean: rules for the start of a worker, for join, and for the size, the address and one byte of an array. The conclusion of `installPar_ok` is '
                       'about a program with exactly these. That C follows them is no premise of that theorem, and it does not say so',
    'ThreadRules.startRule': RULES + ': a start is refused with any error code, or accepted',
    'ThreadRules.sizeRule': RULES + ': the size of a live array',
    'ThreadRules.viewRule': RULES + ': the address of the first byte of a live array',
    'ThreadRules.byteRule': RULES + ': one byte of an array',
    'ThreadRules.progOf': 'the program with the functions of a module and with `ThreadRules.ext` as outside functions',
    'ThreadRules.readEnv': 'a program without functions, in which only the read of one byte (`ThreadRules.byteRule`) has a result',
    'LeanNative.Transform.UnpackLoops.splitAll': 'a function of the compiler: patterns, cells and values to the values in the parts and the cells that are left; it only has the form of outside functions',
    'LeanNative.Transform.UnpackLoops.build': PLAN,
    'LeanNative.Transform.UnpackLoops.emit': PLAN,
    'LeanNative.Transform.UnpackLoops.newDecl': PLAN,
    'LeanNative.Transform.UnpackLoops.runModule': PLAN,
    'LeanNative.Transform.UnpackLoops.stackKept': PLAN,
    'LeanNative.Transform.UnpackLoops.workerDecl': PLAN,
    'LeanNative.Analysis.UnpackPlan.calls': PLAN,
    'LeanNative.Analysis.UnpackPlan.gain': PLAN,
    'LeanNative.Analysis.UnpackPlan.instInhabitedPlan': PLAN,
    'LeanNative.Analysis.UnpackPlan.plan': PLAN,
    'LeanNative.Analysis.UnpackPlan.planOf': PLAN,
    'LeanNative.Analysis.UnpackPlan.search': PLAN,
    'LeanNative.Analysis.UnpackPlan.settle': PLAN,
    'LeanNative.Analysis.UnpackPlan.sunk': PLAN,
    'LeanNative.Analysis.UnpackPlan.sizeLimit': PLAN,
    'LeanNative.Analysis.UnpackPlan.settleSunk': PLAN,
    'LeanNative.Analysis.UnpackPlan.planWith': PLAN,
    'LeanNative.Transform.UnpackLoops.Plan.keep': 'a field of a plan of the compiler: whether an object stays virtual. It gives a `Bool` and only has the form of outside functions',
    'LeanNative.Transform.UnpackLoops.Plan.share': 'a field of a plan of the compiler: whether a join point stays one. It gives a `Bool` and only has the form of outside functions',
}
KINDS = {
    'behaviour of C': 'what the C function does with arguments of the domain',
    'domain clause': 'it also says for which arguments the outside semantics `ext` has a result; C does not decide that',
    'invariant of the representation': 'a condition on the relation between a heap and the memory',
    'namespace check': 'a condition on the names in a module; it says nothing about C',
}

# Runs behind the template of `proof_map.py`, in the same process.
LEAN = r'''
/-! The register of runtime laws, `runtime_laws.py`. -/

def lawStructures : List Name := [LAW_STRUCTURES]
def lawDefs : List Name := [LAW_DEFS]
/-- The passes that a law compares with their input. Their code is not followed. -/
def passes : List Name := [LAW_PASSES]

/-- The names of the laws: each field of each structure that is an assumption, then the definitions. -/
def lawNames : MetaM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for s in lawStructures do
    for f in getStructureFields env s do
      if ← isProof (← getConstInfo (s ++ f)) then out := out.push (s ++ f)
  return out ++ lawDefs.toArray
where isProof (c : ConstantInfo) : MetaM Bool := forallTelescope c.type fun _ b => isProp b

/-- The declaration that a helper made by the elaborator belongs to. -/
def written (n : Name) : Name :=
  let rec strip (fuel : Nat) (m : Name) : Name := match fuel with
    | 0 => m
    | fuel + 1 => if m.isInternalDetail then strip fuel m.getPrefix else m
  let base := strip 9 (privateToUserName n)
  match privatePrefix? n with
  | some p => base.replacePrefix .anonymous p
  | none => base

/-- What Lean makes for a type: constructors, projections, case splits. -/
def made (env : Environment) (c : ConstantInfo) : Bool :=
  c.isCtor || (env.getProjectionFnInfo? c.name).isSome || isRecCore env c.name || isAuxRecursor env c.name || isNoConfusion env c.name

/-- The declaration that a text wrote: for what Lean makes for a type, the type. -/
partial def writtenFor (env : Environment) (n : Name) : Name :=
  let last := n.componentsRev.headD .anonymous
  if (env.find? n).any (made env) || isAuxRecursor env n.getPrefix || [`ctorIdx, `ctorElim, `ctorElimType, `noConfusionType].contains last ||
      (env.find? n.getPrefix).any (·.isCtor) then writtenFor env n.getPrefix else written n

/-- What can be reached from `start` through `next`. A name for which `stop` holds is in the answer, but is not entered. -/
partial def closure (next : Name → Array Name) (stop : Name → Bool) (start : Array Name) : NameSet :=
  start.foldl (go · ·) {}
where go (seen : NameSet) (n : Name) : NameSet :=
  if seen.contains n then seen
  else if stop n then seen.insert n
  else (next n).foldl go (seen.insert n)

/-- The C names that a text writes: `symbols` that stand in it as a whole word, and those that start with its last word, if that word is
more than the prefix which all of them have: `s!"PREFIX_apply_{n}"` begins with the text `PREFIX_apply_`. -/
def symbolsIn (symbols : List String) (s : String) : Array String :=
  let words := s.splitToList fun c => !(c.isAlphanum || c == '_')
  let last := words.getLastD ""
  (symbols.filter fun x => words.contains x || last != "LAW_PREFIX" && last.startsWith "LAW_PREFIX" && x.startsWith last).toArray

/-- One line: each law with its statement, its users and the modules that name its C functions; each theorem of the map with the
laws in its premises and with what else in them speaks about outside functions; and a hash of each definition behind a statement. -/
def register (theorems : List String) (symbols : List String) : MetaM Unit := do
  let env ← getEnv
  let names ← lawNames
  let moduleOf (n : Name) : String := (env.getModuleIdxFor? n).elim "" fun i => toString env.header.moduleNames[i.toNat]!
  let mut all : Array ConstantInfo := #[]
  for c in env.constants.fold (fun a _ c => a.push c) (#[] : Array ConstantInfo) do if ← ofProject c.name then all := all.push c
  let own : NameSet := all.foldl (·.insert ·.name) {}
  let mut types' : Std.HashMap Name (Array Name) := {}
  let mut values' : Std.HashMap Name (Array Name) := {}
  for c in all do
    types' := types'.insert c.name ((← named c.type).filter own.contains)
    if let some v := c.value? (allowOpaque := true) then values' := values'.insert c.name ((← named v).filter own.contains)
  -- what a statement about `n` stands on: its type, and what it is, if it is no proof
  let (types, values) := (types', values')
  let next (n : Name) : Array Name := types.getD n #[] ++ match env.find? n with
    | some (.defnInfo _) | some (.opaqueInfo _) => values.getD n #[]
    | some (.inductInfo i) => i.ctors.toArray
    | _ => #[]
  -- the definitions that are one of `lawDefs` after some unfolding. A structure is not unfolded: what it holds comes out only by a
  -- projection or a case split, and the type of that function names it.
  let mut above : Std.HashMap Name (Array Name) := {}
  for c in all do if c matches .defnInfo _ then for n in values.getD c.name #[] do above := above.insert n ((above.getD n #[]).push c.name)
  let above' := above
  let mut speaks : Std.HashMap Name (Array Name) := {}
  for l in lawDefs do for n in closure (above'.getD · #[]) (fun _ => false) #[l] do speaks := speaks.insert n ((speaks.getD n #[]).push l)
  let mut users : Std.HashMap Name (Array Name) := {}
  for c in all do
    let u := writtenFor env c.name
    if names.contains c.name || lawStructures.contains u then continue
    let mut laws : NameSet := {}
    for n in types.getD c.name #[] ++ values.getD c.name #[] do
      if names.contains n then laws := laws.insert n
      for m in (types.getD n #[]).push n do for l in speaks.getD m #[] do laws := laws.insert l
      let s := n.getPrefix
      if lawStructures.contains s && (n == s ++ `casesOn || n == s ++ `rec || n == s ++ `recOn) then
        for l in names do if l.getPrefix == s then laws := laws.insert l
    for l in laws do
      let us := users.getD l #[]
      unless us.contains u do users := users.insert l (us.push u)
  -- the modules of the compiler that write the name of a C function, also through a constant that is a text or a table of texts
  let mut texts : Std.HashMap Name (Array String) := {}
  for c in all do
    if ["Proofs", "Tests", "Semantics", "Roadmap"].any fun d => (moduleOf c.name).startsWith s!"LeanNative.{d}" then continue
    if let some v := c.value? (allowOpaque := true) then
      let literals := parts (e := v) fun
        | .lit (.strVal s) => if (symbolsIn symbols s).isEmpty then none else some s
        | _ => none
      let found := literals.flatMap (symbolsIn symbols)
      unless found.isEmpty do texts := texts.insert c.name found
  let mut naming : Array (String × String) := #[]
  for c in all do
    if ["Proofs", "Tests", "Semantics", "Roadmap"].any fun d => (moduleOf c.name).startsWith s!"LeanNative.{d}" then continue
    if c.hasValue (allowOpaque := true) then
      for n in (values.getD c.name #[]).push c.name do
        if n == c.name || !((env.find? n).any (·.type.isForall)) then
          for s in texts.getD n #[] do
            unless naming.contains (s, moduleOf c.name) do naming := naming.push (s, moduleOf c.name)
  let sorted (xs : Array String) := toJson (xs.qsort (· < ·))
  let group (n : Name) : String := toString (writtenFor env n)
  let mut laws : Array Json := #[]
  let mut behind : NameSet := {}
  let mut inside : Std.HashMap Name (Array Name) := {}  -- the laws that a law holds. The type of a field names its structure, so only of a definition
  for l in names do
    let some c := env.find? l | throwError "{l} is missing"
    let is ← if lawDefs.contains l then pure s!"{← whole c.type} := {← whole c.value!}" else whole c.type
    let defs := closure next passes.contains (next l)
    behind := defs.foldl (·.insert ·) behind
    if lawDefs.contains l then inside := inside.insert l (names.filter fun n => defs.contains n || defs.contains n.getPrefix && !lawDefs.contains n)
    laws := laws.push (Json.mkObj [("name", toString l), ("whole", s!"{c.levelParams} {is}"),
      ("users", toJson (((users.getD l #[]).map fun u => [toString (privateToUserName u), moduleOf u]).qsort (·.toString < ·.toString))),
      ("definitions", sorted (defs.toArray.foldl (fun a n => if a.contains (group n) then a else a.push (group n)) #[]))])
  let mut hashes : Std.HashMap String (Array String) := {}
  for n in behind.toArray do
    let some c := env.find? n | continue
    if names.contains n then continue
    let value := match c with | .defnInfo d => toString d.value.hash | .opaqueInfo d => toString d.value.hash | _ => ""
    hashes := hashes.insert (group n) ((hashes.getD (group n) #[]).push s!"{n} {c.type.hash} {value}")
  let mut premises : Array Json := #[]
  let settled ← Settled.new
  for t in theorems do
    let out ← Finds.new settled
    walk "" [] (← getConstInfo t.toName).type out (← IO.mkRef #[]) (← IO.mkRef #[])
    for p in ← out.found.get do
      let r := closure next names.contains (if names.contains p.place then p.names.push p.place else p.names)
      let met := names.filter r.contains
      let held := names.filter fun l => met.contains l || r.contains l.getPrefix && !lawDefs.contains l || met.any fun m => (inside.getD m #[]).contains l
      let mut calls : Array String := #[]
      -- what a law says with outside functions is described in its row
      for n in if names.contains p.place then {} else r do
        if names.contains n || lawStructures.contains n || lawStructures.contains n.getPrefix then continue
        if (← settled.speaks n) && !calls.contains (toString (written n)) then calls := calls.push (toString (written n))
      premises := premises.push (Json.mkObj [("theorem", t), ("premise", p.row), ("laws", toJson (held.map toString)), ("calls", sorted calls), ("direct", p.direct)])
  IO.println (Json.mkObj [("name", "runtime laws"), ("kind", "register"), ("laws", .arr laws), ("premises", .arr premises),
    ("naming", toJson (naming.map fun (a, b) => #[a, b])),
    ("definitions", Json.mkObj (hashes.toList.map fun (k, v) => (k, sorted v)))]).compress

run_meta register [THEOREMS] [LAW_SYMBOLS]
'''


def lean() -> str:
    symbols = sorted({c for r in load()['rows'] for c in r['c']})
    names = lambda xs: ', '.join('`' + x for x in xs)
    return (LEAN.replace('LAW_STRUCTURES', names(STRUCTURES)).replace('LAW_DEFS', names(DEFINITIONS)).replace('LAW_PASSES', names(PASSES))
            .replace('LAW_PREFIX', PREFIX)
            .replace('LAW_SYMBOLS', ', '.join(json.dumps(x) for x in symbols)))


def digest(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def load() -> dict:
    return json.loads(TABLE.read_text(encoding='utf-8'))


def dump(register: dict) -> str:
    """A list of texts on one line."""
    text = r'"(?:[^"\\]|\\.)*"'
    return re.sub(rf'\[\s+({text}(?:,\s+{text})*)\s+\]', lambda m: f"[{re.sub(r'\n\s+', ' ', m[1])}]",
                  json.dumps(register, indent=1, ensure_ascii=False)) + '\n'


def short(law: str) -> str:
    """The anchor on the page: `RangeShimSpec.unbox`, or `SetterSpec`."""
    return '.'.join(law.split('.')[-1 if law in DEFINITIONS else -2:])


def sources(root: Path, source) -> dict[str, str]:
    """Law -> its Lean text on one line. `source` is the class `Source` of `proof_map.py`."""
    out = {}
    for name, file in [*STRUCTURES.items(), *DEFINITIONS.items()]:
        found = source.of(root / file).decls.get(name, [])
        if [kind for kind, _, _ in found] != ['structure' if name in STRUCTURES else 'def']:
            continue
        text = found[0][2]
        if name in DEFINITIONS:
            out[name] = ' '.join(text.split())
            continue
        parts = re.split(r"^  (?=[A-Za-z_][\w'?!]*\b[^\n]*:)", text, flags=re.M)
        for part in parts[1:]:
            out[f"{name}.{re.match(r'[^\s:({\[]+', part)[0]}"] = ' '.join(part.split())
    return {n: text for n, text in out.items() if n not in DATA}


def functions(text: str) -> set[str]:
    """The functions that a C file defines. A declaration without a body is none."""
    text = re.sub(r'/\*.*?\*/|//[^\n]*', ' ', text, flags=re.S)
    return set(re.findall(r'^[A-Za-z_][\w *]*\b(\w+)\([^;{}()]*\)\s*\{', text, re.M))


def laws_of(premise: dict, names: list[str]) -> list[str]:
    """The laws that a premise of the map names: one field of `RtLawsOn`, or each structure and definition in its type."""
    one = f"{premise['in']}.{premise['name']}"
    if one in names:
        return [one]
    named = set(re.findall(r"[^\s()\[\]{},]+", premise['type']))
    return [n for n in names if n in named or n.rsplit('.', 1)[0] in named & STRUCTURES.keys()]


def check(register: dict, root: Path, data: dict, source) -> list[str]:
    """Without a compiler. `data` is the map, whose laws must point to the rows."""
    if register.get('schema') != SCHEMA:
        return [f'the schema is not {SCHEMA}']
    errors, rows, texts = [], register['rows'], sources(root, source)
    for name in [*STRUCTURES, *DEFINITIONS]:
        if not any(t == name or t.rsplit('.', 1)[0] == name for t in texts):
            errors.append(f'{name}: not found in {(STRUCTURES | DEFINITIONS)[name]}')
    listed = [r['law'] for r in rows]
    errors += [f'{n}: a law without a row' for n in texts if n not in listed]
    errors += [f'{n}: a row, but no such law' for n in listed if n not in texts]
    errors += [f'{n}: more than one row' for n in sorted(set(listed)) if listed.count(n) > 1]
    if sorted(listed) == sorted(texts) and listed != list(texts):
        errors.append('the rows stand in another order than the laws')
    defined = functions((root / 'runtime/lean_native_rt.c').read_text(encoding='utf-8')) | LIBRARY

    def stands(name: str, ref: dict, symbol: str, kinds: tuple):
        path = root / ref['file']
        if not path.is_file():
            errors.append(f"{name}: no file {ref['file']}")
        elif path.suffix == '.py':
            if not re.search(rf'^def {re.escape(symbol)}\b', path.read_text(encoding='utf-8'), re.M):
                errors.append(f"{name}: no function {symbol} in {ref['file']}")
        elif not source.of(path).find(symbol, kinds):
            errors.append(f"{name}: no {kinds[0]} {symbol} in {ref['file']}")

    for row in rows:
        name = row['law']
        if name in texts and row['source'] != digest(texts[name]):
            errors.append(f'{name}: the Lean text is not the one that this row was written for; read it again, then set `source` to {digest(texts[name])}')
        errors += [f'{name}: {key} is empty' for key in ('says', 'domain', 'close', 'since') if not row.get(key)]
        if row['kind'] not in KINDS:
            errors.append(f"{name}: unknown kind {row['kind']}")
        if not row['c'] and not row.get('no_c'):
            errors.append(f'{name}: names no C function and does not say why')
        errors += [f'{name}: runtime/lean_native_rt.c does not define {c}' for c in row['c'] if c not in defined]
        errors += [f'{name}: the statement names {c}, the row does not' for c in sorted(set(re.findall(rf'"({PREFIX}\w+)"', texts.get(name, ''))))
                   if c not in row['c']]
        for o in row['outside']:
            if not o.get('says'):
                errors.append(f'{name}: a counterexample without a text')
            if 'theorem' in o:
                stands(name, o, o['theorem'], ('theorem', 'lemma'))
        for t in row['tests']:
            stands(name, t, t['symbol'], ('def', 'abbrev', 'theorem'))
        for module, users in row['users'].items():
            path = root / (module.replace('.', '/') + '.lean')
            decls = source.of(path).decls if path.is_file() else {}
            errors += [f'{name}: no {u} in {module}; run proof_map.py --write-uses' for u in users if u not in decls]
        errors += [f'{name}: {t} is not in map.json; run proof_map.py --write-uses' for t in row['theorems'] if t not in data['theorems']]
    # The map points to the rows, so that a law is described in one place.
    wanted = {(p['law'], short(n) if p['in'] else short(n).split('.')[0]) for t in data['theorems'].values() if t['package'] == 'main'
              for p in t['premises'] for n in laws_of(p, listed)}
    for law, anchor in sorted(wanted):
        links = re.findall(r'\]\(runtime-laws\.md#([^)]+)\)', data['laws'][law]['states'])
        if anchor not in links and anchor.split('.')[0] not in links:
            errors.append(f'law {law} of map.json does not point to {anchor} in the register')
    anchors = {short(n) for n in listed} | {short(n).split('.')[0] for n in listed}
    for a in re.findall(r'\(runtime-laws\.md#([^)]+)\)', json.dumps(data, ensure_ascii=False)):
        if a not in anchors:
            errors.append(f'map.json points to {a}, which is not in the register')
    return list(dict.fromkeys(errors))


def uses(answer: dict) -> dict[str, dict]:
    """The computed part of each row, from the line that Lean printed."""
    rows, out = {r['law']: r for r in load()['rows']}, {}
    for law in answer['laws']:
        users = {}
        for user, module in law['users']:
            users.setdefault(module, []).append(user)
        symbols = rows.get(law['name'], {'c': []})['c']
        out[law['name']] = {'users': dict(sorted(users.items())),
                            'code': sorted({module for symbol, module in answer['naming'] if symbol in symbols}),
                            'theorems': sorted({p['theorem'] for p in answer['premises'] if law['name'] in p['laws']})}
    return out


def unlisted(answer: dict) -> list[str]:
    """Premises about outside functions that have no row and no reason."""
    laws, met = {law['name'] for law in answer['laws']}, {}
    for p in answer['premises']:
        place = f"{p['premise']['in'] or p['theorem']}.{p['premise']['name']}"
        for name in p['calls'] + [place] * (p['direct'] and place not in laws):
            met.setdefault(name, p['theorem'])
    return ([f'{n}: speaks about outside functions in a premise of {t}, and has no row; add it, or a reason to NO_ROW' for n, t in met.items() if n not in NO_ROW]
            + [f'{n}: stands in NO_ROW, but in no premise of the map' for n in NO_ROW if n not in met])


def compare(register: dict, answer: dict | None) -> list[str]:
    """Against the compiled laws."""
    if answer is None:
        return ['Lean gave no answer about the laws']
    rows, errors, computed = {r['law']: r for r in register['rows']}, unlisted(answer), uses(answer)
    for law in answer['laws']:
        name = law['name']
        if name not in rows:
            errors.append(f'{name}: a law without a row')
            continue
        if rows[name]['statement'] != digest(law['whole']):
            errors.append(f"{name}: the statement is not the one that this row was written for; read it again, then set `statement` to {digest(law['whole'])}")
        errors += [f'{name}: `{key}` is not what Lean gives; run proof_map.py --write-uses' for key, now in computed[name].items() if rows[name][key] != now]
    errors += [f'{n}: a row, but Lean finds no such law' for n in rows if n not in computed]
    old, new = register['definitions'], {n: digest('\n'.join(parts))[:16] for n, parts in answer['definitions'].items()}
    for n in sorted(old.keys() | new.keys()):
        if n not in new:
            errors.append(f'{n}: in `definitions`, but no law uses it')
        elif old.get(n) != new[n]:
            users = [short(law['name']) for law in answer['laws'] if n in law['definitions']]
            errors.append(f"{n}: a definition behind {', '.join(users[:6])}{f' and {len(users) - 6} more' if len(users) > 6 else ''} "
                          f"{'changed' if n in old else 'is new'}; read these rows again, then set `definitions` to {json.dumps(n)}: \"{new[n]}\"")
    return errors


def short_name(name: str) -> str:
    return '.'.join(name.split('.')[-2:])


def people(users: dict[str, list[str]]) -> str:
    """The names, or only how many there are."""
    count = sum(map(len, users.values()))
    if count <= 12:
        return ', '.join(f"`{n}`" for n in sorted({u.split('.')[-1] for us in users.values() for u in us})) or 'nothing'
    return f'{count} declarations in {len(users)} modules, named in `verification/continuity/runtime-laws.json`'


def page(register: dict) -> str:
    rows = register['rows']
    code = lambda xs: ', '.join(f'`{x}`' for x in xs)
    fields, spare = code(sorted(short(n) for n in DATA)), sum('.NatShimSpec.' in r['law'] for r in rows)
    out = ['# Register of runtime laws', '',
           '<!-- Made by verification/continuity/proof_map.py --write from verification/continuity/runtime-laws.json. -->', '',
           '**Each row is an assumption. No row is proved of the linked C code.** The theorems of the package `main` in the [map](proof-continuity-map.md) take '
           'statements about the C runtime, and about other code outside the module, as premises. This page has one row for each of these that is known. Of a structure of laws each field '
           f'that is an assumption has its own row, and the map points to it. {len(DATA)} fields are no assumption, but what the others speak about, and have no row: {fields}. The {spare} rows of '
           f'`NatShimSpec` are laws that no theorem of the map takes: they belong to a pass that the pipeline does not run. No theorem of the map takes `SumLaw` either: '
           'it is a premise of `RangeSpecBack.stay_ok`, which has no entry there.', '',
           '**Whether a statement is missing here is checked only by a search by the form of types, which can miss a premise.** What counts are the hypotheses of the theorem itself: '
           '`map.json` lists them, also those inside the definitions that the statement unfolds, and `--check-premises` compares each, and a hash of the whole statement, with the compiled theorem. '
           'That comparison does not use this search.', '',
           '**The laws of the final theorems for an optimized and emitted module do not contradict each other.** One model made in Lean meets them together: `Joint.joint_together` in '
           '`LeanNative/Proofs/Continuity/JointTogether.lean`. This says nothing about C. [The table of these laws](research/joint-witness/LAWS.md) names what holds there only in a weak form, and the '
           'laws that belong to other theorems and are not part of it.', '',
           f'{len(rows)} laws, by kind:', '']
    out += [f"- **{k}** ({sum(r['kind'] == k for r in rows)}): {v}." for k, v in KINDS.items()]
    out += ['', '- *Outside the domain* gives examples for which the statement would be false, or that C leaves undefined. The Lean theorem is named where '
            'there is one; the other examples come from reading the C code or from single runs.',
            '- *Used by*, *final theorems* and *compiler code* are computed from the compiled project, by the rules that follow. '
            '*Used by*: each declaration whose statement or proof names the law, or a definition that unfolds to it, or takes its structure apart; not one that only builds the structure or passes the whole of it on. A '
            '*final theorem* is one of the package `main` in the map with the law in its premises, unfolded through structures and definitions; its proof may not need the law.',
            '- *Compiler code*: the modules of the compiler with a text in which the name of the C function stands as a whole word, or whose last word is the beginning '
            f'of the name and longer than `{PREFIX}`; also through a constant that is such a text or a table of them. The module may emit a call or only recognise one. '
            'So a function can be listed that the module does not call; a name put together from the bare prefix and another text is not found.',
            '- A test shows single runs. It proves nothing.',
            f"- The check hashes each statement and the {len(register['definitions'])} definitions of the project behind the statements: what a statement names, and what the "
            f"type or the body of such a definition names in turn; of a theorem only its type. It stops at three passes of the compiler, "
            f"{', '.join(f'`{short_name(p)}`' for p in PASSES)}: their own type and body are hashed, but what only their bodies name is not. A change "
            "there can change when `UnpackLawful` or `callsLawful` asks for something, not what it then says about C.",
            '- **Not read:** the premises of the theorems in the other packages of the map, ' + ', '.join(f'`{n}` (`{d}`)' for n, d in UNSCANNED.items()) +
            '. They can speak about outside functions without a row here: `Entry.wrapper_on_machine` in `x86` does, with `Entry.Others`.', '',
            '| Law | Kind | C functions | Used by | Final theorems | PR |', '|---|---|---|---|---|---|']
    for r in rows:
        out.append(f"| [`{short(r['law'])}`](#{short(r['law'])}) | {r['kind']} | {code(c.removeprefix(PREFIX) for c in r['c']) or r['no_c']} | "
                   f"{sum(map(len, r['users'].values()))} | {len(r['theorems'])} | {', '.join(f'#{n}' for n in r['since'])} |")
    out += ['', '## Premises without a row', '', 'The check searches the premises of the package `main` for outside functions by the form of their types. What it finds must have a row or stand in the list below. '
            'It can miss a premise; the limits that are known:', '']
    out += [f'- {x}' for x in LIMITS]
    out += ['', 'These finds have no row:', '']
    out += [f'- `{n}`: {why}.' for n, why in NO_ROW.items()]
    for name, file in [*STRUCTURES.items(), *DEFINITIONS.items()]:
        last = name.split('.')[-1]
        out += ['', f'## <a id="{last}"></a>`{last}`', '', f'`{name}` in `{file}`.']
        for r in rows:
            if r['law'] != name and r['law'].rsplit('.', 1)[0] != name:
                continue
            if name in STRUCTURES:
                out += ['', f"### <a id=\"{short(r['law'])}\"></a>`{short(r['law'])}`"]
            out += ['', r['says'], '', f"- **Kind:** {r['kind']}.", f"- **C functions:** {code(r['c']) or r['no_c']}."]
            out.append(f"- **Domain:** {r['domain']}")
            for o in r['outside']:
                out.append('- **Outside the domain:** ' + (f"`{o['theorem']}` in `{o['file']}`: " if 'theorem' in o else '') + o['says'].rstrip('. ') + '.')
            out.append(f"- **Used by:** {people(r['users'])}.")
            out.append('- **Final theorems:** ' + (code(sorted({t.split('.')[-1] for t in r['theorems']})) or 'none in the map') + '.')
            out.append('- **Compiler code:** ' + (code(r['code']) or ('none' if r['c'] else 'the law names no C function')) + '.')
            out += [f"- **Test:** `{t['symbol']}` in `{t['file']}`: {t['what']}." for t in r['tests']] or ['- **Test:** none.']
            out.append(f"- **Since:** {', '.join(f'#{n}' for n in r['since'])}.")
            out.append(f"- **How to remove or narrow it:** {r['close']}")
    return '\n'.join(out) + '\n'
