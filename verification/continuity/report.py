"""Executable proof-continuity inventory, AxiomAudit verifier, and L4 receipt gate."""

import argparse
import functools
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
BASE = 'b0d32bc8754f4982c6f6bda44d9a2096a4869e87'
SIP = 'verification/c2-lake-packages/C2CryptoSipHash/C2CryptoSipHash/SipRound.lean'
PROGRAM = '06158393b527f70bbbd00bc8e4f2a92d0294a541332b0c9795b89f76e4814891'
INPUTS = ['LeanNative', 'LeanNative.lean', 'LeanNativeAMDGPU.lean', 'LeanNativeCUDA.lean', 'LeanNativeEmbedded.lean',
          'LeanNativeMetal.lean', 'LeanNativeProofs.lean', 'LeanNativeTPU.lean', 'LeanNativeTests.lean',
          'runtime', 'TRUSTED.md', 'lean-toolchain',
          'lake-manifest.json', 'lakefile.lean', SIP,
          *(f'verification/continuity/{f}' for f in ('proof_map.py', 'map.json', 'ownership.py', 'ownership.json', 'runtime_laws.py',
                                                        'runtime-laws.json', 'levels.py', 'levels.json'))]

# The packages beside the main one, whose theorems the map also names. `MACHINE_TREE` pins every file there, also those that a
# Lean file reads during the build and the lists of the models that `fetch.sh` loads.
MACHINE = 'verification/machine-code'

HEX64_RE = re.compile(r'^[0-9a-f]{64}$')
X86_ROTL64_SIP_HEX = '4889f14889f848d3c0f6c13f480f44c7c3'
X86_SIP_ROUND_V1_HEX = '488d0c374889f048c1c00d4831c848c1c1204801c148c1c0114831c8c3'
X86_SIP_ROUND_V0_HEX = '488d043748c1c60d4831c648c1c0204801f0c3'
X86_ROTL32_CHACHA_HEX = '89f189f8d3c0f6c11f0f44c7c3'


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT)


def compute_working_tree_digest() -> str:
    """Deterministic SHA-256 over working-tree regular files under INPUTS (for pre-commit self-tests)."""
    paths: list[Path] = []
    for item in INPUTS:
        p = ROOT / item
        if p.is_file():
            paths.append(p)
        elif p.is_dir():
            paths.extend(sorted(f for f in p.rglob('*') if f.is_file()))
    h = hashlib.sha256()
    for f in sorted(set(paths), key=lambda x: x.relative_to(ROOT).as_posix()):
        rel = f.relative_to(ROOT).as_posix()
        data = f.read_bytes()
        oid = hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()
        h.update(f'{rel}\0{oid}\0'.encode())
    return h.hexdigest()


def machine_tree() -> str:
    return hashlib.sha256(git('ls-tree', '-r', '-z', 'HEAD', '--', MACHINE)).hexdigest()


def inventory():
    # Pin a tree rather than line numbers. No access to history is needed in shallow CI.
    tree = git('ls-tree', '-r', '-z', 'HEAD', '--', *INPUTS)
    if hashlib.sha256(tree).hexdigest() != TREE:
        raise ValueError('review compiler, proof, trust or fixture changes before rebasing the map')
    if git('diff', '--name-only', 'HEAD', '--', *INPUTS) or git(
            'ls-files', '--others', '--', *INPUTS):
        raise ValueError('uncommitted coverage inputs')
    if machine_tree() != MACHINE_TREE:
        raise ValueError(f'review the changes in {MACHINE}, whose theorems map.json names, before setting MACHINE_TREE')
    if git('diff', '--name-only', 'HEAD', '--', MACHINE) or git(
            'ls-files', '--others', '--exclude-standard', '--', MACHINE):
        raise ValueError(f'uncommitted files in {MACHINE}')
    files = {entry.split(b'\t', 1)[1].decode(): entry.split()[2].decode()
             for entry in tree.split(b'\0') if entry}
    for path, oid in files.items():
        source = ROOT / path
        if source.resolve() != source or not source.is_file():
            raise ValueError(f'not a regular reviewed file: {path}')
        data = source.read_bytes()
        if hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest() != oid:
            raise ValueError(f'working bytes differ from reviewed tree: {path}')
    return files


HARNESS = '''
def main : IO Unit := do
  let input ← IO.getStdin
  let some x := (← input.getLine).trimAscii.toString.toNat?
    | throw (IO.userError "expected x")
  let some y := (← input.getLine).trimAscii.toString.toNat?
    | throw (IO.userError "expected y")
  if x ≥ 2^64 ∨ y ≥ 2^64 then throw (IO.userError "out of range")
  IO.println (sipRoundV1 x.toUInt64 y.toUInt64)
'''.encode()


def program():
    data = (ROOT / SIP).read_bytes() + HARNESS
    if hashlib.sha256(data).hexdigest() != PROGRAM:
        raise ValueError('review changed harness before updating the program pin')
    return data


TREE = 'abb25a3f26c79ad2e9d9ae5df6cfccf65846bea469095cca7474a754af87be90'
MACHINE_TREE = '554fd5d2947293410bbef1528703e6c31f15f0fedaf1c2fbb71e9590d874f7f5'
DRIVER = 'Driver/BuildExe'
PIPE = 'Transform/Pipeline'
INGEST = 'IR/LCNFIngest'
LOWER = 'Backend/LLVMLower'
ATTRS = 'Backend/ExtAttrs'
PROOF = 'Proofs/Lowering/'
ROUND = 'Proofs/IngestAndLoweringProofs'
CONT = 'Proofs/Continuity/'

def _proof_map():
    """`proof_map.py` beside this file. By path: some callers load this file without its directory on `sys.path`."""
    spec = importlib.util.spec_from_file_location('lean_native_proof_map', Path(__file__).resolve().with_name('proof_map.py'))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


# General conditional / compositional contracts (must all be registered in AxiomAudit.pureKernelTheorems).
# They are in `map.json`, with the premises of each theorem. The theorems of 'front' are first-order kernel
# Lean.Expr evaluation (ExprDenote) and the SipRound.lean -> LCNFIngest -> sipRoundRawModule lock
# (ExprLCNFSpecLock), not a general Expr -> LCNF compiler soundness proof; 'front' and 'lcnf' remain L0 globally.
PROOF_MAP = _proof_map()
CONTRACTS = PROOF_MAP.report_contracts(PROOF_MAP.load())

# The theorems each edge must name in `map.json`. It is a second list on purpose: a theorem cannot leave (or enter)
# the map alone.
REQUIRED = {
    'ingest': {
        'Proofs.Continuity.lcnf_pipeline_emit_llvm_sim_fn_from',
        'Proofs.Continuity.lcnf_pipeline_emit_llvm_sim_fn',
        'Proofs.Ingest.ingest_sound_final',
        'Proofs.Ingest.ingest_validated_unique',
    },
    'opt': {
        'Proofs.Passes.PipelineUp.optimizeModule_refinesUpFrom',
        'Proofs.Passes.UnpackLoopsPass.optimizeAll_refinesUpFrom',
        'Proofs.Passes.InlOwn.optimizeModule_modRefinesOn_own',
        'Proofs.Passes.InlOwn.optimizeModule_modRefinesOn_own_ranges',
        'Proofs.Passes.UnpackLoopsPass.optimizeAll_modRefinesOn_own',
        'Proofs.Passes.UnpackLoopsPass.optimizeAll_modRefinesOn_own_ranges',
        'Transform.optimizeModuleCore_eq',
    },
    'cone': {
        'Proofs.Continuity.closeNativeCone_eq_fastCone',
        'Proofs.Continuity.guarded_lookup',
        'Proofs.Continuity.reachable_refused',
        'Proofs.Continuity.retained_lookup',
    },
    'lower': {
        'Proofs.Lowering.LowerSim.pipeline_lower_sim_fnJ_from',
        'Proofs.Lowering.LowerSim.pipeline_lower_sim_fn_from',
        'Proofs.Lowering.LowerSim.pipeline_lower_sim_from',
        'Proofs.Continuity.superset_execFn_eq',
        'Proofs.Lowering.LowerSim.lower_sim_callJ_closed',
        'Proofs.Lowering.LowerSim.pipeline_lower_sim',
        'Proofs.Lowering.LowerSim.pipeline_lower_sim_fn',
        'Proofs.Lowering.LowerSim.pipeline_lower_sim_fnJ',
    },
    'heap': {
        'Proofs.Continuity.pipeline_lower_sim_fn_obj_calls_mem_from',
        'Proofs.Lowering.ObjRel.pipeline_lower_sim_fn_obj_mem_from',
        'Proofs.Continuity.boxedTwoI64Body_omni_distinct',
        'Proofs.Continuity.coreRuntimeShimsLL_parses',
        'Proofs.Continuity.pipeline_lower_sim_fn_obj_calls_mem',
        'Proofs.Continuity.rt_llvm_box_unbox_uint32_roundtrip',
        'Proofs.Continuity.rt_llvm_box_unbox_uint64_roundtrip',
        'Proofs.Continuity.rt_llvm_ctor_set_get_uint64_offset_roundtrip',
        'Proofs.Continuity.rt_llvm_ctor_set_get_uint64_roundtrip',
        'Proofs.Continuity.rt_llvm_is_exclusive_obj_heap_rc',
        'Proofs.Continuity.rt_llvm_is_exclusive_obj_tagged_scalar_safe',
        'Proofs.Continuity.rt_llvm_is_exclusive_unmasked_mutant_refuted',
        'Proofs.Continuity.sipRoundV1Boxed_emitted_llvm_bytemem_correct',
        'Proofs.Continuity.sipRoundV1Boxed_pipeline_bytemem_correct',
        'Proofs.Continuity.twoBoxedAliasedRc1_rejected',
        'Proofs.Continuity.twoBoxedWordAdmission',
        'Proofs.Continuity.unmaskedExclusiveMutantLL_parses',
        'Proofs.Lowering.ObjRel.pipeline_lower_sim_fn_obj_mem',
    },
    'attrs': {
        'Proofs.Continuity.annotateExtAttrs_eq_of_wide',
        'Proofs.Continuity.callSiteExtAttrSafe_annotateExtAttrs',
        'Proofs.Continuity.emitExtAttr_continuity',
        'Proofs.Continuity.execution_eq',
    },
    'print': {
        'Proofs.Continuity.build_emit_llvm_sim_fn_from',
        'Proofs.Continuity.pipeline_emit_llvm_sim_fn_from',
        'Backend.LLVMAst.ppModule_roundtrip',
        'Proofs.Continuity.pipeline_emit_llvm_sim_fn',
        'Proofs.verifyModuleRoundtrip_parse_pp',
    },
    'object': {
        'Proofs.Continuity.x86Rotl64SipBytes_decoded_correct',
        'Proofs.Continuity.x86SipRoundV1ByteMutant18_refuted',
        'Proofs.Continuity.x86SipRoundV1Bytes_decoded_correct',
        'Proofs.Continuity.x86_bad_reloc_mutant_refuted',
        'Proofs.Continuity.x86_flip_cmov_mutant_refuted',
        'Proofs.Continuity.x86_linked_call_and_branch_tv_correct',
        'Proofs.Continuity.x86_rotl32Chacha_tv_correct',
        'Proofs.Continuity.x86_rotl64Sip_tv_correct',
        'Proofs.Continuity.x86_sipRoundV0_tv_correct',
        'Proofs.Continuity.x86_sipRoundV1_llvm_to_elf_bytes_correct',
        'Proofs.Continuity.x86_sipRoundV1_tv_correct',
    },
    'front': {
        'Proofs.Continuity.expr_bare_prop_eq_refuted',
        'Proofs.Continuity.expr_dec_eq_bool_on_u64_refuted',
        'Proofs.Continuity.expr_mismatched_binder_type_refuted',
        'Proofs.Continuity.expr_overapplied_beq_refuted',
        'Proofs.Continuity.expr_overapplied_hadd_refuted',
        'Proofs.Continuity.expr_swapped_bvar_mutant_refuted',
        'Proofs.Continuity.expr_wrong_const_mutant_refuted',
        'Proofs.Continuity.expr_wrong_instance_beq_refuted',
        'Proofs.Continuity.expr_wrong_instance_hadd_refuted',
        'Proofs.Continuity.expr_wrong_instance_ofnat_refuted',
        'Proofs.Continuity.rotl32Chacha_kernel_expr_correct',
        'Proofs.Continuity.rotl64Sip_kernel_expr_correct',
        'Proofs.Continuity.sipRoundV0_kernel_expr_correct',
        'Proofs.Continuity.sipRoundV1_kernel_expr_correct',
        'Proofs.Continuity.sipRoundV1_kernel_expr_to_x86_bytes_end_to_end',
    },
}

# Concrete discharged instance theorems & elaboration checks for the SipRound vertical slice.
# Front and LCNF remain L0 (explicit frontend TCB); ingest is L1 (syntactic translation validation);
# heap stays L2 pending linked runtime verification; opt..print form the L3 LNIR0->.lnir.ll chain.
SLICE_INSTANCES = {
    'ingest': (
        'L1',
        [('Proofs/Ingest/IngestCert', 'ingest_validated_unique'),
         ('Proofs/Ingest/IngestSoundFinal', 'ingest_sound_final'),
         (CONT + 'IngestEmitContinuity', 'lcnf_pipeline_emit_llvm_sim_fn'),
         (CONT + 'IngestEmitContinuity', 'inc64_lcnf_emitted_end_to_end'),
         (CONT + 'IngestEmitContinuity', 'del_lcnf_accepted_both'),
         (CONT + 'IngestEmitContinuity', 'strLit_lcnf_rejected_both')],
        ['live Elab.process + ingestLocalImpureModule == sipRoundRawModule (ContinuitySliceTests)',
         'IngestCert.validateDecl = true across all 8 SipRound & SipMain declarations',
         'LCNFEval -> OmniEval simulation: inc64 lcnf_pipeline_emit_llvm_sim_fn / inc64_lcnf_emitted_end_to_end',
         'shallow Code.del lowered to lean_native_rt_del_object and simulated (del_lcnf_accepted_both); strLit rejected (strLit_lcnf_rejected_both)'],
    ),
    'opt': (
        'L3',
        [(CONT + 'TwoWordAdmission', 'twoWordAdmission'),
         (CONT + 'SipRoundSlice', 'sipRound_scalar_ownOK'),
         (CONT + 'SipRoundSlice', 'rotl64Sip_omni'),
         (CONT + 'SipRoundSlice', 'sipRoundV1_omni')],
        ['ExtRename/ExtNorm/SetterSpec/ExtOwnSig/ExternDet (empty external oracle)',
         'pipeOwnOK + pipeOwnAdm + ObsClosed for arbitrary 64-bit UInt64 pairs (v0, v1)'],
    ),
    'cone': (
        'L3',
        [(CONT + 'SipRoundSlice', 'sipRound_rotl64Sip_pipeEmitFnOK'),
         (CONT + 'SipRoundSlice', 'sipRound_sipRoundV1_pipeEmitFnOK'),
         (CONT + 'SipRoundSlice', 'sipRoundDroppedHelperMutant_rejected')],
        ['unique declaration names + retained first-match lookup in selected cone',
         'closed internal call cone (extern-only fallback helper rejected)',
         'live SipMain.lean selected cone equality (ContinuitySliceTests)'],
    ),
    'lower': (
        'L3',
        [(CONT + 'SipRoundSlice', 'rotl64Sip_emitted_llvm_correct'),
         (CONT + 'SipRoundSlice', 'sipRoundV0_emitted_llvm_correct'),
         (CONT + 'SipRoundSlice', 'sipRoundV1_emitted_llvm_correct')],
        ['jCode + callModJOK + checkLowerModuleFragWF on optimized DAG/cases bodies',
         'ArgsLL + ArgsNorm + bindParamList + explicit topological fuel bound',
         'superset_execFn_eq from subOf to production selected module'],
    ),
    'heap': (
        'L2',
        [(CONT + 'ParsedObjRuntime', 'parsed_obj_shims'),
         (CONT + 'ParsedObjRuntime', 'sipRoundBoxed_parsed_runtime'),
         (CONT + 'ObjInterproc', 'sipRoundV1Boxed_pipeline_bytemem_correct'),
         (CONT + 'ObjInterproc', 'sipRoundV1Boxed_emitted_llvm_bytemem_correct'),
         (CONT + 'SipRoundSlice', 'sipRoundV1Boxed_omni_distinct'),
         (CONT + 'SipRoundSlice', 'sipRoundV1Boxed_aliased_rc1_rejected')],
        ['distinct rc=1 boxed UInt64 cells unboxed, freed, and freshly boxed across internal scalar DAG calls in ByteMem (8-byte HeapMemS, parsed module-backed ObjShims interpreter)',
         'parsed literal Clang -O2 -DNDEBUG <lean/lean.h> 8-byte header box/unbox (32/64-bit), is_exclusive (scalar + heap m_rc), and ctor_set/get_uint64 shims verified in pure kernel',
         'aliased a0=a1=0 at rc=1 rejected both by pipeOwnAdm and OmniEval'],
    ),
    'attrs': (
        'L3',
        [(CONT + 'SipRoundSlice', 'sipRound_cone_wide'),
         (CONT + 'SipRoundSlice', 'callSiteExtAttrSafe_of_checkConeWide')],
        ['targetArch != hostUnknown (.x86_64)',
         'callSiteExtAttrSafe .x86_64 = true and wideLLVMSigs = true on selected cone'],
    ),
    'print': (
        'L3',
        [(CONT + 'SipRoundSlice', 'rotl64Sip_emitted_llvm_correct'),
         (CONT + 'SipRoundSlice', 'sipRoundV1_emitted_llvm_correct'),
         (CONT + 'SipRoundSlice', 'sipRoundV1Rot18Mutant_refuted'),
         (CONT + 'SipRoundSlice', 'rotl64SipUnguarded64ShiftMutant_refuted')],
        ['emitModuleLLVMExtAttr? = some llText and parseModule llText = some llEmit',
         'universal LLVMAst.execFn == (sipRoundV1Spec v0 v1).toBitVec for all 2^128 pairs'],
    ),
}

# id, parents, implementation, input/output observations, invariant or limitation,
# actual check, residual trust, severity and closure criterion. Edges are obligations.
EDGES = [
    ('front', [], DRIVER, 'withElaboratedFile', 'Lean source', 'elaborated environment',
     'Imports, options, initializers and source identity',
     'runFrontend / Elab.process elaboration + ExprDenote first-order kernel Lean.Expr eval & ExprLCNFSpecLock SipRound.lean -> LCNFIngest -> sipRoundRawModule lock (not general Expr -> LCNF soundness)',
     'frontend', 'critical', 'Prove general Lean source / Expr -> .impure LCNF compiler soundness beyond the locked SipRound slice.'),
    ('lcnf', ['front'], INGEST, 'ingestLocalImpureModule', 'elaborated environment', 'impureExt',
     'Local declarations including generated wrappers', 'impureExt lookup + ContinuitySliceTests pin',
     'frontend', 'critical', 'Formalize Lean source-to-.impure LCNF operational semantics.'),
    ('ingest', ['lcnf'], INGEST, 'lowerImpureDecl', 'impureExt', 'LNIR0 / OmniEval',
     'Mangling, erased arguments, signatures, layouts, closed constants and failed declarations',
     'IngestCert.validateDecl syntactic uniqueness check across all 8 SipRound decls; '
     'impure LCNF operational semantics (LCNFEval) with pure-kernel ingest_sound_final, '
     'lcnf_pipeline_emit_llvm_sim_fn, inc64_lcnf_emitted_end_to_end', 'frontend', 'critical',
     'Connect ingest_sound_final to production-ingested SipRound declarations and widen the conforming fragment.'),
    ('opt', ['ingest'], PIPE, 'optimizeModuleCore', 'LNIR0 / OmniEval', 'optimized LNIR0 / OmniEval',
     'ExtRename, ExtNorm, InitOK (setter law or unchanged initializer composition), ExtOwnSig, ExternDet, pipeOwnOK, pipeOwnAdm and ObsClosed',
     'Pure-kernel optimizeModule_modRefinesOn_own instantiated on sipRoundRawModule, which the stage before it (unpackLoops) leaves as it is (unpackLoops_sipRound)', 'kernel', 'high',
     'Generalize automatic pipeOwnAdm discharge beyond scalar and 2-cell boxed entries.'),
    ('cone', ['opt'], DRIVER, 'closeNativeCone', 'optimized LNIR0 / OmniEval', 'selected LNIR0',
     'Root retained; resolution of local, runtime, constant, indirect and external calls',
     'Pure-kernel guarded_lookup + closeNativeCone_eq_fastCone + dropped-helper rejection', 'kernel', 'high',
     'Extend cone transport to modules reading nullary __lnir_const_* wrappers.'),
    ('lower', ['cone'], LOWER, 'lowerModuleChecked', 'selected LNIR0', 'LLVM AST / execFn',
     'DAG jp/jmp + default-cases scalar call-closed fragment, pipeEmitFnOK, ArgsLL, ArgsNorm, OmniEval',
     'Pure-kernel lower_sim_callJ_closed + pipeline_lower_sim_fnJ + superset_execFn_eq', 'kernel', 'high',
     'Extend lowering simulation to recursive functions, closures, and mixed scalar/object calls.'),
    ('heap', ['cone'], 'Backend/RuntimeAbi', 'lookupRuntimeShim?', 'LNIR0 heap', 'ByteMem / execBlockBy',
     'Boxed wrapper ByteMem HeapMemS across internal scalar DAG calls with modeled 8-byte allocation and RC IR',
     'Pure-kernel sipRoundBoxed_parsed_runtime + parsed_obj_shims + aliased rc=1 refutation',
     'runtime', 'high',
     'Relate the restricted ByteMem shim interpreter to general LLVM execution and the linked C allocator and cold release path.'),
    ('attrs', ['lower'], ATTRS, 'annotateExtAttrs', 'LLVM AST / execFn', 'annotated LLVM AST',
     'x86-64 narrow return/parameter and call conventions; unknown host rejected',
     'Pure-kernel emitExtAttr_continuity + callSiteExtAttrSafe_annotateExtAttrs', 'abi', 'high',
     'Validate call-site extension attributes against live target C ABI lowering across non-x86-64 targets (arm64/riscv64/macos).'),
    ('print', ['attrs'], ATTRS, 'emitModuleLLVMExtAttr?', 'annotated LLVM AST', 'LLVM text / parseModule',
     'ppModule_roundtrip + verifyModuleRoundtrip; project parser vs Clang LLVM IR parser',
     'Pure-kernel pipeline_emit_llvm_sim_fn + sipRoundV1_emitted_llvm_correct', 'kernel', 'high',
     'Bridge LLVMAst.execFn to Vellvm / LeanMLIR LLVM IR operational semantics.'),
    ('stock', ['front', 'cone'], DRIVER, 'buildExecutableFromClassified', 'stock EmitC + partition', 'stock.o and optional driver_main.o',
     'Fallbacks, initialization, boxed adapters, constants, main provider and _lean_main -> l_sipRoundV1 call',
     'stripOverriddenCDefs + validate_artifact C prototype & _lean_main relocation verification', 'dispatch', 'critical',
     'Verify stock EmitC _lean_main stdin/stdout Nat-to-UInt64 marshaling beyond ELF relocation checks.'),
    ('object', ['print', 'heap'], DRIVER, 'buildExecutableFromClassified', 'LLVM text + shim bitcode', 'lnir.o',
     'Clang -O3 codegen, target triple, 0-relocation .text bytes vs pure-kernel x86-64 decoder',
     'Pure-kernel x86SipRoundV1Bytes_decoded_correct (29B) & x86Rotl64SipBytes_decoded_correct (17B) + objdump match',
     'toolchain', 'critical',
     'Generalize pure-kernel x86-64 machine-code translation validation beyond straight-line slice kernels.'),
    ('link', ['object', 'stock'], DRIVER, 'buildExecutableFromClassified', 'stock objects and optional lnir.o', 'ELF',
     'Runtime library, symbol resolution, disjoint global definitions and resolved call VMA',
     'validate_artifact nm partition + resolved <_lean_main> call <l_sipRoundV1> VMA check', 'toolchain', 'critical',
     'Extend ELF relocation & symbol-resolution validation to multi-object and dynamic-shim cones.'),
    ('run', ['link'], None, None, 'ELF', 'return, stdout, failure and termination',
     'Live process execution, differential/property vectors, and binary byte-24 rot18 live-dispatch mutation',
     'validate_artifact pinned + SipHash-IV + 32 PRNG vectors + live 0x11->0x12 ELF patch dispatch proof',
     'host', 'critical',
     'Pin container/kernel execution environment or formally model full ELF process startup.'),
]

TRUST = {
    'kernel': ('Lean kernel and model adequacy', 'proof can describe the wrong semantics', 'audit axioms and challenge contracts'),
    'frontend': ('Lean frontend and initializers', 'different bodies or effects', 'capture and relate actual impure declarations'),
    'dispatch': ('driver and EmitC', 'fallback or wrong symbol runs', 'validate partition and live call edges'),
    'runtime': ('lean.h, shim and libleanshared', 'layout or RC violation', 'check live layout and ownership against C'),
    'abi': ('platform extension conventions', 'mismatched high bits', 'validate call-site and entry attributes'),
    'toolchain': ('Clang, LLVM and linker', 'miscompilation or substitution', 'translation validation plus object binding'),
    'host': ('loader, OS and CPU', 'different provider or execution', 'pin loaded images and execution environment'),
}

PROOF_GAP_LEDGER = [
    {
        'id': 'gap-frontend-lcnf-semantics',
        'boundaries': ['front', 'lcnf', 'ingest'],
        'severity': 'critical',
        'current_level': 'L0/L1',
        'target_level': 'L3',
        'blocking_tcb': 'frontend',
        'summary': 'Lean source elaboration remains trusted; .impure LCNF now has a big-step semantics (LCNFEval) with ingest_sound_final proving lowering preserves evaluation into OmniEval for the conforming fragment (witnessed end-to-end on inc64, del rejected), but the universal SipRound ingest instance and non-conforming inputs remain open.',
        'closure_criteria': 'Close InputsConform for production-ingested SipRound declarations and connect source elaboration to the LCNF value/heap model.',
    },
    {
        'id': 'gap-boxed-shim-interproc-bytemem',
        'boundaries': ['heap'],
        'severity': 'high',
        'current_level': 'L2',
        'target_level': 'L3',
        'blocking_tcb': 'runtime',
        'summary': '8-byte HeapMemS and ParsedObjRuntime cover modeled lean_set_st_header, lean_alloc_ctor and the lean_dec_ref fast path for single-threaded and persistent objects, under a fresh-block contract. C forwarders delegate to libleanshared at link time.',
        'closure_criteria': 'Connect the restricted interpreter to LLVM execution and the linked libleanshared allocator and RC implementations, including recursive multi-field lean_del_object.',
    },
    {
        'id': 'gap-general-clang-x86-translation-validation',
        'boundaries': ['object', 'link'],
        'severity': 'critical',
        'current_level': 'L4 (slice) / L0 (general)',
        'target_level': 'L4 (general)',
        'blocking_tcb': 'toolchain',
        'summary': 'x86SipRoundV1Bytes (29B) and x86Rotl64SipBytes (17B) are decoded and proved equivalent for all 2^128 inputs in the Lean kernel and matched in lnir.o/ELF, but general Clang -O3 outputs are not yet decoded in-kernel.',
        'closure_criteria': 'Build a general Lean x86-64 basic-block/CFG instruction decoder and simulation checker for arbitrary scalar/shim native cones.',
    },
    {
        'id': 'gap-stock-emitc-io-harness',
        'boundaries': ['stock', 'run'],
        'severity': 'high',
        'current_level': 'L4 (validated ELF) / TCB-bounded',
        'target_level': 'L4 (minimized TCB)',
        'blocking_tcb': 'dispatch',
        'summary': '_lean_main stdin/stdout parsing remains compiled by stock EmitC; direct R_X86_64_PLT32 relocation and live byte-24 binary mutation prove _lean_main dispatches to lnir.o l_sipRoundV1.',
        'closure_criteria': 'Compile _lean_main or a standalone C ABI harness without EmitC fallback for pure-native CLI entrypoints.',
    },
]


def load_pure_kernel_audit_set() -> set[str]:
    """Extract all theorem constant names registered in `AxiomAudit.pureKernelTheorems`."""
    audit_text = (ROOT / 'LeanNative/Proofs/AxiomAudit.lean').read_text(encoding='utf-8')
    parts = re.findall(r'def (pureKernelTheorems\w+)\s*:\s*List Name\s*:=(.*?)\n  \]', audit_text, re.S)
    whole = re.search(r'def pureKernelTheorems\s*:\s*List Name\s*:=([^\n]*)', audit_text)
    if not parts or not whole or whole.group(1).strip().split(' ++ ') != [n for n, _ in parts]:
        raise ValueError('pureKernelTheorems in LeanNative/Proofs/AxiomAudit.lean is not the sum of its parts')
    # A trailing prime distinguishes Lean names such as envRel_bind and envRel_bind'.
    return {n for _, body in parts for n in re.findall(r"``([A-Za-z0-9_.']+)", body)}


def locate(files, module, name, kind='def', audited_pure: set[str] | None = None):
    path = f'LeanNative/{module}.lean'
    lines = (ROOT / path).read_text(encoding='utf-8').splitlines()
    matches = [i for i, line in enumerate(lines, 1)
               if re.match(rf'^{kind} {re.escape(name)}(?=[\s{{(:]|$)', line)]
    if len(matches) != 1:
        raise ValueError(f'expected unique {kind} {name} in {path}, found {len(matches)}')
    rec = dict(file=path, line=matches[0], symbol=name, git_blob=files[path])
    if kind == 'theorem' and audited_pure is not None:
        ns_matches = [re.match(r'^namespace\s+([A-Za-z0-9_.]+)\s*$', ln) for ln in lines[:matches[0]]]
        ns_list = [m.group(1) for m in ns_matches if m]
        if not ns_list:
            raise ValueError(f'missing namespace before theorem {name} in {path}')
        fq_name = f'{ns_list[-1]}.{name}'
        if fq_name not in audited_pure:
            raise ValueError(f'theorem {fq_name} ({path}) is not registered in AxiomAudit.pureKernelTheorems')
        rec['axiom_audit'] = fq_name
    return rec


# Expected topology, separate from the inventory. Includes conditional native edges.
PARENTS = dict(front=[], lcnf=['front'], ingest=['lcnf'], opt=['ingest'], cone=['opt'],
               lower=['cone'], heap=['cone'], attrs=['lower'], print=['attrs'],
               stock=['front', 'cone'], object=['print', 'heap'], link=['object', 'stock'], run=['link'])


def link_plan(has_native, stock_main):
    objects = [] if stock_main else ['driver_main.o']
    if has_native:
        objects.append('lnir.o')
    return dict(cone='nonempty' if has_native else 'empty',
                route='mixed' if has_native else 'stock-only',
                main_provider='stock.o' if stock_main else 'driver_main.o',
                link_inputs=objects + ['stock.o'],
                skipped=[] if has_native else ['lower', 'heap', 'attrs', 'print', 'object'])


def verify_artifact_receipt(receipt: dict, expected_tree: str = TREE) -> None:
    """Fail-closed verifier for `continuity.artifact.v1` receipts (rejects raw BackendReceipts)."""
    if not isinstance(receipt, dict) or receipt.get('schema') != 'continuity.artifact.v1':
        raise ValueError('unauthenticated or non-continuity artifact receipt (BackendReceipt is not a proof)')
    if receipt.get('backend_receipt_is_proof') is not False:
        raise ValueError('receipt must explicitly mark BackendReceipt proved_decls as non-proof')
    if receipt.get('source_inventory') != expected_tree:
        raise ValueError('artifact receipt source_inventory does not match reviewed TREE')
    if receipt.get('program_sha256') != PROGRAM:
        raise ValueError('artifact receipt program_sha256 does not match reviewed PROGRAM')
    if receipt.get('mode') != 'hybrid' or receipt.get('opt') != '-O3' or receipt.get('lto') != 'off':
        raise ValueError('artifact receipt build mode mismatch')
    if receipt.get('slice_level') != 'L4':
        raise ValueError('artifact receipt slice_level must be L4')

    tc = receipt.get('toolchain', {})
    if tc.get('target_triple') != 'x86_64-unknown-linux-gnu' or tc.get('host_arch') != 'x86_64':
        raise ValueError('artifact receipt target triple mismatch')
    for k in ('clang_binary_sha256', 'clang_entrypoint_sha256', 'lean_h_sha256',
              'libleanshared_so_sha256', 'lean_native_rt_c_sha256', 'lean_native_bin_sha256'):
        if not HEX64_RE.match(str(tc.get(k, ''))):
            raise ValueError(f'invalid toolchain digest {k}')

    arts = receipt.get('artifacts', {})
    for k in ('program_sha256', 'stock_c_sha256', 'lean_native_rt_bc_sha256',
              'lnir_ll_sha256', 'stock_o_sha256', 'lnir_o_sha256', 'elf_sha256'):
        if not HEX64_RE.match(str(arts.get(k, ''))):
            raise ValueError(f'invalid artifact digest {k}')

    abi = receipt.get('abi_checks', {})
    if abi.get('stock_c_overridden_defs_remaining') != 0 or abi.get('llvm_ir_call_site_ext_attr_safe') is not True:
        raise ValueError('ABI or C override stripping check failed in receipt')

    elf = receipt.get('elf_checks', {})
    if elf.get('sipRoundV1_text_bytes_hex') != X86_SIP_ROUND_V1_HEX:
        raise ValueError('ELF l_sipRoundV1 .text bytes do not match kernel-certified 29-byte sequence')
    if elf.get('rotl64Sip_text_bytes_hex') != X86_ROTL64_SIP_HEX:
        raise ValueError('ELF l_rotl64Sip .text bytes do not match kernel-certified 17-byte sequence')
    if elf.get('sipRoundV0_text_bytes_hex') != X86_SIP_ROUND_V0_HEX:
        raise ValueError('ELF l_sipRoundV0 .text bytes do not match kernel-certified sequence')
    if elf.get('rotl32Chacha_text_bytes_hex') != X86_ROTL32_CHACHA_HEX:
        raise ValueError('ELF l_rotl32Chacha .text bytes do not match kernel-certified 13-byte sequence')
    if elf.get('lean_main_call_rel32_resolved') is not True:
        raise ValueError('ELF <_lean_main> resolved e8 rel32 call to l_sipRoundV1 missing')
    if (elf.get('sipRoundV1_reloc_count') != 0
            or elf.get('rotl64Sip_reloc_count') != 0
            or elf.get('sipRoundV0_reloc_count') != 0
            or elf.get('rotl32Chacha_reloc_count') != 0):
        raise ValueError('certified leaf/kernel functions must have 0 internal relocations')
    if elf.get('global_symbol_overlap') != [] or not elf.get('lean_main_to_sipRoundV1_relocs'):
        raise ValueError('ELF symbol partition or _lean_main -> l_sipRoundV1 relocation missing')

    exe = receipt.get('execution_checks', {})
    expected_vecs = [{'x': 1, 'y': 2, 'out': 15032795139},
                     {'x': 18446744073709551615, 'y': 1, 'out': 1073750016}]
    if exe.get('pinned_vectors') != expected_vecs or int(exe.get('property_vector_count', 0)) < 32:
        raise ValueError('pinned or property execution vectors missing in receipt')
    if exe.get('out_of_range_rejected') is not True:
        raise ValueError('out-of-range rejection check missing in receipt')

    neg = receipt.get('negative_controls', {})
    if (neg.get('swapped_provider_rejected') is not True
            or neg.get('rot18_binary_mutant_live_output') != 8590737411
            or neg.get('rot18_binary_mutant_rejected_by_byte_gate') is not True
            or neg.get('rot18_binary_mutant_rejected_by_vector_gate') is not True
            or neg.get('unstripped_stock_c_rejected') is not True):
        raise ValueError('negative/mutant falsification controls incomplete in receipt')


L3_CHAIN = ['opt', 'cone', 'lower', 'attrs', 'print']
L4_ONLY_NODES = ('stock', 'object', 'link', 'run')
NEVER_VERIFIED_FRONTEND = ('front', 'lcnf')

# Monotonic TCB ratchet: trust may shrink, never grow. Any change must tighten or justify these.
TRUST_RATCHET = {
    'max_bv_decide_theorems': 0,
    'max_trusted_sections': 3,
    'max_trusted_subsections': 5,
    'max_trusted_file_entries': 6,
    'max_open_gaps': 4,
}

# Every trusted file by name. Adding, removing or swapping an entry of TRUSTED.md must change this
# list in the same reviewed diff, also below the limit above.
TRUSTED_FILES = (
    'runtime/lean_native_rt.c',
    'LeanNative/IR/LCNFIngest.lean',
    'LeanNative/Driver/BuildExe.lean',
    'LeanNative/Driver/ReplaceGate.lean',
    'LeanNative/Driver/Silent.lean',
)
# The same for the entries below `## Not trusted`.
NOT_TRUSTED_FILES = (
    'LeanNative/Tests/Wave1CoverageTests.lean',
    'LeanNative/Tests/AxiomConeTests.lean',
    'benchmarks/G10Pool.lean',
    'benchmarks/G10EqWork.lean',
    'benchmarks/g10_progressive.c',
    'benchmarks/ordinary/programs.c',
    'runtime/lean_native_par_rt.c',
)
# The trusted files that act only with an option of `build-exe`, and the option. Everything else that TRUSTED.md names
# above `## Not trusted` can change a program without any option but `--backend`, which chooses the route. Written by
# hand: read the driver before changing it.
ONLY_WITH_OPTION = {
    'LeanNative/Backend/SimdFnLower.lean': '--simd',
    'LeanNative/Backend/SimdLower.lean': '--simd',
    'LeanNative/Transform/SimdLoopSpecialize.lean': '--simd',
    'LeanNative/Driver/CpuLevel.lean': '--cpu',
    'LeanNative/Backend/ParLower.lean': '--dataflow-workers',
    'LeanNative/Driver/ParHeads.lean': '--dataflow-workers',
    'LeanNative/Driver/ParStack.lean': '--dataflow-workers',
}
# Files that the trusted part of TRUSTED.md names although no program depends on them, and why. They do not count.
NAMED_BUT_NOT_TRUSTED = {
    'SPEC_CARDS/WAVE2B_PASSES_EQUIV_OPTIMIZE.md': 'text: names the functions for which two laws are false',
    'scripts/check_runtime_abi_sync.py': 'a check in CI: if it is wrong, an error stays unseen, but it makes none',
}
# The modules that `build-exe` can reach and that TRUSTED.md does not name as trusted, in groups with one reason each:
# why a program cannot compute something else than its source because of them, without a theorem or an independent check
# that notices. Written by hand. `check_module_lists` compares them with the imports of the driver. A name in
# backticks is a theorem, and the check looks that it exists; whether it says enough, a reader has to judge.
MAIN = 'LeanNative/Driver/Main.lean'
# The first part of the names of modules outside this repository. Those of Lean are trusted as a whole. `LeanNative/IR/Types.lean`
# imports `LeanSys.Par` of the package lean-sys, which lakefile.lean fixes to a commit, and gives five of its names
# on; nothing else in the compiler uses them, so no program depends on that package.
OUTSIDE = ('Init', 'Std', 'Lean', 'Lake', 'LeanSys')
NOT_TRUSTED_MODULES = (
    ('holds imports only',
     'LeanNative.lean LeanNative/Backend/LLVMAst.lean'),
    ('a stage of the optimizer, or the list of stages: `optimizeAll_refinesUp` is about the code that a build runs',
     """LeanNative/Transform/BitpackArray.lean LeanNative/Transform/CopyForward.lean LeanNative/Transform/FoldScalarInit.lean
     LeanNative/Transform/Guarded.lean LeanNative/Transform/InlineCases.lean LeanNative/Transform/InlineGuard.lean
     LeanNative/Transform/JoinSink.lean LeanNative/Transform/KWayLoopReassoc.lean LeanNative/Transform/Outline.lean
     LeanNative/Transform/PerceusReuse.lean LeanNative/Transform/Pipeline.lean LeanNative/Transform/RangeSpec.lean
     LeanNative/Transform/ScalarJoinArgs.lean LeanNative/Transform/SelectConvert.lean LeanNative/Transform/SignedDivBranch.lean
     LeanNative/Transform/SinkBoxDrop.lean LeanNative/Transform/UnboxScalarArray.lean
     LeanNative/Transform/UnboxScalarTuple.lean LeanNative/Transform/UnpackLoops.lean LeanNative/Transform/WordAlg.lean
     LeanNative/Transform/WordPeephole.lean"""),
    ('an analysis, a plan or rules that only these stages use: the same theorem `optimizeAll_refinesUp` holds for their result',
     """LeanNative/Analysis/AiPcc.lean LeanNative/Analysis/ModularDiv.lean LeanNative/Analysis/ObjTypes.lean
     LeanNative/Analysis/RangeFacts.lean LeanNative/Analysis/RangePlan.lean LeanNative/Analysis/UnpackPlan.lean
     LeanNative/Roadmap/Loop/Lang.lean LeanNative/Transform/Stop.lean"""),
    ('no stage of a build; the lowering uses its patterns only to put the hint against unrolling on a loop',
     'LeanNative/Transform/NatCountdownSpec.lean'),
    ('reports why a stage changed a function: by `optimizeWith_fst` the report does not change the module',
     """LeanNative/Transform/Decision/Basic.lean LeanNative/Transform/Decision/BitpackArray.lean
     LeanNative/Transform/Decision/CopyForward.lean LeanNative/Transform/Decision/FoldScalarInit.lean
     LeanNative/Transform/Decision/InlineCases.lean LeanNative/Transform/Decision/KWayLoopReassoc.lean
     LeanNative/Transform/Decision/NatCountdownSpec.lean LeanNative/Transform/Decision/PerceusReuse.lean
     LeanNative/Transform/Decision/Pipeline.lean LeanNative/Transform/Decision/RangeSpec.lean
     LeanNative/Transform/Decision/ScalarJoinArgs.lean LeanNative/Transform/Decision/SelectConvert.lean
     LeanNative/Transform/Decision/SignedDivBranch.lean LeanNative/Transform/Decision/SimdLoopSpecialize.lean
     LeanNative/Transform/Decision/UnboxScalarArray.lean LeanNative/Transform/Decision/UnboxScalarTuple.lean
     LeanNative/Transform/Decision/WordPeephole.lean"""),
    ('reports where a stage could change a function; no program is made from it',
     """LeanNative/Transform/Eligible/BitpackArray.lean LeanNative/Transform/Eligible/CopyForward.lean
     LeanNative/Transform/Eligible/FoldRules.lean LeanNative/Transform/Eligible/InlineCases.lean
     LeanNative/Transform/Eligible/KWayLoopReassoc.lean LeanNative/Transform/Eligible/NatCountdownSpec.lean
     LeanNative/Transform/Eligible/PerceusReuse.lean LeanNative/Transform/Eligible/Pipeline.lean
     LeanNative/Transform/Eligible/RangeSpec.lean LeanNative/Transform/Eligible/Scan.lean
     LeanNative/Transform/Eligible/SelectConvert.lean LeanNative/Transform/Eligible/SignedDivBranch.lean
     LeanNative/Transform/Eligible/SimdLoopSpecialize.lean LeanNative/Transform/Eligible/UnboxScalarArray.lean
     LeanNative/Transform/Eligible/UnboxScalarTuple.lean LeanNative/Transform/Eligible/WordPeephole.lean"""),
    ('recognised loops: `tryCheckedDataflow_sound` covers what --enable-dataflow puts in place of a function, '
     '`optimizeAll_refinesUp` what the stages do with them; --simd takes only the forms of loops and the choice from here',
     """LeanNative/Backend/SimdChoose.lean LeanNative/Certs/F2Simd.lean LeanNative/Dataflow/Extract.lean
     LeanNative/Dataflow/Hardware.lean LeanNative/Dataflow/Lower.lean LeanNative/Dataflow/LowerSimd.lean
     LeanNative/Dataflow/Partition.lean LeanNative/Dataflow/Progressive.lean LeanNative/Dataflow/Recurrence.lean
     LeanNative/Dataflow/Schedule.lean LeanNative/Dataflow/ScheduleCost.lean LeanNative/Dataflow/Syntax.lean
     LeanNative/Transform/CertifiedGate.lean"""),
    ('the cache of compiled functions: a hit has to equal what the lowering makes afresh; the other two can only refuse one',
     'LeanNative/Driver/ArtifactCache.lean LeanNative/Backend/FastCheck.lean LeanNative/Backend/VeIRValidator.lean'),
    ('reads back what was printed: `ppModule_roundtrip`, `ppModuleFast_roundtrip`; no program is made from it',
     'LeanNative/Backend/LLVMAst/Parse.lean'),
    ('says for which modules a theorem about the lowering holds; no build asks it',
     'LeanNative/Backend/LowerFragment.lean'),
    ('the last check of a parallel module: `threads_ok_checked`, `threads_ok_fold`',
     'LeanNative/Backend/ParLLVMCheck.lean'),
    ('data and a meaning that stand between two theorems: what one says about them the other one uses',
     """LeanNative/IR/LNIR0.lean LeanNative/Semantics/HeapAndPrim.lean LeanNative/Transform/ParFold.lean
     LeanNative/Transform/ParSum.lean LeanNative/Transform/Replace/Kernel.lean"""),
    ('the code of a proved kernel: `lower_ok`', 'LeanNative/Transform/Replace/Lower.lean'),
    ('operations on signed words: `signed_lookup` says that each gives what the function of Lean gives',
     'LeanNative/IR/SignedPrim.lean'),
    ('theorems and pure target definitions only; Lean\'s kernel checks them again in every program that uses them',
     """LeanNative/Driver/WalkLaws.lean LeanNative/Driver/DivisorLaws.lean LeanNative/Driver/SegmentLaws.lean
     LeanNative/Driver/ButterflyLaws.lean LeanNative/Driver/Gf2FoldLaws.lean
     LeanNative/Driver/VectorLaws.lean LeanNative/Driver/SortedSearchLaws.lean LeanNative/Driver/MatrixTransposeLaws.lean"""),
    ('reports and times; the output of the second run of clang is thrown away',
     'LeanNative/Driver/ClangRemarks.lean LeanNative/Driver/OptFacts.lean LeanNative/Driver/Telemetry.lean'),
    ('only the command optimize, which writes a source file with theorems that Lean checks when it is compiled',
     """LeanNative/Driver/Optimize.lean LeanNative/Transform/CongruenceDag.lean LeanNative/Transform/DagEmbed.lean
     LeanNative/Transform/DagLand.lean LeanNative/Certs/WordCertLemmas.lean"""),
    ('only the census, the commands backend-plan and ingest-check, and the self-test', 'LeanNative/Driver/Census.lean LeanNative/Driver/Wave1Rows.lean'),
    ('code for graphics processors; build-exe makes none',
     """LeanNative/CUDA/Eval.lean LeanNative/CUDA/Syntax.lean LeanNative/GPU/DSL.lean LeanNative/GPU/Ref.lean
     LeanNative/GPU/Tile/Syntax.lean LeanNative/Metal/Syntax.lean LeanNative/SPIRV/Binary.lean LeanNative/SPIRV/Eval.lean
     LeanNative/SPIRV/Syntax.lean"""),
    ('dataflow code that build-exe does not call',
     """LeanNative/Dataflow/AffineNest.lean LeanNative/Dataflow/DomainPrune.lean LeanNative/Dataflow/F2Affine.lean
     LeanNative/Dataflow/GPUBridge.lean LeanNative/Dataflow/SegmentScan.lean LeanNative/Dataflow/StreamFuse.lean
     LeanNative/Dataflow/TiledMatmul.lean LeanNative/Dataflow/TreeCatamorphism.lean"""),
    ('only the command lint', 'LeanNative/Lint/Runner.lean LeanNative/Lint/TrustedGate.lean LeanNative/Lint/Twins.lean'),
    ('code that build-exe does not call',
     'LeanNative/Spec.lean LeanNative/Backend/Semantics.lean LeanNative/Transform/ClosureUnbox.lean'),
    ('decides which functions get the word cold, a hint for the place of the code', 'LeanNative/IR/ColdName.lean'),
)
# SHA-256 of TRUSTED.md with the line counts of its entries left out (those must equal the files). No program can tell
# whether a sentence adds trust, so every change of the text fails until reviewers have read it for that
# question and the new value is written here by hand. No script updates it.
TRUSTED_TEXT = '827a9cc09ff188ecfb997c4b29b4a232f69a116d4ee21b1526aeddfef9a16905'
# SHA-256 of lakefile.lean, which decides the library of each module. Lake runs it as a program, so reading it for
# the names of the test modules would not be enough. Reviewers check that no library but `LeanNativeTests` has a
# module below LeanNative/Tests, then the new value is written here by hand. No script updates it.
LAKEFILE_TEXT = '2403336a2dc2c0738bfaec5e01f6f27212965b6d96b22e149971cdb0bf269493'
# SHA-256 of the manifest of each CPU model. A manifest names every file, form and hardware run of its model
# (verification/machine-code/MANIFEST.md), and only such a manifest may be one entry for many files. Reviewers read
# what changed in it, then the new value is written here by hand. No script updates it.
MANIFESTS = {
    'verification/machine-code/arm64/manifest.json': 'eea031e10755b600d21bc4eda8540296e4133937a71fac818d1c138f55a5c491',
    'verification/machine-code/x86-64/manifest.json': '6c560ab51379cffb2dbb6d1908e388954d6417103652c1eee26bc133b3cca573',
}

BV_DECIDE_FORBIDDEN_FILES = (
    'LeanNative/Proofs/AxiomAudit.lean',
    'LeanNative/Proofs/AxiomCone.lean',
    'turbo-lean.toml',
)


def trusted_document():
    """TRUSTED.md as the lint reads it. `read_text` would turn a carriage return into a line end, which
    the lint does not see as one."""
    return (ROOT / 'TRUSTED.md').read_bytes().decode('utf-8')


def trust_ratchet_counts():
    """Measure current trust surface so `validate` can reject TCB growth fail-closed."""
    bv_tokens = 0
    for rel in BV_DECIDE_FORBIDDEN_FILES:
        txt = (ROOT / rel).read_text(encoding='utf-8')
        bv_tokens += len(re.findall(r'bvDecideTheorems|_native\.bv_decide', txt))
    trusted_text = trusted_document()
    if '\n## Not trusted\n' not in trusted_text:
        raise ValueError('TRUSTED.md missing ## Not trusted boundary heading for TRUST_RATCHET')
    trusted_body = trusted_text.split('\n## Not trusted\n', 1)[0]
    trusted_sections = [ln for ln in trusted_body.splitlines() if ln.startswith('## ')]
    trusted_subsections = [ln for ln in trusted_body.splitlines() if ln.startswith('### ')]
    trusted_file_entries = trusted_entries(trusted_body)
    return {
        'bv_decide_theorems': bv_tokens,
        'trusted_sections': len(trusted_sections),
        'trusted_subsections': len(trusted_subsections),
        'trusted_file_entries': len(trusted_file_entries),
        'open_gaps': len(PROOF_GAP_LEDGER),
    }


# Every line that `parseTrustedLineEntry?` of the lint reads as an entry matches ENTRY_LIKE_RE. ENTRY_RE has
# only ASCII digits, because the lint skips a line whose number has others.
ENTRY_LIKE_RE = re.compile(r'\s*`.*?`,\s*[\d_]')
ENTRY_RE = re.compile(r'`([^`]+)`, ([0-9]+) lines\\?')
COMMENT_MARK_RE = re.compile(r'--|/-|-/')
# No unquoted name contains `#` or `@`; a command may follow the name without a space.
IMPORT_RE = re.compile(r'\bimport(?:\s+all(?=[\s«]))?(?:\s+|(?=«))((?:«[^»]*»|[^\s«».#@]+)(?:\.(?:«[^»]*»|[^\s«».#@]+))*)')


def trusted_entries(text):
    """Paths of the entries in `text`. A line that looks like an entry but is spelled differently is an error,
    so this list and the one the lint reads cannot differ."""
    paths = []
    for line in text.split('\n'):
        if ENTRY_LIKE_RE.match(line):
            entry = ENTRY_RE.fullmatch(line)
            if not entry:
                raise ValueError(f'TRUST_RATCHET: write the entry as `path`, N lines: {line!r}')
            paths.append(entry[1])
    return paths


def trusted_text_digest(text):
    lines = [re.sub('[0-9]+ lines', 'N lines', ln) if ENTRY_RE.fullmatch(ln) else ln for ln in text.split('\n')]
    return hashlib.sha256('\n'.join(lines).encode()).hexdigest()


@functools.cache
def imported_modules(source):
    """Names after `import` anywhere outside comments. Reads too much rather than too little."""
    code, depth, pos = [], 0, 0
    # Each search starts where the last mark ended: the marks of `--/--` may overlap.
    while mark := COMMENT_MARK_RE.search(source, pos):
        start = mark.start()
        if depth == 0:
            code += [source[pos:start], ' ']
            if mark[0] == '--':
                end = source.find('\n', start)
                pos = len(source) if end < 0 else end
                continue
        if mark[0] == '--':
            # Inside a block comment `--/` ends the comment at its last two characters.
            pos = start + 1
            continue
        depth = max(0, depth + (1 if mark[0] == '/-' else -1))
        pos = mark.end()
    if depth == 0:
        code.append(source[pos:])
    return [re.sub('[«»]', '', name) for name in IMPORT_RE.findall(''.join(code))]


def check_entry_sizes(text):
    """The line count of each entry is that of the file, counted as `countLines` of the lint does."""
    for line in text.split('\n'):
        if entry := ENTRY_RE.fullmatch(line):
            data = (ROOT / entry[1]).read_bytes()
            lines = data.count(b'\n') + (not data.endswith(b'\n') and data != b'')
            if entry[2] != str(lines):
                raise ValueError(f'TRUST_RATCHET: {entry[1]} has {lines} lines, TRUSTED.md states {entry[2]}')


def is_test_module(rel):
    return rel == 'LeanNativeTests.lean' or rel.startswith('LeanNative/Tests/')


def check_trusted_files(text, sources):
    """The entries are exactly TRUSTED_FILES and NOT_TRUSTED_FILES; the text and lakefile.lean are the
    reviewed ones. A Lean file listed as not trusted is no module of the compiler or its proofs, and nothing
    outside the tests imports it, directly or through a test module.
    `sources` maps the path of each Lean file to its text."""
    trusted, _, rest = text.partition('\n## Not trusted\n')
    for part, files in (trusted, TRUSTED_FILES), (rest, NOT_TRUSTED_FILES):
        listed = trusted_entries(part)
        if sorted(listed) != sorted(files):
            raise ValueError(f'TRUST_RATCHET: the entries {sorted(listed)} are not the reviewed list {sorted(files)}')
    digest = trusted_text_digest(text)
    if digest != TRUSTED_TEXT:
        raise ValueError('TRUST_RATCHET: the text of TRUSTED.md changed. Reviewers must read the change for added trust; '
                         f'then set TRUSTED_TEXT to {digest}')
    digest = hashlib.sha256(sources['lakefile.lean'].encode()).hexdigest()
    if digest != LAKEFILE_TEXT:
        raise ValueError('TRUST_RATCHET: lakefile.lean changed. Reviewers must check that only LeanNativeTests has test '
                         f'modules; then set LAKEFILE_TEXT to {digest}')
    # A library may start at any folder, so a module name stands for every file whose path ends with it.
    files = {}
    for rel in sources:
        parts = rel.removesuffix('.lean').split('/')
        for i in range(len(parts)):
            files.setdefault('.'.join(parts[i:]), []).append(rel)
    todo = [rel for rel in sources if not is_test_module(rel)]
    imported = set()
    while todo:
        for name in imported_modules(sources[todo.pop()]):
            for rel in files.get(name, []):
                if rel not in imported:
                    imported.add(rel)
                    if is_test_module(rel):
                        todo.append(rel)
    for rel in trusted_entries(rest):
        if rel in imported or rel.startswith('LeanNative') and not is_test_module(rel):
            raise ValueError(f'TRUST_RATCHET: {rel} is listed as not trusted but is part of the product')
    check_entry_sizes(text)


def check_manifests():
    """The manifests are the reviewed ones, and TRUSTED.md names a CPU model only by a complete one. That a manifest
    is true is checked by verification/machine-code/manifest.py."""
    folder = ROOT / 'verification/machine-code'
    found = sorted(path.relative_to(ROOT).as_posix() for path in folder.glob('*/manifest.json'))
    if found != sorted(MANIFESTS):
        raise ValueError(f'TRUST_RATCHET: the manifests {found} are not the reviewed list {sorted(MANIFESTS)}')
    for path, reviewed in MANIFESTS.items():
        digest = hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
        if digest != reviewed:
            raise ValueError(f'TRUST_RATCHET: {path} changed. Reviewers must read the change for added trust; '
                             f'then set its value in MANIFESTS to {digest}')
    for path in trusted_entries(trusted_document().partition('\n## Not trusted\n')[0]):
        if not path.startswith('verification/machine-code/'):
            continue
        if path not in MANIFESTS:
            raise ValueError(f'TRUST_RATCHET: {path} is part of a CPU model; the entry must name its manifest.json')
        status = json.loads((ROOT / path).read_text(encoding='utf-8'))['status']
        if status != 'complete':
            raise ValueError(f'TRUST_RATCHET: {path} cannot be a trusted entry: {status}')


# A file with an extension, as TRUSTED.md names it in its sentences.
FILE_NAME_RE = re.compile(r'`([\w./-]+/[\w.-]+\.[a-z]+)`')


HEADER_WORD_RE = re.compile(r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*")
HEADER_KEYWORDS = ('module', 'prelude', 'public', 'private', 'meta', 'import', 'all')


def after_blanks(rel, source, pos):
    """The place of the next text in `source` from `pos` on that is neither blank nor a comment."""
    while True:
        pos = re.compile(r'\s*').match(source, pos).end()
        if source.startswith('--', pos):
            end = source.find('\n', pos)
            pos = len(source) if end < 0 else end
        elif source.startswith('/-', pos):
            depth, pos = 1, pos + 2
            while depth:
                mark = re.compile(r'/-|-/').search(source, pos)
                if not mark:
                    raise ValueError(f'TRUST_RATCHET: {rel} has a comment without an end')
                depth, pos = depth + (1 if mark[0] == '/-' else -1), mark.end()
        else:
            return pos


def header_imports(rel, source):
    """The imports at the top of a file; Lean takes none after the first other command. Comments may stand between any
    two words. A word of the header that runs into something else, and a name that is not plain, such as one in `«»`,
    is an error."""
    names, pos = [], after_blanks(rel, source, 0)

    def word():
        """The word at `pos`, or none if something else stands there; moves `pos` to the text after it."""
        nonlocal pos
        start, found = pos, HEADER_WORD_RE.match(source, pos)
        if not found:
            return None
        end = found.end()
        if not (end == len(source) or source[end].isspace() or source.startswith(('/-', '--'), end)):
            if re.match(r'\w+', found[0])[0] not in HEADER_KEYWORDS and not reading:
                return None
            raise ValueError(f'TRUST_RATCHET: {rel} has an import that cannot be read: {source[start:start + 60]!r}')
        pos = after_blanks(rel, source, end)
        return found[0]

    while True:
        reading, start = False, pos
        found = word()
        while found in ('public', 'private', 'meta'):
            found = word()
        if found in ('module', 'prelude'):
            continue
        if found != 'import':
            return names
        reading = True
        name = word()
        if name == 'all':
            name = word()
        if name is None or name in HEADER_KEYWORDS:
            raise ValueError(f'TRUST_RATCHET: {rel} has an import that cannot be read: {source[start:start + 60]!r}')
        names.append(name)


def reachable_modules(sources):
    """The modules that the program `lean-native` is made of: MAIN and all that it imports from this repository.
    `sources` maps the path of each Lean file to its text. An import of something neither here nor in OUTSIDE is an
    error, also of a module that a library of lakefile.lean keeps in another folder."""
    found, todo = set(), [MAIN]
    while todo:
        rel = todo.pop()
        if rel in found:
            continue
        found.add(rel)
        for name in header_imports(rel, sources[rel]):
            path = name.replace('.', '/') + '.lean'
            if path in sources:
                todo.append(path)
            elif name.split('.')[0] not in OUTSIDE:
                raise ValueError(f'TRUST_RATCHET: {rel} imports {name}, which is neither in this repository nor in OUTSIDE')
    return found


def check_module_lists(text, sources, groups=NOT_TRUSTED_MODULES):
    """Each module of the compiler is either named above `## Not trusted` in TRUSTED.md or in one of the `groups`, and
    the lists name nothing else."""
    def refuse(what, paths):
        if paths:
            raise ValueError(f'TRUST_RATCHET: {what}: {" ".join(sorted(paths))}')
    listed = [path for _, paths in groups for path in paths.split()]
    refuse('twice in NOT_TRUSTED_MODULES', {path for path in listed if listed.count(path) > 1})
    named = set(FILE_NAME_RE.findall(text.partition('\n## Not trusted\n')[0]))
    modules = reachable_modules(sources)
    refuse('a module of the compiler that is neither named as trusted in TRUSTED.md nor in NOT_TRUSTED_MODULES',
           modules - named - set(listed))
    refuse('in NOT_TRUSTED_MODULES, but no module of the compiler', set(listed) - modules)
    refuse('in NOT_TRUSTED_MODULES, but named as trusted in TRUSTED.md', set(listed) & named)
    refuse('named as trusted in TRUSTED.md, but no module of the compiler',
           {path for path in named if path.endswith('.lean')} - modules)
    refuse('in ONLY_WITH_OPTION, but not named as trusted in TRUSTED.md', set(ONLY_WITH_OPTION) - named)
    refuse('in NAMED_BUT_NOT_TRUSTED, but not named in TRUSTED.md', set(NAMED_BUT_NOT_TRUSTED) - named)
    for theorem in {name for reason, _ in groups for name in re.findall('`([^`]+)`', reason)}:
        stated = re.compile(rf'^(?:@\[[^\]]*\] )?theorem (?:\w+\.)*{re.escape(theorem)}(?![\w.\'])', re.M)
        if not any(stated.search(source) for source in sources.values()):
            raise ValueError(f'TRUST_RATCHET: NOT_TRUSTED_MODULES names the theorem {theorem}, which does not exist')


def trusted_size(read=lambda path: (ROOT / path).read_bytes() if (ROOT / path).is_file() else None):
    """Files and lines behind each trusted entry, however few the entries are. `read` gives the bytes of a file or None.
    The manifest of a CPU model stands for all files of the model that our theorems import. The files of
    NAMED_BUT_NOT_TRUSTED are left out, also for an older commit."""
    def lines(path):
        data = read(path)
        if data is None:
            raise ValueError(f'TRUSTED_SIZE: {path} is missing')
        return data.count(b'\n') + (not data.endswith(b'\n') and data != b'')
    models = {path: json.loads(data)['size'] for path in MANIFESTS if (data := read(path)) is not None}
    text = read('TRUSTED.md').decode('utf-8').partition('\n## Not trusted\n')[0]
    entries = trusted_entries(text)
    product = {path: models.pop(path) if path in models else {'files': 1, 'lines': lines(path)} for path in entries}
    counted = set(entries)
    for path in entries:
        if path in MANIFESTS:
            counted |= {f'{path.rpartition("/")[0]}/{name}' for name in json.loads(read(path))['files']}
    counted |= set(NAMED_BUT_NOT_TRUSTED)
    named = sorted({path for path in FILE_NAME_RE.findall(text) if path not in counted and read(path) is not None})
    return {'product': product, 'experimental': models, 'named_without_entry': {path: lines(path) for path in named}}


def lean_sources():
    """Every Lean file that git tracks, in any folder, whatever library or package it belongs to. Like
    `trusted_document`, this keeps carriage returns, so the digest of lakefile.lean covers them."""
    paths = [os.fsdecode(path) for path in git('ls-files', '-z').split(b'\0')]
    return {path: (ROOT / path).read_bytes().decode('utf-8') for path in paths if path.endswith('.lean')}


def validate(data):
    ratchet = trust_ratchet_counts()
    for metric, limit_key in (
        ('bv_decide_theorems', 'max_bv_decide_theorems'),
        ('trusted_sections', 'max_trusted_sections'),
        ('trusted_subsections', 'max_trusted_subsections'),
        ('trusted_file_entries', 'max_trusted_file_entries'),
    ):
        if ratchet[metric] > TRUST_RATCHET[limit_key]:
            raise ValueError(f"{metric} count {ratchet[metric]} exceeds TRUST_RATCHET ({TRUST_RATCHET[limit_key]})")
    check_trusted_files(trusted_document(), lean_sources())
    check_module_lists(trusted_document(), lean_sources())
    check_manifests()
    open_gaps = max(ratchet['open_gaps'], len(data['proof_gap_ledger']))
    if open_gaps > TRUST_RATCHET['max_open_gaps']:
        raise ValueError(f"open gap count {open_gaps} exceeds TRUST_RATCHET ({TRUST_RATCHET['max_open_gaps']})")

    nodes = data['boundaries']
    if {k: n['upstream'] for k, n in nodes.items()} != PARENTS:
        raise ValueError('changed production dependencies')
    has_l4 = bool(data['artifacts'])
    if has_l4:
        if len(data['artifacts']) != 1:
            raise ValueError('expected single authenticated slice artifact receipt')
        verify_artifact_receipt(data['artifacts'][0], expected_tree=data['source_inventory'])

    for key, n in nodes.items():
        if n['risk'] not in ('critical', 'high'):
            raise ValueError(f'invalid risk: {key}')
        if key in NEVER_VERIFIED_FRONTEND:
            if n['slice_level'] != 'L0' or n['observed'] is not False or n['discharged'] != []:
                raise ValueError(f'frontend TCB boundary {key} cannot claim verified slice coverage')
        elif key in SLICE_INSTANCES:
            exp_level, _, exp_discharged = SLICE_INSTANCES[key]
            if n['slice_level'] != exp_level or n['observed'] is not False:
                raise ValueError(f'unexpected offline slice claim on {key}: {n["slice_level"]}')
            if n['discharged'] != exp_discharged or not n['slice_proofs']:
                raise ValueError(f'missing kernel-audited slice proofs on {key}')
        elif key in L4_ONLY_NODES:
            if not has_l4:
                if n['slice_level'] != 'L0' or n['observed'] is not False or n['discharged'] != []:
                    raise ValueError(f'inventory cannot authenticate {key} without L4 artifact receipt')
            else:
                if n['slice_level'] != 'L4' or n['observed'] is not True or not n['discharged']:
                    raise ValueError(f'incomplete L4 artifact claim on {key}')
        else:
            raise ValueError(f'unknown boundary {key}')

    expected_path_ids = ['lnir0_to_emitted_llvm_ir'] + (['lnir0_to_validated_x86_64_elf'] if has_l4 else [])
    if [p['id'] for p in data['certified_paths']] != expected_path_ids:
        raise ValueError('unexpected certified_paths list')
    for p in data['certified_paths']:
        if any(b in NEVER_VERIFIED_FRONTEND for b in p['boundaries']):
            raise ValueError('certified path cannot include unproved Lean source/LCNF frontend')


def check_required(named: dict[str, list[str]]):
    """The map names exactly the theorems of `REQUIRED`."""
    want = {key: {'LeanNative.' + n for n in names} for key, names in REQUIRED.items()}
    have = {key: set(names) for key, names in named.items()}
    for key in sorted(want.keys() | have.keys()):
        gone, new = want.get(key, set()) - have.get(key, set()), have.get(key, set()) - want.get(key, set())
        if gone or new or (key in want) != (key in have):
            raise ValueError(f'contracts of {key}: map.json lacks {sorted(gone)}, and REQUIRED lacks {sorted(new)}')


def report(artifact_receipt: dict | None = None):
    files = inventory()
    program()
    audited_pure = load_pure_kernel_audit_set()
    if artifact_receipt is not None:
        verify_artifact_receipt(artifact_receipt, expected_tree=TREE)

    nodes = {}
    check_required(PROOF_MAP.load()['report_contracts'])
    for key, parents, module, name, src, dst, needs, check, trust, risk, close in EDGES:
        if key in nodes or any(p not in nodes for p in parents) or trust not in TRUST:
            raise ValueError(f'invalid edge {key}')
        proofs = [locate(files, m, n, 'theorem', audited_pure) for m, n in CONTRACTS.get(key, [])]
        slice_level = 'L0'
        slice_proofs = []
        discharged = []
        observed = False
        if key in SLICE_INSTANCES:
            slice_level, inst_thms, discharged = SLICE_INSTANCES[key]
            slice_proofs = [locate(files, m, n, 'theorem', audited_pure) for m, n in inst_thms]
            discharged = list(discharged)
        elif artifact_receipt is not None and key in L4_ONLY_NODES:
            slice_level = 'L4'
            observed = True
            if key == 'stock':
                discharged = [
                    'overridden C definitions stripped (0 remaining)',
                    'uint64_t l_sipRoundV1(uint64_t, uint64_t) prototype & direct _lean_main relocation verified',
                ]
            elif key == 'object':
                slice_proofs = [locate(files, m, n, 'theorem', audited_pure) for m, n in CONTRACTS['object']]
                discharged = [
                    '29-byte l_sipRoundV1 and 17-byte l_rotl64Sip .text match pure-kernel x86-64 decoder (all 2^128 inputs)',
                    '0 internal relocations inside l_sipRoundV1 and l_rotl64Sip in lnir.o',
                ]
            elif key == 'link':
                discharged = [
                    'disjoint global T symbols across lnir.o (13 native decls) and stock.o (main, _lean_main)',
                    'resolved final-ELF <_lean_main> call instruction targets exact <l_sipRoundV1> VMA',
                ]
            elif key == 'run':
                discharged = [
                    'pinned vectors (1,2)->15032795139 & (2^64-1,1)->1073750016 + 39 boundary/PRNG vectors + 2^64 rejection',
                    'live binary byte-24 (0x11->0x12) rot18 patch changes output to 8590737411 and fails byte+vector gates',
                ]

        nodes[key] = dict(upstream=parents, implementation=locate(files, module, name) if module else None,
                          source=src, target=dst, requires=needs, mechanism=check, tcb=trust,
                          related_contracts=proofs, contract_ceiling='L2' if proofs else None,
                          slice_level=slice_level, slice_proofs=slice_proofs,
                          observed=observed, discharged=discharged, risk=risk, close=close)

    if 'run' not in nodes or not CONTRACTS.keys() <= nodes.keys():
        raise ValueError('missing execution or contract boundary')
    for key, node in nodes.items():
        node['downstream'] = [k for k, n in nodes.items() if key in n['upstream']]
        if not node['downstream'] and key != 'run':
            raise ValueError(f'disconnected obligation: {key}')
        direct = {node['tcb']}
        if key == 'stock':
            direct.update(['runtime', 'abi', 'toolchain'])
        node['trust_dependencies'] = sorted(direct.union(
            *(nodes[p]['trust_dependencies'] for p in node['upstream'])))

    pipeline = (ROOT / 'LeanNative/Transform/Pipeline.lean').read_text(encoding='utf-8')
    passes = re.findall(r'name := "([^"]+)", runModule := (\w+\.(?:runModule|factorModule))', pipeline)
    if passes != [
        ('inline-cases', 'InlineGuard.runModule'),
        ('copy-forward', 'CopyForward.runModule'),
        ('fold-scalar-init', 'FoldScalarInit.runModule'),
        ('scalar-join-args', 'ScalarJoinArgs.factorModule'),
        ('unbox-scalar-tuple', 'UnboxScalarTuple.runModule'),
        ('unbox-scalar-array', 'UnboxScalarArray.runModule'),
        ('bitpack-array', 'BitpackArray.runModule'),
        ('copy-forward', 'CopyForward.runModule'),
        ('unbox-scalar-tuple', 'UnboxScalarTuple.runModule'),
        ('perceus-reuse', 'PerceusReuse.runModule'),
        ('range-spec', 'RangeSpec.runModule'),
        ('kway-loop-reassoc', 'KWayLoopReassoc.runModule'),
        ('simd-loop-specialize', 'SimdLoopSpecialize.runModule'),
        ('select-convert', 'SelectConvert.runModule'),
        ('word-peephole', 'WordPeephole.runModule'),
        ('signed-div-branch', 'SignedDivBranch.runModule'),
    ]:
        raise ValueError('review default pass inventory')

    certified_paths = [
        {
            'id': 'lnir0_to_emitted_llvm_ir',
            'maturity_level': 'L3',
            'root_declarations': ['l_sipRoundV1', 'l_rotl64Sip', 'l_sipRoundV0'],
            'boundaries': list(L3_CHAIN),
            'entry_semantics': 'LNIR0 / OmniEval on production-ingested sipRoundRawModule (all 2^128 UInt64 pairs)',
            'exit_semantics': 'LLVMAst.parseModule (ExtAttrs.emitModuleLLVMExtAttr? (BuildExe.selected ...)) / LLVMAst.execFn',
            'headline_theorems': [
                'LeanNative.Proofs.Continuity.pipeline_emit_llvm_sim_fn',
                'LeanNative.Proofs.Continuity.rotl64Sip_emitted_llvm_correct',
                'LeanNative.Proofs.Continuity.sipRoundV0_emitted_llvm_correct',
                'LeanNative.Proofs.Continuity.sipRoundV1_emitted_llvm_correct',
            ],
            'unverified_upstream_tcb': ['front', 'lcnf', 'ingest (L1 syntactic IngestCert only)'],
            'residual_trust': ['kernel', 'abi'],
        }
    ]
    artifacts = []
    if artifact_receipt is not None:
        artifacts = [artifact_receipt]
        certified_paths.append({
            'id': 'lnir0_to_validated_x86_64_elf',
            'maturity_level': 'L4',
            'root_declarations': ['l_sipRoundV1', 'l_rotl64Sip'],
            'boundaries': ['opt', 'cone', 'lower', 'attrs', 'print', 'object', 'stock', 'link', 'run'],
            'entry_semantics': 'LNIR0 / OmniEval on SipRound.lean + SipMain.lean hybridcone (all 2^128 UInt64 pairs for native kernel)',
            'exit_semantics': 'Validated Linux x86-64 ELF executable (.text 29B/17B kernel-decoded + relocation + live rot18 mutation verified)',
            'headline_theorems': [
                'LeanNative.Proofs.Continuity.sipRoundV1_emitted_llvm_correct',
                'LeanNative.Proofs.Continuity.x86SipRoundV1Bytes_decoded_correct',
                'LeanNative.Proofs.Continuity.x86Rotl64SipBytes_decoded_correct',
                'LeanNative.Proofs.Continuity.x86SipRoundV1ByteMutant18_refuted',
            ],
            'elf_sha256': artifact_receipt['artifacts']['elf_sha256'],
            'unverified_upstream_tcb': ['front', 'lcnf', 'ingest (L1 syntactic IngestCert only)'],
            'residual_trust': sorted(set(TRUST)),
        })

    unbound = ([] if artifact_receipt is not None else
               ['host triple', 'argv', 'sysroot', 'imports', 'runtime C provider',
                'headers', 'Clang', 'linker', 'loaded libraries'])

    result = dict(
        schema='continuity.v3',
        reviewed_base=BASE,
        source_inventory=TREE,
        evidence_kind=('source + AxiomAudit pure-kernel cone + authenticated L4 x86-64 ELF receipt'
                       if artifact_receipt is not None else
                       'source + AxiomAudit pure-kernel cone inspection; no ELF artifact observation'),
        axiom_audit_pure_theorem_count=len(audited_pure),
        program_sha256=PROGRAM,
        harness_sha256=hashlib.sha256(HARNESS).hexdigest(),
        fixture_sha256=hashlib.sha256((ROOT / SIP).read_bytes()).hexdigest(),
        planned_only=artifact_receipt is None,
        unbound=unbound,
        link_plans=[link_plan(native, main) for native in (False, True) for main in (False, True)],
        entrypoints=[locate(files, m, n) for m, n in [
            ('Driver/Main', 'runMain'), (DRIVER, 'buildExecutable'),
            (DRIVER, 'classifyAndEmitSource'), (DRIVER, 'classifyFromIngested'),
            (DRIVER, 'stripOverriddenCDefs'), (DRIVER, 'constReadWrappers'),
            ('Driver/BackendMode', 'planBackendDispatch'), ('IR/Types', 'hostDefault'),
            ('Backend/LLVMAst/Eval', 'execFn')]],
        semantics=[locate(files, 'Semantics/OmniEval', 'OmniEval', 'inductive'),
                   locate(files, 'IR/LNIR0', 'Code', 'inductive')],
        trusted_contract=files['TRUSTED.md'],
        trusted_size=trusted_size(),
        input=dict(path=SIP, blob=files[SIP],
                   root='sipRoundV1', helper='rotl64Sip', target='x86_64-unknown-linux-gnu',
                   mode='hybrid', opt='-O3', lto='off',
                   harness=('validated SipMain.lean ELF via validate_artifact.py'
                            if artifact_receipt is not None else
                            'separate, unexecuted slice.py output')),
        default_passes=passes,
        boundaries=nodes,
        artifacts=artifacts,
        certified_paths=certified_paths,
        proof_gap_ledger=PROOF_GAP_LEDGER,
        open_by_risk={r: [k for k, n in nodes.items() if n['risk'] == r and n['slice_level'] in ('L0', 'L1', 'L2')]
                      for r in ('critical', 'high')},
        tcb={k: dict(trusted=v[0], failure=v[1], reduce=v[2]) for k, v in TRUST.items()},
        outside_slice=['lnir', 'lakeLlvm', 'optimize/DAG', 'ThinLTO', 'arm64', 'riscv64',
                       'macosArm64', 'macosX86_64', 'hostUnknown', 'Embedded', 'CUDA', 'Metal', 'TPU'],
    )
    validate(result)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifact-receipt', help='path to authenticated continuity.artifact.v1 JSON receipt')
    parser.add_argument('--require-l3', action='store_true',
                        help='require at least the L3 LNIR0->emitted-LLVM certified production path')
    parser.add_argument('--require-certified', action='store_true',
                        help='require an authenticated L4 ELF artifact receipt bound to TREE and PROGRAM')
    args = parser.parse_args()
    receipt_data = None
    if args.artifact_receipt:
        receipt_data = json.loads(Path(args.artifact_receipt).read_text(encoding='utf-8'))
    result = report(artifact_receipt=receipt_data)
    print(json.dumps(result, indent=2, sort_keys=True))
    if args.require_l3 and not any(p['maturity_level'] in ('L3', 'L4') for p in result['certified_paths']):
        raise SystemExit('no L3 certified production path')
    if args.require_certified and not result['artifacts']:
        raise SystemExit('no certified production path: L4 artifact receipt required')
