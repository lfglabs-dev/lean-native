#!/usr/bin/env python3
"""The map of proof continuity: `map.json` is the source, `docs/proof-continuity-map.md` is made from it.

  python3 -I verification/continuity/proof_map.py --check            no compiler: page, call path, theorems, audit list
  python3 -I verification/continuity/proof_map.py --check-premises   with Lean, after `lake build`: hypotheses
  python3 -I verification/continuity/proof_map.py --write            write the page again, and that of the register
  python3 -I verification/continuity/proof_map.py --write-uses       with Lean: who uses each runtime law, then as --write

`--check-premises` reads the hypotheses out of the compiled theorems and compares them with the map, both ways. It also
looks at the axioms of each theorem: `AxiomAudit` cannot see the packages outside the main one.
`report.py` takes its theorem lists from the same file. The register of runtime laws, `runtime_laws.py`, and the categories,
`levels.py`, have no command of their own: these check and write them too. The numbers of the coverage tables are in `levels.json`,
which `levels.py --measure` writes with Lean. `--check` warns, and does not fail, when files changed on which they depend.
No command checks whether a sentence of `map.json` is true. `--write` publishes what stands there."""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MAP = Path(__file__).resolve().with_name('map.json')
PAGE = 'docs/proof-continuity-map.md'
SCHEMA = 'continuity.map.v1'
# Who gives a premise. The first four are open assumptions of a theorem; the last two are not.
GIVERS = {
    'runtime law': 'a statement about the runtime or other outside code; nothing proves it of the linked code',
    'checked at run time': 'the compiled program tests it',
    'checked per program': 'the compiler tests it for each program and refuses when it fails',
    'nobody': 'nothing in the production route tests or proves it',
    'step': 'the production step itself returned this result; without it there is nothing to prove',
    'run': 'only says which function, arguments and evaluation the statement is about',
}
CLOSED = ('step', 'run')
# The texts that a closed premise may have, by law, letter by letter. The list is here and not in `map.json`: calling an open
# premise closed then needs a change of this file too. A pattern would not do, since `A ∧ B` fits a pattern that ends with
# "anything". `gives`: only inside a definition of `result_shapes`, or behind the state that a result speaks about.
CLOSED_FORMS = {
    'chosen': {
        '(fun x => True) m',
        'Adm fn d.params roots env h',
        'WF m',
    },
    'run': {
        '(LeanNative.Proofs.Continuity.selected filePath raw fb arch).findDecl? name = none',
        "(d, d') ∈ m.decls.zip ds",
        '(fun x => x ∈ LeanNative.Proofs.Passes.UnpackLoopsPass.loopFns) fn',
        '(fun x => x ∈ S) fn',
        'Entry.Word α n',
        'Entry.Word β m',
        'Entry.Word β w',
        'fn ∈ T',
        'LeanNative.Proofs.Passes.Own.Reach R h c',
        'LeanNative.Proofs.Passes.Own.persAt h a = false',
        'LeanNative.Proofs.Passes.Own.extConst r.fst args h Q',
        'LeanNative.Semantics.LCNFImpure.LCNFEvalOn LeanNative.Semantics.LCNFImpure.CtorObj lp ρ [] h code Q',
        'LeanNative.Semantics.LCNFImpure.bindL? d.params.toList args [] = some ρ',
        'LeanNative.Semantics.LCNFImpure.bindL? dL.params.toList vals [] = some ρ',
        'LeanNative.Semantics.OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf ext m) env [] h d.body Q',
        'LeanNative.Semantics.OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf ext raw) env [] h d.body Q',
        'LeanNative.Semantics.OmniEval (LeanNative.Replace.sourceProg P f k g) env [] heap d.body Q',
        ('LeanNative.Semantics.OmniEval P (env.bind dst (LeanNative.Replace.word (LeanNative.Replace.apply k.params g '
            'xs))) jps heap rest Q'),
        'LeanNative.Semantics.OmniEval P (env.bind dst (LeanNative.Replace.word (k.value xs))) jps h rest Q',
        ('LeanNative.Semantics.OmniEval prog (LeanNative.Proofs.Continuity.twoWordEnv 0 1 w0 w1) [] { nextAddr := 2 } '
            'd.body fun v h => v = LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.i64 res ∧ h = { nextAddr := 2 }'),
        'LeanNative.Semantics.OmniEval { decls := m.decls, extCall := E } env [] h c Q',
        'LeanNative.Semantics.OmniEval { decls := m.decls, extCall := E } envR jpsR hR c Q',
        'LeanNative.Semantics.bindParamList d.params vals [] = some env',
        'LeanNative.Semantics.bindParamList d.params vs [] = some env',
        ('List.find? (fun c => c.fst == d.name) (LeanNative.Driver.BuildExe.dataflowCandidates env pkg) = some (sym, '
            'src)'),
        'List.find? (fun x => x.name == callee) prog.decls = some d',
        'List.find? (fun x => x.name == d.name) ll.fns = some fn',
        'List.find? (fun x => x.name == d.name) m.decls = some d',
        'List.find? (fun x => x.name == f) m.decls = some d',
        'List.find? (fun x => x.name == fn) m.decls = some d',
        'List.find? (fun x => x.name == fn) raw.decls = some d',
        'List.find? (fun x => x.name == sym) llSub.fns = some fn',
        'List.lookup fn W = some w',
        "P.decls = m'.decls",
        'P.decls = m.decls',
        'X86Lower.Item',
        'c ∈ callers',
        'd ∈ (LeanNative.Proofs.Continuity.selected filePath raw fb arch).decls',
        'd ∈ LeanNative.Proofs.Ingest.part keep lp.decls',
        'd ∈ decls',
        'd ∈ ds',
        'd ∈ lp.decls',
        'd ∈ m.decls',
        'd.value = Compiler.LCNF.DeclValue.code code',
        'dL ∈ LeanNative.Proofs.Ingest.part keep lp.decls',
        'dL ∈ lp.decls',
        'dL.value = Compiler.LCNF.DeclValue.code code',
        'env.lookup? x = some (LeanNative.Semantics.Val.ptr a)',
        'env.lookup? x = some v',
        'ext fn args h Q',
        'ext r.fst args h Q',
        'fn ∈ S',
        'i ∈ is',
        'name ∈ names',
        'r ∈ t',
        'r.snd.snd = false',
        'r.snd.snd = true',
        's ∈ m.externSigs',
        's.fst = f',
        'site ∈ a.calls',
        'n ∈ u.holders',
        'q ∈ r.calls',
        'site ∈ r.sites',
        'site ∈ rep.sites',
        'sym ∈ T',
        'u ∈ us',
        ('¬(xs.size < 2 ^ 59 ∧ z &&& 3#64 = 3#64) → Q (LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.usize 0#64) '
            'h'),
        ("∀ (h' : LeanNative.Semantics.Heap), ThreadRules.Calm h' → h'.cells.Perm h.cells → "
            "LeanNative.Semantics.OmniEval (ThreadRules.progOf A m') (env.bind dst (e.value n ex)) jps h' rest Q"),
        ('∀ (r : BitVec 64), r ≠ 0#64 → Q (LeanNative.Semantics.Val.word LeanNative.IR.ScalarTy.usize r) (h.writeCell '
            'out (LeanNative.Replace.arrayCell 1 (Entry.multiplesOf3 xs)))'),
        ("∀ (v : LeanNative.Semantics.Val) (h' : LeanNative.Semantics.Heap), LeanNative.Replace.Gives w.owned h a rc xs "
            "(Entry.multiplesOf3 xs) v h' → LeanNative.Semantics.OmniEval P (env.bind dst v) jps h' rest Q"),
        ("∀ (v : LeanNative.Semantics.Val) (h' : LeanNative.Semantics.Heap), LeanNative.Replace.Gives w.owned h a rc xs "
            "(f xs) v h' → LeanNative.Semantics.OmniEval P (env.bind dst v) jps h' rest Q"),
        ('LeanNative.Semantics.OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf '
            'LeanNative.Proofs.Passes.UnpackLoopsPass.model2 LeanNative.Proofs.Passes.UnpackLoopsPass.loopModule) env [] h d.body Q'),
        'List.find? (fun x => x.name == fn) LeanNative.Proofs.Passes.UnpackLoopsPass.loopModule.decls = some d',
        ('LeanNative.Semantics.OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf '
            'LeanNative.Proofs.Passes.UnpackLoopsPass.model2 LeanNative.Proofs.Passes.UnpackSinkWitness.sinkModule) env [] h d.body Q'),
        'List.find? (fun x => x.name == fn) LeanNative.Proofs.Passes.UnpackSinkWitness.sinkModule.decls = some d',
    },
    'step': {
        'ArmLower.compile k = some (Installed.bits code)',
        'ArmLower.compile k = some bytes',
        'Entry.Spec.read name = some (Entry.Spec.emit c g)',
        'Entry.Spec.read name = some (Entry.Spec.joined n op g i)',
        'Entry.Spec.read name = some (Entry.Spec.total n g i)',
        'Entry.compile p = some b',
        'Entry.cpuWordBytes = some bytes',
        'Entry.emitPlan name c g cs = some p',
        'Entry.mixPlan name n op g i cs = some p',
        'LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr? src arch = some text',
        'LeanNative.Backend.LLVMAst.parseModule LeanNative.Proofs.Continuity.coreRuntimeShimsLL = some m',
        ('LeanNative.Backend.LLVMLower.lowerModuleChecked (LeanNative.Proofs.Continuity.selected filePath raw fb arch) '
            'arch = some llSel'),
        'LeanNative.Backend.LLVMLower.verifyModuleRoundtrip cand = some llMod',
        'LeanNative.Dataflow.checkedCandidate d src = some (b, body)',
        ('LeanNative.IR.LCNFIngest.lowerImpureDecl (LeanNative.IR.ConstFold.foldDecl (LeanNative.IR.ConstFold.table ok '
            'decls) d) pkgPfx 16384 callees = Except.ok dN'),
        'LeanNative.IR.LCNFIngest.lowerImpureDecl d pkgPfx 16384 callees = Except.ok dN',
        'LeanNative.IR.LCNFIngest.lowerImpureDecl dL pkgPfx 16384 callees = Except.ok d',
        'LeanNative.IR.LCNFIngest.lowerImpureDecl src pkgPfx 16384 callees = Except.ok d',
        "LeanNative.Replace.install m f k = some m'",
        "ThreadRules.installPar m f (ThreadRules.Plan.sum e o) W minN = some m'",
        "ThreadRules.installPar m f e W minN = some m'",
        "ThreadRules.markFold d F = some (p, d')",
        "ThreadRules.markPar d src = some (e, d')",
        "ThreadRules.markSum d l = some (p, d')",
        'X86Lower.compile k = some bytes',
        'l.term? = some (o, e)',
    },
    'fuel': {
        '8193 ≤ k',
        '16384 ≤ k',
        ('4097 * (LeanNative.Proofs.Lowering.LowerSim.topo (LeanNative.Proofs.Lowering.LowerSim.subOf '
            '(LeanNative.Transform.optimizeModule m).fst (LeanNative.Proofs.Lowering.LowerSim.closeOver fn '
            '(LeanNative.Transform.optimizeModule m).fst))).length + 4096 ≤ k'),
        ('4097 * (LeanNative.Proofs.Lowering.LowerSim.topo (LeanNative.Transform.optimizeModule m).fst).length + 4096 ≤ '
            'k'),
        ('4097 * (LeanNative.Proofs.Lowering.LowerSim.topoJ (LeanNative.Proofs.Continuity.scSubMod '
            '(LeanNative.Proofs.Lowering.LowerSim.subOf (LeanNative.Transform.optimizeModule m).fst '
            '(LeanNative.Proofs.Lowering.LowerSim.closeOver fn (LeanNative.Transform.optimizeModule m).fst)) '
            'scNames)).length ≤ k'),
        ('4097 * (LeanNative.Proofs.Lowering.LowerSim.topoJ (LeanNative.Proofs.Lowering.LowerSim.subOf '
            '(LeanNative.Transform.optimizeModule m).fst (LeanNative.Proofs.Lowering.LowerSim.closeOver fn '
            '(LeanNative.Transform.optimizeModule m).fst))).length + 4096 ≤ k'),
        ('4097 * (LeanNative.Proofs.Lowering.LowerSim.topoJ (LeanNative.Proofs.Lowering.LowerSim.subOf '
            '(LeanNative.Transform.optimizeModule raw).fst (LeanNative.Proofs.Lowering.LowerSim.closeOver '
            '(LeanNative.IR.LCNFIngest.mangleDeclName pkgPfx dL.name) (LeanNative.Transform.optimizeModule '
            'raw).fst))).length + 4096 ≤ k'),
        ('4097 * (LeanNative.Proofs.Lowering.LowerSim.topoJ (LeanNative.Proofs.Lowering.LowerSim.subOf '
            '(LeanNative.Transform.optimizeModule raw).fst (LeanNative.Proofs.Lowering.LowerSim.closeOver fn '
            '(LeanNative.Transform.optimizeModule raw).fst))).length + 4096 ≤ k'),
        ('4097 * (LeanNative.Proofs.Lowering.LowerSim.topoJ (LeanNative.Proofs.Lowering.LowerSim.subOf '
            '(LeanNative.Transform.optimizeAll raw) (LeanNative.Proofs.Lowering.LowerSim.closeOver fn '
            '(LeanNative.Transform.optimizeAll raw)))).length + 4096 ≤ k'),
        '4097 * (LeanNative.Proofs.Lowering.LowerSim.topoJ m).length + 4096 ≤ k',
        'k₀ ≤ k',
    },
    'concrete': {
        'p &&& 1#64 = 0#64',
        'p &&& 1#64 = 1#64',
    },
    'arrays-mem': {
        'ThreadRules.Arrays',
    },
    'mc-rule': {
        'Entry.Rule',
    },
    'gives': {
        'F ≤ f',
        'i < u.size',
        'm.phys x = m.phys (b + a + i)',
        'p ∈ ps',
        'r.view.machine = Image.Machine.x86_64',
        'rep.view.machine = Image.Machine.x86_64',
        'st.globals = gl',
        'st.mem = μ',
        '∀ (p : Image.Patch), p ∈ ps → i < p.start ∨ p.stop ≤ i',
        'LeanNative.Analysis.ObjTypes.outside (LeanNative.Transform.RangeSpec.runModule plan m).externSigs f = some s',
        'LeanNative.Proofs.Passes.ObjTypes.Fit s.fst vs',
        'LeanNative.Proofs.Ingest.HeapConf h',
        'ext f vs h Q',
    },
}
# Bounds on the steps of the evaluator that do not follow the size of a module. They are enough for one given run only.
FUEL_OF_ONE_RUN = {'8193 ≤ k', '16384 ≤ k', 'k₀ ≤ k'}
# The types of all arguments that are no assumptions. An argument of another type is an error until its type is read and stands
# here: it may hold an assumption, as `{ x // P x }`, `PLift P` or a structure with a proof do. A type that holds one belongs into
# CARRIERS, and its arguments are premises. The walk itself finds a structure of the project with a proof among its own fields.
CARRIERS = {'Entry.World', 'X86.Demo.Setting'}
DATA_TYPES = {
    'Arm64.CpuProgram',
    'ArmLower.Cpu',
    'ArmLower.Found',
    'Array UInt32',
    'Array UInt32 → Array UInt32',
    'Array α',
    'Array α → β',
    'BitVec 32',
    'BitVec 64',
    'BitVec 64 → Prop',
    'BitVec 8',
    'Bool',
    'ByteArray',
    'Compiler.LCNF.Code Compiler.LCNF.Purity.impure',
    'Compiler.LCNF.Decl Compiler.LCNF.Purity.impure',
    'Entry.Built',
    'Entry.Files.Answer',
    'Entry.Join',
    'Entry.Mix',
    'Entry.Plan',
    'Entry.Task',
    'Entry.Term 32 Entry.Kind.cond',
    'Entry.Term 32 Entry.Kind.word',
    'Entry.Term m Entry.Kind.word',
    'Entry.Term w Entry.Kind.word',
    'Environment',
    'Expr',
    'Feas.St',
    'Fin (h.lastCore + 1)',
    'Image.Call',
    'Image.Caller',
    'Image.Memory',
    'Image.Patch',
    'Image.Report',
    'Image.View',
    'Kernels.Vec.Registers',
    'LeanNative.Backend.LLVMAst.ExecState',
    'LeanNative.Backend.LLVMAst.LLVMFn',
    'LeanNative.Backend.LLVMAst.LLVMModule',
    'LeanNative.Backend.LLVMAst.LLVMVal',
    'LeanNative.Analysis.ObjTypes.Sig',
    'LeanNative.Backend.TargetIR.ByteMem',
    ('LeanNative.Backend.TargetIR.GlobalSym → List LeanNative.Backend.LLVMAst.LLVMVal → '
     'LeanNative.Backend.TargetIR.ByteMem → Option LeanNative.Backend.LLVMAst.ExtResult'),
    'LeanNative.IR.Addr',
    'LeanNative.IR.Addr → Nat → Prop',
    'LeanNative.IR.Addr → Prop',
    'LeanNative.IR.LNIR0.Code',
    'LeanNative.IR.LNIR0.Decl',
    'LeanNative.IR.LNIR0.Decl → Option LeanNative.Transform.RangeSpec.Plan',
    'LeanNative.IR.LNIR0.Module',
    'LeanNative.IR.LNIR0.Module → LeanNative.Transform.UnpackLoops.Plan',
    'LeanNative.IR.TargetArch',
    'LeanNative.IR.VarId',
    'LeanNative.Loop.K',
    'LeanNative.Proofs.Continuity.Bounds',
    'LeanNative.Proofs.Continuity.RtTable',
    'LeanNative.Proofs.Ingest.ConstFoldSound.Ext',
    'LeanNative.Proofs.Lowering.ObjRel.AddrMap',
    'LeanNative.Proofs.Lowering.ObjRel.AllocState',
    'LeanNative.Proofs.Lowering.ObjRel.Oracle',
    'LeanNative.Proofs.Lowering.RtSim.MemRel',
    'LeanNative.Proofs.Lowering.RtSim.SafeHeap',
    'LeanNative.Proofs.Lowering.RtSim.StopsAt',
    'LeanNative.Proofs.Passes.HeapRename.AMap',
    'LeanNative.Proofs.Passes.ModRefines.DeclAdmitted',
    'LeanNative.Proofs.Passes.ModRefines.ExtOracle',
    'LeanNative.Proofs.Passes.Own.OwnRow',
    'LeanNative.Proofs.Passes.Own.Sig',
    'LeanNative.Replace.ArrayWrapper',
    'LeanNative.Replace.Exp',
    'LeanNative.Replace.Fn k.params',
    'LeanNative.Replace.K',
    'LeanNative.Semantics.Heap',
    'LeanNative.Semantics.HeapObj → Prop',
    'LeanNative.Semantics.JPEnv',
    'LeanNative.Semantics.LCNFImpure.LEnv',
    'LeanNative.Semantics.LCNFImpure.LProg',
    'LeanNative.Semantics.ProgEnv',
    'LeanNative.Semantics.Val',
    'LeanNative.Semantics.Val → LeanNative.Semantics.Heap → Prop',
    'LeanNative.Semantics.Val → List LeanNative.Semantics.Val → LeanNative.Semantics.Heap → (LeanNative.Semantics.Val → LeanNative.Semantics.Heap → Prop) → Prop',
    'LeanNative.Semantics.VarEnv',
    'List (BitVec 64)',
    'List (BitVec 8)',
    'List (BitVec 8) → Bool',
    'List (Compiler.LCNF.Decl Compiler.LCNF.Purity.impure)',
    'List (LeanNative.Backend.TargetIR.GlobalSym × BitVec 64)',
    'List (Name × LeanNative.IR.LCNFIngest.CalleeInfo)',
    'List (String × Expr)',
    'List (String × List LeanNative.IR.LNIRType × LeanNative.IR.LNIRType)',
    'List (String × String)',
    'List ByteArray',
    'List LeanNative.Backend.LLVMAst.LLVMVal',
    'List LeanNative.IR.Addr',
    'List LeanNative.IR.LNIR0.Decl',
    'List LeanNative.IR.VarId',
    'List LeanNative.Loop.Arg',
    'List LeanNative.Proofs.Passes.Own.OwnRow',
    'List LeanNative.Semantics.JPEntry',
    'List LeanNative.Semantics.LCNFImpure.LJPEntry',
    'List LeanNative.Semantics.Val',
    'List Name',
    'List String',
    'List ThreadRules.LVal',
    'List UInt64',
    'List X86.Byte',
    'Name → Bool',
    'Nat',
    'Option (List Nat)',
    'Option LeanNative.Backend.TargetIR.RegName',
    'String',
    'String × List LeanNative.IR.LNIRType × LeanNative.IR.LNIRType',
    'String → Bool',
    'ThreadRules.Fold',
    'ThreadRules.LL.Oracle',
    # An argument with a default: the user of the theorem may give another.
    'optParam (LeanNative.IR.LNIR0.Module → Prop) fun x => True',
    'optParam LeanNative.Proofs.Passes.ModRefines.DeclAdmitted fun x x_1 x_2 x_3 x_4 => True',
    'ThreadRules.Loop',
    'ThreadRules.Oracle',
    'ThreadRules.Plan',
    'ThreadRules.Red',
    'Type',
    'UInt32',
    'UInt64',
    'X86.Contents',
    'X86.Evidence',
    'X86.User.Footprint',
    'X86.User.U64',
    'X86.User.UserConfig',
    'X86.User.UserMachine X86.User.Linux.interface X86.User.Linux.State',
    'X86.UserRegs',
    'X86Lower.Found',
    'X86Lower.View',
    'optParam LeanNative.IR.TargetArch LeanNative.IR.TargetArch.x86_64',
    'α',
}
# What a theorem gives may use these names, into which the walk does not look: no module of `roots` declares them, or, for the
# four that say what a run reaches, they are inductive.
OUTSIDE = {
    'Arm64.StepReaches', 'ArmLower.Reaches', 'Eq', 'Kernels.Vec.Reaches',
    'LE.le', 'LeanNative.Semantics.LCNFImpure.LCNFEvalOn', 'LeanNative.Semantics.OmniEval', 'List.Nodup',
    'Membership.mem', 'Ne', 'Not', 'True', 'X86.User.Total',
}
# What decides what `--check-premises` can see is fixed here, not in `map.json`: a condition could otherwise be hidden by a change
# of the data alone. RESULT_SHAPES: the definitions that the walk through a theorem does not enter. PACKAGES: where Lean runs, what
# it imports, where the sources of its theorems stand (`files`), and the modules whose definitions the walk does enter (`roots`).
# `package_of` gives the package of a name.
RESULT_SHAPES = {
    'LeanNative.Proofs.Continuity.RunsTo',
    'LeanNative.Proofs.Lowering.RtSim.Ends',
    'LeanNative.Proofs.Lowering.RtSim.Runs',
    'LeanNative.Proofs.Lowering.RtSim.Makes',
    'LeanNative.Proofs.Lowering.RtSim.Answered',
    'LeanNative.Proofs.Lowering.RtSim.StopsIn',
    'LeanNative.Proofs.Lowering.RtSim.Good',
    'LeanNative.Proofs.Lowering.RtSim.After',
    'LeanNative.Proofs.Lowering.ObjRel.HeapMem',
    'LeanNative.Proofs.Lowering.ObjRel.HeapMemS',
    'LeanNative.Proofs.Passes.HeapRename.HeapWF',
    'LeanNative.Proofs.Passes.HeapRename.CellsPos',
    'LeanNative.Proofs.Passes.Own.HeapShaped',
    'LeanNative.Proofs.Passes.Own.ownAdm',
    'LeanNative.Proofs.Passes.Own.callAdm',
    'LeanNative.Proofs.Passes.UnboxSim.unboxAdm',
    'LeanNative.Proofs.Passes.ValNorm.HeapNorm',
    'LeanNative.Proofs.Passes.ValNorm.EnvNorm',
    'LeanNative.Replace.Contracts',
    'LeanNative.Replace.Installed',
    'ThreadRules.LL.Keeps',
    'ThreadRules.Fold.Ok',
    'image:Image.Loaded',
    'image:Image.Installed',
    'image:Image.Reaches',
    'image:Image.Copied',
    'image:Image.From',
    'arm64:ArmLower.After',
    'arm64:Entry.Fits',
    'arm64:Entry.Kernel',
    'arm64:Entry.Ends',
    'arm64:Entry.Returned',
    'arm64:Entry.Answer',
    'x86:X86Lower.After',
    'x86:Entry.Returned',
    'x86:Entry.Done',
    'x86:Entry.Answer',
    'x86:Entry.WordBack',
    'x86:Entry.FeatureWordTrue',
    'x86:Entry.machineCall',
    'arm64-plans:Entry.ObjectAnswer',
    'arm64-plans:Entry.WordAnswer',
}
PACKAGES = {
    'main': {
        'dir': '.',
        'files': ('LeanNative/',),
        'imports': ('LeanNativeProofs',),
        'roots': ('LeanNative',),
        'build': 'lake build LeanNativeProofs'},
    'image': {
        'dir': 'verification/machine-code/image',
        'files': ('verification/machine-code/image/Image/',),
        'imports': ('Image.Proof',),
        'roots': ('Image',),
        'build': 'lake build'},
    'arm64': {
        'dir': 'verification/machine-code/arm64/entry',
        'files': tuple(f'verification/machine-code/arm64/{d}/' for d in ('entry/Entry', 'installed/Installed', 'lower/ArmLower')),
        'imports': ('Entry.Example', 'Entry.User', 'Entry.Receipt', 'Image.Proof', 'ArmLower.Instances', 'Installed.Call'),
        'roots': ('Entry', 'Installed', 'ArmLower', 'Image', 'LeanNative', 'Feas'),
        'build': 'lake build'},
    'x86': {
        'dir': 'verification/machine-code/x86-64/entry',
        'files': tuple(f'verification/machine-code/x86-64/{d}/' for d in ('entry/Entry', 'lower/X86Lower')),
        'imports': ('Entry.Joined', 'Entry.User', 'Entry.Receipt', 'Entry.Example', 'Entry.Forms', 'Entry.CpuWordProof', 'Entry.Feature'),
        'roots': ('Entry', 'Installed', 'X86Lower', 'Kernels', 'Image', 'LeanNative'),
        'build': 'verification/machine-code/x86-64/fetch.sh, then lake build'},
    'arm64-plans': {
        'dir': 'verification/machine-code/arm64/plans',
        'files': ('verification/machine-code/arm64/plans/Plans/',),
        'imports': ('Plans.EmitUser', 'Plans.GatherUser', 'Plans.Files'),
        'roots': ('Plans', 'Rules', 'Entry', 'Installed', 'ArmLower', 'Image', 'LeanNative', 'Feas'),
        'build': 'lake build'},
}
# Structures that hold the premises of a theorem together. Where a theorem asks for one, each field is read as a premise of its own.
BUNDLES = ('LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom', 'LeanNative.Proofs.Lowering.RtSim.RtLawsOn')
# A closed text that is closed only where it stands: elsewhere the same words would be an assumption about the heap.
# `chosen`: a condition that the theorem leaves free is closed only where it is one of the theorem; with another premise about it that premise is open.
ONLY_IN = {('chosen', 'Adm fn d.params roots env h'): 'LeanNative.Semantics.RefinesOn',
           ('chosen', 'WF m'): 'LeanNative.Proofs.Passes.RelPassContract',
           **{('gives', t): 'LeanNative.Proofs.Passes.ObjTypes.ObjExt' for t in (
               'LeanNative.Analysis.ObjTypes.outside (LeanNative.Transform.RangeSpec.runModule plan m).externSigs f = some s',
               'LeanNative.Proofs.Passes.ObjTypes.Fit s.fst vs', 'LeanNative.Proofs.Ingest.HeapConf h', 'ext f vs h Q')},
           ('run', 'LeanNative.Proofs.Passes.Own.persAt h a = false'): 'LeanNative.Proofs.Passes.Own.RcInv',
           ('run', 'n ∈ u.holders'): 'Image.From'}
# The edges that may be called proved, each with its general theorems. The roles stand in `map.json`, and only the premises of a
# general theorem count: with another role an open premise would no longer stop the word.
PROVED = {'print': ['LeanNative.Proofs.verifyModuleRoundtrip_parse_pp']}
# The laws that a checker or the running program gives, each with the packages where a command runs it. Elsewhere the same premise is
# open: the checkers of the machine code run on x86-64 only (`image` holds the checker's own theorems).
CHECKED_IN = {
    'validated': {'main'}, 'roundtrip-ok': {'main'}, 'k-wf': {'main'}, 'calls-with-words': {'main'}, 'threads-ok': {'main'},
    'gate-accept': {'main'}, 'mc-gate-accept': {'x86'}, 'mc-entry-check': {'x86'}, 'mc-image-check': {'image', 'x86'},
    'mc-program-check': {'x86'},
}
AXIOMS = ('propext', 'Classical.choice', 'Quot.sound')
ROLES = ('general', 'instance', 'refutation', 'support')

DECL = re.compile(
    r'^(?:@\[[^\]]*\]\s*)*((?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*)'
    r'(theorem|lemma|def|abbrev|structure|inductive|instance|opaque|axiom|class)\s+([^\s({:\[]+)')


class MapError(Exception):
    pass


def without_comments(text: str) -> str:
    """Lean source with comments blanked and the lines kept. String literals stay."""
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == '/-':
            depth, i = depth + 1, i + 2
        elif depth and two == '-/':
            depth, i = depth - 1, i + 2
        elif depth:
            out.append('\n' if text[i] == '\n' else '')
            i += 1
        elif two == '--':
            while i < len(text) and text[i] != '\n':
                i += 1
        elif text[i] == '"':
            j = i + 1
            while j < len(text) and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            out.append(text[i:j + 1])
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)


class Source:
    """Declarations of one file: full name -> list of (kind, line, body without comments)."""
    cache: dict[Path, 'Source'] = {}

    def __init__(self, path: Path):
        lines = without_comments(path.read_text(encoding='utf-8')).split('\n')
        scopes: list[tuple[str, str]] = []
        self.decls: dict[str, list[tuple[str, int, str]]] = {}
        marks = []
        for n, line in enumerate(lines, 1):
            if (m := re.match(r'(?:noncomputable\s+)?(namespace|section|mutual)\b\s*(\S*)', line)):
                scopes.append((m[1], m[2]))
                marks.append((n, None, None))
            elif re.match(r'end\b', line):
                if scopes:
                    scopes.pop()
                marks.append((n, None, None))
            elif (m := DECL.match(line)):
                space = '.'.join(name for kind, name in scopes if kind == 'namespace')
                name = m[3][len('_root_.'):] if m[3].startswith('_root_.') else '.'.join(filter(None, [space, m[3]]))
                marks.append((n, m[2], name))
            elif re.match(r'\S', line) and not re.match(r'[|)}\]]|where\b|termination_by|decreasing_by', line):
                marks.append((n, None, None))
        for i, (n, kind, name) in enumerate(marks):
            if name:
                stop = marks[i + 1][0] - 1 if i + 1 < len(marks) else len(lines)
                self.decls.setdefault(name, []).append((kind, n, '\n'.join(lines[n - 1:stop])))

    @classmethod
    def of(cls, path: Path) -> 'Source':
        if path not in cls.cache:
            if not path.is_file():
                raise MapError(f'no file {path}')
            cls.cache[path] = cls(path)
        return cls.cache[path]

    def find(self, name: str, kinds=None) -> list[tuple[str, int, str]]:
        """By full name, or by its last components."""
        return [d for full, ds in self.decls.items() if full == name or full.endswith('.' + name)
                for d in ds if kinds is None or d[0] in kinds]


def lean_name(key: str) -> str:
    """Two packages may use the same full name. The map then writes `package:Full.name`."""
    return key.split(':', 1)[-1]


def package_of(key: str) -> str:
    return key.split(':', 1)[0] if ':' in key else 'main'


def load(path: Path = MAP) -> dict:
    data = json.loads(path.read_text(encoding='utf-8'))
    if data.get('schema') != SCHEMA:
        raise MapError(f'schema of {path.name} is not {SCHEMA}')
    return data


def report_contracts(data: dict) -> dict[str, list[tuple[str, str]]]:
    """Edge id -> [(module below LeanNative/, theorem)], as `report.py` cites them."""
    out = {}
    for key, names in data['report_contracts'].items():
        out[key] = []
        for name in names:
            file = data['theorems'][name]['file']
            out[key].append((file.removeprefix('LeanNative/').removesuffix('.lean'), name.split('.')[-1]))
    return out


def audited(root: Path) -> set[str]:
    text = (root / 'LeanNative/Proofs/AxiomAudit.lean').read_text(encoding='utf-8')
    parts = re.findall(r'def (pureKernelTheorems\w+)\s*:\s*List Name\s*:=(.*?)\n  \]', text, re.S)
    whole = re.search(r'def pureKernelTheorems\s*:\s*List Name\s*:=([^\n]*)', text)
    if not parts or not whole or whole[1].strip().split(' ++ ') != [n for n, _ in parts]:
        raise MapError('pureKernelTheorems in AxiomAudit.lean is not the sum of its parts')
    return {n for _, body in parts for n in re.findall(r"``([A-Za-z0-9_.']+)", without_comments(body))}


def open_premises(data: dict, edge: dict) -> list[str]:
    """Laws that the general theorems of an edge leave open, in the order of the map."""
    seen = []
    for ref in edge.get('theorems', []):
        if ref['role'] != 'general':
            continue
        for p in data['theorems'][ref['name']]['premises']:
            if data['laws'][p['law']]['by'] not in CLOSED and p['law'] not in seen:
                seen.append(p['law'])
    return seen


def check_edge(root: Path, data: dict, edge: dict, errors: list[str]) -> None:
    at = f"edge {edge['id']}"

    def symbol(ref: dict, what: str):
        """The unique definition that `ref` names, or None with an error."""
        try:
            found = Source.of(root / ref['file']).find(ref['symbol'])
        except MapError as e:
            errors.append(f'{at}: {what}: {e}')
            return None
        if len(found) != 1:
            errors.append(f"{at}: {what}: {len(found)} definitions of {ref['symbol']} in {ref['file']}")
            return None
        return found[0]

    for step in edge['steps']:
        symbol(step, 'step')
        caller = step.get('called_from')
        if caller is None:
            if not step.get('entry'):
                errors.append(f"{at}: step {step['symbol']} names no caller and is not marked as an entry")
            continue
        body = symbol(caller, 'caller')
        last = step['symbol'].split('.')[-1]
        if body and not re.search(rf'(?<![\w?!\']){re.escape(last)}(?![\w?!\'])', body[2]):
            errors.append(f"{at}: {caller['symbol']} does not mention {step['symbol']}")
    for route in edge['routes']:
        if route not in data['routes']:
            errors.append(f'{at}: unknown route {route}')
    if not edge['routes']:
        errors.append(f'{at}: no route')
    cls = edge['class']
    if cls not in CLASSES:
        errors.append(f'{at}: unknown class {cls}')
    general = []
    for ref in edge.get('theorems', []):
        if ref['role'] not in ROLES:
            errors.append(f"{at}: unknown role {ref['role']}")
        if ref['name'] not in data['theorems']:
            errors.append(f"{at}: theorem {ref['name']} is not in the table")
            return
        if ref['role'] == 'general':
            general.append(ref['name'])
    left = open_premises(data, edge)
    if cls == 'proved' and (not general or left or edge.get('assumes')):
        errors.append(f'{at}: called proved, but ' + ('no general theorem' if not general else
                      f'these premises are open: {left}' if left else 'it names an assumption'))
    if cls == 'proved' and general != PROVED.get(edge['id']):
        errors.append(f'{at}: called proved, but its general theorems are not those in PROVED of proof_map.py')
    if cls == 'conditionally proved' and (not general or not (left or edge.get('assumes'))):
        errors.append(f'{at}: called conditionally proved, but ' +
                      ('no premise is open' if general else 'no general theorem'))
    if cls == 'validated' and not edge.get('checkers'):
        errors.append(f'{at}: called validated without a checker')
    if cls == 'tested' and not edge.get('tests'):
        errors.append(f'{at}: called tested without a test')
    if cls == 'trusted' and not edge.get('assumes'):
        errors.append(f'{at}: called trusted without the statement that is assumed')
    if cls in ('proved', 'conditionally proved') and not edge.get('not_covered'):
        errors.append(f'{at}: says nothing about what its theorems do not cover')
    for checker in edge.get('checkers', []):
        symbol(checker, 'checker')
        if not checker.get('when') or 'proved' not in checker:
            errors.append(f"{at}: checker {checker['symbol']} does not say when it runs and whether it is proved")
    for test in edge.get('tests', []):
        if not (root / test['file']).is_file():
            errors.append(f"{at}: no test {test['file']}")
        if not isinstance(test.get('ci'), bool):
            errors.append(f"{at}: test {test['file']} does not say whether CI runs it")


def module_beside(name: str):
    spec = importlib.util.spec_from_file_location(f'lean_native_{name}', Path(__file__).resolve().with_name(f'{name}.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def ownership_module():
    return module_beside('ownership')


def runtime_laws_module():
    return module_beside('runtime_laws')


levels = module_beside('levels')
CLASSES = tuple(levels.CATEGORIES)


def ownership_errors(root: Path) -> list[str]:
    """The table that the law `ext-own-sig` names (`ownership.py --check`)."""
    module = ownership_module()
    rows = json.loads((root / 'verification/continuity/ownership.json').read_text(encoding='utf-8'))
    errors = module.check(rows, root)
    if not errors and (root / module.PAGE).read_text(encoding='utf-8') != module.page(rows):
        errors.append(f'{module.PAGE} is not what ownership.json gives; run ownership.py --write')
    return [f'ownership: {e}' for e in errors]


def runtime_laws_errors(root: Path, data: dict) -> list[str]:
    """The register of the runtime laws, to which the laws of the map point."""
    module = runtime_laws_module()
    register = module.load()
    errors = module.check(register, root, data, Source)
    page = root / module.PAGE
    if not errors and (not page.is_file() or page.read_text(encoding='utf-8') != module.page(register)):
        errors.append(f'{module.PAGE} is not what {module.TABLE.name} gives; run proof_map.py --write')
    return [f'runtime laws: {e}' for e in errors]


def check(root: Path, data: dict, measured: dict | None = None) -> list[str]:
    measured = levels.load() if measured is None else measured
    errors: list[str] = []
    listed = audited(root)
    for name in sorted(RESULT_SHAPES ^ data['result_shapes'].keys()):
        errors.append(f'{name}: ' + ('a definition of a result in map.json, but not in RESULT_SHAPES of proof_map.py: the conditions inside '
                                     'it would not be read' if name in data['result_shapes'] else 'in RESULT_SHAPES, but not in map.json'))
    if 'packages' in data:
        errors.append('map.json has a table of packages; the only one is PACKAGES in proof_map.py')
    for name, entry in [*data['theorems'].items(), *data['result_shapes'].items()]:
        if name.startswith('main:'):
            errors.append(f'{name}: a name of the main package is written without a package, so that it stands here once')
        if entry['package'] != package_of(name):
            errors.append(f"{name}: the name says package {package_of(name)}, not {entry['package']}")
        if package_of(name) not in PACKAGES:
            errors.append(f'{name}: unknown package {package_of(name)}')
    general = {ref['name'] for e in data['edges'] for ref in e.get('theorems', []) if ref['role'] == 'general'}
    for name, t in data['theorems'].items():
        try:
            found = Source.of(root / t['file']).decls.get(lean_name(name), [])
        except MapError as e:
            errors.append(f'{name}: {e}')
            continue
        if not t['file'].startswith(PACKAGES.get(package_of(name), {}).get('files', ())) or '..' in t['file']:
            errors.append(f"{name}: {t['file']} is no source of the package {package_of(name)}")
        if [d[0] for d in found] not in (['theorem'], ['lemma']):
            errors.append(f"{name}: not exactly one theorem of this name in {t['file']}")
        if t['package'] == 'main' and (name in listed) == bool(t.get('not_audited')):
            errors.append(f'{name}: ' + ('listed in AxiomAudit, but the map gives a reason why not' if name in listed
                                         else 'not listed in AxiomAudit, and the map gives no reason'))
        if t['package'] != 'main' and not t.get('not_audited'):
            errors.append(f'{name}: outside of the main package AxiomAudit cannot list it; the map must say so')
        for p in t['premises']:
            if p.get('law') not in data['laws']:
                errors.append(f"{name}: premise {p['name']} : {p['type'][:60]} has no known law")
            elif data['laws'][p['law']]['by'] in CLOSED and p['type'] not in CLOSED_FORMS.get(p['law'], ()):
                errors.append(f"{name}: premise {p['name']} : {p['type'][:60]} is called closed ({p['law']}), but this text is not in CLOSED_FORMS")
            elif data['laws'][p['law']]['by'].startswith('checked') and package_of(name) not in CHECKED_IN.get(p['law'], ()):
                errors.append(f"{name}: premise {p['name']} is called checked ({p['law']}), but CHECKED_IN names no command for {package_of(name)}")
            elif p['law'] == 'gives' and not p['in']:
                errors.append(f"{name}: premise {p['name']} : {p['type'][:60]} is not part of a result")
            elif p['in'] != ONLY_IN.get((p['law'], p['type']), p['in']):
                errors.append(f"{name}: premise {p['name']} : {p['type'][:60]} is closed only inside {ONLY_IN[p['law'], p['type']]}")
            elif p['in'] in BUNDLES and data['laws'][p['law']]['by'] in CLOSED:
                errors.append(f"{name}: premise {p['name']} : {p['type'][:60]} is a field of {p['in']}, which the theorem assumes; it cannot be closed")
            if p.get('law') == 'fuel' and p['type'] in FUEL_OF_ONE_RUN and (name in general or not re.search(r'\bexec(Fn|BlockBy)\b', t['gives'])):
                errors.append(f"{name}: the bound {p['type']} is one for a single run: not for a general theorem, nor for one that gives no run")
    for name, law in data['laws'].items():
        if law['by'] not in GIVERS:
            errors.append(f"law {name}: unknown giver {law['by']}")
        checker = law.get('checker')
        if law['by'].startswith('checked') != bool(checker):
            errors.append(f'law {name}: a checker is named exactly when the premise is checked')
        if checker and len(Source.of(root / checker['file']).find(checker['symbol'])) != 1:
            errors.append(f"law {name}: no unique checker {checker['symbol']} in {checker['file']}")
    ids = [e['id'] for e in data['edges']]
    if len(set(ids)) != len(ids):
        errors.append('two edges have the same id')
    for edge in data['edges']:
        check_edge(root, data, edge, errors)
        for before in edge['after']:
            if before not in ids:
                errors.append(f"edge {edge['id']}: unknown predecessor {before}")
    used = {r['name'] for e in data['edges'] for r in e.get('theorems', [])}
    errors += [f'{name}: in the table, but on no edge' for name in data['theorems'] if name not in used]
    used_laws = {p['law'] for t in data['theorems'].values() for p in t['premises']}
    errors += [f'law {name}: no theorem has it' for name in data['laws'] if name not in used_laws]
    for route in data['routes']:
        if not any(route in e['routes'] for e in data['edges']):
            errors.append(f'route {route}: no edge')
    for key, names in data['report_contracts'].items():
        edge = next((e for e in data['edges'] if e['id'] == key), None)
        cited = {r['name'] for r in edge.get('theorems', [])} if edge else set()
        errors += [f'report contract {key}: {n} is not on that edge' for n in names if n not in cited]
    for row in data['trust']:
        for key in ('id', 'statement', 'where', 'if_false', 'today', 'close', 'effort'):
            if not row.get(key):
                errors.append(f"trust row {row.get('id')}: {key} is empty")
        for e in row.get('edges', []):
            if e not in ids:
                errors.append(f"trust row {row.get('id')}: unknown edge {e}")
    covered = {law for row in data['trust'] for law in row.get('laws', [])}
    errors += [f'trust table: unknown law {law}' for law in covered if law not in data['laws']]
    errors += [f'trust table: no row for law {n}' for n, law in data['laws'].items()
               if law['by'] in ('runtime law', 'nobody') and n not in covered]
    with_rows = {e for row in data['trust'] for e in row.get('edges', [])}
    errors += [f"trust table: no row for the {e['class']} edge {e['id']}" for e in data['edges']
               if e['class'] in ('trusted', 'tested') and e['id'] not in with_rows]
    errors += ownership_errors(root)
    errors += runtime_laws_errors(root, data)
    errors += levels.check(root, data, runtime_laws_module().load()['rows'], Source, measured)
    if not errors:
        page = root / PAGE
        if not page.is_file() or page.read_text(encoding='utf-8') != render(data, measured):
            errors.append(f'{PAGE} is not what map.json gives with levels.json; run proof_map.py --write')
    return errors


# ---- the page

table = levels.table
PROOFS = 'LeanNative/Proofs/'
# Said once for the page, not at each theorem.
ELSEWHERE = '`AxiomAudit` covers the main package only; `--check-premises --package {}` looks at its axioms.'


def difference(has: list[str], before: dict[str, list[str]], shown) -> str:
    """The open premises of a theorem: all, or what it has more and less than an earlier one, if that is shorter."""
    best = ', '.join(map(shown, has))
    short, text = len(has), f'Open premises: {best}.'
    for name, old in before.items():
        more, less = [x for x in has if x not in old], [x for x in old if x not in has]
        if len(more) + len(less) + 3 < short:
            short = len(more) + len(less) + 3
            text = f'Open premises: those of `{name}`' + (', and ' + ', '.join(map(shown, more)) if more else '') + \
                (', without ' + ', '.join(less) if less else '') + '.'
    return text


def render(data: dict, measured: dict) -> str:
    laws, theorems = data['laws'], data['theorems']
    out = ['# Map of proof continuity', '',
           '<!-- Made by verification/continuity/proof_map.py --write from map.json and levels.json. -->', '',
           'From a Lean declaration to the bytes that run. This page is generated: change '
           '`verification/continuity/map.json`, then run `python3 -I verification/continuity/proof_map.py --write`.', '']
    out += [line for line in data['intro']] + ['']
    register = {runtime_laws_module().short(r['law']).split('.')[0] for r in runtime_laws_module().load()['rows']}
    out += levels.categories() + levels.coverage(data, measured, {e['id']: open_premises(data, e) for e in data['edges']}) + levels.violations(data) + levels.unsupported(data)
    out += ['## Who gives a premise', '']
    out += [f'- **{k}**: {v}.' for k, v in GIVERS.items()] + ['']
    out += ['## Routes', '']
    out += table(['Route', 'How to get it', 'CI', 'Edges in order'],
                 [[f"`{k}`: {r['title']}", r['how'], r['ci'],
                   ', '.join(f"[{e['id']}](#{e['id']})" for e in data['edges'] if k in e['routes'])]
                  for k, r in data['routes'].items()])
    out += ['## Edges', '']
    rows = []
    for e in data['edges']:
        left = open_premises(data, e)
        count = {g: sum(laws[x]['by'] == g for x in left) for g in GIVERS}
        rows.append([f"[{e['id']}](#{e['id']})", f"{e['from']} → {e['to']}", f"**{e['class']}**",
                     '; '.join([f'{n} {g}' for g, n in count.items() if n] +
                               ['none; one assumption beside the theorems'] * bool(e['class'] == 'conditionally proved' and e.get('assumes')))
                     or '-'])
    out += table(['Edge', 'From → to', 'Class', 'Open premises of its general theorems'], rows)
    out += [f'Below, a path of a theorem without a folder of the repository at its front starts at `{PROOFS}`. Each theorem has the names of its open '
            'premises, also as a difference to another one of the edge; `map.json` has their text. Tests run in CI unless the page says otherwise. `AxiomAudit` covers the main package only: a theorem in a file of '
            '`verification/` is not in it, and `--check-premises --package` looks at its axioms.', '']
    for e in data['edges']:
        out += [f"### {e['id']}", '', f"{e['from']} → {e['to']}. **{e['class']}**. Routes: {', '.join(f'`{r}`' for r in e['routes'])}.", '']
        out += ['Done by:']
        for s in e['steps']:
            by = s.get('called_from')
            out.append(f"- `{s['symbol']}` in `{s['file']}`" + (f", called from `{by['symbol']}`" if by else '')
                       + (f": {s['note']}" if s.get('note') else ''))
        out.append('')
        if e.get('assumes'):
            out += [f"Assumed: {e['assumes']}", '']
        if e.get('checkers'):
            out += ['Checked by:']
            out += [f"- `{c['symbol']}` in `{c['file']}`, {c['when']}. Checker proved: {c['proved']}" for c in e['checkers']]
            out.append('')
        if e.get('theorems'):
            out += ['Theorems:']
            groups: dict[tuple, list[str]] = {}
            met: set[str] = set()
            before: dict[str, list[str]] = {}
            for r in e['theorems']:
                t = theorems[r['name']]
                has = [x for x in dict.fromkeys(p['law'] for p in t['premises']) if laws[x]['by'] not in CLOSED]
                # A name is a link where the edge has it first.
                tail = ' ' + difference(has, before, lambda x: x if x in met else f'[{x}](#law-{x})') if has else ' No open premise.'
                met |= set(has)
                before[r['name'].split('.')[-1]] = has
                tail += f" Not in AxiomAudit: {t['not_audited']}" if t.get('not_audited', usual := ELSEWHERE.format(t['package'])) != usual else ''
                groups.setdefault((r['role'], t['file'], r.get('note', ''), tail), []).append(r['name'].split('.')[-1])
            for (role, file, note, tail), names in groups.items():
                out.append(f"- {role}, `{file.removeprefix(PROOFS)}`: " + ', '.join(f'`{n}`' for n in names) + '.' + (f' {note}' if note else '') + tail)
            out.append('')
        if e.get('not_covered'):
            out += ['Not covered:'] + [f'- {x}' for x in e['not_covered']] + ['']
        if e.get('tests'):
            out += ['Tests: ' + '; '.join(f"`{t['file']}`" + ('' if t['ci'] else ' (not in CI)') +
                                          (f" {t['what']}" if t.get('what') else '') for t in e['tests']) + '.', '']
    out += ['## Premises', '',
            'Every hypothesis of every theorem above belongs to one of these. The exact Lean text of each is in '
            '`map.json`; `--check-premises` compares it with the compiled theorem.', '']
    for g in GIVERS:
        out += [f'### Given by: {g}', '']
        rows = []
        for name, law in laws.items():
            if law['by'] != g:
                continue
            uses = [e['id'] for e in data['edges']
                    if any(p['law'] == name for r in e.get('theorems', []) for p in theorems[r['name']]['premises'])]
            c = law.get('checker')
            rows.append([f'<a id="law-{name}"></a>{name}', law['states'] + (f" Checker: `{c['symbol']}` in `{c['file']}`; "
                         f"proved: {c['proved']}" if c else ''), ', '.join(uses)])
        out += table(['Name', 'Statement', 'Edges'], rows)
    out += ['## Definitions that describe a result', '',
            'The premise check does not count what stands inside these definitions as an assumption, because they say '
            'what a theorem gives. The text of each definition is in `map.json` and is compared. A definition that this '
            'text uses is not followed.', '']
    out += [f"- `{k}`: {v['says']}" for k, v in data['result_shapes'].items()] + ['']
    if data['trust']:
        out += ['## Assumptions, and what would remove them', '',
                'If false: what can go wrong for a user. Effort: S is a change in one place with the theorem at hand, M needs a '
                'new theorem or checker over existing definitions, L needs a new semantics or a new proof of outside code. '
                'These are sizes, not times.', '']
        out += table(['Assumption', 'Where used', 'If false', 'Support today', 'Cheapest next step', 'Effort'],
                     [[f"<a id=\"trust-{r['id']}\"></a>**{r['id']}**: {r['statement']}", r['where'], r['if_false'], r['today'], r['close'], r['effort']]
                      for r in data['trust']])
    out += ['## Where a document says something else than the code', '']
    out += table(['Document', 'It says', 'The code or theorem gives'],
                 [[f"`{r['where']}`", r['says'], r['gives']] for r in data['overclaims']])
    out += [''] + levels.appendix(data, measured)
    return '\n'.join(out).rstrip('\n') + '\n'


# ---- the hypotheses, read by Lean

LEAN = r'''import Lean
IMPORTS
open Lean Meta

def roots : List Name := [ROOTS]
def shapes : List Name := [SHAPES]
def bundles : List Name := [BUNDLES]
def carriers : List Name := [CARRIERS]

/-- Declared in a module whose first name component is one of `roots`. The namespace does not decide this:
the thread proofs are in the namespace `ThreadRules`. -/
def ofProject (n : Name) : MetaM Bool := do
  let env ← getEnv
  let some i := env.getModuleIdxFor? n | return false
  return roots.contains env.header.moduleNames[i.toNat]!.getRoot

/-- A structure of the project that is not a proposition but has a law among its fields, or a type of `carriers`. -/
def carriesLaw (type : Expr) : MetaM Bool := do
  let .const n us := (← whnfR type).getAppFn | return false
  if carriers.contains n then return true
  unless (← ofProject n) && isStructure (← getEnv) n do return false
  let ctor := getStructureCtor (← getEnv) n
  forallTelescopeReducing (ctor.type.instantiateLevelParams ctor.levelParams us) fun xs _ =>
    (xs.extract ctor.numParams xs.size).anyM fun x => do isProp (← inferType x)

def text (e : Expr) : MetaM String := do
  let s := (← ppExpr e).pretty (width := 1000000)
  return " ".intercalate ((s.splitOn "\n").map (fun l => l.trimAscii.toString))

/-- The whole statement with every type written out, also of the arguments that are not assumptions: a theorem with
one more argument `(x : Empty)` has the same premises and gives the same. Nothing is cut (`⋯`). -/
def whole (e : Expr) : MetaM String :=
  withOptions (fun o => ((o.set `pp.all true).set `pp.deepTerms true).set `pp.maxSteps (100000000 : Nat)) do
    let s ← text e
    if s.contains '⋯' then throwError "a statement is cut in print" else return s

/-- What `f` finds in the parts of `e`, each once. -/
partial def parts [BEq α] (f : Expr → Option α) (e : Expr) (seen : Array α := #[]) : Array α :=
  match (e.find? fun x => (f x).any (!seen.contains ·)).bind f with
  | some a => parts f e (seen.push a)
  | none => seen

/-- The constants in `e`. A primitive projection counts as the function of that field. -/
def named (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let fields := parts (e := e) fun
    | .proj s i _ => if isStructure env s then some (s, i) else none
    | _ => none
  return e.getUsedConstants ++ fields.filterMap fun (s, i) => (getStructureFields env s)[i]?.map (s ++ ·)

/-- A type with a field of the type `state`, such as the results of a call with the memory after it. -/
def carries (type state : Expr) : MetaM Bool := do
  let type ← whnf type
  let .const s us := type.getAppFn | return false
  unless isStructure (← getEnv) s do return false
  let c := getStructureCtor (← getEnv) s
  let t ← instantiateForall (c.type.instantiateLevelParams c.levelParams us) (type.getAppArgs.extract 0 c.numParams)
  forallTelescope t fun xs _ => xs.anyM fun x => do isDefEq (← inferType x) state

/-- The one rule for the form of outside functions. A type is read with all its arguments, also those that a definition hides or that are
written out. The answer has each argument at which the form begins: a name, or the pointer of a closure, then values, then a state. The
second part says that the end has the form too: a condition on the results (`Prop`, and the last argument is a function), or an
`Option` of results that hold a state. A proof has no such place. -/
def places (type : Expr) : MetaM (Array (Nat × Bool)) :=
  forallTelescopeReducing type fun xs b => do
    if ← isProp b then return #[]
    let mut out := #[]
    for i in [0:xs.size - 2] do
      unless (← whnf (← inferType xs[i+1]!)).isAppOf ``List do continue
      let last ← inferType xs.back!
      let full ← if b.isProp then pure (← whnf last).isForall else do
        let b ← whnf b
        if b.isAppOf ``Option && xs.size == i + 3 then carries b.appArg! last else pure false
      out := out.push (i, full)
    return out

/-- What is decided already, for types and for constants. -/
structure Settled where
  types : IO.Ref (Std.HashMap Expr Bool)
  constants : IO.Ref (Std.HashMap Name Bool)

def Settled.new : IO Settled := return ⟨← IO.mkRef {}, ← IO.mkRef {}⟩

/-- Outside functions, a function that gives them, or data that holds them in an argument of a constructor, at any depth and with the
parameters of the type put in: a program, or a pair with a program. -/
partial def Settled.holds (settled : Settled) (type : Expr) : MetaM Bool := do
  let seen ← IO.mkRef ({} : Std.HashSet Expr)
  let r ← go seen type
  unless r do for t in ← seen.get do unless t.hasFVar do settled.types.modify (·.insert t false)
  return r
where go (seen : IO.Ref (Std.HashSet Expr)) (type : Expr) : MetaM Bool := do
  if let some r := (← settled.types.get)[type]? then return r
  if (← seen.get).contains type then return false
  seen.modify (·.insert type)
  let r ← if (← places type).any fun (i, full) => i == 0 || full then pure true else
    forallTelescopeReducing type fun _ b => do
      if b.isSort then return false
      if ← isProp b then return false
      let b ← whnf b
      let .const s us := b.getAppFn | return false
      let some (.inductInfo i) := (← getEnv).find? s | return false
      -- What the constructors take depends on the parameters alone. A type that holds itself at another index, or as what a function
      -- gives, is a new type at each step (the index or the domain is a new variable), but the family is the same.
      let params := b.getAppArgs.extract 0 i.numParams
      let family := mkAppN b.getAppFn params
      unless family == type do
        if (← seen.get).contains family then return false
        seen.modify (·.insert family)
      i.ctors.anyM fun c => do
        let c ← getConstInfo c
        let t ← instantiateForall (c.type.instantiateLevelParams c.levelParams us) params
        forallTelescope t fun xs _ => xs.anyM fun x => do go seen (← inferType x)
  if r then settled.types.modify (·.insert type true)
  return r

/-- What Lean makes for a declaration: a case split, or a part of its body. The declaration itself is looked at. -/
def helper (n : Name) : MetaM Bool := do
  let env ← getEnv
  return isRecCore env n || isAuxRecursor env n || isNoConfusion env n || (← isMatcher n) || n.isInternalDetail && env.contains n.getPrefix

/-- A constant that gives outside functions, or data that holds them. By the whole type, and by the type that is written behind the
arguments: if that is the name of a type of functions, the end does not have to have the form. -/
def Settled.gives (settled : Settled) (n : Name) : MetaM Bool := do
  if ← helper n then return false
  let type := (← getConstInfo n).type
  if (← places type).any (·.2) then return true
  if ← forallTelescopeReducing type fun _ b => pure !b.isSort <&&> settled.holds b then return true
  forallTelescope type fun xs b => do
    let b ← match (← getEnv).getProjectionFnInfo? n with
      | some p => inferType (mkAppN (mkConst n ((← getConstInfo n).levelParams.map .param)) (xs.extract 0 (p.numParams + 1)))
      | none => pure b
    forallTelescopeReducing b fun _ r => pure !r.isProp <&&> return (← places b).any (·.1 == 0)

/-- A constant that speaks about outside functions: it gives them, or it takes them as an argument, alone or in data. The function of a
field that is data counts only by what it gives. -/
def Settled.speaks (settled : Settled) (n : Name) : MetaM Bool := do
  if let some r := (← settled.constants.get)[n]? then return r
  let r ← if ← helper n then pure false else if ← settled.gives n then pure true else
    forallTelescopeReducing (← getConstInfo n).type fun xs b => do
      if ← isProp b then return false
      if !b.isSort && ((← getEnv).getProjectionFnInfo? n).isSome then return false
      xs.anyM fun x => do settled.holds (← inferType x)
  settled.constants.modify (·.insert n r)
  return r

/-- `e` with the value of each local definition (`let`) in its place. -/
def withoutLets (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    if let .letE _ _ v b _ := e then return .visit (b.instantiate1 v)
    let .fvar x := e.getAppFn | return .continue
    let some v ← x.getValue? | return .continue
    return .visit (v.beta e.getAppArgs))

/-- An assumption: as the map has it, its place, the constants in it, and whether it speaks about outside functions itself: it applies
them (a variable, the field of a program, or a definition that gives them), or it has them, alone or in data, as an argument of something
that is neither a predicate of the project on them nor gives them again, such as `=`. -/
structure Found where
  row : Json
  place : Name
  names : Array Name
  direct : Bool

/-- What the walk finds, and what it has decided on the way. -/
structure Finds where
  found : IO.Ref (Array Found)
  settled : Settled

def Finds.new (settled : Settled) : IO Finds := return ⟨← IO.mkRef #[], settled⟩

def assumption (site : String) (name : Name) (type : Expr) (out : Finds) : MetaM Unit := do
  let name := name.eraseMacroScopes
  let direct ← IO.mkRef false
  let env ← getEnv
  let full ← withoutLets type
  Meta.forEachExpr full fun e => do
    let .app f a := e | return
    if ← direct.get then return
    let head := f.getAppFn
    let field := head.constName?.bind env.getProjectionFnInfo?
    let here ← match head.constName? with
      | some n => ofProject n <&&> pure !(env.find? n matches some (.inductInfo _)) <&&> pure (field.all (·.numParams < f.getAppNumArgs))
      | none => pure (head.isFVar || head.isProj)
    if here then
      let at' ← places (← inferType f)
      let at0 := at'.filter (·.1 == 0)
      let written ← match head.constName? with
        | some n => if field.isSome then pure true else forallTelescope (← getConstInfo n).type fun xs b => do
            if xs.size > f.getAppNumArgs then return false
            forallTelescopeReducing b fun _ r => return !r.isProp
        | none => pure true
      if at0.any (·.2) && !at'.any (fun (i, full) => i > 0 && full) || written && !at0.isEmpty then direct.set true
    if ← out.settled.holds (← inferType a) then
      let named ← match head.constName? with
        | some n => ofProject n <&&> (pure field.isSome <||> out.settled.gives n <||> (out.settled.speaks n <&&>
            forallTelescopeReducing (← getConstInfo n).type fun _ b => pure b.isSort))
        | none => pure false
      unless named do direct.set true
  let row := Json.mkObj [("name", toString name), ("type", ← text type), ("in", site)]
  let found : Found := ⟨row, site.toName ++ name, ← named full, ← direct.get⟩
  out.found.modify (·.push found)

/-- The fields of a structure in `bundles`, each as an assumption. -/
def fields (type : Expr) (out : Finds) : MetaM Unit := do
  let n := type.getAppFn.constName!
  let ctor := getStructureCtor (← getEnv) n
  let t ← instantiateForall (ctor.type.instantiateLevelParams ctor.levelParams type.getAppFn.constLevels!)
    (type.getAppArgs.extract 0 ctor.numParams)
  forallTelescope t fun xs _ => do
    for x in xs do
      let ty ← inferType x
      unless ← isProp ty do throwError "{n} has a field that is no assumption"
      assumption (toString n) (← x.fvarId!.getUserName) ty out

/-- Every assumption on the way to what the statement gives: in front of it, inside it, and inside each
definition of the project that it uses for what it gives. A name in `shapes` is not entered. `out` gets the assumptions,
`data` the types of all other arguments, `outside` what the walk does
not enter: no module of `roots` declares it, or it is neither a definition nor a structure. -/
partial def walk (site : String) (seen : List Name) (e : Expr) (out : Finds)
    (data outside : IO.Ref (Array String)) : MetaM Unit := do
  let skipped (n : String) : MetaM Unit := outside.modify fun d => if d.contains n then d else d.push n
  let e := e.consumeMData
  match e with
  | .forallE .. =>
    forallBoundedTelescope e (some 1) fun xs body => do
      let x := xs[0]!
      let type ← inferType x
      if (← isProp type) || (← carriesLaw type) then
        let bundle ← whnfR type
        if bundles.any bundle.isAppOf then fields bundle out
        else assumption site (← x.fvarId!.getUserName) type out
      else
        let t ← text type
        data.modify fun d => if d.contains t then d else d.push t
      walk site seen body out data outside
  | .letE n t v b _ => withLetDecl n t v fun x => walk site seen (b.instantiate1 x) out data outside
  | .proj .. | .mvar .. => return
  | _ =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if let .fvar x := f then
      if let some v ← x.getValue? then walk site seen (v.beta args) out data outside
      return
    if f.isLambda then return ← walk site seen e.headBeta out data outside
    match f.constName? with
    | some ``And | some ``Or => for a in args do walk site seen a out data outside
    | some ``Iff => for a in args do walk site seen a out data outside
    | some ``Exists => lambdaBoundedTelescope args[1]! 1 fun _ b => walk site seen b out data outside
    | some n =>
      unless ← ofProject n do
        return ← skipped (toString n)
      if shapes.contains n then return
      if seen.contains n then return
      match (← getEnv).find? n with
      | some (.defnInfo _) =>
        if let some e' ← unfoldDefinition? e then walk (toString n) (n :: seen) e' out data outside
      | some (.inductInfo i) =>
        if isStructure (← getEnv) n then
          let c := getStructureCtor (← getEnv) n
          let t ← instantiateForall (c.type.instantiateLevelParams c.levelParams f.constLevels!)
            (args.extract 0 i.numParams)
          forallTelescope t fun xs _ => do for x in xs do
            let ty ← inferType x
            if ← isProp ty then walk (toString n) (n :: seen) ty out data outside
        else skipped (toString n)
      | _ => skipped (toString n)
    | none => return

def row (settled : Settled) (kind : String) (s : String) : MetaM Unit := do
  let some c := (← getEnv).find? s.toName | IO.println (Json.mkObj [("name", s), ("kind", "missing")]).compress
  if kind == "shape" then
    let body ← match c with
      | .defnInfo d => text d.value
      | .inductInfo _ => text (getStructureCtor (← getEnv) s.toName).type
      | _ => return
    IO.println (Json.mkObj [("name", s), ("kind", "shape"), ("is", body)]).compress
  else
    let out ← Finds.new settled
    let data ← IO.mkRef #[]
    let outside ← IO.mkRef #[]
    walk "" [] c.type out data outside
    let some i := (← getEnv).getModuleIdxFor? s.toName | throwError "{s} stands in no module"
    IO.println (Json.mkObj [("name", s), ("kind", if c.isTheorem then "theorem" else "other"),
      ("axioms", toJson ((← collectAxioms s.toName).map toString)),
      ("module", toString (← getEnv).header.moduleNames[i.toNat]!),
      ("premises", .arr ((← out.found.get).map (·.row))), ("data", toJson (← data.get)),
      ("outside", toJson (← outside.get)), ("gives", ← forallTelescope c.type fun _ b => text b),
      ("whole", s!"{c.levelParams} {← whole c.type}")]).compress

run_meta do
  let settled ← Settled.new
  for s in [THEOREMS] do row settled "theorem" s
  for s in [SHAPE_ROWS] do row settled "shape" s
'''


def read_premises(root: Path, package: dict, theorems: list[str], shapes: list[str]) -> dict[str, dict]:
    strings = lambda xs: ', '.join(json.dumps(x, ensure_ascii=False) for x in xs)
    names = lambda xs: ', '.join('`' + x for x in xs)
    lean = LEAN + (runtime_laws_module().lean() if package is PACKAGES['main'] else '')
    source = (lean.replace('IMPORTS', '\n'.join('import ' + m for m in package['imports']))
              .replace('[ROOTS]', f"[{names(package['roots'])}]").replace('[SHAPES]', f'[{names(shapes)}]')
              .replace('[BUNDLES]', f'[{names(BUNDLES)}]')
              .replace('[CARRIERS]', f'[{names(sorted(CARRIERS))}]')
              .replace('[THEOREMS]', f'[{strings(theorems)}]').replace('[SHAPE_ROWS]', f'[{strings(shapes)}]'))
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / 'Premises.lean'
        file.write_text(source, encoding='utf-8')
        run = subprocess.run(['lake', 'env', 'lean', str(file)], cwd=root / package['dir'], capture_output=True, text=True,
                             env={**os.environ, 'SANDBOXED_ALLOW_RAW_LAKE': '1'})
    if run.returncode != 0:
        raise MapError(f"Lean cannot read the theorems of {package['dir']} (is it built?):\n{run.stdout[-2000:]}{run.stderr[-2000:]}")
    rows = [json.loads(line) for line in run.stdout.splitlines() if line.startswith('{')]
    return {r['name']: r for r in rows}


def bare(premises: list[dict]) -> list[tuple[str, str, str]]:
    return [(p['name'], p['in'], p['type']) for p in premises]


def digest(statement: str) -> str:
    return hashlib.sha256(statement.encode()).hexdigest()


def compare(data: dict, package: str, rows: dict[str, dict]) -> list[str]:
    errors = []

    def same(name: str, mine: list[dict], theirs: list[dict]):
        a, b = bare(mine), bare(theirs)
        if a == b:
            return
        where = lambda p: f"`{p[0]} : {p[2]}`" + (f' inside {p[1]}' if p[1] else '')
        errors.extend(f'{name}: the map forgets the premise {where(p)}' for p in b if b.count(p) > a.count(p))
        errors.extend(f'{name}: the theorem does not have the premise {where(p)}' for p in a if a.count(p) > b.count(p))
        if sorted(a) == sorted(b):
            errors.append(f'{name}: the premises stand in another order')

    for name, t in data['theorems'].items():
        if package_of(name) != package:
            continue
        row = rows.get(lean_name(name))
        if row is None or row['kind'] != 'theorem':
            errors.append(f"{name}: Lean finds no theorem of this name ({row['kind'] if row else 'no answer'})")
            continue
        same(name, t['premises'], row['premises'])
        if not t['file'].endswith('/' + row['module'].replace('.', '/') + '.lean') and t['file'] != row['module'].replace('.', '/') + '.lean':
            errors.append(f"{name}: Lean has it from the module {row['module']}, not from {t['file']}")
        errors.extend(f'{name}: an argument has the type {x}, which is not in DATA_TYPES; it may hold an assumption'
                      for x in row['data'] if x not in DATA_TYPES)
        errors.extend(f'{name}: what it gives uses {x}, into which the walk does not look and which is not in OUTSIDE' for x in row['outside'] if x not in OUTSIDE)
        errors.extend(f'{name}: depends on the axiom {a}' for a in row['axioms'] if a not in AXIOMS)
        if t['gives'] != row['gives']:
            errors.append(f'{name}: the theorem gives something else than the map says:\n  {row["gives"]}')
        if t['statement'] != digest(row['whole']):
            errors.append(f"{name}: the statement is not the one in the map; read it again, then set `statement` to {digest(row['whole'])}")
    for name in sorted(RESULT_SHAPES):
        if package_of(name) != package:
            continue
        s = data['result_shapes'].get(name)
        row = rows.get(lean_name(name))
        if row is None or row['kind'] != 'shape':
            errors.append(f'{name}: Lean finds no definition of this name')
        elif s is None or s['is'] != row['is']:
            errors.append(f'{name}: the definition is not the one in the map:\n  {row["is"]}')
    return errors


def of_package(data: dict, package: str) -> tuple[list[str], list[str]]:
    return ([lean_name(n) for n in data['theorems'] if package_of(n) == package],
            [lean_name(n) for n in sorted(RESULT_SHAPES) if package_of(n) == package])


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    what = parser.add_mutually_exclusive_group(required=True)
    what.add_argument('--check', action='store_true')
    what.add_argument('--check-premises', action='store_true')
    what.add_argument('--write', action='store_true')
    what.add_argument('--write-uses', action='store_true')
    parser.add_argument('--package', action='append', help='with --check-premises: only this package (default: main)')
    args = parser.parse_args(argv)
    try:
        data = load()
        if args.write or args.write_uses:
            laws = runtime_laws_module()
            register = laws.load()
            if args.write_uses:
                found = laws.uses(read_premises(ROOT, PACKAGES['main'], *of_package(data, 'main'))[laws.ANSWER])
                for r in register['rows']:
                    r.update(found.get(r['law'], {}))
                laws.TABLE.write_text(laws.dump(register), encoding='utf-8')
            (ROOT / PAGE).write_text(render(data, levels.load()), encoding='utf-8')
            (ROOT / laws.PAGE).write_text(laws.page(register), encoding='utf-8')
            print(f'wrote {PAGE} and {laws.PAGE}')
            return 0
        if args.check:
            measured = levels.load()
            errors = check(ROOT, data, measured)
            if (old := levels.changed_since(ROOT, measured)):
                print(f"proof map: warning: changed since levels.json was measured: {', '.join(old)}", file=sys.stderr)
            done = f"{len(data['edges'])} edges, {len(data['theorems'])} theorems"
        else:
            errors, count = [], 0
            for package in args.package or ['main']:
                if package not in PACKAGES:
                    raise MapError(f'unknown package {package}')
                theorems, shapes = of_package(data, package)
                rows = read_premises(ROOT, PACKAGES[package], theorems, shapes)
                errors += compare(data, package, rows)
                if package == 'main':
                    laws = runtime_laws_module()
                    errors += [f'runtime laws: {e}' for e in laws.compare(laws.load(), rows.get(laws.ANSWER))]
                count += sum(len(t['premises']) for n, t in data['theorems'].items() if package_of(n) == package)
            done = f"{count} premises, packages {', '.join(args.package or ['main'])}"
    except MapError as e:
        errors, done = [str(e)], ''
    for e in errors:
        print(f'proof map: {e}', file=sys.stderr)
    print(f'proof map: FAIL, {len(errors)} errors' if errors else f'proof map: PASS ({done})')
    return 1 if errors else 0


if __name__ == '__main__':
    sys.exit(main())
