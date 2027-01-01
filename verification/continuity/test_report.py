import contextlib
import copy
import hashlib
import importlib.util
import io
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock
from unittest.mock import patch

import proof_map
import report
import trusted_size


def sample_valid_l4_receipt():
    h = 'a' * 64
    return {
        'schema': 'continuity.artifact.v1',
        'source_inventory': report.TREE,
        'program_sha256': report.PROGRAM,
        'fixture_path': report.SIP,
        'root_symbol': 'l_sipRoundV1',
        'helper_symbol': 'l_rotl64Sip',
        'mode': 'hybrid',
        'opt': '-O3',
        'lto': 'off',
        'backend_receipt_is_proof': False,
        'slice_level': 'L4',
        'toolchain': {
            'host_os': 'Linux',
            'host_arch': 'x86_64',
            'target_triple': 'x86_64-unknown-linux-gnu',
            'clang_version': 'clang version 23.1.1',
            'clang_binary_sha256': h,
            'clang_entrypoint_sha256': h,
            'lean_h_sha256': h,
            'libleanshared_so_sha256': h,
            'lean_native_rt_c_sha256': h,
            'lean_native_bin_sha256': h,
        },
        'artifacts': {
            'program_sha256': report.PROGRAM,
            'stock_c_sha256': h,
            'lean_native_rt_bc_sha256': h,
            'lnir_ll_sha256': h,
            'stock_o_sha256': h,
            'lnir_o_sha256': h,
            'elf_sha256': h,
        },
        'abi_checks': {
            'stock_c_overridden_defs_remaining': 0,
            'c_abi_prototypes_verified': ['l_rotl64Sip', 'l_sipRoundV0', 'l_sipRoundV1'],
            'llvm_ir_call_site_ext_attr_safe': True,
        },
        'elf_checks': {
            'link_plan': report.link_plan(has_native=True, stock_main=True),
            'compiled_native_count': 13,
            'global_symbol_overlap': [],
            'lean_main_to_sipRoundV1_relocs': [('R_X86_64_PLT32', 'l_sipRoundV1-0x4')],
            'elf_sipRoundV1_vma': '0x31f0',
            'elf_rotl64Sip_vma': '0x2580',
            'sipRoundV1_text_bytes_hex': report.X86_SIP_ROUND_V1_HEX,
            'rotl64Sip_text_bytes_hex': report.X86_ROTL64_SIP_HEX,
            'sipRoundV1_reloc_count': 0,
            'rotl64Sip_reloc_count': 0,
            'sipRoundV0_text_bytes_hex': report.X86_SIP_ROUND_V0_HEX,
            'rotl32Chacha_text_bytes_hex': report.X86_ROTL32_CHACHA_HEX,
            'sipRoundV0_reloc_count': 0,
            'rotl32Chacha_reloc_count': 0,
            'lean_main_call_rel32_resolved': True,
        },
        'execution_checks': {
            'pinned_vectors': [
                {'x': 1, 'y': 2, 'out': 15032795139},
                {'x': 18446744073709551615, 'y': 1, 'out': 1073750016},
            ],
            'property_vector_count': 39,
            'out_of_range_rejected': True,
        },
        'negative_controls': {
            'swapped_provider_rejected': True,
            'rot18_binary_mutant_live_output': 8590737411,
            'rot18_binary_mutant_rejected_by_byte_gate': True,
            'rot18_binary_mutant_rejected_by_vector_gate': True,
            'unstripped_stock_c_rejected': True,
        },
        'residual_tcb': ['frontend', 'kernel', 'runtime', 'toolchain', 'host'],
    }


class ContinuityTests(unittest.TestCase):
    def test_receipt_is_not_proof(self):
        # The hybrid driver marks retained declarations proved := true for roundtrip eligibility;
        # offline report() must never treat BackendReceipt as an ELF certificate.
        self.assertIn('proved := true', (report.ROOT / 'LeanNative/Driver/BuildExe.lean').read_text())
        data = report.report()
        self.assertEqual(data['schema'], 'continuity.v3')
        for k in ('front', 'lcnf', 'stock', 'object', 'link', 'run'):
            self.assertEqual(data['boundaries'][k]['slice_level'], 'L0')
            self.assertFalse(data['boundaries'][k]['observed'])
        self.assertFalse(data['artifacts'])
        with self.assertRaises(ValueError):
            report.verify_artifact_receipt({'backend': 'hybrid', 'proved_decls': ['l_sipRoundV1']})
        check = subprocess.run([sys.executable, report.__file__, '--require-certified'], capture_output=True)
        self.assertNotEqual(check.returncode, 0)
        self.assertIn(b'no certified production path', check.stderr)

    def test_l3_lnir0_chain_and_axiom_audit_enforced(self):
        data = report.report()
        nodes = data['boundaries']
        self.assertEqual(nodes['ingest']['slice_level'], 'L1')
        self.assertEqual(nodes['heap']['slice_level'], 'L2')
        self.assertTrue(nodes['heap']['slice_proofs'])
        for thm in nodes['heap']['slice_proofs'] + nodes['heap']['related_contracts']:
            self.assertIn('axiom_audit', thm)
        for k in ('opt', 'cone', 'lower', 'attrs', 'print'):
            self.assertEqual(nodes[k]['slice_level'], 'L3')
            self.assertTrue(nodes[k]['slice_proofs'])
            for thm in nodes[k]['slice_proofs'] + nodes[k]['related_contracts']:
                self.assertIn('axiom_audit', thm)
        self.assertEqual([p['id'] for p in data['certified_paths']], ['lnir0_to_emitted_llvm_ir'])

        # Dropping a cited theorem from AxiomAudit.pureKernelTheorems must fail closed
        audited = report.load_pure_kernel_audit_set()
        self.assertIn('LeanNative.Proofs.Continuity.sipRoundV1_emitted_llvm_correct', audited)
        incomplete = audited - {'LeanNative.Proofs.Continuity.sipRoundV1_emitted_llvm_correct'}
        with patch.object(report, 'load_pure_kernel_audit_set', return_value=incomplete):
            with self.assertRaisesRegex(ValueError, 'not registered in AxiomAudit.pureKernelTheorems'):
                report.report()

    def test_every_reader_of_the_audit_list_sees_all_parts(self):
        repo = report.ROOT
        def load(path):
            spec = importlib.util.spec_from_file_location(Path(path).stem, repo / path)
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            return module
        cone, observatory = load('verification/continuity/hot_cone_coverage.py'), load('observatory/collect_observatory.py')
        evidence = load('verification/evidence_report.py')
        rel = 'LeanNative/Proofs/AxiomAudit.lean'
        text = (repo / rel).read_text(encoding='utf-8')
        every = re.findall(r"^  [\[,] ``([A-Za-z0-9_.']+)", text.split('def pureKernelTheoremsPart1', 1)[1].split('def pureKernelTheorems :', 1)[0], re.M)
        listed = lambda t: evidence.parse_theorems(t)[1]
        self.assertEqual(observatory.parse_pure_kernel_theorems(), every)
        self.assertEqual(report.load_pure_kernel_audit_set(), set(every))
        self.assertEqual(cone.audit_set(repo), set(every))
        self.assertEqual(sum(len(re.findall(evidence.ENTRY, line)) for line in listed(text)), len(every))
        # A part that is not appended would not be audited, so nobody may count it.
        for part in ('Part2', 'RuntimeLaws'):
            with self.subTest(part=part), tempfile.TemporaryDirectory() as tmp:
                appended = f' ++ pureKernelTheorems{part}'
                self.assertIn(appended, text)
                (Path(tmp) / rel).parent.mkdir(parents=True)
                (Path(tmp) / rel).write_text(text.replace(appended, ''), encoding='utf-8')
                self.assertIsNone(listed((Path(tmp) / rel).read_text(encoding='utf-8')))
                with patch.object(report, 'ROOT', Path(tmp)), patch.object(observatory, 'REPO_ROOT', Path(tmp)):
                    for read in (report.load_pure_kernel_audit_set, observatory.parse_pure_kernel_theorems, lambda: cone.audit_set(tmp)):
                        with self.assertRaisesRegex(ValueError, 'not the sum of its parts'):
                            read()

    def test_authenticated_l4_receipt_preserves_frontend_tcb_boundary(self):
        rec = sample_valid_l4_receipt()
        data = report.report(artifact_receipt=rec)
        nodes = data['boundaries']
        for k in ('front', 'lcnf'):
            self.assertEqual(nodes[k]['slice_level'], 'L0')
            self.assertFalse(nodes[k]['observed'])
        self.assertEqual(nodes['ingest']['slice_level'], 'L1')
        self.assertEqual(nodes['heap']['slice_level'], 'L2')
        for k in ('stock', 'object', 'link', 'run'):
            self.assertEqual(nodes[k]['slice_level'], 'L4')
            self.assertTrue(nodes[k]['observed'])
        self.assertEqual(
            [p['id'] for p in data['certified_paths']],
            ['lnir0_to_emitted_llvm_ir', 'lnir0_to_validated_x86_64_elf'],
        )
        # Claiming verified coverage on front or lcnf is always rejected
        for front_key in ('front', 'lcnf'):
            bad = copy.deepcopy(data)
            bad['boundaries'][front_key]['slice_level'] = 'L3'
            with self.assertRaisesRegex(ValueError, 'frontend TCB'):
                report.validate(bad)

        # Tampering with .text bytes or mutant dispatch output in receipt must fail closed
        bad_bytes = copy.deepcopy(rec)
        bad_bytes['elf_checks']['sipRoundV1_text_bytes_hex'] = 'c3'
        with self.assertRaises(ValueError):
            report.report(artifact_receipt=bad_bytes)

        bad_mut = copy.deepcopy(rec)
        bad_mut['negative_controls']['rot18_binary_mutant_live_output'] = 15032795139
        with self.assertRaises(ValueError):
            report.report(artifact_receipt=bad_mut)

        for reloc_key in ('sipRoundV0_reloc_count', 'rotl32Chacha_reloc_count'):
            bad_reloc = copy.deepcopy(rec)
            bad_reloc['elf_checks'][reloc_key] = 1
            with self.assertRaises(ValueError):
                report.report(artifact_receipt=bad_reloc)
            missing_reloc = copy.deepcopy(rec)
            del missing_reloc['elf_checks'][reloc_key]
            with self.assertRaises(ValueError):
                report.report(artifact_receipt=missing_reloc)

    def test_stale_tree_or_dirty_driver(self):
        real = report.git
        for operation in ['ls-tree', 'diff', 'ls-files']:
            def changed(cmd, *args):
                return b'changed' if cmd == operation else real(cmd, *args)
            with self.subTest(operation=operation), patch.object(report, 'git', changed):
                with self.assertRaises(ValueError):
                    report.report()

    def test_harness_has_exact_input_prefix(self):
        program = subprocess.check_output([sys.executable, '-B', report.ROOT / 'verification/continuity/slice.py'])
        self.assertTrue(program.startswith((report.ROOT / report.SIP).read_bytes()))
        self.assertEqual(hashlib.sha256(program).hexdigest(), report.report()['program_sha256'])

    def test_wrong_entry_rejected_by_inventory(self):
        with patch.object(report, 'HARNESS', report.HARNESS.replace(b'sipRoundV1', b'sipRoundV0')):
            with self.assertRaisesRegex(ValueError, 'changed harness'):
                report.report()

    def test_external_execution_inherits_both_link_inputs(self):
        nodes = report.report()['boundaries']
        self.assertIsNone(nodes['run']['implementation'])
        self.assertEqual(set(nodes['run']['trust_dependencies']), set(report.TRUST))
        self.assertTrue({'runtime', 'abi', 'toolchain'} <= set(nodes['stock']['trust_dependencies']))

    def test_every_dependency_required(self):
        data = report.report()
        for key, node in data['boundaries'].items():
            for parent in node['upstream']:
                with self.subTest(key=key, parent=parent), patch.dict(node, upstream=[
                        p for p in node['upstream'] if p != parent]):
                    with self.assertRaisesRegex(ValueError, 'changed production dependencies'):
                        report.validate(data)
        del data['boundaries']['stock']
        with self.assertRaises(ValueError):
            report.validate(data)

    def test_unauthenticated_promotion_rejected(self):
        data = report.report()
        for claim in [dict(slice_level='L4'), dict(observed=True), dict(discharged=['proved']), dict(risk='none')]:
            with self.subTest(claim=claim), patch.dict(data['boundaries']['object'], claim):
                with self.assertRaises(ValueError):
                    report.validate(data)
        data['certified_paths'].append({'id': 'forged', 'boundaries': ['opt']})
        with self.assertRaises(ValueError):
            report.validate(data)

    def test_link_variants_and_gap_ledger(self):
        out = report.report()
        plans = out['link_plans']
        self.assertEqual([p['link_inputs'] for p in plans], [
            ['driver_main.o', 'stock.o'], ['stock.o'],
            ['driver_main.o', 'lnir.o', 'stock.o'], ['lnir.o', 'stock.o']])
        for plan in plans[:2]:
            self.assertEqual(plan['route'], 'stock-only')
            self.assertIn('object', plan['skipped'])
        self.assertEqual(len(out['proof_gap_ledger']), 4)
        heap = next(g for g in out['proof_gap_ledger'] if g['id'] == 'gap-boxed-shim-interproc-bytemem')
        self.assertEqual((heap['current_level'], heap['target_level']), ('L2', 'L3'))
        self.assertIn('libleanshared', heap['summary'])
        self.assertIn('lean_del_object', heap['closure_criteria'])
        for gap in out['proof_gap_ledger']:
            self.assertIn(gap['severity'], ('critical', 'high'))
            self.assertTrue(gap['closure_criteria'])

    def test_trusted_files_are_named(self):
        text = report.trusted_document()
        sources = report.lean_sources()
        report.check_trusted_files(text, sources)
        self.assertLessEqual(len(report.TRUSTED_FILES), report.TRUST_RATCHET['max_trusted_file_entries'])
        entry = '`LeanNative/Driver/BuildExe.lean`,'
        fixture = 'LeanNative/Tests/AxiomConeTests.lean'
        self.assertEqual(text.count(entry), 1)
        self.assertIn(f'`{fixture}`,', text.split('\n## Not trusted\n', 1)[1])
        extra = '`LeanNative/Driver/Extra.lean`, 10 lines\n'
        changed = {
            'added': text.replace('\n## Not trusted\n', f'\n{extra}\n## Not trusted\n'),
            'swapped': text.replace(entry, '`LeanNative/Driver/Extra.lean`,'),
            'removed': text.replace(entry, 'BuildExe.lean,'),
            'called not trusted': text + '\n' + extra,
        }
        with_extra = {**sources, 'LeanNative/Driver/Extra.lean': ''}
        for name, bad in changed.items():
            with self.subTest(change=name), self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
                report.check_trusted_files(bad, with_extra)
        # Spellings that the lint also reads as an entry must not hide one from the count, whatever the text digest is.
        for line in (' `lakefile.lean`, 119 lines', '\t`lakefile.lean`, 119 lines', '`lakefile.lean`, 119',
                     '`lakefile.lean`,  119 lines', '`lakefile.lean`, 119 lines of code', '`a`b.lean`, 1 lines',
                     '`lakefile.lean`, \uff11\uff11\uff19 lines', '`lakefile.lean`, 11\u0669 lines'):
            with self.subTest(line=line), self.assertRaisesRegex(ValueError, 'write the entry as'):
                report.trusted_entries(f'{text}\n{line}\n')
        # An entry cannot stand on both sides, or twice.
        for line in ('`runtime/lean_native_rt.c`, 556 lines', f'`{fixture}`, 265 lines'):
            for bad in (text.replace('\n## Not trusted\n', f'\n{line}\n\n## Not trusted\n'), f'{text}\n{line}\n'):
                with self.subTest(line=line), self.assertRaisesRegex(ValueError, 'not the reviewed list'):
                    report.check_trusted_files(bad, sources)
        # Any other change of the text needs a new digest: every wording, name and place, on both sides.
        name = 'LeanNative/Backend/RuntimeAbi.lean'
        for line in (f'- `{name}` (204 SLOC)', f'`{name}`: LOC 204', f'`{name}`,\n204 lines', f'**`{name}`**, *204* lines',
                     '`extra_shim.o`', 'runtime/Makefile', 'NewBackend.zig', 'The checker in Spec is also trusted.', ' '):
            for bad in (text.replace('\n## Not trusted\n', f'\n{line}\n\n## Not trusted\n'), f'{text}\n{line}\n'):
                with self.subTest(line=line), self.assertRaisesRegex(ValueError, 'text of TRUSTED.md changed'):
                    report.check_trusted_files(bad, sources)
        # The lint ends a line only at a line feed, so a carriage return can hide the next entry from it. Read from a file.
        ingest = '\n\n`LeanNative/IR/LCNFIngest.lean`, '
        self.assertEqual(text.count(ingest), 1)
        with tempfile.TemporaryDirectory() as tmp, patch.object(report, 'ROOT', Path(tmp)):
            for end in ('\r\r', '\r\n\r\n', '\n\r', '\r\n'):
                (Path(tmp) / 'TRUSTED.md').write_bytes(text.replace(ingest, end + ingest[2:]).encode())
                with self.subTest(end=end), self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
                    report.check_trusted_files(report.trusted_document(), sources)
        moved = text.replace('\n## Not trusted\n', '\n').replace('\n## Compiler CLI driver\n', '\n## Not trusted\n')
        with self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
            report.check_trusted_files(moved, sources)
        # The digest leaves the line count of an entry out; it must be the count of the file, written plainly.
        size = (report.ROOT / entry.strip('`,')).read_bytes().count(b'\n')
        self.assertIn(f'{entry} {size} lines\n', text)
        for count in (f'{size + 1}', f'0{size}', '0'):
            bad = text.replace(f'{entry} {size} lines\n', f'{entry} {count} lines\n')
            self.assertEqual(report.trusted_text_digest(bad), report.TRUSTED_TEXT)
            with self.subTest(count=count), self.assertRaisesRegex(ValueError, f'BuildExe.lean has {size} lines'):
                report.check_trusted_files(bad, sources)
        with self.assertRaisesRegex(ValueError, 'text of TRUSTED.md changed'):
            report.check_trusted_files(text.replace('Exports 168 ', 'Exports 169 '), sources)
        # A fixture that production reaches, directly or through a test module, is not a fixture.
        for via in ('LeanNative.Tests.AxiomConeTests', 'LeanNativeTests'):
            root, _, tail = via.partition('.')
            quoted = f'«{root}»' + (tail and f'.{tail}')
            for line in (f'import {via}', f'public meta import all {via}', f'import /- a -/ {via}',
                         f'/- a /- b -/ -/ import\n  {via}-- c', f'import LeanNative.Spec import {via}',
                         f'/- a --/ import {via}', f'-- /-\nimport {via}',
                         f'/- --/-- /-\nimport {via}', f'/- ---/ import {via}', f'/--/ -/ import {via}',
                         f'import {via}#guard true', f'import {via}@[simp] theorem t : 1 = 1 := rfl',
                         'import ' + '.'.join(f'«{part}»' for part in via.split('.')),
                         f'import{quoted}', f'import all{quoted}',
                         f'import «LeanNative».Spec import {via}'):
                for rel in ('LeanNative.lean', 'LeanNativeProofs.lean', 'benchmarks/Wave3Dogfood/AuditJsonTape.lean'):
                    bad = {**sources, rel: f'{line}\n{sources[rel]}'}
                    with self.subTest(file=rel, line=line), self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
                        report.check_trusted_files(text, bad)
        # A library can also have a module that nothing imports. Only the reviewed lakefile.lean says which.
        lake = sources['lakefile.lean']
        for old, new in (('.one `LeanNativeProofs,', '.one `LeanNativeProofs, .one `LeanNative.Tests.AxiomConeTests,'),
                         ('.submodules `LeanNative.Proofs\n', '.submodules `LeanNative\n')):
            self.assertIn(old, lake)
            with self.subTest(glob=new), self.assertRaisesRegex(ValueError, 'lakefile.lean changed'):
                report.check_trusted_files(text, {**sources, 'lakefile.lean': lake.replace(old, new)})
        # Other line ends are a change too. Read from a file.
        with tempfile.TemporaryDirectory() as tmp, patch.object(report, 'ROOT', Path(tmp)):
            report.git('init', '-q')
            for end in ('\r\n', '\r'):
                (Path(tmp) / 'lakefile.lean').write_bytes(lake.replace('\n', end).encode())
                report.git('add', '.')
                with self.subTest(end=end), self.assertRaisesRegex(ValueError, 'lakefile.lean changed'):
                    report.check_trusted_files(text, {**sources, **report.lean_sources()})
        # Files in hidden folders are read too.
        with tempfile.TemporaryDirectory() as tmp, patch.object(report, 'ROOT', Path(tmp)):
            rel = '.github/é/Check.lean'
            (Path(tmp) / rel).parent.mkdir(parents=True)
            (Path(tmp) / rel).write_text('import LeanNative.Tests.AxiomConeTests\n', encoding='utf-8')
            report.git('init', '-q')
            report.git('add', '.')
            hidden = report.lean_sources()
        self.assertEqual(list(hidden), [rel])
        with self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
            report.check_trusted_files(text, {**sources, **hidden})
        bad = {**sources, 'LeanNative.lean': f'import G10Pool\n{sources["LeanNative.lean"]}'}
        with self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
            report.check_trusted_files(text, bad)
        for line in (f'-- import {fixture}', '/- /- -/ import LeanNativeTests -/', '/-- import LeanNativeTests -/'):
            with self.subTest(comment=line):
                report.check_trusted_files(text, {**sources, 'LeanNative.lean': f'{line}\n{sources["LeanNative.lean"]}'})

    def test_every_module_of_the_compiler_is_trusted_or_has_a_reason(self):
        text, sources = report.trusted_document(), report.lean_sources()
        groups = report.NOT_TRUSTED_MODULES
        report.check_module_lists(text, sources)
        main, syntax, pipeline = report.MAIN, 'LeanNative/Backend/LLVMAst/Syntax.lean', 'LeanNative/Transform/Pipeline.lean'
        self.assertIn(pipeline, report.reachable_modules(sources))
        new = 'LeanNative/Driver/Extra.lean'
        with_new = {**sources, new: '', main: f'import LeanNative.Driver.Extra\n{sources[main]}'}
        renamed = {path: source.replace('LeanNative.IR.ColdName', 'LeanNative.IR.Cold') for path, source in sources.items()}
        renamed['LeanNative/IR/Cold.lean'] = renamed.pop('LeanNative/IR/ColdName.lean')
        def without(path):
            return tuple((reason, ' '.join(p for p in paths.split() if p != path)) for reason, paths in groups)
        def plus(reason, paths):
            return (*groups, (reason, paths))
        neither, no_module = 'neither named as trusted', 'in NOT_TRUSTED_MODULES, but no module of the compiler'
        for name, message, args in (
                ('new module', f'{neither}.*: {new}$', (text, with_new)),
                ('missing in the list', f'{neither}.*: {pipeline}$', (text, sources, without(pipeline))),
                ('missing in the text', f'{neither}.*: {syntax}$', (text.replace(f'`{syntax}`', 'that file'), sources)),
                ('called not trusted', f'{neither}.*: {syntax}$',
                 (text.replace(f'`{syntax}`', 'that file') + f'\n`{syntax}`\n', sources)),
                ('extra, no file', f'{no_module}: {new}$', (text, sources, plus('x', new))),
                ('extra, not in the compiler', f'{no_module}: LeanNativeTests.lean$', (text, sources, plus('x', 'LeanNativeTests.lean'))),
                ('renamed', f'{neither}.*: LeanNative/IR/Cold.lean$', (text, renamed)),
                ('renamed, new name added', f'{no_module}: LeanNative/IR/ColdName.lean$',
                 (text, renamed, plus('x', 'LeanNative/IR/Cold.lean'))),
                ('twice', f'twice in NOT_TRUSTED_MODULES: {pipeline}$', (text, sources, plus('x', pipeline))),
                ('in both', f'but named as trusted.*: {syntax}$', (text, sources, plus('x', syntax))),
                ('named, no module', f'named as trusted in TRUSTED.md, but no module.*: {new}$',
                 (text.replace('\n## Not trusted\n', f'\nSee `{new}`.\n\n## Not trusted\n'), sources)),
                ('no such theorem', 'names the theorem no_such_theorem, which', (text, sources, plus('`no_such_theorem`', ''))),
                ('import from outside', f'{main} imports Elsewhere.Code, which',
                 (text, {**sources, main: f'import Elsewhere.Code\n{sources[main]}'}))):
            with self.subTest(name), self.assertRaisesRegex(ValueError, f'TRUST_RATCHET: .*{message}'):
                report.check_module_lists(*args)
        for name, value, message in (('ONLY_WITH_OPTION', {**report.ONLY_WITH_OPTION, pipeline: '--x'}, f'not named as trusted.*: {pipeline}$'),
                                     ('NAMED_BUT_NOT_TRUSTED', {'a/b.md': 'x'}, 'but not named in TRUSTED.md: a/b.md$')):
            with self.subTest(name), patch.object(report, name, value), self.assertRaisesRegex(ValueError, message):
                report.check_module_lists(text, sources)
        # `validate` asks for it.
        with patch.object(report, 'NOT_TRUSTED_MODULES', plus('x', pipeline)), \
                patch.object(report.check_module_lists, '__defaults__', (plus('x', pipeline),)):
            with self.assertRaisesRegex(ValueError, 'twice in NOT_TRUSTED_MODULES'):
                report.validate(report.report())

    def test_imports_of_the_compiler_are_read_or_refused(self):
        for source, names in (
                ('', []),
                ('import A.B\nimport C -- import D\n\ndef x := "\nimport E\n"', ['A.B', 'C']),
                ('/- a /- import B -/ c --/ module\nprelude\npublic import A\nmeta import all C\n  import\n\tD', ['A', 'C', 'D']),
                ('/-- import B -/\npublic def x := 1', []), ('private import A', ['A']), ("import A'.Bé_1", ["A'.Bé_1"]),
                ('module/- c -/\npublic import A', ['A']), ('module\npublic/- c -/ import A', ['A']),
                ('import A\nimport /- -/ B', ['A', 'B']), ('public /- -/ import -- c\n all/- -/B', ['B']),
                ('import A--c', ['A']), ('import A/- -/import B', ['A', 'B']), ('module\npublic meta def x := 1', []),
                ('import A\n#eval 1', ['A']), ('import A\n@[simp] def x := 1\nimport B', ['A'])):
            with self.subTest(source):
                self.assertEqual(report.header_imports('X.lean', source), names)
        for source in ('import LeanNative.«Extra--Probe»', 'import «Wave3Dogfood».X', 'import A.«B»', 'import«A»', 'import A;',
                       'public import/- -/«B»', 'module;import A', 'import', 'import all', 'import all\nimport B', 'public import A.'):
            with self.subTest(source), self.assertRaisesRegex(ValueError, 'X.lean has an import that cannot be read'):
                report.header_imports('X.lean', source)
        with self.assertRaisesRegex(ValueError, 'without an end'):
            report.header_imports('X.lean', '/- /- -/ import A')
        # A module in the folder of another library has a name without the folder: it is not passed over.
        sources = report.lean_sources()
        for line in 'import\tWave3Dogfood.X', 'import\nWave3Dogfood.X':
            with self.assertRaisesRegex(ValueError, 'imports Wave3Dogfood.X, which is neither'):
                report.reachable_modules({**sources, report.MAIN: f'{line}\n{sources[report.MAIN]}'})

    def test_both_sizes_are_shown(self):
        """The size of all trusted files, and beside it that of the files that matter without an option."""
        sizes = report.trusted_size()
        files = {**{path: part['lines'] for path, part in sizes['product'].items()}, **sizes['named_without_entry']}
        few = {path: lines for path, lines in files.items() if path not in report.ONLY_WITH_OPTION}
        self.assertEqual(len(files), len(few) + len(report.ONLY_WITH_OPTION))
        self.assertEqual(trusted_size.without_option(sizes), (len(few), sum(few.values())))
        self.assertFalse(set(report.NAMED_BUT_NOT_TRUSTED) & set(files))
        page = trusted_size.page(sizes)
        self.assertIn(f'**The product trusts {len(files)} files with {sum(files.values()):,} lines of this repository:**', page)
        self.assertIn(f'**Without any option {len(few)} files with {sum(few.values()):,} lines of these matter.**', page)
        self.assertIn(f'| **The same without any option** | **{len(few)}** | **{sum(few.values()):,}** | |', page)
        for path, lines in sizes['named_without_entry'].items():
            option = report.ONLY_WITH_OPTION.get(path)
            self.assertIn(f'| `{path}` | 1 | {lines:,} | {f"`{option}`" if option else ""} |', page)
        for path in report.NAMED_BUT_NOT_TRUSTED:
            self.assertIn(f'- `{path}`: ', page)
        # An option that is no longer in the list moves its file to the part without an option.
        option_only = dict(report.ONLY_WITH_OPTION)
        path = next(iter(option_only))
        del option_only[path]
        with patch.object(report, 'ONLY_WITH_OPTION', option_only):
            self.assertEqual(trusted_size.without_option(sizes), (len(few) + 1, sum(few.values()) + files[path]))
        # TRUSTED.md gives the same numbers.
        text = ' '.join(report.trusted_document().split())
        self.assertIn(f'In all these are {len(files)} files of this repository', text)
        self.assertIn(f'{len(few)} of them matter without any option but `--backend`', text)
        self.assertIn(f'The other {len(report.ONLY_WITH_OPTION)} matter only with', text)
        self.assertEqual(set(report.ONLY_WITH_OPTION.values()), {'--simd', '--cpu', '--dataflow-workers'})

    def test_manifests_are_the_reviewed_ones(self):
        """The other faults are in verification/machine-code/test_manifest.py."""
        data = report.report()
        path = next(iter(report.MANIFESTS))
        for bad, message in (({**report.MANIFESTS, path: 'a' * 64}, 'changed. Reviewers must read'),
                             ({path: report.MANIFESTS[path]}, 'are not the reviewed list')):
            with self.subTest(message), patch.object(report, 'MANIFESTS', bad):
                with self.assertRaisesRegex(ValueError, message):
                    report.validate(data)
        size = data['trusted_size']
        self.assertEqual(sorted(size['product']), sorted(report.TRUSTED_FILES))
        self.assertEqual(sorted(size['experimental']), sorted(set(report.MANIFESTS) - set(report.TRUSTED_FILES)))

    def test_trust_ratchet_blocks_growth(self):
        self.assertEqual(report.TRUST_RATCHET, {
            'max_bv_decide_theorems': 0,
            'max_trusted_sections': 3,
            'max_trusted_subsections': 5,
            'max_trusted_file_entries': 6,
            'max_open_gaps': 4,
        })
        counts = report.trust_ratchet_counts()
        self.assertEqual(counts['bv_decide_theorems'], 0)
        self.assertEqual(counts['trusted_sections'], report.TRUST_RATCHET['max_trusted_sections'])
        # Exact, not "at most": a new trusted entry must change these numbers even while it is under the limit.
        self.assertEqual(counts['trusted_subsections'], 5)
        self.assertEqual(counts['trusted_file_entries'], len(report.TRUSTED_FILES))
        self.assertEqual(counts['open_gaps'], report.TRUST_RATCHET['max_open_gaps'])
        data = report.report()
        report.validate(data)
        for metric in ('bv_decide_theorems', 'trusted_sections', 'trusted_subsections',
                       'trusted_file_entries', 'open_gaps'):
            bad = dict(counts, **{metric: report.TRUST_RATCHET[f'max_{metric}'] + 1})
            with self.subTest(metric=metric), patch.object(report, 'trust_ratchet_counts', return_value=bad):
                with self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
                    report.validate(data)
        more_gaps = copy.deepcopy(data)
        more_gaps['proof_gap_ledger'].append(dict(data['proof_gap_ledger'][0], id='gap-extra'))
        with self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
            report.validate(more_gaps)
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            for rel in (*report.BV_DECIDE_FORBIDDEN_FILES, 'TRUSTED.md'):
                dst = tmp_root / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_text((report.ROOT / rel).read_text(encoding='utf-8'), encoding='utf-8')
            for rel, snippet in (
                ('LeanNative/Proofs/AxiomAudit.lean', '\ndef bvDecideTheorems : List Name := [``foo]\n'),
                ('LeanNative/Proofs/AxiomCone.lean', '\n-- re-admit _native.bv_decide.ax_1\n'),
                ('turbo-lean.toml', '\nallow = ["*._native.bv_decide.ax_*"]\n'),
            ):
                orig = (tmp_root / rel).read_text(encoding='utf-8')
                try:
                    (tmp_root / rel).write_text(orig + snippet, encoding='utf-8')
                    with patch.object(report, 'ROOT', tmp_root):
                        with self.assertRaisesRegex(ValueError, 'TRUST_RATCHET'):
                            report.validate(data)
                finally:
                    (tmp_root / rel).write_text(orig, encoding='utf-8')


class ProofMapTests(unittest.TestCase):
    """`map.json`, its page, and the rules of `proof_map.py`. Only two tests of the runtime laws need Lean."""

    def setUp(self):
        self.data = proof_map.load()

    def errors(self, data):
        return proof_map.check(report.ROOT, data)

    def edge(self, key):
        return next(e for e in self.data['edges'] if e['id'] == key)

    def expect(self, text):
        found = self.errors(self.data)
        self.assertTrue(any(text in e for e in found), found)

    def test_map_and_page_agree_with_the_tree(self):
        self.assertEqual(self.errors(self.data), [])

    def test_report_and_map_have_the_same_boundaries(self):
        ids = {e['id'] for e in self.data['edges']}
        self.assertLessEqual({e[0] for e in report.EDGES}, ids)
        self.assertEqual(report.CONTRACTS, proof_map.report_contracts(self.data))

    def test_open_premise_is_not_called_proved(self):
        self.edge('opt')['class'] = 'proved'
        self.expect('these premises are open')

    def test_open_premise_cannot_be_called_closed(self):
        closed = [k for k, law in self.data['laws'].items() if law['by'] in proof_map.CLOSED]
        self.assertEqual(set(closed), set(proof_map.CLOSED_FORMS))
        premises = [p for t in self.data['theorems'].values() for p in t['premises']]
        for law, texts in proof_map.CLOSED_FORMS.items():
            self.assertEqual(texts, {p['type'] for p in premises if p['law'] == law}, law)
        kept = {(p['type'], law) for p in premises if p['law'] not in closed for law in closed
                if (law != 'gives' or p['in']) and p['type'] in proof_map.CLOSED_FORMS[law]}
        self.assertEqual(kept, set())
        for p in self.data['theorems']['LeanNative.Proofs.Ingest.ingest_sound_closed']['premises']:
            p['law'] = 'run'
        self.expect('is called closed (run), but this text is not in CLOSED_FORMS')

    def test_condition_cannot_stand_beside_a_closed_premise(self):
        for law, text in (('run', 'd ∈ ds'), ('step', 'Entry.compile p = some b'), ('run', "P.decls = m'.decls")):
            premise = next(p for t in self.data['theorems'].values() for p in t['premises'] if (p['law'], p['type']) == (law, text))
            premise['type'] = text + ' ∧ Extra x = true'
            self.expect(f'{premise["type"]} is called closed ({law}), but this text is not in CLOSED_FORMS')
            premise['type'] = text

    def test_assumed_field_cannot_be_called_closed(self):
        inside = proof_map.BUNDLES[0]
        premise = next(p for t in self.data['theorems'].values() for p in t['premises'] if p['in'] == inside)
        for law in ('gives', 'run'):
            premise['law'], premise['type'] = law, sorted(proof_map.CLOSED_FORMS[law])[0]
            self.expect(f'is a field of {inside}, which the theorem assumes; it cannot be closed')

    def test_text_closed_in_one_place_is_not_closed_elsewhere(self):
        for (law, text), inside in proof_map.ONLY_IN.items():
            found = [p for t in self.data['theorems'].values() for p in t['premises'] if (p['law'], p['type']) == (law, text)]
            self.assertTrue(found)
            for premise in found:
                self.assertEqual(premise['in'], inside)
                # `gives` is refused outside every definition by a rule of its own, which comes first.
                for other, says in (('', 'is not part of a result' if law == 'gives' else f'is closed only inside {inside}'),
                                    ('LeanNative.Other', f'is closed only inside {inside}')):
                    premise['in'] = other
                    self.expect(says)
                premise['in'] = inside

    def test_steps_of_one_run_do_not_close_a_general_theorem(self):
        name = 'LeanNative.Proofs.Lowering.LowerSim.lower_sim_callJ_closed'
        premise = next(p for p in self.data['theorems'][name]['premises'] if p['law'] == 'fuel')
        for bound in sorted(proof_map.FUEL_OF_ONE_RUN):
            premise['type'] = bound
            self.expect(f'{name}: the bound {bound} is one for a single run')

    def test_steps_of_one_run_need_a_run(self):
        name = 'LeanNative.Proofs.Continuity.PrintContinuity.mixed_emitted'
        self.data['theorems'][name]['gives'] = 'True'
        self.expect(f'{name}: the bound 8193 ≤ k is one for a single run')

    def test_condition_cannot_be_hidden_as_a_result(self):
        name = next(n for n in self.data['theorems'] if n.startswith('ThreadRules.'))
        inside = 'ThreadRules.ParCallOK'
        for t in self.data['theorems'].values():
            t['premises'] = [p for p in t['premises'] if p['in'] != inside]
        self.data['result_shapes'][inside] = {'says': 'x', 'package': self.data['theorems'][name]['package'], 'is': 'x'}
        self.expect(f'{inside}: a definition of a result in map.json, but not in RESULT_SHAPES')

    def test_open_premise_cannot_be_hidden_by_a_role(self):
        edge = self.edge('cone')
        for ref in edge['theorems']:
            ref['role'] = 'support'
        free = next(r for r in edge['theorems'] if not any(self.data['laws'][p['law']]['by'] not in proof_map.CLOSED
                                                           for p in self.data['theorems'][r['name']]['premises']))
        free['role'] = 'general'
        edge['class'] = 'proved'
        edge.pop('assumes', None)
        self.assertEqual(proof_map.open_premises(self.data, edge), [])
        self.expect('its general theorems are not those in PROVED')

    def test_premise_is_checked_only_where_a_command_runs_the_checker(self):
        for name, i, law in (('arm64:Entry.check_fits', 1, 'mc-entry-check'), ('arm64:Entry.call_correct', None, 'mc-image-check')):
            with self.subTest(law):
                premises = self.data['theorems'][name]['premises']
                premise = premises[i] if i is not None else next(p for p in premises if p['law'] == 'mc-arm-image-check')
                old, premise['law'] = premise['law'], law
                self.expect(f'is called checked ({law}), but CHECKED_IN names no command for arm64')
                premise['law'] = old
        # the gate for `f = K.denote k` and the one for `f = s` are two checkers
        premise = next(p for p in self.data['theorems']['x86:Entry.program_correct']['premises'] if p['law'] == 'mc-gate-accept')
        premise['law'] = 'gate-accept'
        self.expect('is called checked (gate-accept), but CHECKED_IN names no command for x86')

    def test_map_cannot_bring_its_own_package(self):
        self.data['packages'] = {'other': {'dir': '.', 'imports': ['LeanNativeProofs'], 'roots': []}}
        self.expect('the only one is PACKAGES')

    def test_theorem_cannot_be_moved_to_another_package(self):
        name = 'ThreadRules.installPar_ok'
        self.data['theorems'][name] |= {'package': 'other', 'not_audited': 'x'}
        self.expect(f'{name}: the name says package main, not other')
        self.assertIn(name, proof_map.of_package(self.data, 'main')[0])

    def test_theorem_cannot_be_renamed_into_another_package(self):
        # `x86` imports modules of the main package: Lean would find the theorem there, but AxiomAudit would no longer be asked.
        name = 'LeanNative.Replace.install_ok'
        moved = f'x86:{name}'
        self.data['theorems'][moved] = self.data['theorems'].pop(name) | {'package': 'x86', 'not_audited': 'x'}
        for e in self.data['edges']:
            for t in e.get('theorems', []):
                t['name'] = moved if t['name'] == name else t['name']
        self.expect(f'{moved}: LeanNative/Proofs/Replace/InstallProof.lean is no source of the package x86')

    def test_theorem_cannot_stand_twice(self):
        # `main:X` would be a second entry for `X`, with its own reason why AxiomAudit does not list it.
        name = 'LeanNative.Replace.install_ok'
        again = f'main:{name}'
        self.data['theorems'][again] = self.data['theorems'][name] | {'not_audited': 'x'}
        for e in self.data['edges']:
            e['theorems'] = e.get('theorems', []) + [t | {'name': again} for t in e.get('theorems', []) if t['name'] == name]
        self.expect(f'{again}: a name of the main package is written without a package')

    def test_result_shape_cannot_be_moved_to_another_package(self):
        name = 'ThreadRules.Fold.Ok'
        self.data['result_shapes'][name]['package'] = 'image'
        self.expect(f'{name}: the name says package main, not image')
        self.assertIn(name, proof_map.of_package(self.data, 'main')[1])

    def test_machine_code_sources_are_pinned(self):
        real = report.git
        entries = real('ls-tree', '-r', '-z', 'HEAD', '--', report.MACHINE).split(b'\0')
        self.assertEqual(report.machine_tree(), report.MACHINE_TREE)
        for path in ('x86-64/entry/Entry/Spec.lean', 'arm64/lower/test/forms-spark.tsv'):
            entry = next(e for e in entries if e.endswith(f'{report.MACHINE}/{path}'.encode()))
            other = entry.replace(entry.split()[2], b'0' * 40)
            with mock.patch.object(report, 'git', lambda *a: real(*a).replace(entry, other)):
                with self.assertRaisesRegex(ValueError, 'before setting MACHINE_TREE'):
                    report.inventory()

    def test_assumption_beside_the_theorems_is_not_called_proved(self):
        self.edge('dataflow')['class'] = 'proved'
        self.expect('it names an assumption')

    def test_page_must_follow_the_data(self):
        self.edge('lcnf')['assumes'] += ' Changed.'
        self.expect('is not what map.json gives')

    def violation(self, key):
        return next(v for v in self.data['violations'] if v['id'] == key)

    def test_violation_names_what_exists(self):
        v = self.violation('reserved-unsafe-rec')
        for field, old in (('edges', v['edges']), ('laws', v['laws'])):
            v[field] = old + ['no-such']
            self.expect(f'violation reserved-unsafe-rec: unknown {field[:-1]} no-such')
            v[field] = old
        v['outcome'] = 'fine'
        self.expect('violation reserved-unsafe-rec: unknown outcome fine')

    def test_violation_has_a_test_or_says_that_it_has_none(self):
        v = self.violation('reserved-unsafe-rec')
        for tests in ([], '', 'none yet', None):
            v['tests'] = tests
            self.expect('violation reserved-unsafe-rec: has no test and does not say "no test"')
        v['tests'] = [{'file': 'LeanNative/Tests/RuntimeLawTests.lean', 'symbol': 'noSuchTest', 'what': 'x'}]
        self.expect('violation reserved-unsafe-rec: test: 0 definitions of noSuchTest')

    def test_violation_told_elsewhere_is_told_there(self):
        for key, field in (('stream-address', 'outside'), ('write-to-persistent', 'text'), ('musttail-riscv', 'text')):
            ref = self.violation(key)['told'][0]
            old, ref[field] = ref[field], 'no such words'
            self.expect('no such words')
            ref[field] = old
        self.violation('stream-address')['told'][0]['law'] = 'NoSuchLaw'
        self.expect('violation stream-address: 0 rows NoSuchLaw in the register')
        self.violation('musttail-riscv')['statement'] = 'told a second time'
        self.expect('violation musttail-riscv: needs either statement, input and what was seen')

    def row(self, name):
        return next(r for r in self.data['coverage']['passes'] if r['pass'] == name)

    def test_row_of_a_pass_names_what_exists(self):
        r = self.row('fold-scalar-init')
        for field, text in (('class', 'unknown category no-such'), ('edge', 'unknown edge no-such'), ('runs', 'the pipeline runs')):
            kept, r[field] = r[field], 'no-such'
            self.expect(f'pass fold-scalar-init: {text}')
            r[field] = kept
        r['theorems'] = ['LeanNative.noSuchTheorem']
        self.expect('pass fold-scalar-init: LeanNative.noSuchTheorem is not among the theorems of the edge opt, so no check reads its premises')

    def test_rows_of_the_passes_are_the_pipeline(self):
        rows = self.data['coverage']['passes']
        rows[3], rows[4] = rows[4], rows[3]
        self.expect('passes: the rows are not the passes of the build in their order')
        del rows[5]
        self.expect('passes: the rows are not the passes of the build in their order')

    def test_stages_are_ordered_pairs_with_repetitions(self):
        text, kept = 'coverage: stages is not the list of names and functions of defaultPasses', self.data['coverage']['stages']
        second = [i for i, (n, _) in enumerate(kept) if n == 'copy-forward'][1]
        for change in (lambda s: s.pop(), lambda s: s.pop(second), lambda s: s.insert(second, s[second]), lambda s: s.reverse(),
                       lambda s: s[second].__setitem__(1, 'FoldScalarInit.runModule')):
            self.data['coverage']['stages'] = copy.deepcopy(kept)
            change(self.data['coverage']['stages'])
            self.expect(text)

    def test_second_run_of_a_pass_has_the_same_function(self):
        levels = proof_map.levels
        stages = levels.pipeline(report.ROOT, proof_map.Source)
        second = [i for i, (n, _) in enumerate(stages) if n == 'copy-forward'][1]
        stages[second] = ('copy-forward', 'Other.runModule')
        with mock.patch.object(levels, 'pipeline', lambda *_: stages):
            self.expect(f'pass copy-forward: the pipeline runs Other.runModule at stage {second + 1}')
            self.expect('coverage: stages is not the list')

    def registered(self, name):
        """The entry in `theorems` for the theorem of a pass."""
        return self.data['theorems'][self.row(name)['theorems'][0]]

    NOT_PROVED = 'called proved, but no theorem of it is `PassSound` for every `ext` and `Adm` without another premise'

    def test_theorem_of_a_pass_is_registered_at_its_edge(self):
        """So the checks of the axioms and of the premises apply to it."""
        for r in self.data['coverage']['passes']:
            edge = self.edge(r['edge'])
            for name in r['theorems']:
                says = f"pass {r['pass']}: {name} is not among the theorems of the edge {r['edge']}, so no check reads its premises"
                kept, edge['theorems'] = edge['theorems'], [t for t in edge['theorems'] if t['name'] != name]
                self.expect(says)
                edge['theorems'] = kept
                entry = self.data['theorems'].pop(name)
                self.assertIn(says, proof_map.levels.pass_errors(report.ROOT, self.data, proof_map.Source))
                self.data['theorems'][name] = entry

    def test_row_of_a_pass_has_no_premises_of_its_own(self):
        for key in ('laws', 'entry', 'asks', 'observes'):
            r = self.row('copy-forward')
            r[key] = []
            self.expect(f'pass copy-forward: has {key} of its own; the premises are those that Lean reads of its theorems')
            del r[key]

    def test_category_of_a_pass_follows_from_its_theorem(self):
        for r in self.data['coverage']['passes']:
            if r['edge'] == 'opt' and r['class'] == 'conditionally proved':
                r['class'] = 'proved'
                self.expect(f"pass {r['pass']}: {self.NOT_PROVED}")
                r['class'] = 'conditionally proved'
        r = self.row('copy-forward')
        r['class'] = 'conditionally proved'
        self.expect('pass copy-forward: called conditionally proved, but its theorem has no premise of its own')
        r['class'], r['theorems'] = 'proved', []
        self.expect('pass copy-forward: called proved, with 0 theorems')
        self.row('const-fold')['class'] = 'proved'
        self.expect('pass const-fold: called proved, but its edge fold is conditionally proved')

    def test_proved_pass_has_a_theorem_for_all_ext_and_adm_and_every_module(self):
        t = self.registered('copy-forward')
        gives, premises = t['gives'], copy.deepcopy(t['premises'])
        for old, new in (('(fun x => True)', 'NamesNodup'), ('(fun x => True)', '(fun m => m.decls = [])'), (' Adm ', ' perceusAdm '),
                         (' ext ', ' never '), ('.PassSound ', '.PassContract '), ('.PassSound ', '.PassContractUp ')):
            self.assertIn(old, gives)
            t['gives'] = gives.replace(old, new, 1)
            self.expect(f'pass copy-forward: {self.NOT_PROVED}')
        t['gives'] = gives
        self.assertEqual(premises[0]['type'], '(fun x => True) m')
        for change in (lambda p: p[0].update(type='NamesNodup m'), lambda p: p.pop(), lambda p: p[2].update(type='perceusAdm fn d.params roots env h'),
                       lambda p: p.insert(0, {'law': 'chosen', 'name': 'h', 'in': '', 'type': 'ext = ext'})):
            t['premises'] = copy.deepcopy(premises)
            change(t['premises'])
            self.expect(f'pass copy-forward: {self.NOT_PROVED}')

    def test_theorem_of_a_pass_speaks_about_the_function_that_runs(self):
        for r in self.data['coverage']['passes']:
            if r['edge'] != 'opt':
                continue
            function = proof_map.levels.runs(report.ROOT, proof_map.Source, r['runs'])
            t = self.data['theorems'][r['theorems'][0]]
            gives = t['gives']
            self.assertIn(function, gives)
            for other in ('LeanNative.Transform.Other.runModule', function + "'", function + '.go', 'My' + function, 'x.' + function):
                t['gives'] = gives.replace(function, other)
                self.expect(f"pass {r['pass']}: what {r['theorems'][0]} gives does not name {function}, which the build runs")
            t['gives'] = gives

    def test_rows_of_the_passes_show_the_open_premises_of_their_theorems(self):
        def line(name):
            return next(x for x in proof_map.render(self.data, proof_map.levels.load()).splitlines() if x.startswith(f'| {name} '))
        self.assertIn('[constant-body](#law-constant-body)', line('const-fold'))
        for law in ('names-nodup', 'roundtrip-ok'):
            self.assertIn(f'[{law}](#law-{law})', line('closeNativeCone'))
        self.data['theorems']['LeanNative.Proofs.Ingest.ConstFoldSound.fold_sound']['premises'][0]['law'] = 'names-nodup'
        self.assertIn('[names-nodup](#law-names-nodup)', line('const-fold'))
        for name in ('unbox-scalar-tuple', 'unbox-scalar-array', 'bitpack-array'):
            for part in ('[ext-rename-from](#law-ext-rename-from)', '(`startsFrom N unboxAdm`)', '[obs-closed](#law-obs-closed)'):
                self.assertIn(part, line(name))
        for part in ('[ext-dead-from](#law-ext-dead-from)', '(`startsFrom n₀ perceusAdm`)', '[obs-up](#law-obs-up)'):
            self.assertIn(part, line('perceus-reuse'))
        # `obs-up` is narrower than the contract, so only `obs-closed` is marked as a part of it. A pass called proved has nothing else.
        self.assertNotIn('of the contract', line('perceus-reuse'))
        called = [r['pass'] for r in self.data['coverage']['passes'] if r['edge'] == 'opt' and r['class'] == 'proved']
        self.assertTrue(called)
        for name in called:
            self.assertEqual(line(name).split(' | ')[4], '[obs-closed](#law-obs-closed) (of the contract)')
        for part in ('obj-setter', 'calls-in', 'ext-rename', 'adm-start'):
            self.assertIn(f'[{part}](#law-{part})', line('unpack-loops'))
        self.registered('fold-scalar-init')['premises'][0]['law'] = 'range-shim'
        self.assertIn('[range-shim](#law-range-shim)', line('fold-scalar-init'))
        self.row('const-fold')['theorems'] = ['LeanNative.Proofs.Ingest.ConstFoldSound.fold_sound', 'LeanNative.Proofs.Passes.CopyForwardProofs.noSuch']
        self.expect('pass const-fold: LeanNative.Proofs.Passes.CopyForwardProofs.noSuch is not among the theorems of the edge fold')

    @unittest.skipUnless((report.ROOT / '.lake/build/lib/lean/LeanNativeProofs.olean').is_file(), 'needs `lake build LeanNativeProofs`')
    def test_theorems_of_the_passes_are_what_lean_reads(self):
        names = sorted({n for r in self.data['coverage']['passes'] for n in r['theorems']})
        rows = proof_map.read_premises(report.ROOT, proof_map.PACKAGES['main'], [proof_map.lean_name(n) for n in names], [])
        def errors(data):
            return [e for e in proof_map.compare(data, 'main', rows) if any(n in e for n in names)]
        self.assertEqual(errors(self.data), [])
        for r in self.data['coverage']['passes']:
            for name in r['theorems']:
                for change in (lambda t: t.update(gives=t['gives'] + ' '), lambda t: t['premises'].pop(0), lambda t: t.update(statement='0' * 64),
                               lambda t: t['premises'][0].update(type='NamesNodup m')):
                    data = copy.deepcopy(self.data)
                    change(data['theorems'][name])
                    self.assertTrue(any(name in e for e in errors(data)), name)

    def test_row_of_a_route_says_what_is_checked_and_by_what(self):
        rows = self.data['coverage']['executables']
        r = next(r for r in rows if 'kernel' in r['routes'])
        r['receipt']['by'][0]['symbol'] = 'noSuchCheck'
        self.expect('executables, kernel, receipt: 0 definitions of noSuchCheck')
        r['receipt']['by'] = []
        self.expect('executables, kernel, receipt: needs what is checked and by what')
        r['routes'] = ['no-such']
        self.expect('executables: unknown route no-such')
        self.expect('executables: route kernel stands 0 times, not once')

    def measured(self, change, text):
        """An error for a change of levels.json. The files count as those of the measure: the test is about the data."""
        data = proof_map.levels.load()
        data['inputs'] = proof_map.levels.inputs(report.ROOT)
        change(data)
        found = proof_map.check(report.ROOT, self.data, data)
        self.assertTrue(any(text in e for e in found), found)

    def test_rows_say_what_is_assumed_and_what_the_module_fails(self):
        """Made data: a row with a condition of the module is 0 when the module fails it, and copies of a helper are counted once."""
        levels = proof_map.levels
        data = levels.load()
        test = {says: t for _, says, t in levels.CONDITIONS}
        strict = test['one of these two, `apply_*` and `l_*` refused']
        owned = test['`pipeOwnOK`, rows of `ownership.json`, and `callsLawful` for the module']
        p = data['programs']['bit_count']
        f = next(f for f in p['functions'] if levels.WORDS(p, f))
        f['holds'] = [*f['holds'], 'ownership']
        self.assertFalse(strict(p, f) or owned(p, f))
        p['fails_for_module'].update(opt_from_strict=[], opt=[])
        self.assertTrue(strict(p, f) and owned(p, f))
        before = levels.distinct_words(data)
        self.assertIn('12 functions are 2 distinct helpers', before)
        f['size'] += 1
        self.assertIn('12 functions are 3 distinct helpers', levels.distinct_words(data))
        for key in 'hij':
            held = next(f for p in data['programs'].values() for f in levels.BLOCKS[key][2](p) or [])
            held['holds'] = [*held['holds'], 'words']
            self.assertFalse(any(held is f for p in data['programs'].values() for f in levels.BLOCKS[key][2](p) or []))

    def test_measured_row_names_what_exists(self):
        name = 'bit_count'
        first = lambda d: d['programs'][name]['functions'][0]
        self.measured(lambda d: first(d)['holds'].append('no-such'), 'unknown condition no-such')
        self.measured(lambda d: first(d)['main'].append('no-such'), 'main reaches it in no-such, which is no column')
        self.measured(lambda d: d['programs'][name]['fails_for_module'].pop('opt'), f'levels.json, {name}: unknown condition opt of a module')
        self.measured(lambda d: d['programs'][name]['passes'].pop(), f'levels.json, {name}: the passes are not those of')
        self.measured(lambda d: d['programs'].update(nosuch=d['programs'][name]), 'levels.json: no program nosuch')
        self.measured(lambda d: d['programs'].pop(name), f'levels.json: program {name} is not measured')
        self.measured(lambda d: first(d).pop('own'), f'levels.json, {name}: made by an older script')

    def test_blockers_are_those_of_the_functions_outside_ingest(self):
        levels, text = proof_map.levels, 'the blockers are not those of the native functions outside `ingest`'
        name, p = next((n, p) for n, p in levels.load()['programs'].items() if p['blockers'])
        first = next(iter(p['blockers']))
        self.measured(lambda d: d['programs'][name]['blockers'].pop(first), f'levels.json, {name}: {text}')
        self.measured(lambda d: d['programs'][name].pop('blockers'), f'levels.json, {name}: {text}')
        self.measured(lambda d: d['programs'][name]['blockers'][first].update(body=[], needs=[], other=[]), f'{first}: nothing blocks it')
        self.measured(lambda d: d['programs'][name]['blockers'][first].update(needs=['no-such']), f'{first}: nothing blocks it, or an unknown construct')
        with mock.patch.object(levels, 'CONSTRUCTS', levels.CONSTRUCTS[1:]):
            self.expect('levels.py: CONSTRUCTS is not the list of MeasureIngestBlockers.lean')
        page = proof_map.render(self.data, levels.load())
        for c in levels.CONSTRUCTS:
            self.assertIn(f'\n| {c} | ', page)

    def test_blockers_must_agree_with_the_conditions(self):
        levels = proof_map.levels
        p = {'functions': [{'name': 'f', 'size': 3, 'holds': ['native', 'ingest']}, {'name': 'g', 'size': 4, 'holds': ['native']}, {'name': 'h', 'size': 5, 'holds': []}]}
        row = lambda n, size, covered: {'name': n, 'size': size, 'covered': covered, 'body': [], 'needs': ['del'], 'other': []}
        self.assertEqual(levels.blocked_by('x', p, [row('f', 3, True), row('g', 4, False)]), {'g': {'body': [], 'needs': ['del'], 'other': []}})
        for rows in ([row('f', 3, True)], [row('f', 3, False), row('g', 4, False)], [row('f', 3, True), row('g', 5, False)]):
            with self.assertRaises(SystemExit):
                levels.blocked_by('x', p, rows)

    def test_change_of_a_script_repeats_only_what_depends_on_it(self):
        levels, old = proof_map.levels, proof_map.levels.load()
        now, stamp = levels.inputs(report.ROOT), {'commit': '0' * 40, 'date': '2000-01-01'}
        old['inputs'] = dict(now)
        self.assertEqual(levels.start_from(old, now, stamp), old)
        for group in now:
            new = levels.start_from(old, {**now, group: '0' * 64}, stamp)
            if group != levels.BLOCKERS_GROUP:
                self.assertEqual(new['programs'], {})
                continue
            self.assertEqual((new['commit'], new['blockers']), (old['commit'], stamp))
            self.assertEqual(new['programs'], {n: {k: v for k, v in p.items() if k != 'blockers'} for n, p in old['programs'].items()})

    def test_page_names_the_functions_with_both_sides_that_main_reaches(self):
        levels, data = proof_map.levels, proof_map.levels.load()
        f = next(f for p in data['programs'].values() for f in p['functions'] if 'ingest' in f['holds'] and levels.WORDS(p, f))
        for reached in (False, True):
            f['main'] = [w for w in f['main'] if w != 'optimized'] + ['optimized'] * reached
            self.assertEqual(f"`{f['name']}`" in levels.reached_by_main(data).split('; ')[0], reached)

    def test_page_is_what_the_measured_rows_give(self):
        self.measured(lambda d: d['programs']['bit_count']['functions'].pop(), 'is not what map.json gives with levels.json')
        self.measured(lambda d: d.update(commit='0' * 40), 'is not what map.json gives with levels.json')
        kept = self.data['violations'].pop()
        self.expect('is not what map.json gives with levels.json')
        self.data['violations'].append(kept)
        self.data['unsupported'][-1]['items'][0]['what'] += ' Changed.'
        self.expect('is not what map.json gives with levels.json')

    def test_old_measure_is_said_and_does_not_fail(self):
        levels, data = proof_map.levels, proof_map.levels.load()
        data['inputs'] = levels.inputs(report.ROOT)
        self.assertEqual(levels.changed_since(report.ROOT, data), [])
        for group in data['inputs']:
            old = copy.deepcopy(data)
            old['inputs'][group] = '0' * 64
            self.assertEqual(levels.changed_since(report.ROOT, old), [group])
            self.assertEqual(proof_map.check(report.ROOT, self.data, old), [])
            said = io.StringIO()
            with mock.patch.object(levels, 'load', lambda: old), contextlib.redirect_stderr(said), contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(proof_map.main(['--check']), 0)
            self.assertIn(f'changed since levels.json was measured: {group}\n', said.getvalue())

    def test_no_line_of_the_page_is_free(self):
        """Any other text on the page is refused, also a claim about the age of the numbers."""
        page = (report.ROOT / proof_map.PAGE).read_text(encoding='utf-8')
        read = Path.read_text
        claims = ('Files on which the numbers depend: not changed since.', 'Files on which the numbers depend: **changed since: the programs.**',
                  'Files on which the numbers depend: every function is proved.', 'Every function is proved.')
        for claim in claims:
            for text in (page + claim + '\n', page.replace('\n### Transformations\n', f'\n{claim}\n\n### Transformations\n')):
                self.assertNotEqual(text, page)
                with mock.patch.object(Path, 'read_text', lambda p, *a, **k: text if p == report.ROOT / proof_map.PAGE else read(p, *a, **k)):
                    self.expect('is not what map.json gives with levels.json')
        self.assertFalse(any(c in page for c in claims))

    def test_no_number_joins_ingestion_and_the_later_edges_unsaid(self):
        """A row with conditions of both sides begins with the words that say so."""
        for edges, says, _ in proof_map.levels.CONDITIONS:
            both = 'ingest' in edges.split() and len(edges.split()) > 1
            self.assertEqual(both, says.startswith('**both sides**'), says)
            if both:
                for name in ('ingest_sound_closed_world', 'pipeline_emit_llvm_sim_fn_from', 'pipeline_emit_llvm_rt_counts'):
                    self.assertIn(f'`{name}`', says)

    def test_row_of_the_counts_needs_both_checks_with_the_same_bounds(self):
        levels = proof_map.levels
        p = {'fails_for_module': {'opt_from': []}}
        apart = {'holds': ['native', 'rtEmitOK', 'countsOK with bounds read in C', 'readsOK']}
        self.assertFalse(levels.CALLS(p, apart))
        self.assertTrue(levels.CALLS(p, {'holds': [*apart['holds'], levels.JOINT]}))

    def test_refused_names_are_those_of_the_scripts(self):
        self.data['coverage']['refused_names']['Measure'].pop()
        self.expect('coverage: refused_names of Measure is not its list looksAtAddresses')

    def test_law_called_false_needs_a_violation(self):
        law = next(k for k in self.data['laws'] if not any(k in v['laws'] for v in self.data['violations']))
        self.data['laws'][law]['states'] += ' The register names a function for which it is false.'
        self.expect(f'law {law}: called false for some input')

    def test_unsupported_names_what_exists_once_per_edge(self):
        item = self.data['unsupported'][0]['items'][0]
        item['then'] = 'ignored'
        self.expect('unknown outcome ignored')
        item['where'] = [{'file': 'LeanNative/Driver/BuildExe.lean', 'symbol': 'noSuchGuard'}]
        self.expect('0 definitions of noSuchGuard in LeanNative/Driver/BuildExe.lean')
        item['where'] = []
        self.expect('does not say where the code decides it')
        row = self.data['unsupported'][1]
        kept, row['items'] = row['items'], []
        self.expect(f"unsupported: edge {row['edge']} has no item")
        row['items'] = kept
        gone = self.data['unsupported'].pop()['edge']
        self.expect(f'unsupported: edge {gone} stands 0 times, not once')
        self.data['nothing_refused']['edges'] += [gone, gone, 'no-such']
        self.expect(f'unsupported: edge {gone} stands 2 times, not once')
        self.expect('unsupported: unknown edge no-such')

    def test_category_of_an_edge_is_one_of_the_five(self):
        for name in ('unsupported fragment', 'known contract violation', 'nearly proved'):
            self.edge('lcnf')['class'] = name
            self.expect(name)

    def test_call_path_is_the_one_in_the_code(self):
        for step, symbol in enumerate(('unpackLoops', 'optimizeWith')):
            self.edge('opt')['steps'][step]['called_from'] = {'file': 'LeanNative/Driver/BuildExe.lean', 'symbol': 'closeNativeCone'}
            self.expect(f'closeNativeCone does not mention {symbol}')

    def test_unknown_theorem_and_audit_gap_are_refused(self):
        name = next(n for n, t in self.data['theorems'].items() if t.get('not_audited'))
        del self.data['theorems'][name]['not_audited']
        self.expect('not listed in AxiomAudit, and the map gives no reason')
        self.data['theorems'][name]['file'] = 'LeanNative/Driver/BuildExe.lean'
        self.expect('not exactly one theorem of this name')

    def test_open_law_needs_a_row_in_the_trust_table(self):
        self.data['trust'] = [r for r in self.data['trust'] if 'ext-dead' not in r.get('laws', [])]
        self.expect('trust table: no row for law ext-dead')
        self.data['trust'] = []
        self.expect('trust table: no row for law ext-dead')

    def rows(self):
        """What Lean would answer for the main package. The whole statement of a theorem is its name here."""
        rows = {}
        for n, t in self.data['theorems'].items():
            if t['package'] == 'main':
                t['statement'] = proof_map.digest(n)
                rows[n] = {'kind': 'theorem', 'axioms': ['propext'], 'premises': list(t['premises']), 'gives': t['gives'], 'whole': n,
                           'module': t['file'].removesuffix('.lean').replace('/', '.'), 'data': ['Nat'], 'outside': ['Eq']}
        return rows | {n: {'kind': 'shape', 'is': s['is']} for n, s in self.data['result_shapes'].items() if s['package'] == 'main'}

    def test_new_argument_that_is_no_premise_is_found(self):
        rows = self.rows()
        name = next(n for n in rows if n.endswith('.extOwnSig_empty'))
        rows[name]['whole'] = '(impossible : Empty) → ' + rows[name]['whole']
        self.assertEqual([e for e in proof_map.compare(self.data, 'main', rows) if not e.startswith(f'{name}: the statement is not')], [])
        self.assertEqual(len(proof_map.compare(self.data, 'main', rows)), 1)

    def test_condition_cannot_be_hidden_in_the_type_of_an_argument(self):
        rows = self.rows()
        name = 'LeanNative.Replace.install_ok'
        rows[name] |= {'data': ['Nat', '{ x // Extra x }'], 'outside': ['Eq', 'Other.Claim'], 'module': 'LeanNative.Other'}
        found = proof_map.compare(self.data, 'main', rows)
        for text in ('an argument has the type { x // Extra x }, which is not in DATA_TYPES', 'uses Other.Claim, into which the walk does not look',
                     'Lean has it from the module LeanNative.Other'):
            self.assertTrue(any(text in e for e in found), found)
        self.assertEqual(len(found), 3)
        self.assertFalse(proof_map.CARRIERS & proof_map.DATA_TYPES)

    def test_contract_cannot_leave_or_enter_the_map_alone(self):
        named = self.data['report_contracts']
        report.check_required(named)
        for change in (lambda c: c['opt'].pop(), lambda c: c['opt'].append('LeanNative.x'), lambda c: c.pop('cone'), lambda c: c.update(new=[])):
            other = copy.deepcopy(named)
            change(other)
            with self.assertRaisesRegex(ValueError, 'contracts of'):
                report.check_required(other)

    def test_forgotten_or_invented_premise_is_found(self):
        rows = self.rows()
        self.assertEqual(proof_map.compare(self.data, 'main', rows), [])
        name = next(n for n in rows if n.endswith('.optimizeModule_refinesUp'))
        gone = self.data['theorems'][name]['premises'].pop()
        self.assertTrue(any('the map forgets the premise' in e for e in proof_map.compare(self.data, 'main', rows)))
        self.data['theorems'][name]['premises'] += [gone, {**gone, 'name': 'made_up'}]
        self.assertTrue(any('does not have the premise' in e for e in proof_map.compare(self.data, 'main', rows)))
        rows[name]['axioms'].append('sorryAx')
        self.assertIn(f'{name}: depends on the axiom sorryAx', proof_map.compare(self.data, 'main', rows))

    def test_ownership_table_must_fit_the_runtime(self):
        ownership = proof_map.ownership_module()
        table = json.loads(ownership.TABLE.read_text(encoding='utf-8'))
        self.assertEqual(ownership.check(table, report.ROOT), [])
        row = next(r for r in table['rows'] if r['symbol'] == 'lean_native_rt_array_push')
        row['calls'] = 'lean_array_pop'
        self.assertTrue(any('the C text no longer only calls' in e for e in ownership.check(table, report.ROOT)))
        row['params'][1]['object'] = False
        self.assertTrue(any('objects differ from RuntimeAbi.lean' in e for e in ownership.check(table, report.ROOT)))
        table['rows'].remove(row)
        self.assertTrue(any('not each function once' in e for e in ownership.check(table, report.ROOT)))

    def test_ownership_mark_against_the_header_gives_no_row(self):
        ownership = proof_map.ownership_module()
        mark = lambda borrow: {'lean': 'Array', 'object': True, 'borrow': borrow, 'void': False, 'erased': False}
        decl = lambda *marks: {'name': 'f', 'params': [mark(b) for b in marks], 'result_object': True}
        header = ownership.header_marks('static inline lean_obj_res lean_f(b_lean_obj_arg a) {')
        judge = lambda *decls: ownership.judge('lean_native_rt_f', list(decls), 'lean_f', header)[1]
        self.assertIsNone(judge(decl(True)))
        self.assertEqual(judge(decl(False)), 'header-disagrees')
        self.assertEqual(judge(decl(True), decl(False)), 'declarations-disagree')
        self.assertEqual(judge(), 'no-declaration')

    def test_register_of_runtime_laws_must_fit_the_lean_text(self):
        laws = proof_map.runtime_laws_module()
        register = laws.load()

        def found(change, data=self.data):
            other = copy.deepcopy(register)
            change({laws.short(r['law']): r for r in other['rows']}, other['rows'])
            return laws.check(other, report.ROOT, data, proof_map.Source)

        self.assertEqual(found(lambda by, rows: None), [])
        for law in ('RangeShimSpec.unbox', 'RtLawsOn.wf', 'SetterSpec'):
            for change, text in ((lambda by, rows: rows.remove(by[law]), 'a law without a row'),
                                 (lambda by, rows: by[law].update(law='LeanNative.gone'), 'a row, but no such law'),
                                 (lambda by, rows: by[law].update(source='0' * 64), 'the Lean text is not the one')):
                self.assertTrue(any(text in e for e in found(change)), (law, text))
        self.assertTrue(any('the statement names lean_native_rt_unbox' in e for e in found(lambda by, rows: by['RangeShimSpec.unbox'].update(c=[], no_c='x'))))
        data = copy.deepcopy(self.data)
        data['laws']['range-shim']['states'] = 'The shims compute.'
        self.assertIn('law range-shim of map.json does not point to RangeShimSpec in the register', found(lambda by, rows: None, data))

    def test_changed_field_is_seen_in_the_lean_text(self):
        laws = proof_map.runtime_laws_module()
        name, file = next(x for x in laws.STRUCTURES.items() if x[0].endswith('.RangeShimSpec'))
        old = laws.sources(report.ROOT, proof_map.Source)
        text = (report.ROOT / file).read_text(encoding='utf-8')
        for a, b, changed in (('  unbox :', '  unbox (extra : False) :', {f'{name}.unbox'}), ('  box :', '  new : True\n  box :', {f'{name}.new'})):
            self.assertEqual(text.count(a), 1)
            with tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp) / file
                path.parent.mkdir(parents=True)
                path.write_text(text.replace(a, b), encoding='utf-8')
                with patch.object(laws, 'STRUCTURES', {name: file}), patch.object(laws, 'DEFINITIONS', {}):
                    new = laws.sources(Path(tmp), proof_map.Source)
            self.assertEqual({n for n in new if new[n] != old.get(n)}, changed)

    @unittest.skipUnless((report.ROOT / '.lake/build/lib/lean/LeanNativeProofs.olean').is_file(), 'needs `lake build LeanNativeProofs`')
    def test_register_of_runtime_laws_must_fit_the_compiled_laws(self):
        laws = proof_map.runtime_laws_module()
        register = laws.load()
        rows = proof_map.read_premises(report.ROOT, proof_map.PACKAGES['main'], *proof_map.of_package(self.data, 'main'))
        answer = rows[laws.ANSWER]
        self.assertEqual(laws.compare(register, answer), [])
        for key, value, text in (('statement', '0' * 64, 'the statement is not the one'), ('users', {}, '`users` is not what Lean gives'),
                                 ('theorems', [], '`theorems` is not what Lean gives')):
            other = copy.deepcopy(register)
            next(r for r in other['rows'] if r['law'].endswith('RangeShimSpec.unbox'))[key] = value
            self.assertTrue(any(text in e for e in laws.compare(other, answer)), text)
        name = 'LeanNative.Proofs.Ingest.isObjVal'
        for change, text in ((lambda d: d.update({name: '0' * 16}), f'{name}: a definition behind '),
                             (lambda d: d.pop(name), 'is new; read these rows again'), (lambda d: d.update(gone='0' * 16), 'but no law uses it')):
            other = copy.deepcopy(register)
            change(other['definitions'])
            self.assertTrue(any(text in e for e in laws.compare(other, answer)), text)
        with patch.dict(laws.NO_ROW):
            del laws.NO_ROW['LeanNative.Proofs.Passes.PipelineRefines.InitOK']
            laws.NO_ROW['LeanNative.gone'] = 'x'
            found = laws.compare(register, answer)
        self.assertEqual(len(found), 2)
        self.assertTrue(found[0].startswith('LeanNative.Proofs.Passes.PipelineRefines.InitOK: speaks about outside functions in a premise of'))
        self.assertEqual(found[1], 'LeanNative.gone: stands in NO_ROW, but in no premise of the map')
        gone = register['rows'].pop()['law']
        self.assertIn(f'{gone}: a law without a row', laws.compare(register, answer))

    SMALL = '''
namespace Small
abbrev Oracle := String → List Nat → Nat → (Nat → Nat → Prop) → Prop
abbrev small (n : Nat) : Prop := n < 256
structure Shim (ext : Oracle) : Prop where
  one : ∀ h Q, ext "rt_one" [] h Q → Q 1 h
  two : ∀ n h Q, small n → ext "rt_two" [n] h Q → Q n h
def Alone (ext : Oracle) : Prop := ∀ n h Q, small n → ext "rt_alone" [n] h Q → Q n h
def Either (ext : Oracle) : Prop := (∀ h Q, ¬ ext "rt_two" [] h Q) ∨ Alone ext
def Again (ext : Oracle) : Prop := ∀ f vs h Q, ext f vs h Q → ext f vs h Q
def never : Oracle := fun _ _ _ _ => False
-- a user that gives the structure back, or takes it apart
theorem gives (ext : Oracle) (H : Shim ext) : Shim ext := ⟨H.one, H.two⟩
theorem never_ok : Shim never := ⟨fun _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩
theorem opens (ext : Oracle) : Shim ext → ∀ h Q, ext "rt_one" [] h Q → Q 1 h | ⟨a, _⟩ => a
theorem splits (ext : Oracle) (H : Shim ext) : ∀ h Q, ext "rt_one" [] h Q → Q 1 h := by cases H; assumption
-- a stand-alone law through a local name, a part of a conjunction, a helper
theorem names (ext : Oracle) (H : Alone ext) : ext "rt_alone" [1] 0 (fun a _ => a = 1) → True := fun h => have K := H; have := K 1 0 _ (by decide) h; trivial
theorem half (ext : Oracle) (H : True ∧ Alone ext) : ext "rt_alone" [1] 0 (fun a _ => a = 2) → False := fun h => absurd (H.2 1 0 _ (by decide) h) (by decide)
theorem helper (ext : Oracle) (H : True ∧ Alone ext) : Alone ext := H.2
theorem helped (ext : Oracle) (H : True ∧ Alone ext) : ext "rt_alone" [1] 0 (fun a _ => a = 2) → False := fun h => absurd (helper ext H 1 0 _ (by decide) h) (by decide)
-- final theorems: a law in one branch of a definition, and a premise without a row
theorem final (ext : Oracle) (_ : Either ext) : True := trivial
theorem other (ext : Oracle) (_ : Again ext) : True := trivial
theorem raw (ext : Oracle) (_ : ∀ h Q, ext "rt_one" [] h Q → Q 1 h) : True := trivial
-- a law behind a local definition: the premise itself, a function that gives it, the rest of the statement
theorem letProp (ext : Oracle) : let P := Alone ext; P → True := fun _ => trivial
theorem letFun (ext : Oracle) : let P := fun e => Alone e; P ext → True := fun _ => trivial
theorem letRest (ext : Oracle) : let P := Alone ext → True; P := fun _ => trivial
-- outside functions under a binder of the premise itself
theorem inner (_ : ∀ e : Oracle, ∀ h Q, e "rt_one" [] h Q → Q 1 h) : True := trivial
theorem innerLet (ext : Oracle) (_ : let e := ext; ∀ h Q, e "rt_one" [] h Q → Q 1 h) : True := trivial
-- outside functions that are named and not applied, that a constant gives, or that the type of a predicate hides
theorem equal (ext e : Oracle) (_ : ext = e) : True := trivial
theorem isNever (ext : Oracle) (_ : ext = never) : True := trivial
def wrap (ext : Oracle) : Oracle := fun f vs h Q => f ≠ "" ∧ ext f vs h Q
theorem wrapped (ext : Oracle) (_ : ∀ h Q, (wrap ext) "rt_one" [] h Q → Q 1 h) : True := trivial
abbrev Judgement := Oracle → Prop
def Hidden : Judgement := fun ext => ∀ f vs h Q, ext f vs h Q → ext f vs h Q
theorem hidden (ext : Oracle) (_ : Hidden ext) : True := trivial
structure Program where
  size : Nat
  call : Oracle
def load (ext : Oracle) : Program := ⟨0, ext⟩
theorem loaded (ext : Oracle) (P : Program) (_ : P = load ext) : True := trivial
-- the same forms, written in another way: all arguments written out, an argument that an abbreviation hides, a program that is built without
-- outside functions as an argument, a parameter of a structure, a pair, a number that is read from a program
def deny (_f : String) (_vs : List Nat) (_h : Nat) (_Q : Nat → Nat → Prop) : Prop := False
theorem denied (_ : ∀ h Q, deny "rt_one" [] h Q → Q 1 h) : True := trivial
abbrev Family := Nat → Oracle
def family : Family := fun _ _ _ _ _ => False
theorem ofFamily (_ : ∀ h Q, family 0 "rt_one" [] h Q → Q 1 h) : True := trivial
def Each (e : Family) : Prop := ∀ n f vs h Q, e n f vs h Q → e n f vs h Q
theorem each (e : Family) (_ : Each e) : True := trivial
def silent (n : Nat) : Program := ⟨n, fun _ _ _ _ => False⟩
theorem built (P : Program) (_ : P = silent 3) : True := trivial
structure Tagged (α : Type) where
  tag : Nat
  it : α
def Inside (t : Tagged Oracle) : Prop := ∀ f vs h Q, t.it f vs h Q → t.it f vs h Q
theorem inside (t : Tagged Oracle) (_ : Inside t) : True := trivial
def Second (p : Nat × Oracle) : Prop := ∀ f vs h Q, p.2 f vs h Q → p.2 f vs h Q
theorem second (p : Nat × Oracle) (_ : Second p) : True := trivial
def size (P : Program) : Nat := P.size
theorem sized (P : Program) (_ : size P = 1) : True := trivial
-- no outside functions: a function of a list
def sum (xs : List Nat) (a b : Nat) : Nat := xs.foldl (· + ·) (a + b)
theorem summed (_ : sum [1] 2 3 = 6) : True := trivial
-- types that hold themselves at another index, without outside functions and with them
inductive Chain : Nat → Type where
  | nil : Chain 0
  | cons (n : Nat) (t : Chain n) : Chain (n + 1)
theorem chained (n : Nat) (c : Chain n) (_ : c = c) : True := trivial
inductive Row : Nat → Type where
  | more (n : Nat) (r : Row n) : Row (n + 1)
  | last (e : Oracle) : Row 0
theorem rowed (n : Nat) (r : Row n) (_ : r = r) : True := trivial
-- the same, as what a function gives whose domain is new at each step
inductive Asks : Type where
  | done : Asks
  | ask (n : Nat) (k : Fin n → Asks) : Asks
theorem asked (a : Asks) (_ : a = a) : True := trivial
inductive Calls : Type where
  | ask (n : Nat) (k : Fin n → Calls) : Calls
  | call (e : Oracle) : Calls
theorem called (a : Calls) (_ : a = a) : True := trivial
-- a law that names an opaque constant
opaque limit : Nat := 255
def Limited (ext : Oracle) : Prop := ∀ h Q, ext "rt_limit" [limit] h Q → Q 1 h
end Small
'''
    SMALL_CODE = '''
namespace SmallCode
def table : List (String × Nat) := [("rt_two", 1)]
def emit (n : Nat) : String := s!"call {(table.map (·.1)).getD n "rt_alone"}"
end SmallCode
'''
    # The name of a C function in parts: its beginning, and a text around it. Of the last module nothing is found: the page says so.
    SMALL_NAMES = {'SmallStart': 'def SmallStart.emit (n : Nat) : String := s!"rt_al{n}"\n',
                   'SmallText': 'def SmallText.emit (n : Nat) : String := s!"%{n} = call ptr @rt_one(i64 {n})"\n',
                   'SmallBare': 'def SmallBare.emit (s : String) : String := "rt_" ++ s\ndef SmallBare.other : String := "rt_ones, start_one"\n'}

    @unittest.skipUnless(shutil.which('lake'), 'needs Lean')
    def test_register_misses_no_use_in_a_small_project(self):
        """The faults of the first version, planted in a small project and read by the real extractor."""
        laws = proof_map.runtime_laws_module()
        rows = [{'law': n, 'c': [c]} for n, c in (('Small.Shim.one', 'rt_one'), ('Small.Shim.two', 'rt_two'), ('Small.Alone', 'rt_alone'),
                                               ('Small.Limited', 'rt_limit'))]
        modules = ['Small', 'SmallCode', *self.SMALL_NAMES]
        package = {'dir': '.', 'imports': modules, 'roots': modules}
        theorems = ['Small.' + n for n in ('final', 'other', 'raw', 'letProp', 'letFun', 'letRest', 'inner', 'innerLet', 'equal', 'isNever', 'wrapped', 'hidden', 'loaded',
                                               'denied', 'ofFamily', 'each', 'built', 'inside', 'second', 'sized', 'summed', 'chained',
                                               'rowed', 'asked', 'called')]

        def answer(text):
            (root / 'Small.lean').write_text(text, encoding='utf-8')
            run = subprocess.run(['lake', 'build'], cwd=root, capture_output=True, text=True, env={**os.environ, 'SANDBOXED_ALLOW_RAW_LAKE': '1'})
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            return proof_map.read_premises(root, package, theorems, [])[laws.ANSWER]

        with (tempfile.TemporaryDirectory() as tmp, patch.dict(proof_map.PACKAGES, main=package), patch.object(laws, 'load', lambda: {'rows': rows}),
              patch.object(proof_map, 'runtime_laws_module', lambda: laws), patch.object(laws, 'STRUCTURES', {'Small.Shim': 'Small.lean'}),
              patch.object(laws, 'DEFINITIONS', {'Small.Alone': 'Small.lean', 'Small.Limited': 'Small.lean'}),
              patch.object(laws, 'PREFIX', 'rt_'), patch.object(laws, 'PASSES', []), patch.object(laws, 'NO_ROW', {})):
            root = Path(tmp)
            (root / 'lean-toolchain').write_text((report.ROOT / 'lean-toolchain').read_text(encoding='utf-8'), encoding='utf-8')
            (root / 'lakefile.toml').write_text(f'name = "small"\ndefaultTargets = {json.dumps(modules)}\n' + ''.join(f'[[lean_lib]]\nname = "{m}"\n' for m in modules),
                                                encoding='utf-8')
            for module, text in {'SmallCode': self.SMALL_CODE, **self.SMALL_NAMES}.items():
                (root / f'{module}.lean').write_text(text, encoding='utf-8')
            first = answer(self.SMALL)
            found = laws.uses(first)
            by = lambda law: {u.removeprefix('Small.') for u in found[law]['users'].get('Small', [])}
            self.assertLessEqual({'gives', 'opens', 'splits'}, by('Small.Shim.one') & by('Small.Shim.two'))
            self.assertNotIn('never_ok', by('Small.Shim.one'))  # it only builds the structure
            self.assertLessEqual({'names', 'half', 'helper', 'helped', 'Either', 'final'}, by('Small.Alone'))
            self.assertEqual(found['Small.Alone']['theorems'], ['Small.final', 'Small.letFun', 'Small.letProp', 'Small.letRest'])
            self.assertEqual(found['Small.Shim.one']['theorems'], [])
            # `Small` holds the laws, and so the names; in the repository, modules of proofs are not looked at
            self.assertEqual({law: r['code'] for law, r in found.items()},
                             {'Small.Shim.one': ['Small', 'SmallText'], 'Small.Shim.two': ['Small', 'SmallCode'],
                              'Small.Alone': ['Small', 'SmallCode', 'SmallStart'], 'Small.Limited': ['Small']})
            self.assertEqual([e.split(':')[0] for e in laws.unlisted(first)],
                             ['Small.Either', 'Small.Again', 'Small.raw.x', 'Small.inner.x', 'Small.innerLet.x', 'Small.equal.x', 'Small.never',
                              'Small.isNever.x', 'Small.wrap', 'Small.wrapped.x', 'Small.Hidden', 'Small.Program.mk', 'Small.load', 'Small.loaded.x',
                              'Small.deny', 'Small.denied.x', 'Small.family', 'Small.ofFamily.x', 'Small.Each', 'Small.silent', 'Small.built.x',
                              'Small.Inside', 'Small.Second', 'Small.size', 'Small.sized.x', 'Small.Row.last',
                              'Small.Row.more', 'Small.rowed.x', 'Small.Calls.ask', 'Small.Calls.call', 'Small.called.x'])
            register = {'rows': [{'law': law['name'], 'statement': laws.digest(law['whole']), **found[law['name']]} for law in first['laws']],
                        'definitions': {n: laws.digest('\n'.join(p))[:16] for n, p in first['definitions'].items()}}
            changed = laws.compare(register, answer(self.SMALL.replace('n < 256', 'n < 257').replace('limit : Nat := 255', 'limit : Nat := 254')))
            self.assertEqual([e for e in changed if 'has no row' not in e and not e.startswith('Small.small: a definition behind Shim.one, Shim.two, Alone changed')
                              and not e.startswith('Small.limit: a definition behind Limited changed')], [])
            self.assertEqual(len(changed), 33)

    def test_the_register_names_each_package_that_it_does_not_read(self):
        laws = proof_map.runtime_laws_module()
        self.assertEqual(laws.UNSCANNED, {n: p['dir'] for n, p in proof_map.PACKAGES.items() if n != 'main'})
        readme = (laws.HERE / 'README.md').read_text(encoding='utf-8')
        for name in laws.UNSCANNED:
            self.assertIn(f'`{name}`', readme)

    def test_only_a_defined_c_function_counts(self):
        laws = proof_map.runtime_laws_module()
        text = 'int rt_f(int a);\n/* int rt_g(int a) { */\nstatic int rt_h(int a);\nint rt_i(int a,\n         int b)\n{\n    return rt_f(a);\n}\n'
        self.assertEqual(laws.functions(text), {'rt_i'})
        runtime = 'runtime/lean_native_rt.c'
        source = (report.ROOT / runtime).read_text(encoding='utf-8')
        name = 'lean_native_rt_unbox'
        self.assertIn(name, laws.functions(source))
        self.assertNotIn(name, laws.functions(re.sub(rf'(\b{name}\([^)]*\))\s*\{{', r'\1; void gone(void) {', source)))

    def test_qualified_name_must_have_its_package(self):
        name = next(n for n, t in self.data['theorems'].items() if t['package'] == 'x86')
        self.assertEqual(proof_map.lean_name(name), name.split(':', 1)[1])
        self.data['theorems'][name]['package'] = 'image'
        self.expect(name)


if __name__ == '__main__':
    unittest.main()
