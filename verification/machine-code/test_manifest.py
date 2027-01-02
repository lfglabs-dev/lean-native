"""Plants faults in a copy of the tree and requires that `manifest.py` or `trusted_size.py` fails for that reason.

Needs both upstream trees: run the two `fetch.sh` first.
"""

import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
MC = 'verification/machine-code/'
X86, ARM = MC + 'x86-64/', MC + 'arm64/'
MODEL = X86 + 'port/x86-model/x86/lean/X86/'
FORMS = X86 + 'lower/X86Lower/Forms.lean'
ISA = ARM + 'vendor/Arm64/Trusted/ISA/Memory.lean'
TABLE = ARM + 'lower/test/forms-spark.tsv'
ARM_LOG, ARM_LOG_2 = ARM + 'lower/evidence/core.txt', ARM + 'lower/evidence/core2.txt'
X925 = 'MIDR 0x410fd851, part 0xd85 Cortex-X925, implementer 0x41'
A725 = 'MIDR 0x410fd871, part 0xd87 Cortex-A725, implementer 0x41'


def pin(path):
    """The upstream commit that `fetch.sh` names."""
    return re.search('^pin=(.*)$', (ROOT / path / 'fetch.sh').read_text(), re.M)[1]


class ManifestTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name) / 'repo'
        for name in ('LeanNative', 'SPEC_CARDS', 'verification/continuity', 'verification/machine-code'):
            shutil.copytree(ROOT / name, self.root / name, symlinks=True, ignore=shutil.ignore_patterns('.lake', '__pycache__'))
        for name in ('TRUSTED.md', 'lean-toolchain', 'runtime/lean_native_rt.c', 'scripts/check_runtime_abi_sync.py'):
            (self.root / name).parent.mkdir(exist_ok=True)
            shutil.copy(ROOT / name, self.root / name)

    def run_script(self, script, *args):
        run = subprocess.run([sys.executable, *([] if 'continuity' in script else ['-I']), '-B', self.root / script, *args],
                             capture_output=True, text=True)
        self.assertIn(run.returncode, (0, 1), run.stderr)
        self.assertNotIn('Traceback', run.stderr)
        return run

    def passes(self, *args, script=MC + 'manifest.py'):
        run = self.run_script(script, *args)
        self.assertEqual(run.returncode, 0, run.stderr)
        return run.stdout

    def fails(self, *reasons, args=(), script=MC + 'manifest.py', only=False):
        """It fails, each of `reasons` is in a message, and with `only` there is no other message."""
        run = self.run_script(script, *args)
        self.assertEqual(run.returncode, 1, run.stdout)
        for reason in reasons:
            self.assertIn(reason, run.stderr)
        if only:
            for line in run.stderr.splitlines():
                self.assertTrue(any(reason in line for reason in reasons), line)

    def replace(self, name, old, new, count=1):
        file = self.root / name
        text = file.read_text(encoding='utf-8')
        self.assertIn(old, text)
        file.write_text(text.replace(old, new, count), encoding='utf-8')

    def append(self, name, text='\n-- planted\n'):
        with open(self.root / name, 'a', encoding='utf-8') as f:
            f.write(text)

    def pin(self):
        """What a careless reviewer would do: accept each manifest as it is."""
        for path in (X86, ARM):
            digest = hashlib.sha256((self.root / path / 'manifest.json').read_bytes()).hexdigest()
            file = self.root / 'verification/continuity/report.py'
            text, n = re.subn(f"'{path}manifest.json': '[0-9a-f]*'", f"'{path}manifest.json': '{digest}'",
                              file.read_text(encoding='utf-8'))
            self.assertEqual(n, 1)
            file.write_text(text, encoding='utf-8')

    def edit_manifest(self, path, change):
        """Writes a manifest that agrees with the planted fault, and its digest in report.py."""
        file = self.root / path / 'manifest.json'
        manifest = json.loads(file.read_text(encoding='utf-8'))
        change(manifest)
        script = 'import json, sys; sys.path.insert(0, sys.argv[1]); import manifest; ' \
                 'open(sys.argv[2], "w", encoding="utf-8").write(manifest.dump(json.load(sys.stdin)))'
        subprocess.run([sys.executable, '-I', '-B', '-c', script, self.root / MC, file], input=json.dumps(manifest),
                       text=True, check=True)
        self.pin()

    def test_tree_as_it_is(self):
        out = self.passes()
        self.assertRegex(out, r'x86-64: ok\. \d+ files, \d+ lines, \d+ forms, [1-9]\d* hardware runs; complete')
        self.assertIn('arm64: ok.', out)
        self.passes(script='verification/continuity/trusted_size.py')

    # Files

    def test_missing_file(self):
        (self.root / MODEL / 'Fetch.lean').unlink()
        self.fails('X86/Fetch.lean: missing file, upstream has it', 'X86/Fetch.lean: missing file, the manifest has it')

    def test_missing_vendor_file(self):
        (self.root / ISA).unlink()
        self.fails('ISA/Memory.lean: missing file, the manifest has it')

    def test_extra_file(self):
        for name in (MODEL + 'Planted.lean', ARM + 'vendor/Arm64/Planted.lean'):
            (self.root / name).write_text('axiom planted : False\n')
        self.fails('X86/Planted.lean: extra file, upstream does not have it',
                   'port/x86-model/x86/lean/X86/Planted.lean: a file of the model that is not in the manifest',
                   'vendor/Arm64/Planted.lean: extra file',
                   'vendor/Arm64/Planted.lean: a file of the model that is not in the manifest', only=True)

    def test_vendor_file_of_upstream(self):
        """Upstream has the file, so only the manifest can tell. With and without a root in the lakefile."""
        name = 'AsmCore/Pure/Align.lean'
        text = subprocess.run(['git', '-c', 'safe.directory=*', '-C', ROOT / ARM / 'upstream', 'show',
                               f'af5086ea93b3b41e989462d01991333ff78d5553:arm64-semantics/{name}'], capture_output=True, check=True)
        (self.root / ARM / 'vendor' / name).write_bytes(text.stdout)
        reason = f'vendor/{name}: a file of the model that is not in the manifest'
        self.fails(reason, only=True)
        self.replace(ARM + 'lakefile.toml', '  "AsmCore.Pure.BitVecOps",', '  "AsmCore.Pure.Align",\n  "AsmCore.Pure.BitVecOps",')
        self.fails(reason, 'lakefile.toml: changed, the manifest has', only=True)

    def test_changed_build_file(self):
        names = ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain')
        for name in names:
            self.append(ARM + name, '\n')
        self.fails(*(f'arm64: {name}: changed, the manifest has' for name in names), only=True)

    def test_roots_that_the_reader_does_not_know(self):
        self.replace(ARM + 'lakefile.toml', '"AsmCore.Memory"', '"«AsmCore».Memory"')
        self.fails('cannot read the roots of Arm64')

    def test_changed_file(self):
        self.append(MODEL + 'Fetch.lean')
        self.append(ISA)
        self.fails('X86/Fetch.lean: changed file, not the content of upstream', 'X86/Fetch.lean: changed, the manifest has',
                   'ISA/Memory.lean: changed file, not the content of upstream', 'ISA/Memory.lean: changed, the manifest has',
                   'part "size"', only=True)

    def test_changed_file_with_changed_manifest(self):
        for path, name in (X86, MODEL + 'Fetch.lean'), (ARM, ISA):
            self.append(name)
            data = (self.root / name).read_bytes()

            def accept(m):
                old = m['files'][name.removeprefix(path)]
                new = [hashlib.sha256(data).hexdigest(), data.count(b'\n')]
                m['files'][name.removeprefix(path)] = new
                m['size']['lines'] += new[1] - old[1]
            self.edit_manifest(path, accept)
        self.fails('X86/Fetch.lean: changed file, not the content of upstream',
                   'ISA/Memory.lean: changed file, not the content of upstream', only=True)

    def test_renamed_file(self):
        (self.root / ISA).rename(self.root / ISA.replace('Memory', 'Storage'))
        self.fails('renamed file: vendor/Arm64/Trusted/ISA/Memory.lean of the manifest is now '
                   'vendor/Arm64/Trusted/ISA/Storage.lean', 'ISA/Storage.lean: extra file, upstream does not have it',
                   'import Arm64.Trusted.ISA.Memory in vendor/')

    def test_link_in_the_model(self):
        # The same words behind a link are not the reviewed file.
        file = self.root / MODEL / 'Fetch.lean'
        file.rename(self.root / 'Fetch.lean')
        file.symlink_to(self.root / 'Fetch.lean')
        self.fails('X86/Fetch.lean: changed file', 'X86/Fetch.lean: a link to a file elsewhere', only=True)

    # Imports

    def test_import_that_is_not_in_the_manifest(self):
        manifest = json.loads((self.root / X86 / 'manifest.json').read_text(encoding='utf-8'))
        name = next(n for n in manifest['not_imported'] if '/x86/lean/X86/' in n)
        module = name.removeprefix('port/x86-model/x86/lean/').removesuffix('.lean').replace('/', '.')
        # Files on which no hardware log depends: of the lowering, and of the two packages that use it.
        for ours in ('lower/X86Lower/Main.lean', 'installed/Installed/Call.lean', 'entry/Entry/Call.lean'):
            with self.subTest(ours):
                kept = (self.root / X86 / ours).read_bytes()
                self.replace(X86 + ours, 'import ', f'import {module}\nimport ')
                self.fails(f'{name}: imported by our theorems but not in the manifest')
                (self.root / X86 / ours).write_bytes(kept)

    def test_arm_import_that_is_not_in_the_manifest(self):
        # `vendor/` has only the files that are imported, so these come from the upstream tree: one below a root of the model, one beside.
        for name in ('AsmCore/Pure/Align.lean', 'ProofLib.lean'):
            show = ['git', '-C', self.root / ARM / 'upstream', 'show', f'{pin(ARM)}:arm64-semantics/{name}']
            file = self.root / ARM / 'vendor' / name
            file.parent.mkdir(exist_ok=True)
            file.write_bytes(subprocess.run(show, check=True, capture_output=True).stdout)
        self.append(ARM + 'entry/lakefile.toml', '\n[[lean_lib]]\nname = "ProofLib"\nsrcDir = "../vendor"\n')
        for ours in ('lower/ArmLower/Main.lean', 'installed/Installed/Call.lean', 'entry/Entry/Call.lean'):
            for module in ('AsmCore.Pure.Align', 'ProofLib'):
                with self.subTest(ours=ours, module=module):
                    kept = (self.root / ARM / ours).read_bytes()
                    self.replace(ARM + ours, 'import ', f'import {module}\nimport ')
                    self.fails(f'vendor/{module.replace(".", "/")}.lean: imported by our theorems but not in the manifest')
                    (self.root / ARM / ours).write_bytes(kept)

    def test_import_that_no_file_has(self):
        self.replace(X86 + 'lower/X86Lower/Main.lean', 'import ', 'import Unknown.Model\nimport ')
        self.fails('import Unknown.Model in lower/X86Lower/Main.lean: 0 files have this name', only=True)

    def test_import_from_elsewhere(self):
        """The package of another repository that the root package uses is no way around the check."""
        for path, cpu in (X86, 'x86-64'), (ARM, 'arm64'):
            self.replace(path + 'entry/Entry/Call.lean', 'import ', 'import LeanSys.Par\nimport ')
        self.fails(*(f'{cpu}: import LeanSys.Par in entry/Entry/Call.lean: 0 files have this name' for cpu in ('x86-64', 'arm64')),
                   only=True)

    def test_manifest_leaves_out_an_import(self):
        def leave_out(m):
            m['size']['lines'] -= m['files'].pop('port/x86-model/x86/lean/X86/Fetch.lean')[1]
            m['size']['files'] -= 1
        self.edit_manifest(X86, leave_out)
        self.fails('X86/Fetch.lean: imported by our theorems but not in the manifest', 'part "size"', only=True)

    # Upstream

    def test_other_commit_is_fetched(self):
        port = self.root / X86 / 'port'
        git = ['git', '-C', port, '-c', 'user.name=t', '-c', 'user.email=t@t', '-c', 'core.hooksPath=/dev/null']
        subprocess.run([*git, 'commit', '-q', '--allow-empty', '--no-gpg-sign', '-m', 'other'], check=True)
        self.fails('other upstream commit: port/ is at', only=True)

    def test_other_commit_is_pinned(self):
        for path in X86, ARM:
            self.replace(path + 'fetch.sh', pin(path), 'a' * 40)
        self.fails('x86-64: other upstream commit: port/ is at', 'arm64: other upstream commit: ' + 'a' * 40,
                   only=True)

    def test_manifest_names_another_commit(self):
        for path in X86, ARM:
            self.edit_manifest(path, lambda m: m['upstream'].update(commit='a' * 40))
        self.fails('x86-64: other upstream:', 'arm64: other upstream:', only=True)

    def test_upstream_is_not_fetched(self):
        shutil.rmtree(self.root / X86 / 'port')
        shutil.rmtree(self.root / ARM / 'upstream')
        self.fails('port/ is missing: run fetch.sh first', 'upstream/ is missing: run fetch.sh first', only=True)
        # `--offline` does what is possible and says what it left out.
        out = self.passes('--offline')
        self.assertIn('NOT CHECKED against upstream: port/', out)
        self.assertIn('NOT CHECKED against upstream: upstream/', out)

    def test_changed_patch(self):
        self.replace(X86 + 'port.patch', '\n+  ', '\n+  /- planted -/ ')
        self.fails('port.patch: changed, the manifest has', 'changed file, not the content of upstream with our patches',
                   'evidence for another revision: port.patch', only=True)

    # Forms and evidence

    def log(self):
        """The only log: with a second one a form could keep its evidence."""
        first, *others = sorted((self.root / X86 / 'lower/evidence').iterdir())
        for log in others:
            log.unlink()
        if others:
            self.passes('--write')
            self.pin()
        return first.relative_to(self.root).as_posix()

    def test_form_without_evidence(self):
        self.replace(FORMS, '.imul, .div', '.imul, .imul3, .div')
        self.replace(FORMS, '| imul | div', '| imul | imul3 | div')
        self.fails("form without hardware evidence: ('imul3',)", 'form that is not in the manifest',
                   'evidence for another revision', only=True)

    def test_form_missing_in_the_list(self):
        self.replace(FORMS, '.imul, .div', '.imul')
        self.fails('the list `forms` has no div', 'evidence for another revision', only=True)

    def test_list_that_the_reader_does_not_know(self):
        self.replace(FORMS, '.imul, .div', '.imul, if true then .div else .div')
        self.fails('x86-64: Forms.lean: ', 'evidence for another revision', only=True)

    def test_row_missing_in_the_log(self):
        log = self.root / self.log()
        lines = [ln for ln in log.read_text().split('\n') if not ln.startswith('POPCNT ')]
        log.write_text('\n'.join(lines))
        self.fails('form without hardware evidence: POPCNT r64, r64', 'the test did not pass', 'part "evidence"',
                   'part "forms"', only=True)

    def test_difference_in_the_log(self):
        log = self.root / self.log()
        text, n = re.subn(r'(?m)^(POPCNT r64, r64 +\d+ +)0 ', r'\g<1>1 ', log.read_text())
        self.assertEqual(n, 1)
        log.write_text(text)
        self.fails('form POPCNT r64, r64 has', 'and 1 differences', 'part "evidence"', only=True)

    def test_evidence_for_another_revision(self):
        for name in ('LeanNative/Backend/TargetIR.lean', X86 + 'lower/X86Lower/Mem.lean', X86 + 'lower/test/hardware.c'):
            with self.subTest(name):
                self.append(name, '\n')
                self.fails(f'evidence for another revision: {name} is not the one that was tested')

    def test_evidence_for_another_model(self):
        self.replace(self.log(), 'upstream 3237c149', 'upstream 00000000')
        self.fails('evidence for another revision: upstream is not', 'part "evidence"', only=True)

    def test_log_that_does_not_name_a_file(self):
        """Each file, in each log of both CPUs, also if the manifest is written again."""
        for cpu, count in (X86, 13), (ARM, 12):
            for log in sorted((self.root / cpu / 'lower/evidence').iterdir()):
                text = log.read_text()
                lines = [ln for ln in text.split('\n') if ln.startswith('file ')]
                self.assertEqual(len(lines), count)
                for line in lines:
                    with self.subTest(log=log.name, line=line):
                        log.write_text(text.replace(line + '\n', ''))
                        reason = f'{log.name}: does not say which {line.split("  ")[1]} it tested'
                        self.fails(reason, args=['--offline'])
                        self.fails(reason, args=['--offline', '--write'])
                log.write_text(text)

    def test_log_that_names_another_file(self):
        log = self.root / self.log()
        name = X86 + 'lower/X86Lower/Search.lean'
        digest = hashlib.sha256((self.root / name).read_bytes()).hexdigest()
        log.write_text(log.read_text().replace('\nlog\n', f'\nfile {digest}  {name}\nlog\n', 1))
        self.fails(f'names {name}, which is not in the list `bound`')

    def test_no_evidence(self):
        shutil.rmtree(self.root / X86 / 'lower/evidence')
        self.fails('there is no hardware evidence', 'form without hardware evidence: RET')

    def arm_with_forms(self):
        """ArmLower with a list of two forms and a run on each core."""
        bound = ['lower/ArmLower/Forms.lean', 'lower/ArmLower/Emit.lean', 'lower/ArmLower/Encode.lean', 'lower/test/Snippets.lean',
                 'lower/test/forms-spark.tsv', '/LeanNative/Backend/TargetIR.lean', '/LeanNative/Roadmap/Loop/Lang.lean',
                 '/LeanNative/Roadmap/Loop/Mach/Code.lean', 'difftest/emitted.py', 'difftest/cases.py', 'difftest/compare.py', 'difftest/Run.lean']
        for name in bound:
            if not name.startswith('/') and not (self.root / ARM / name).exists():
                (self.root / ARM / name).write_text('-- a new file\n')
        (self.root / TABLE).write_text(
            'number\tword\tform\tequal\tdifferent\terror\tverdict\tnote\n'
            '0\taa0003e0\torr\t552\t0\t0\tagrees\t\n1\td65f03c0\tret\t12\t0\t0\tagrees\t\n')
        shutil.rmtree(self.root / ARM / 'lower/evidence', ignore_errors=True)
        (self.root / ARM / 'lower/evidence').mkdir()
        self.arm_log(bound)

    def arm_log(self, bound):
        commit = re.search('^pin=(.*)$', (self.root / ARM / 'fetch.sh').read_text(), re.M)[1]
        head = ['test emitted.py', 'date 2026-12-26', f'upstream {commit}', 'system Linux', 'seed 1', 'cases 560']
        names = [n[1:] if n.startswith('/') else ARM + n for n in bound]
        head += [f'file {hashlib.sha256((self.root / n).read_bytes()).hexdigest()}  {n}' for n in names]
        body = ['log', f'core 1: {X925}', '2 forms, 2 agree; 560 cases, 560 equal', 'planted fault found', 'passed', '']
        text = '\n'.join(head + body)
        (self.root / ARM_LOG).write_text(text)
        (self.root / ARM_LOG_2).write_text(text.replace(X925, A725))

    def test_arm_with_evidence_is_complete(self):
        self.arm_with_forms()
        self.assertIn('2 forms, 2 hardware runs; complete', self.passes('--write'))
        self.pin()
        self.passes()

    def test_arm_wrong_run(self):
        self.arm_with_forms()
        for file, old, new, reason in (
                (TABLE, '552\t0\t0\tagrees', '551\t1\t0\tBLOCKED', 'line 0 of the table does not say'),
                (TABLE, '552\t0\t0', '551\t0\t1', 'form aa0003e0 orr has 552 cases and 1 differences'),
                (TABLE, '552\t0', '0\t0', 'form aa0003e0 orr has 0 cases'),
                (ARM_LOG, '560 equal', '559 equal', 'the test did not pass'),
                (ARM_LOG, 'planted fault found\n', '', 'the test did not pass'),
                (ARM_LOG, f'core 1: {X925}\n', '', 'does not name one processor')):
            with self.subTest(new or old):
                text = (self.root / file).read_text()
                self.replace(file, old, new)
                self.fails(reason, args=['--write'])
                (self.root / file).write_text(text)

    def test_arm_without_valid_evidence(self):
        """A run at another revision or no run is an error, and no manifest is written."""
        forms = ARM + 'lower/ArmLower/Forms.lean'
        self.arm_with_forms()
        self.passes('--write')
        self.pin()
        self.passes()
        manifest = self.root / ARM / 'manifest.json'
        complete = manifest.read_text()
        for change, reason in ((lambda: self.append(forms), f'evidence for another revision: {forms} is not'),
                               (lambda: [(self.root / log).unlink() for log in (ARM_LOG, ARM_LOG_2)], 'there is no hardware evidence')):
            change()
            self.fails(reason)
            self.fails(reason, args=['--write'])
            self.assertEqual(manifest.read_text(), complete)

    def test_arm_logs_of_this_repository(self):
        """The runs that are here: for each core a changed file that a log names, and no log at all."""
        name = 'LeanNative/Roadmap/Loop/Mach/Code.lean'
        logs = sorted(p.name for p in (self.root / ARM / 'lower/evidence').iterdir())
        self.assertEqual(logs, ['cortex-a725-seed1.txt', 'cortex-x925-seed1.txt'])
        self.append(name, '\n')
        self.fails(*(f'lower/evidence/{log}: evidence for another revision: {name} is not' for log in logs))
        shutil.rmtree(self.root / ARM / 'lower/evidence')
        self.fails('arm64: the lowering has a list of forms, but there is no hardware evidence',
                   'arm64: form without hardware evidence: ')

    def test_one_run_for_each_processor(self):
        """The run of one core under both names, a missing core and an unlisted one."""
        evidence = self.root / ARM / 'lower/evidence'
        x925, a725 = evidence / 'cortex-x925-seed1.txt', evidence / 'cortex-a725-seed1.txt'
        kept = x925.read_text()
        missing = f'0 hardware logs instead of one for the processor {X925}'
        for text, reasons in ((a725.read_text(), (missing, f'2 hardware logs instead of one for the processor {A725}')),
                              (None, (missing,)),
                              (kept.replace(X925, 'MIDR 0x0'), (missing, 'is not in the list `processors` of manifest.py: MIDR 0x0'))):
            with self.subTest(reasons[-1]):
                x925.unlink()
                if text is not None:
                    x925.write_text(text)
                self.fails(*reasons, args=['--write'], only=True)
                self.fails(*reasons, 'part "evidence"')
                x925.write_text(kept)
        self.passes()

    # Review

    def test_changed_manifest_needs_a_reviewed_digest(self):
        self.edit_manifest(X86, lambda m: m['not_tested'].pop())
        shutil.copy(ROOT / 'verification/continuity/report.py', self.root / 'verification/continuity/report.py')
        reason = 'x86-64/manifest.json changed. Reviewers must read the change'
        self.fails(reason, 'part "not_tested" of the manifest is not what the files give', only=True)
        self.fails(reason, script='verification/continuity/trusted_size.py')

    def test_every_part_is_compared(self):
        """Each part of a manifest with a wrong value and an accepted digest."""
        whole = (self.root / X86 / 'manifest.json').read_text(encoding='utf-8')
        for part in json.loads(whole):
            with self.subTest(part):
                def spoil(m):
                    value = m[part]
                    if isinstance(value, dict):
                        value[next(iter(value))] = [0]
                    else:
                        m[part] = value[1:]
                self.edit_manifest(X86, spoil)
                self.fails('x86-64: ')
                (self.root / X86 / 'manifest.json').write_text(whole, encoding='utf-8')
        self.pin()
        self.passes()

    def test_third_manifest(self):
        shutil.copytree(self.root / ARM, self.root / MC / 'riscv', symlinks=True)
        self.fails('are not the reviewed list', only=True)

    def add_entry(self, path):
        lines = (self.root / path).read_bytes().count(b'\n')
        self.replace('TRUSTED.md', '\n## Not trusted\n', f'\n`{path}`, {lines} lines\n\n## Not trusted\n')

    def test_incomplete_manifest_is_no_entry(self):
        self.edit_manifest(ARM, lambda m: m.update(status='incomplete: planted'))
        self.add_entry(ARM + 'manifest.json')
        self.fails('arm64/manifest.json cannot be a trusted entry: incomplete: planted',
                   'part "status" of the manifest is not what the files give', only=True)

    def test_part_of_a_model_is_no_entry(self):
        self.add_entry(ISA)
        self.fails('Memory.lean is part of a CPU model; the entry must name its manifest.json', only=True)

    # Size

    def test_size_counts_the_files_behind_an_entry(self):
        script = 'verification/continuity/trusted_size.py'
        self.add_entry(X86 + 'manifest.json')
        self.fails('TRUSTED_SIZE.md is not what the files give', script=script, only=True)
        self.passes('--write', script=script)
        size = json.loads((self.root / X86 / 'manifest.json').read_text(encoding='utf-8'))['size']
        page = (self.root / 'verification/continuity/TRUSTED_SIZE.md').read_text(encoding='utf-8')
        row = f'| `{X86}manifest.json` | {size["files"]:,} | {size["lines"]:,} |'
        self.assertIn(row, page.split('## Experimental')[0])

    def test_total_has_the_files_that_are_no_entry(self):
        script = 'verification/continuity/trusted_size.py'
        size = json.loads(self.run_report_size())
        files = {**{p: s['lines'] for p, s in size['product'].items()}, **size['named_without_entry']}
        self.assertEqual(len(files), len(size['product']) + len(size['named_without_entry']))
        for path, lines in files.items():
            self.assertEqual((self.root / path).read_bytes().count(b'\n'), lines, path)
        page = (self.root / 'verification/continuity/TRUSTED_SIZE.md').read_text(encoding='utf-8')
        self.assertIn(f'| **Entries and named files** | **{len(files):,}** | **{sum(files.values()):,}** | |', page)
        # A file of a model that is an entry counts once.
        self.add_entry(ARM + 'manifest.json')
        self.replace('TRUSTED.md', '\n## Not trusted\n', f'\nSee `{ISA}`.\n\n## Not trusted\n')
        self.assertNotIn(ISA, json.loads(self.run_report_size())['named_without_entry'])

    def run_report_size(self):
        run = subprocess.run([sys.executable, '-B', '-c', 'import json, report; print(json.dumps(report.trusted_size()))'],
                             cwd=self.root / 'verification/continuity', capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        return run.stdout

    def test_grown_file_changes_the_size(self):
        self.append('runtime/lean_native_rt.c', '\n')
        self.fails('TRUSTED_SIZE.md is not what the files give', script='verification/continuity/trusted_size.py', only=True)

    def test_change_against_a_base(self):
        script = 'verification/continuity/trusted_size.py'
        git = ['git', '-C', self.root, '-c', 'user.name=t', '-c', 'user.email=t@t', '-c', 'core.hooksPath=/dev/null',
               '-c', 'commit.gpgsign=false']
        subprocess.run([*git, 'init', '-q'], check=True)
        # As on `main` before there were manifests, and then with them.
        subprocess.run([*git, 'add', 'TRUSTED.md', 'LeanNative', 'SPEC_CARDS', 'runtime', 'lean-toolchain', 'scripts'], check=True)
        subprocess.run([*git, 'commit', '-q', '-m', 'base'], check=True)
        self.assertIn('manifest.json  (new)', self.passes('--base', 'HEAD', script=script))
        subprocess.run([*git, 'add', X86 + 'manifest.json', ARM + 'manifest.json'], check=True)
        subprocess.run([*git, 'commit', '-q', '-m', 'manifests'], check=True)
        self.append('runtime/lean_native_rt.c', '\n\n\n')
        self.append('LeanNative/Backend/RuntimeAbi.lean', '\n\n')
        out = self.passes('--write', '--base', 'HEAD', script=script)
        self.assertRegex(out, r'product +1 +\d+ +\+3  runtime/lean_native_rt\.c\n')
        self.assertRegex(out, r'named +1 +\d+ +\+2  LeanNative/Backend/RuntimeAbi\.lean\n')
        self.assertRegex(out, r'product +5 +\d+ +\+3  TOTAL, \+0 files')
        named = len(json.loads(self.run_report_size())['named_without_entry'])
        self.assertRegex(out, rf'named +{named} +\d+ +\+2  TOTAL, \+0 files')
        self.assertRegex(out, rf'product\+named +{5 + named} +\d+ +\+5  TOTAL, \+0 files')
        self.assertRegex(out, r'experimental +\d+ +\d+ +\+0  TOTAL, \+0 files')
        self.fails('git does not know the base nowhere', args=('--base', 'nowhere'), script=script, only=True)


if __name__ == '__main__':
    unittest.main()
