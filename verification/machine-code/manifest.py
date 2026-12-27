"""Checks the manifests of the CPU models: `python3 -I manifest.py`. See MANIFEST.md.

Everything is computed again from the files, the pinned upstream commit and the hardware logs, and only then compared
with the manifest. `--write` writes the manifests; it cannot write their digests in `report.py`.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / 'verification/continuity'))
import report  # noqa: E402

# `package`: the Lake package of the lowering; its lakefiles say where modules are. `users`: further packages whose theorems are about the
# model; their imports count too. `model`: the folder with the model.
# `forms`: the list of instruction forms. `bound`: every file of this repository that decides the cases of the hardware test, `/` for the
# root; each log must name exactly these. `Depends.lean` found them.
# `processors`: as the logs name them; there must be exactly one log for each.
# `upstream`: what `fetch.sh` fetches, and the folder in that repository that `model` holds.
CPUS = {
    'x86-64': dict(package='lower', users=['entry'], model='port/x86-model', upstream=('port', 'x86-model'), patches=['port.patch'],
                   licence=('Apache-2.0; opcode maps from Intel XED (Apache-2.0); formula shapes from Cephes (own terms)',
                            ['port/LICENSE', 'port/NOTICE', 'port/x86-model/x86/NOTICE', 'port/x86-model/x86-user/NOTICE',
                             'port/x86-model/third_party/xed/LICENSE', 'port/x86-model/third_party/cephes/readme']),
                   theorem='X86Lower.emit_forms', not_tested=[('lower/HARDWARE.md', '## Not covered')],
                   forms='lower/X86Lower/Forms.lean',
                   bound=['/LeanNative/Backend/TargetIR.lean', 'kernels/Kernels/MemRules.lean', 'kernels/Kernels/Rules.lean',
                          'kernels/Kernels/WideHost.lean', 'lower/X86Lower/Base.lean', 'lower/X86Lower/Emit.lean',
                          'lower/X86Lower/Forms.lean', 'lower/X86Lower/Mem.lean', 'lower/X86Lower/Rules.lean',
                          'lower/X86Lower/VecIns.lean', 'lower/test/Hardware.lean', 'lower/test/hardware.c',
                          'lower/test/hardware.sh'],
                   processors=['AMD Ryzen 9 9950X 16-Core Processor            , signature 0xb40f40, in a virtual machine'],
                   # written by hand from the files, for readers; no check relies on it
                   summaries={'lower/HARDWARE.md': 'Runs without a log here: AMD EPYC 9575F, 276 forms, seed 1; before KMOVW was '
                              'added, 275 forms on AMD Ryzen 9 9950X3D, seeds 1 and 2, and on an AMD EPYC with signature 0xb40f40, seed 1; '
                              '512 cases for each form, 0 differences'}),
    'arm64': dict(package='lower', users=['entry'], model='vendor', upstream=('upstream', 'arm64-semantics'), patches=[],
                  licence=('Apache-2.0', ['vendor/LICENSE']),
                  theorem='ArmLower.emit_forms', not_tested=[('lower/HARDWARE.md', '## Not covered'), ('README.md', '## Not done')],
                  forms='lower/ArmLower/Forms.lean',
                  bound=['/LeanNative/Backend/TargetIR.lean', '/LeanNative/Roadmap/Loop/Lang.lean',
                         '/LeanNative/Roadmap/Loop/Mach/Code.lean', 'lower/ArmLower/Forms.lean', 'lower/ArmLower/Emit.lean',
                         'lower/ArmLower/Encode.lean', 'lower/test/Snippets.lean', 'lower/test/forms-spark.tsv', 'difftest/emitted.py', 'difftest/cases.py',
                         'difftest/compare.py', 'difftest/Run.lean'],
                  processors=['MIDR 0x410fd851, part 0xd85 Cortex-X925, implementer 0x41',
                              'MIDR 0x410fd871, part 0xd87 Cortex-A725, implementer 0x41'],
                  summaries={'results/difftest-spark-hardware.md': 'Snippets, not forms: Cortex-X925 and Cortex-A725, 25 December '
                             '2026, 100 seeds; 71 of 74 snippets agree',
                             'results/difftest-qemu10.0.13-vl128-100seeds.tsv': 'The same snippets under qemu, not on hardware'}),
}
BUILD_FILES = ('lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain')
LEAN_ITSELF = ('Init', 'Std', 'Lean')
# What `lakefile.lean` of the root package requires from other repositories. Only files below `LeanNative/` may import it, and only while no
# package here has a file of that name. It cannot import the model: it does not require this repository.
ELSEWHERE = ('LeanSys',)


class Refused(Exception):
    """The rest of this manifest cannot be computed."""


def count_lines(data):
    """As `countLines` of the lint."""
    return data.count(b'\n') + (not data.endswith(b'\n') and data != b'')


def entry(path):
    data = path.read_bytes()
    return [hashlib.sha256(data).hexdigest(), count_lines(data)]


def blob(path):
    """Git's name for the content of a file or link."""
    data = os.fsencode(os.readlink(path)) if path.is_symlink() else path.read_bytes()
    return hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()


def walk(folder):
    """All files below `folder` but Lake's build products."""
    for at, folders, files in os.walk(folder):
        folders[:] = [f for f in folders if f != '.lake' and not (Path(at) / f).is_symlink()]
        yield from (Path(at) / f for f in files)
        yield from (p for p in map(Path(at).joinpath, os.listdir(at)) if p.is_symlink() and p.is_dir())


class Check:
    def __init__(self, cpu, offline):
        self.cpu, self.offline, self.errors, self.notes = cpu, offline, [], []
        self.dir = HERE / cpu
        self.config = CPUS[cpu]
        self.model = self.dir / self.config['model']

    def error(self, text):
        if text not in self.errors:
            self.errors.append(text)

    def name(self, path):
        return Path(path).relative_to(self.dir).as_posix()

    # Upstream

    def pin(self):
        text = (self.dir / 'fetch.sh').read_text(encoding='utf-8')
        pins = re.findall(r'^pin=([0-9a-f]{40})$', text, re.M)
        urls = re.findall(r'remote add origin (https://\S+)$', text, re.M)
        if len(pins) != 1 or len(urls) != 1:
            raise Refused('fetch.sh does not name one full commit and one URL')
        return urls[0], pins[0]

    def git(self, *args, index=None):
        """Git in the fetched repository, without network, hooks and settings of the user."""
        env = dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM='1')
        for name in ('GIT_DIR', 'GIT_WORK_TREE', 'GIT_INDEX_FILE'):
            env.pop(name, None)
        if index:
            env['GIT_INDEX_FILE'] = index
        run = subprocess.run(['git', '-c', 'core.hooksPath=/dev/null', '-c', 'core.fsmonitor=false', '-c', 'safe.directory=*',
                              '-C', str(self.dir / self.config['upstream'][0]), *args], env=env, capture_output=True)
        if run.returncode:
            raise Refused(f'git {args[0]} in the upstream tree: {run.stderr.decode(errors="replace").strip()}')
        return run.stdout

    def upstream_blobs(self, commit):
        """Path in `model` to blob for each file of the pinned commit, with the local patches. A commit is named by the
        hash of its content, down to each file, so it does not matter where the objects come from."""
        folder = self.config['upstream'][1] + '/'
        with tempfile.TemporaryDirectory() as tmp:
            index = os.path.join(tmp, 'index')
            self.git('read-tree', commit, index=index)
            for patch in self.config['patches']:
                self.git('apply', '--cached', '--whitespace=nowarn', str(self.dir / patch), index=index)
            listed = self.git('ls-files', '-s', '-z', '--', folder, index=index)
        blobs = {}
        for line in listed.split(b'\0')[:-1]:
            meta, path = line.split(b'\t', 1)
            blobs[os.fsdecode(path).removeprefix(folder)] = meta.split()[1].decode()
        return blobs

    def check_upstream(self):
        """The model is the pinned commit with the patches of this repository, file by file."""
        fetched, folder = self.config['upstream']
        _, commit = self.pin()
        if not (self.dir / fetched).is_dir():
            if self.offline:
                self.notes.append(f'NOT CHECKED against upstream: {fetched}/ is missing')
                return
            raise Refused(f'{fetched}/ is missing: run fetch.sh first')
        whole = self.model.is_relative_to(self.dir / fetched)
        if whole:
            head = self.git('rev-parse', 'HEAD').decode().strip()
            if head != commit:
                raise Refused(f'other upstream commit: {fetched}/ is at {head}, fetch.sh pins {commit}')
        else:
            try:
                self.git('cat-file', '-e', commit + '^{commit}')
            except Refused:
                raise Refused(f'other upstream commit: {commit} is not in {fetched}/') from None
        expected = self.upstream_blobs(commit)
        present = {p.relative_to(self.model).as_posix(): p for p in walk(self.model)}
        for path in sorted(expected.keys() - present.keys()) if whole else ():
            self.error(f'{self.config["model"]}/{path}: missing file, upstream has it')
        for path, file in sorted(present.items()):
            if path not in expected:
                self.error(f'{self.config["model"]}/{path}: extra file, upstream does not have it')
            elif blob(file) != expected[path]:
                self.error(f'{self.config["model"]}/{path}: changed file, not the content of upstream with our patches')

    # Imports

    def packages(self):
        """The folders with modules, as (source folder, library or None, is it our own?). They come from the lakefiles,
        starting at the lowering and its users."""
        starts = [self.dir / name for name in (self.config['package'], *self.config.get('users', []))]
        found, todo, seen, self.package_dirs = [], starts, set(), []
        while todo:
            package = todo.pop().resolve()
            if package in seen:
                continue
            seen.add(package)
            if package == ROOT:
                found.append((ROOT, None, False))
                continue
            if not (package / 'lakefile.toml').is_file():
                raise Refused(f'{os.path.relpath(package, self.dir)}: no lakefile.toml')
            lake = tomllib.loads((package / 'lakefile.toml').read_text(encoding='utf-8'))
            for need in lake.get('require', []):
                if 'path' not in need:
                    raise Refused(f'{self.name(package)}: a required package has no path')
                todo.append(package / need['path'])
            for lib in lake.get('lean_lib', []):
                source = (package / lake.get('srcDir', '.') / lib.get('srcDir', '.')).resolve()
                # As Lake: the modules that `globs` gives, else `roots`, else the name of the library. Of each, its first part
                # counts with all modules below it, so a file that upstream has and no root names is found too.
                roots = lib.get('globs', lib.get('roots', [lib['name']]))
                roots = [roots] if isinstance(roots, str) else roots
                if not roots or not all(isinstance(r, str) and re.fullmatch(r'\w+(\.\w+)*(\.[+*])?', r) for r in roots):
                    raise Refused(f'{self.name(package)}: cannot read the roots of {lib["name"]}')
                for root in sorted({r.split('.')[0] for r in roots}):
                    found.append((source, root, not source.is_relative_to(self.model)))
                if source.is_relative_to(self.model) and package not in self.package_dirs:
                    self.package_dirs.append(package)
        return found

    @staticmethod
    def modules(source, root):
        """The file of the module `root` and all modules below it."""
        return {p for p in [source / f'{root}.lean', *walk(source / root)] if p.suffix == '.lean' and p.is_file()}

    def closure(self):
        """The files of the model that the theorems import, directly or not."""
        packages = self.packages()
        sources = sorted({source for source, _, _ in packages})
        todo = []
        for source, lib, ours in packages:
            if ours:
                todo += self.modules(source, lib)
        if not todo:
            raise Refused('no theorem found')
        self.theorems, seen, asked = len(todo), set(), {}
        while todo:
            file = todo.pop()
            if file in seen:
                continue
            seen.add(file)
            if not file.resolve().is_relative_to(self.model if file.is_relative_to(self.model) else ROOT):
                self.error(f'{os.path.relpath(file, self.dir)}: a link to a file elsewhere')
            for module in report.imported_modules(file.read_text(encoding='utf-8')):
                if module.split('.')[0] in LEAN_ITSELF:
                    continue
                if module not in asked:
                    asked[module] = [p for s in sources if (p := s / (module.replace('.', '/') + '.lean')).is_file()]
                if not asked[module] and module.split('.')[0] in ELSEWHERE and file.is_relative_to(ROOT / 'LeanNative'):
                    continue
                if len(asked[module]) != 1:
                    self.error(f'import {module} in {os.path.relpath(file, self.dir)}: '
                               f'{len(asked[module])} files have this name')
                todo += asked[module]
        self.others = {self.name(p) for source, lib, ours in packages if lib and not ours for p in self.modules(source, lib)}
        return {self.name(p) for p in seen if p.is_relative_to(self.model)}

    def model_files(self):
        files = self.closure()
        others = self.others - files
        build = {self.name(folder / name) for folder in self.package_dirs for name in BUILD_FILES if (folder / name).is_file()}
        return [{name: entry(self.dir / name) for name in sorted(names)} for names in (files, others, build)]

    def patches(self):
        out = {}
        for name in self.config['patches']:
            text = (self.dir / name).read_text(encoding='utf-8')
            out[name] = entry(self.dir / name) + [len(re.findall(r'^diff --git ', text, re.M)),
                                                  len(re.findall(r'^\+(?!\+\+ )', text, re.M)),
                                                  len(re.findall(r'^-(?!-- )', text, re.M))]
        return out

    # Forms and evidence

    def check_bound(self, label, files):
        """The log must name exactly the files of `bound`, whatever it says about itself. A definition that the cases newly
        reach needs an edit of a file that reached it, so of one of these, and then a new run, whose list `Depends.lean` makes.
        For x86 this also checks that each instruction `Form.insn` names has a definition in one of them."""
        prefix = self.dir.relative_to(ROOT).as_posix() + '/'
        bound = {name[1:] if name.startswith('/') else prefix + name for name in self.config['bound']}
        for name in sorted(bound - files.keys()):
            self.error(f'{label}: does not say which {name} it tested')
        for name in sorted(files.keys() - bound):
            self.error(f'{label}: names {name}, which is not in the list `bound` of manifest.py')
        if self.cpu != 'x86-64':
            return
        text = (self.dir / self.config['forms']).read_text(encoding='utf-8')
        cases = re.findall(r'^  \| .*? => (.*)$', text.split('def Form.insn', 1)[1].split('/--', 1)[0], re.M)
        used = set(re.findall(r'(?<![\w.])(?:X86Lower\.|Kernels\.)?([A-Za-z_]\w*)', '\n'.join(cases)))
        where = {}
        for folder in ('lower/X86Lower', 'kernels/Kernels'):
            for p in sorted((self.dir / folder).glob('*.lean')):
                for name in re.findall(r'^(?:def|abbrev) (\w+)\b[^\n]*: (?:X86\.)?Instr\b', p.read_text(encoding='utf-8'), re.M):
                    where.setdefault(name, []).append(prefix + self.name(p))
        for name in sorted(used & where.keys()):
            if not set(where[name]) & files.keys():
                self.error(f'{label}: does not say which {name} it tested, defined in {where[name][0]}')

    def log(self, path):
        """One hardware run: what identifies it, and the rows of its forms."""
        label = self.name(path)
        lines = path.read_text(encoding='utf-8').splitlines()
        if 'log' not in lines:
            raise Refused(f'{label}: no log')
        head, rows = {}, {}
        files = {}
        for line in lines[:lines.index('log')]:
            key, _, value = line.partition(' ')
            if key == 'file':
                digest, _, name = value.partition('  ')
                files[name] = digest
            elif key in head:
                raise Refused(f'{label}: {key} occurs twice')
            else:
                head[key] = value
        body = lines[lines.index('log') + 1:]
        need = {'date', 'upstream', 'system', 'seed', 'cases'}
        if not need <= head.keys():
            raise Refused(f'{label}: does not state {sorted(need - head.keys())}')
        cpu = [m[1] for ln in body if (m := re.fullmatch(r'(?:processor: |core \d+: (?=MIDR ))(.*)', ln))]
        if len(cpu) != 1:
            raise Refused(f'{label}: does not name one processor')
        _, commit = self.pin()
        revision = [('upstream', head['upstream'], commit)]
        for i, patch in enumerate(self.config['patches']):
            revision.append((patch, head.get('patch'), entry(self.dir / patch)[0]))
        for name, digest in files.items():
            now = ROOT / name
            revision.append((name, digest, entry(now)[0] if now.is_file() else None))
        self.check_bound(label, files)
        for name in [name for name, tested, now in revision if tested != now]:
            self.error(f'{label}: evidence for another revision: {name} is not the one that was tested')
        for name, cases, differences in self.rows(label, body, int(head['cases'])):
            if name in rows:
                self.error(f'{label}: form {name} occurs twice')
            if differences or not cases:
                self.error(f'{label}: form {name} has {cases} cases and {differences} differences')
            rows[name] = cases
        run = dict(sha256=entry(path)[0], cpu=cpu[0], date=head['date'], system=head['system'], seed=int(head['seed']),
                   cases_per_form=int(head['cases']) if self.cpu == 'x86-64'
                   else [min(rows.values(), default=0), max(rows.values(), default=0)],
                   forms=len(rows), cases=sum(rows.values()) if self.cpu == 'x86-64' else int(head['cases']), differences=0)
        return run, rows

    def table(self):
        """Name, cases and differences of each ARM form, from the table of `difftest/emitted.py`. A comparison counts for several
        forms, so the cases do not add up to those of the run."""
        name = 'lower/test/forms-spark.tsv'
        lines = (self.dir / name).read_text(encoding='utf-8').splitlines()
        columns = lines[0].split('\t')
        if columns[:3] != ['number', 'word', 'form'] or len(lines) < 2 or any(ln.count('\t') != len(columns) - 1 for ln in lines):
            raise Refused(f'{name}: not the table of emitted.py')
        for number, line in enumerate(lines[1:]):
            row = dict(zip(columns, line.split('\t')))
            if row['number'] != str(number) or row['verdict'] != 'agrees':
                self.error(f'{name}: line {number} of the table does not say that the form agrees')
            bad = int(row['different']) + int(row['error'])
            yield f'{row["word"]} {row["form"]}', int(row['equal']) + bad, bad

    def rows(self, label, body, cases):
        if self.cpu == 'arm64':
            # The runs on all processors give the same table.
            rows = list(self.table())
            for line in (f'{len(rows)} forms, {len(rows)} agree; {cases} cases, {cases} equal', 'planted fault found', 'passed'):
                if body.count(line) != 1:
                    self.error(f'{label}: the test did not pass: no line "{line}"')
            yield from rows
            return
        found = [m for ln in body if (m := re.fullmatch(r'(\S.*?) +(\d+) +(\d+) +(\d+) +([CPAZSO]*) +(\d+)', ln))]
        total = len(found)
        if (body[-1] != 'passed'
                or f'{total} forms, 0 without cases, 0 with differences; {total * cases} cases, 0 differences' not in
                '\n'.join(body)
                or f'{total} forms, 0 without cases, {total} with differences; {total} cases, {total} differences' not in
                body[-2]):
            self.error(f'{label}: the test did not pass')
        for m in found:
            yield m[1], int(m[2]), int(m[3])

    def forms(self):
        """The forms that the lowering can emit, with the hardware runs that cover each."""
        runs, covered = {}, {}
        for path in sorted((self.dir / 'lower/evidence').glob('*')):
            run, rows = self.log(path)
            runs[self.name(path)] = run
            for name, cases in rows.items():
                covered.setdefault(name, {})[self.name(path)] = cases
        listed = self.dir / self.config['forms']
        if self.cpu == 'x86-64':
            names = x86_forms(listed.read_text(encoding='utf-8'))
        else:
            # Lean computes the list by running `emit`; `FormsTested.lean` compares it with this table.
            names = [name for name, _, _ in self.table()]
        if not runs:
            self.error('the lowering has a list of forms, but there is no hardware evidence')
        tested = [run['cpu'] for run in runs.values()]
        for cpu in self.config['processors']:
            if tested.count(cpu) != 1:
                self.error(f'{tested.count(cpu)} hardware logs instead of one for the processor {cpu}')
        for cpu in sorted(set(tested) - set(self.config['processors'])):
            self.error(f'hardware log for a processor that is not in the list `processors` of manifest.py: {cpu}')
        for name in names:
            if name not in covered:
                self.error(f'form without hardware evidence: {name}')
        for name in covered.keys() - set(names):
            self.error(f'evidence for a form that the lowering does not have: {name}')
        return {name: covered.get(name, {}) for name in names}, runs

    def not_tested(self):
        file, heading = next(((f, h) for f, h in self.config['not_tested'] if (self.dir / f).is_file()), (None, None))
        if not file:
            raise Refused('no file says what was not tested')
        text = (self.dir / file).read_text(encoding='utf-8')
        if text.count(heading + '\n') != 1:
            raise Refused(f'{file}: no section {heading}')
        section = text.split(heading + '\n', 1)[1].split('\n## ', 1)[0]
        return [' '.join(item.split()) for item in re.split(r'^- ', section, flags=re.M)[1:]]

    # The manifest

    def compute(self, old):
        if old:
            # First, because the rest stops at a patch that does not apply.
            self.compare_part('patches', old['patches'], self.patches(), {})
        self.check_upstream()
        url, commit = self.pin()
        licence, files = self.config['licence']
        if self.offline and not self.model.is_dir():
            self.notes.append(f'NOT CHECKED: files and imports, {self.config["model"]}/ is missing')
            model = [old[key] for key in ('files', 'not_imported', 'build_files')]
            licences = old['licence']['files']
        else:
            model = self.model_files()
            licences = {name: entry(self.dir / name) for name in files}
        forms, runs = self.forms()
        return {
            'cpu': self.cpu,
            # Anything that is missing is an error, so no other value is written. `report.py` accepts no other for an entry.
            'status': 'complete',
            'upstream': {'url': url, 'commit': commit, 'path': self.config['upstream'][1]},
            'licence': {'id': licence, 'files': licences},
            'size': {'files': len(model[0]), 'lines': sum(n for _, n in model[0].values())},
            'patches': self.patches(),
            'forms_from': {'list': self.config['forms'], 'complete_by': self.config['theorem']},
            'evidence': runs,
            'evidence_not_by_form': {name: [entry(self.dir / name)[0], says]
                                     for name, says in self.config['summaries'].items()},
            'not_tested': self.not_tested(),
            'forms': forms,
            'files': model[0],
            'not_imported': model[1],
            'build_files': model[2],
        }

    def compare_part(self, part, was, now, fresh):
        """`fresh`: digest to name of the files that the manifest does not have."""
        texts = {'files': 'imported by our theorems but not in the manifest',
                 'not_imported': 'a file of the model that is not in the manifest'}
        for name in sorted(was.keys() - now.keys()):
            if (self.dir / name).is_file():
                self.error(f'{name}: in part "{part}" of the manifest, but it does not belong there')
            elif was[name][0] in fresh:
                self.error(f'renamed file: {name} of the manifest is now {fresh[was[name][0]]}')
            else:
                self.error(f'{name}: missing file, the manifest has it')
        for name in sorted(now.keys() - was.keys()):
            self.error(f'{name}: {texts.get(part, "not in the manifest")}')
        for name in sorted(was.keys() & now.keys()):
            if was[name] != now[name]:
                self.error(f'{name}: changed, the manifest has {was[name]}, the file {now[name]}')

    def compare(self, old, new):
        if old.keys() != new.keys():
            raise Refused(f'the manifest has other parts: {sorted(old.keys() ^ new.keys())}')
        parts = ('files', 'not_imported', 'build_files', 'patches')
        known = {name for part in parts for name in old[part]}
        fresh = {value[0]: name for part in parts for name, value in new[part].items() if name not in known}
        for part in parts:
            self.compare_part(part, old[part], new[part], fresh)
        if old['upstream'] != new['upstream']:
            self.error(f'other upstream: the manifest has {old["upstream"]}, fetch.sh {new["upstream"]}')
        if old['status'] == new['status']:
            for name in new['forms'].keys() - old['forms'].keys():
                self.error(f'form that is not in the manifest: {name}')
            for name in old['forms'].keys() - new['forms'].keys():
                self.error(f'the manifest has a form that the lowering does not have: {name}')
        for part in new:
            if part not in (*parts, 'upstream') and old[part] != new[part] \
                    and (part != 'forms' or old[part].keys() == new[part].keys()):
                self.error(f'part "{part}" of the manifest is not what the files give')


# The list of forms for x86. This reads the few constructs that `Forms.lean` uses and refuses all others.

HOLE = ('·',)
TOKEN = re.compile(r'\s*(?:(?P<method>(?<=[\w\])])\.(?:map|flatMap)\b)|(?P<name>[A-Za-z_]\w*(?:\.(?!map\b|flatMap\b)[A-Za-z_]\w*)*'
                   r'|\.[A-Za-z_]\w*)|(?P<number>\d+)|(?P<mark>\+\+|=>|<\||[][(),·]))')


class Forms:
    def __init__(self, source):
        self.defs = {}
        for m in re.finditer(r'^def (\w+)((?: \(\w+ : \w+\))?) : List [^\n]*? :=\s(.*?)(?=\n\n|\Z)', source, re.M | re.S):
            self.defs[m[1]] = (re.findall(r'\((\w+) :', m[2]), self.tokens(m[3]))

    def tokens(self, text):
        out, at, text = [], 0, text.rstrip()
        while at < len(text):
            m = TOKEN.match(text, at)
            if not m:
                raise Refused(f'Forms.lean: cannot read {text[at:at + 40]!r}')
            out.append((m.lastgroup, m[m.lastgroup]))
            at = m.end()
        return out + [('end', '')]

    def value(self, name, *args):
        if name not in self.defs:
            raise Refused(f'Forms.lean: no list {name}')
        params, tokens = self.defs[name]
        if len(params) != len(args):
            raise Refused(f'Forms.lean: {name} needs {len(params)} arguments')
        value, at = self.expr(tokens, 0, dict(zip(params, args)))
        if tokens[at][0] != 'end':
            raise Refused(f'Forms.lean: cannot read {name} from {tokens[at][1]!r}')
        return value

    def expr(self, t, at, env):
        value, at = self.item(t, at, env)
        while t[at][1] == '++':
            more, at = self.item(t, at + 1, env)
            if not isinstance(value, list) or not isinstance(more, list):
                raise Refused('Forms.lean: ++ needs two lists')
            value = value + more
        return value, at

    def item(self, t, at, env):
        value, at = self.atom(t, at, env)
        while True:
            kind, text = t[at]
            if kind == 'method':
                if t[at + 1][1] == 'fun':
                    f, at = self.function(t, at + 1, env)
                else:
                    f, at = self.atom(t, at + 1, env)
                if not isinstance(value, list):
                    raise Refused(f'Forms.lean: {text} needs a list')
                results = [self.fill(f, x) for x in value]
                value = [y for r in results for y in r] if text == '.flatMap' else results
            elif kind in ('name', 'number') or text in ('(', '[', '·'):
                arg, at = self.atom(t, at, env)
                value = self.apply(value, arg)
            else:
                return value, at

    def function(self, t, at, env):
        if t[at + 1][0] != 'name' or t[at + 2][1] != '=>':
            raise Refused('Forms.lean: only `fun x => ...`')
        name, start = t[at + 1][1], at + 3
        # Run it once to find its end.
        _, end = self.expr(t, start, {**env, name: ('?',)})
        return (lambda x: self.expr(t, start, {**env, name: x})[0]), end

    def atom(self, t, at, env):
        kind, text = t[at]
        if kind == 'number':
            return int(text), at + 1
        if text == '·':
            return HOLE, at + 1
        if text == '(':
            f = self.function if t[at + 1][1] == 'fun' else self.expr
            value, at = f(t, at + 1, env)
            if t[at][1] != ')':
                raise Refused('Forms.lean: ) expected')
            return value, at + 1
        if text == '[':
            values, at = [], at + 1
            while t[at][1] != ']':
                value, at = self.expr(t, at, env)
                values.append(value)
                if t[at][1] not in (',', ']'):
                    raise Refused('Forms.lean: ] expected')
                at += t[at][1] == ','
            return values, at + 1
        if kind == 'name':
            if text in env:
                return env[text], at + 1
            if text in self.defs:
                return (lambda x: self.value(text, x)) if self.defs[text][0] else self.value(text), at + 1
            if '.' in text or text in ('some', 'none', 'true', 'false'):
                return (text.split('.')[-1],), at + 1
        raise Refused(f'Forms.lean: cannot read {text!r}')

    def apply(self, f, x):
        if callable(f):
            return f(x)
        if not isinstance(f, tuple):
            raise Refused('Forms.lean: this is not a function')
        return f + (x,)

    def fill(self, f, x):
        """`f` of `x`, where `f` may be a term with a `·`."""
        if isinstance(f, tuple) and HOLE in f:
            i = f.index(HOLE)
            return f[:i] + (x,) + f[i + 1:]
        return self.apply(f, x)


COND = dict(equal='E', notEqual='NE', below='B', aboveOrEqual='AE', belowOrEqual='BE', above='A', less='L',
            greaterOrEqual='GE', lessOrEqual='LE', greater='G')
PACKED = dict(padd='VPADD', psub='VPSUB', pmull='VPMULL', pand='VPAND', pandn='VPANDN', por='VPOR', pxor='VPXOR')
PREDICATE = dict(equal='VPCMPEQ', notEqual='VPCMPNEQ', below='VPCMPLTU', belowOrEqual='VPCMPLEU', less='VPCMPLT',
                 lessOrEqual='VPCMPLE', overlap='VPTESTM')
FIXED = dict(movRR='MOV r64, r64', movI32='MOV r32, imm32', movI64='MOV r64, imm64', mov32='MOV r32, r32',
             imul='IMUL r64, r64', div='DIV RCX', popcnt='POPCNT r64, r64', test='TEST RCX, RCX', jmp='JMP rel', ret='RET',
             save='MOVQ xmm, r64', restore='MOVQ r64, xmm', kmov='KMOVW r32, K1')


def x86_name(form):
    """`name` of `test/Hardware.lean`. A form that this does not know has its Lean text as its name."""
    def word(x):
        return x[0] if len(x) == 1 else None

    def place(ix):
        return 'b+disp' if ix == ('none',) else f'b+{int(ix[1][0][1:])}*i+disp'

    kind, *a = form
    try:
        if kind in FIXED and not a:
            return FIXED[kind]
        if kind == 'alu':
            return f'{word(a[0]).upper()} r64, {dict(true="imm", false="r64")[word(a[1])]}'
        if kind == 'cmp':
            return f'CMP r64, {dict(true="imm", false="r64")[word(a[0])]}'
        if kind == 'sh':
            return f'{word(a[0]).upper()} r64, {dict(true="CL", false="imm8")[word(a[1])]}'
        if kind == 'cmov':
            return f'CMOV{COND[word(a[0])]} r64, r64'
        if kind == 'jcc':
            return f'J{COND[word(a[0])]} rel'
        if kind in ('load', 'store'):
            return f'{kind}{word(a[0])[1:]} [{place(a[1])}]'
        if kind == 'vlow':
            return f'VMOV{a[0]} r, xmm'
        bits = int(word(a[0])[1:])
        if kind == 'vbin':
            op = a[1]
            name = PACKED[op[0]] if len(op) == 1 else \
                f'V{op[0].upper()}{dict(unsigned="U", signed="S")[word(op[1])]}'
            return f'{name}{a[2]} {bits}'
        if kind == 'vshift':
            return f'{dict(shl="VPSLL", shr="VPSRL", sar="VPSRA")[word(a[1])]}{a[2]} {bits}, imm8'
        return {'vmov': lambda: f'VMOVDQU32 {bits}', 'vsplat': lambda: f'VPBROADCAST{a[1]} {bits}, r',
                'vcmp': lambda: f'{PREDICATE[word(a[1])]}{a[2]} {bits}', 'vfill': lambda: f'VPMOVM2{a[1]} {bits}',
                'vblend': lambda: f'VPBLENDM{a[1]} {bits}', 'valign': lambda: f'VALIGND {bits}',
                'vcompress': lambda: f'VPCOMPRESS{a[1]} {bits}', 'vload': lambda: f'VMOVDQU32 {bits}, [{place(a[1])}]',
                'vstore': lambda: f'VMOVDQU32 [{place(a[1])}], {bits}'}[kind]()
    except (KeyError, IndexError, TypeError, ValueError):
        return str(form)


def x86_forms(source):
    listed = Forms(source).value('forms')
    names = [x86_name(form) for form in listed]
    if len(set(names)) != len(names):
        raise Refused('Forms.lean: a form occurs twice')
    declared = source.split('inductive Form\n', 1)[1].split('\n\n', 1)[0]
    for name in re.findall(r'\| (\w+)', declared):
        if name not in {form[0] for form in listed}:
            raise Refused(f'Forms.lean: the list `forms` has no {name}')
    return names


def dump(manifest):
    """JSON with one line for each file and each form, so that a diff shows what changed."""
    def flat(x):
        return json.dumps(x, ensure_ascii=False)
    parts = []
    for key, value in manifest.items():
        if isinstance(value, dict) and value:
            value = '{\n' + ',\n'.join(f'  {flat(k)}: {flat(v)}' for k, v in value.items()) + '\n }'
        elif isinstance(value, list) and value:
            value = '[\n' + ',\n'.join(f'  {flat(v)}' for v in value) + '\n ]'
        else:
            value = flat(value)
        parts.append(f' {flat(key)}: {value}')
    return '{\n' + ',\n'.join(parts) + '\n}\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--write', action='store_true', help='write the manifests; reviewers then change MANIFESTS in report.py')
    parser.add_argument('--offline', action='store_true', help='leave out what needs the fetched upstream trees, and say so')
    parser.add_argument('--upstream', choices=CPUS, help='only compare this model with upstream')
    args = parser.parse_args()
    failed = False
    for cpu in [args.upstream] if args.upstream else CPUS:
        check, path, size = Check(cpu, args.offline), HERE / cpu / 'manifest.json', ''
        try:
            if args.upstream:
                check.check_upstream()
            else:
                old = json.loads(path.read_text(encoding='utf-8')) if path.is_file() else None
                if old is None and (args.offline or not args.write):
                    raise Refused('no manifest.json')
                new = check.compute(old)
                if not args.write:
                    if path.read_text(encoding='utf-8') != dump(old):
                        check.error('manifest.json is not written as --write writes it')
                    check.compare(old, new)
                elif not check.errors:
                    path.write_text(dump(new), encoding='utf-8')
                size = (f'{new["size"]["files"]} files, {new["size"]["lines"]} lines, {len(new["forms"])} forms, '
                        f'{len(new["evidence"])} hardware runs; {new["status"]}')
        except Refused as e:
            check.error(str(e))
        for text in check.notes:
            print(f'{cpu}: {text}')
        for text in check.errors:
            print(f'{cpu}: {text}', file=sys.stderr)
        failed |= bool(check.errors)
        if not check.errors:
            print(f'{cpu}: ok. {size}')
    if not args.write and not args.upstream:
        try:
            report.check_manifests()
        except ValueError as e:
            print(e, file=sys.stderr)
            failed = True
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
