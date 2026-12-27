#!/usr/bin/env python3
"""The map of proof continuity: `map.json` is the source, `docs/proof-continuity-map.md` is made from it.

  python3 -I verification/continuity/proof_map.py --check            no compiler: page, call path, theorems, audit list
  python3 -I verification/continuity/proof_map.py --check-premises   with Lean, after `lake build`: hypotheses
  python3 -I verification/continuity/proof_map.py --write            write the page again

`--check-premises` reads the hypotheses out of the compiled theorems and compares them with the map, both ways. It also
looks at the axioms of each theorem: `AxiomAudit` cannot see the packages outside the main one.
`report.py` takes its theorem lists from the same file."""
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
CLASSES = ('proved', 'conditionally proved', 'validated', 'tested', 'trusted')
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
# The forms that a closed premise may have, by law. The list is here and not in `map.json`: calling an open premise closed
# then needs a change of this file too. A law of the runtime, a checker or a condition on the entry state has none of them.
_NAME = r"[\w₀-₉']+"
_PROGRAM = (rf'(?:P|lp|prog|\(LeanNative\.Proofs\.Passes\.ModRefines\.progOf ext {_NAME}\)|\(LeanNative\.Replace\.sourceProg P f k g\)|'
            r"\(ThreadRules\.progOf A m'\)|\{ decls := m\.decls, extCall := E \})")
_RUN = rf'LeanNative\.Semantics\.(?:LCNFImpure\.LCNFEval|OmniEval) {_PROGRAM} '
_STEPS = ('LeanNative.Backend.LLVMAst.parseModule', 'LeanNative.IR.LCNFIngest.lowerImpureDecl', 'LeanNative.Replace.install',
          'LeanNative.Dataflow.checkedCandidate', 'LeanNative.Backend.LLVMLower.lowerModuleChecked',
          'LeanNative.Backend.ExtAttrs.emitModuleLLVMExtAttr?', 'LeanNative.Backend.LLVMLower.verifyModuleRoundtrip',
          'ThreadRules.installPar', 'ThreadRules.markPar', 'ThreadRules.markSum', 'ThreadRules.markFold', 'Entry.compile',
          'ArmLower.compile', 'X86Lower.compile', 'Entry.emitPlan', 'Entry.mixPlan', 'Image.view')
CLOSED_SHAPES = {
    'run': [
        _RUN + r'(?!.*→).*',                                              # the evaluation
        r'∀ \((?:h\'|v) : [^→]* → (?:[^→]* → )?' + _RUN + r'(?!.*→).*',      # the evaluation of what follows a call
        rf'LeanNative\.Semantics\.(?:LCNFImpure\.bindL\?|bindParamList) dL?\.params(?:\.toList)? {_NAME} \[\] = some (?:ρ|env)',
        rf'List\.find\? \(fun (?:x => x\.name|c => c\.fst) == [\w.]+\) [^=]* = some (?:d|fn|\(sym, src\))',
        r'dL?\.value = Compiler\.LCNF\.DeclValue\.code code',
        rf"(?:{_NAME}|\(d, d'\)) ∈ [^∀∃→¬=]*", r'\(fun x => x ∈ S\) fn', r"P\.decls = m'?\.decls",
        r'env\.lookup\? x = some (?:v|\(LeanNative\.Semantics\.Val\.ptr a\))',
        r'(?:ext|LeanNative\.Proofs\.Passes\.Own\.extConst) (?:fn|r\.fst) args h Q', r'LeanNative\.Proofs\.Passes\.Own\.Reach R h c',
        r'r\.snd\.snd = (?:true|false)', r's\.fst = f', r'Entry\.Word [αβ] [nm]', r'X86Lower\.Item',
        r'\(LeanNative\.Proofs\.Continuity\.selected filePath raw fb arch\)\.findDecl\? name = none',
        r'¬\(xs\.size < 2 \^ 59 ∧ z &&& 3#64 = 3#64\) → Q .*', r'∀ \(r : BitVec 64\), r ≠ 0#64 → Q .*'],  # what the caller wants of the result
    'step': [
        '(?:' + '|'.join(map(re.escape, _STEPS)) + r") (?!.* = .* = )[^→]* = (?:some|Except\.ok) .*",
        r'l\.term\? = some \(o, e\)', r'Entry\.cpuWordBytes = some bytes',
        r'(?:rep|r)\.view\.machine = Image\.Machine\.(?:aarch64|x86_64)', r'\(Entry\.receipt .*\)\.accepted = true'],
    'fuel': [r'k₀ ≤ k', r'8193 ≤ k', r'16384 ≤ k', r'4097 \* .*\.length(?: \+ 4096)? ≤ k'],
    'concrete': [r'p &&& 1#64 = [01]#64'],
    'arrays-mem': [r'ThreadRules\.Arrays'],
    'mc-rule': [r'Entry\.Rule'],
    # Only inside a definition of `result_shapes`, or behind the state that a result speaks about.
    'gives': [r'st\.mem = μ', r'st\.globals = gl', r'F ≤ f', r'p ∈ ps', r'i < u\.size', r'm\.phys x = m\.phys \(b \+ a \+ i\)',
              r'∀ \(p : Image\.Patch\), p ∈ ps → i < p\.start ∨ p\.stop ≤ i', r'(?:rep|r)\.view\.machine = Image\.Machine\.x86_64'],
}
# What decides what `--check-premises` can see is fixed here, not in `map.json`: a condition could otherwise be hidden by a change
# of the data alone. RESULT_SHAPES: the definitions that the walk through a theorem does not enter. PACKAGES: where Lean runs, what
# it imports, and the modules whose definitions the walk does enter (`roots`). `package_of` gives the package of a name.
RESULT_SHAPES = {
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
        'imports': ('LeanNativeProofs',),
        'roots': ('LeanNative',),
        'build': 'lake build LeanNativeProofs'},
    'image': {
        'dir': 'verification/machine-code/image',
        'imports': ('Image.Proof',),
        'roots': ('Image',),
        'build': 'lake build'},
    'arm64': {
        'dir': 'verification/machine-code/arm64/entry',
        'imports': ('Entry.Example', 'Entry.User', 'Entry.Receipt', 'Image.Proof', 'ArmLower.Instances', 'Installed.Call'),
        'roots': ('Entry', 'Installed', 'ArmLower', 'Image', 'LeanNative', 'Feas'),
        'build': 'lake build'},
    'x86': {
        'dir': 'verification/machine-code/x86-64/entry',
        'imports': ('Entry.Joined', 'Entry.User', 'Entry.Receipt', 'Entry.Example', 'Entry.Forms', 'Entry.CpuWordProof', 'Entry.Feature'),
        'roots': ('Entry', 'Installed', 'X86Lower', 'Image', 'LeanNative'),
        'build': 'verification/machine-code/x86-64/fetch.sh, then lake build'},
    'arm64-plans': {
        'dir': 'verification/machine-code/arm64/plans',
        'imports': ('Plans.EmitUser', 'Plans.GatherUser'),
        'roots': ('Plans', 'Rules', 'Entry', 'Installed', 'ArmLower', 'Image', 'LeanNative', 'Feas'),
        'build': 'lake build'},
}
# Structures that hold the premises of a theorem together. Where a theorem asks for one, each field is read as a premise of its own.
BUNDLES = ('LeanNative.Proofs.Passes.OptStep.RuntimeLawsFrom',)
# The edges that may be called proved, each with its general theorems. The roles stand in `map.json`, and only the premises of a
# general theorem count: with another role an open premise would no longer stop the word.
PROVED = {'print': ['LeanNative.Proofs.verifyModuleRoundtrip_parse_pp']}
# The laws that a checker or the running program gives, each with the packages where a command runs it. Elsewhere the same premise is
# open: the checkers of the machine code run on x86-64 only (`image` holds the checker's own theorems).
CHECKED_IN = {
    'validated': {'main'}, 'roundtrip-ok': {'main'}, 'k-wf': {'main'}, 'calls-with-words': {'main'}, 'threads-ok': {'main'},
    'gate-accept': {'main', 'x86'}, 'mc-entry-check': {'x86'}, 'mc-image-check': {'image', 'x86'},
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


def ownership_module():
    spec = importlib.util.spec_from_file_location('lean_native_ownership', Path(__file__).resolve().with_name('ownership.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def ownership_errors(root: Path) -> list[str]:
    """The table that the law `ext-own-sig` names (`ownership.py --check`)."""
    module = ownership_module()
    rows = json.loads((root / 'verification/continuity/ownership.json').read_text(encoding='utf-8'))
    errors = module.check(rows, root)
    if not errors and (root / module.PAGE).read_text(encoding='utf-8') != module.page(rows):
        errors.append(f'{module.PAGE} is not what ownership.json gives; run ownership.py --write')
    return [f'ownership: {e}' for e in errors]


def check(root: Path, data: dict) -> list[str]:
    errors: list[str] = []
    listed = audited(root)
    for name in sorted(RESULT_SHAPES ^ data['result_shapes'].keys()):
        errors.append(f'{name}: ' + ('a definition of a result in map.json, but not in RESULT_SHAPES of proof_map.py: the conditions inside '
                                     'it would not be read' if name in data['result_shapes'] else 'in RESULT_SHAPES, but not in map.json'))
    if 'packages' in data:
        errors.append('map.json has a table of packages; the only one is PACKAGES in proof_map.py')
    for name, entry in [*data['theorems'].items(), *data['result_shapes'].items()]:
        if entry['package'] != package_of(name):
            errors.append(f"{name}: the name says package {package_of(name)}, not {entry['package']}")
        if package_of(name) not in PACKAGES:
            errors.append(f'{name}: unknown package {package_of(name)}')
    for name, t in data['theorems'].items():
        try:
            found = Source.of(root / t['file']).decls.get(lean_name(name), [])
        except MapError as e:
            errors.append(f'{name}: {e}')
            continue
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
            elif data['laws'][p['law']]['by'] in CLOSED and not any(re.fullmatch(s, p['type']) for s in CLOSED_SHAPES.get(p['law'], ())):
                errors.append(f"{name}: premise {p['name']} : {p['type'][:60]} is called closed ({p['law']}), but has none of its forms")
            elif data['laws'][p['law']]['by'].startswith('checked') and package_of(name) not in CHECKED_IN.get(p['law'], ()):
                errors.append(f"{name}: premise {p['name']} is called checked ({p['law']}), but CHECKED_IN names no command for {package_of(name)}")
            elif p['law'] == 'gives' and not p['in']:
                errors.append(f"{name}: premise {p['name']} : {p['type'][:60]} is not part of a result")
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
    if data['trust']:
        errors += [f'trust table: no row for law {n}' for n, law in data['laws'].items()
                   if law['by'] in ('runtime law', 'nobody') and n not in covered]
        with_rows = {e for row in data['trust'] for e in row.get('edges', [])}
        errors += [f"trust table: no row for the {e['class']} edge {e['id']}" for e in data['edges']
                   if e['class'] in ('trusted', 'tested') and e['id'] not in with_rows]
    errors += ownership_errors(root)
    if not errors:
        page = root / PAGE
        if not page.is_file() or page.read_text(encoding='utf-8') != render(data):
            errors.append(f'{PAGE} is not what map.json gives; run proof_map.py --write')
    return errors


# ---- the page

def cell(text: str) -> str:
    return text.replace('|', '\\|').replace('\n', ' ')


def table(head: list[str], rows: list[list[str]]) -> list[str]:
    return ['| ' + ' | '.join(head) + ' |', '|' + '---|' * len(head)] + \
        ['| ' + ' | '.join(cell(c) for c in r) + ' |' for r in rows] + ['']


def render(data: dict) -> str:
    laws, theorems = data['laws'], data['theorems']
    out = ['# Map of proof continuity', '',
           '<!-- Made by verification/continuity/proof_map.py --write from verification/continuity/map.json. -->', '',
           'From a Lean declaration to the bytes that run. This page is generated: change '
           '`verification/continuity/map.json`, then run `python3 -I verification/continuity/proof_map.py --write`.', '']
    out += [line for line in data['intro']] + ['']
    out += ['## Classes', '',
            '- **proved**: a theorem for all inputs; no premise is open.',
            '- **conditionally proved**: a theorem, and premises that are open or an assumption beside it. Each is named below.',
            '- **validated**: a checker looks at each program or build.',
            '- **tested**: only tests.',
            '- **trusted**: assumed.', '',
            'Who gives a premise:', '']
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
    for e in data['edges']:
        out += [f"### {e['id']}", '', f"{e['from']} → {e['to']}. **{e['class']}**. Routes: "
                + ', '.join(f'`{r}`' for r in e['routes']) + '.', '']
        out += ['Done by:', '']
        for s in e['steps']:
            by = s.get('called_from')
            out.append(f"- `{s['symbol']}` in `{s['file']}`" + (f", called from `{by['symbol']}`" if by else '')
                       + (f": {s['note']}" if s.get('note') else ''))
        out.append('')
        if e.get('assumes'):
            out += [f"Assumed: {e['assumes']}", '']
        if e.get('checkers'):
            out += ['Checked by:', '']
            out += [f"- `{c['symbol']}` in `{c['file']}`, {c['when']}. Checker proved: {c['proved']}" for c in e['checkers']]
            out.append('')
        if e.get('theorems'):
            out += ['Theorems:', '']
            groups: dict[tuple, list[str]] = {}
            for r in e['theorems']:
                t = theorems[r['name']]
                has = [x for x in dict.fromkeys(p['law'] for p in t['premises']) if laws[x]['by'] not in CLOSED]
                tail = ' Open premises: ' + ', '.join(f'[{x}](#law-{x})' for x in has) + '.' if has else ' No open premise.'
                tail += f" Not in AxiomAudit: {t['not_audited']}" if t.get('not_audited') else ''
                groups.setdefault((r['role'], t['file'], r.get('note', ''), tail), []).append(r['name'].split('.')[-1])
            for (role, file, note, tail), names in groups.items():
                out.append(f"- {role}, `{file}`: " + ', '.join(f'`{n}`' for n in names) + '.' + (f' {note}' if note else '') + tail)
            out.append('')
        if e.get('not_covered'):
            out += ['Not covered:', ''] + [f'- {x}' for x in e['not_covered']] + ['']
        if e.get('tests'):
            out += ['Tests: ' + '; '.join(f"`{t['file']}` ({'in CI' if t['ci'] else 'not in CI'})" +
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
                     [[f"**{r['id']}**: {r['statement']}", r['where'], r['if_false'], r['today'], r['close'], r['effort']]
                      for r in data['trust']])
    if data.get('measure'):
        out += ['## A measure per program', ''] + data['measure'] + ['']
    out += ['## Where a document says something else than the code', '']
    out += table(['Document', 'It says', 'The code or theorem gives'],
                 [[f"`{r['where']}`", r['says'], r['gives']] for r in data['overclaims']])
    return '\n'.join(out).rstrip('\n') + '\n'


# ---- the hypotheses, read by Lean

LEAN = r'''import Lean
IMPORTS
open Lean Meta

def roots : List Name := [ROOTS]
def shapes : List Name := [SHAPES]
def bundles : List Name := [BUNDLES]

/-- Declared in a module whose first name component is one of `roots`. The namespace does not decide this:
the thread proofs are in the namespace `ThreadRules`. -/
def ofProject (n : Name) : MetaM Bool := do
  let env ← getEnv
  let some i := env.getModuleIdxFor? n | return false
  return roots.contains env.header.moduleNames[i.toNat]!.getRoot

/-- A structure of the project that is not a proposition but has a law among its fields. -/
def carriesLaw (type : Expr) : MetaM Bool := do
  let .const n us := (← whnfR type).getAppFn | return false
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

def assumption (site : String) (name : Name) (type : Expr) (out : IO.Ref (Array Json)) : MetaM Unit := do
  out.modify (·.push (Json.mkObj [("name", toString name.eraseMacroScopes), ("type", ← text type), ("in", site)]))

/-- The fields of a structure in `bundles`, each as an assumption. -/
def fields (type : Expr) (out : IO.Ref (Array Json)) : MetaM Unit := do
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
definition of the project that it uses for what it gives. A name in `shapes` is not entered. -/
partial def walk (site : String) (seen : List Name) (e : Expr) (out : IO.Ref (Array Json)) : MetaM Unit := do
  let e := e.consumeMData
  match e with
  | .forallE .. =>
    forallBoundedTelescope e (some 1) fun xs body => do
      let x := xs[0]!
      let type ← inferType x
      if (← isProp type) || (← carriesLaw type) then
        if bundles.any type.consumeMData.isAppOf then fields type.consumeMData out
        else assumption site (← x.fvarId!.getUserName) type out
      walk site seen body out
  | .letE n t v b _ => withLetDecl n t v fun x => walk site seen (b.instantiate1 x) out
  | .proj .. | .mvar .. | .fvar .. => return
  | _ =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if f.isLambda then return ← walk site seen e.headBeta out
    match f.constName? with
    | some ``And | some ``Or => for a in args do walk site seen a out
    | some ``Iff => for a in args do walk site seen a out
    | some ``Exists => lambdaBoundedTelescope args[1]! 1 fun _ b => walk site seen b out
    | some n =>
      unless ← ofProject n do return
      if shapes.contains n then return
      if seen.contains n then return
      match (← getEnv).find? n with
      | some (.defnInfo _) =>
        if let some e' ← unfoldDefinition? e then walk (toString n) (n :: seen) e' out
      | some (.inductInfo i) =>
        if isStructure (← getEnv) n then
          let c := getStructureCtor (← getEnv) n
          let t ← instantiateForall (c.type.instantiateLevelParams c.levelParams f.constLevels!)
            (args.extract 0 i.numParams)
          forallTelescope t fun xs _ => do for x in xs do
            let ty ← inferType x
            if ← isProp ty then walk (toString n) (n :: seen) ty out
      | _ => return
    | none => return

def row (kind : String) (s : String) : MetaM Unit := do
  let some c := (← getEnv).find? s.toName | IO.println (Json.mkObj [("name", s), ("kind", "missing")]).compress
  if kind == "shape" then
    let body ← match c with
      | .defnInfo d => text d.value
      | .inductInfo _ => text (getStructureCtor (← getEnv) s.toName).type
      | _ => return
    IO.println (Json.mkObj [("name", s), ("kind", "shape"), ("is", body)]).compress
  else
    let out ← IO.mkRef #[]
    walk "" [] c.type out
    IO.println (Json.mkObj [("name", s), ("kind", if c.isTheorem then "theorem" else "other"),
      ("axioms", toJson ((← collectAxioms s.toName).map toString)),
      ("premises", .arr (← out.get)), ("gives", ← forallTelescope c.type fun _ b => text b),
      ("whole", s!"{c.levelParams} {← whole c.type}")]).compress

run_meta do
  for s in [THEOREMS] do row "theorem" s
  for s in [SHAPE_ROWS] do row "shape" s
'''


def read_premises(root: Path, package: dict, theorems: list[str], shapes: list[str]) -> dict[str, dict]:
    strings = lambda xs: ', '.join(json.dumps(x, ensure_ascii=False) for x in xs)
    names = lambda xs: ', '.join('`' + x for x in xs)
    source = (LEAN.replace('IMPORTS', '\n'.join('import ' + m for m in package['imports']))
              .replace('[ROOTS]', f"[{names(package['roots'])}]").replace('[SHAPES]', f'[{names(shapes)}]')
              .replace('[BUNDLES]', f'[{names(BUNDLES)}]')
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
    parser.add_argument('--package', action='append', help='with --check-premises: only this package (default: main)')
    args = parser.parse_args(argv)
    try:
        data = load()
        if args.write:
            (ROOT / PAGE).write_text(render(data), encoding='utf-8')
            print(f'wrote {PAGE}')
            return 0
        if args.check:
            errors = check(ROOT, data)
            done = f"{len(data['edges'])} edges, {len(data['theorems'])} theorems"
        else:
            errors, count = [], 0
            for package in args.package or ['main']:
                if package not in PACKAGES:
                    raise MapError(f'unknown package {package}')
                theorems, shapes = of_package(data, package)
                errors += compare(data, package, read_premises(ROOT, PACKAGES[package], theorems, shapes))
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
