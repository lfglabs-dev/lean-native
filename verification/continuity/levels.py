"""What the map of proof continuity says by category and by level: the definitions, the known violations, what each edge
refuses, and the coverage of passes, functions, kernels, programs and executables.

What a person read in the code is in `map.json`, what is measured in `levels.json`. `proof_map.py` writes the page from both. It checks
names, files, lists, classes and the premises of the passes. It does not check whether a sentence written by hand is true, such as `says` of
an executable or `statement`, `input` and `seen` of a violation: change one to a falsehood, run `--write`, and the page says it.

  python3 -I verification/continuity/levels.py --measure [PROGRAM ...]

needs a build of `LeanNativeProofs`. It runs the `Measure*.lean` of `MEASURES` and `BLOCKERS` on each program, one after the other, and
writes `levels.json`. When only the script `BLOCKERS` has changed, only that one runs again. Programs that were measured on the same files stay as they are, so it can be stopped and started again."""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import re
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = 'verification/continuity'
DATA = ROOT / HERE / 'levels.json'
PROGRAMS = 'benchmarks/ordinary/programs'
MEASURES = ('MeasureLevels', 'Measure', 'MeasureRuntimeCalls')
# It has a digest of its own, so a change of it leaves what the three others measured.
BLOCKERS = 'MeasureIngestBlockers'
BLOCKERS_GROUP = 'the script of the blockers'
# The constructs of that script, in its order. `measured_errors` compares them with its text.
CONSTRUCTS = ('call of a closure outside the rule for it', 'closure made', 'string literal', 'Nat literal from 2^31', 'del', 'reset or reuse',
              'dec by more than one, or checked with known fields', 'code that ingest refuses because of `unsafe`', 'in the fragment, but not lowered')

# The seven categories, from strong to weak. The first five are the classes of an edge; `proof_map.CLASSES` has the same order.
CATEGORIES = {
    'proved': ('proved for all inputs', 'a theorem covers all inputs. Of an edge, no premise is open. Of a pass, no premise is open but the one that its contract '
               '`PassSound` always has: what the caller observes is in `ObsClosed` ([obs-closed](#law-obs-closed)). Nobody proves that of a caller; '
               'the table of the passes marks it "of the contract", and it stands at every pass whose theorem gives this contract.'),
    'conditionally proved': ('conditionally proved', 'a theorem covers all inputs that meet its premises, and at least one premise is open, '
                             'or an assumption stands beside the theorem. Each is named at the edge.'),
    'validated': ('translation validation', 'a checker looks at each program or build, and what it does not accept is not used. '
                  'Whether the checker itself is proved stands at the edge.'),
    'tested': ('tested only', 'no theorem and no checker, only tests of some programs.'),
    'trusted': ('trusted', 'assumed. Tests may exist; they are named at the edge.'),
}
LISTS = {
    'known contract violation': 'an input is known for which an edge or a law, as it is stated here, is false.',
    'unsupported fragment': 'code that a route does not take: the build stops, or the code goes another way.',
}
OUTCOMES = ('wrong value', 'hang', 'refused build', 'no wrong output known')
FATES = ('the build stops', 'stock C', 'left as it was', 'another route')
NO_TEST = 'no test'


def cell(text: str) -> str:
    return text.replace('|', '\\|').replace('\n', ' ')


def table(head: list[str], rows: list[list[str]]) -> list[str]:
    return ['| ' + ' | '.join(head) + ' |', '|' + '---|' * len(head)] + \
        ['| ' + ' | '.join(cell(c) for c in r) + ' |' for r in rows] + ['']


def place(root: Path, source, ref: dict) -> str | None:
    """Why `ref` does not name exactly one definition."""
    if not (root / ref['file']).is_file():
        return f"no file {ref['file']}"
    n = len(source.of(root / ref['file']).find(ref['symbol']))
    return None if n == 1 else f"{n} definitions of {ref['symbol']} in {ref['file']}"


# ---- known violations

def told(ref: dict, data: dict, rows: list[dict]) -> str | None:
    """Why the place to which a violation points does not tell it."""
    if 'law' in ref:
        found = [r for r in rows if r['law'].endswith('.' + ref['law'])]
        if len(found) != 1:
            return f"{len(found)} rows {ref['law']} in the register of runtime laws"
        if not any(ref['outside'] == o.get('theorem') or ref['outside'] in o['says'] for o in found[0]['outside']):
            return f"the row {ref['law']} of the register has nothing outside it that says: {ref['outside']}"
    elif 'edge' in ref:
        edge = next((e for e in data['edges'] if e['id'] == ref['edge']), {})
        if not any(ref['text'] in x for x in edge.get('not_covered', [])):
            return f"edge {ref['edge']} does not say: {ref['text']}"
    else:
        row = next((r for r in data['trust'] if r['id'] == ref.get('trust')), {})
        if not any(ref['text'] in x for x in row.values() if isinstance(x, str)):
            return f"trust row {ref.get('trust')} does not say: {ref['text']}"
    return None


def violation_errors(root: Path, data: dict, rows: list[dict], source) -> list[str]:
    errors, ids = [], [v['id'] for v in data['violations']]
    errors += [f'violation {i}: stands twice' for i in sorted(set(ids)) if ids.count(i) > 1]
    for v in data['violations']:
        at = f"violation {v['id']}"
        errors += [f'{at}: unknown edge {e}' for e in v['edges'] if e not in {x['id'] for x in data['edges']}]
        errors += [f'{at}: unknown law {x}' for x in v['laws'] if x not in data['laws']]
        if not v['edges']:
            errors.append(f'{at}: names no edge')
        if v['outcome'] not in OUTCOMES:
            errors.append(f"{at}: unknown outcome {v['outcome']}")
        errors += [f'{at}: {k} is empty' for k in ('stock', 'theorem') if not v.get(k)]
        own = [k for k in ('statement', 'input', 'seen') if v.get(k)]
        if bool(v.get('told')) == bool(own) or len(own) not in (0, 3):
            errors.append(f'{at}: needs either statement, input and what was seen, or the place that tells them')
        errors += [f'{at}: {why}' for ref in v.get('told', []) if (why := told(ref, data, rows))]
        if v.get('tests') != NO_TEST:
            if not isinstance(v.get('tests'), list) or not v['tests']:
                errors.append(f'{at}: has no test and does not say "{NO_TEST}"')
                continue
            errors += [f'{at}: test: {why}' for ref in v['tests'] if (why := place(root, source, ref))]
    named = {x for v in data['violations'] for x in v['laws']}
    errors += [f'law {n}: called false for some input, but no violation names it' for n, law in data['laws'].items()
               if re.search(r'\b[Ff]alse for\b|\bit is false\b', law['states']) and n not in named]
    return errors


def violations(data: dict) -> list[str]:
    def place_of(ref: dict) -> str:
        if 'law' in ref:
            what = f"`{ref['outside']}`" if re.fullmatch(r"[\w.']+", ref['outside']) else f"“{ref['outside']}”"
            return f"[{ref['law']}](runtime-laws.md#{ref['law']}): {what}"
        if 'edge' in ref:
            return f"[{ref['edge']}](#{ref['edge']}), not covered: “{ref['text']}”"
        return f"[{ref['trust']}](#trust-{ref['trust']}): “{ref['text']}”"

    out = ['## Known violations', '',
           'Each row contradicts an edge or a law as it stands here. A case that a law excludes by a condition is no violation; the register of '
           'runtime laws lists those; stock Lean calls the same C functions and has no such laws. Where another page or row tells the case, the table only links to it. "An assumption": no theorem of this '
           'project is false by the row, but those with this premise say nothing about such a program.', '',
           'The sentences are written by hand. `--check` sees only that the edges, laws and tests exist and that a quoted text stands at the place it '
           'links to. It does not see whether a statement, an input or what was seen is true.', '']
    rows = []
    for v in data['violations']:
        against = [f'edge [{e}](#{e})' for e in v['edges']] + [f'law [{x}](#law-{x})' for x in v['laws']]
        tests = NO_TEST if v['tests'] == NO_TEST else '; '.join(f"`{t['symbol']}` in `{t['file']}`: {t['what']}" for t in v['tests'])
        case = f"{v['statement']} Input: {v['input']}." if v.get('statement') else 'Told in ' + '; '.join(map(place_of, v['told'])) + '.'
        rows.append([f"<a id=\"violation-{v['id']}\"></a>{v['id']}", ', '.join(against), case,
                     f"**{v['outcome']}**" + (f". {v['seen']}" if v.get('seen') else ''), v['stock'], v['theorem'], tests])
    return out + table(['Violation', 'Contradicts', 'Statement and smallest input', 'What happens', 'Stock Lean', 'What is false', 'Test'], rows)


# ---- what is not supported

def unsupported_errors(root: Path, data: dict, source) -> list[str]:
    errors, ids = [], [e['id'] for e in data['edges']]
    free = data['nothing_refused']['edges']
    listed = [u['edge'] for u in data['unsupported']] + free
    errors += [f'unsupported: unknown edge {e}' for e in listed if e not in ids]
    errors += [f'unsupported: edge {e} stands {listed.count(e)} times, not once' for e in ids if listed.count(e) != 1]
    for u in data['unsupported']:
        if not u['items']:
            errors.append(f"unsupported: edge {u['edge']} has no item; an edge where no refusal was found stands in nothing_refused")
        for item in u['items']:
            at = f"unsupported at {u['edge']}: {item['what'][:50]}"
            if item['then'] not in FATES:
                errors.append(f"{at}: unknown outcome {item['then']}")
            if not item['where']:
                errors.append(f'{at}: does not say where the code decides it')
            errors += [f'{at}: {why}' for ref in item['where'] if (why := place(root, source, ref))]
    return errors


def unsupported(data: dict) -> list[str]:
    out = ['## Unsupported, by edge', '',
           'What the code refuses at each edge, and what becomes of it. Gathered by reading the named functions; the check only tests that they exist.', '']
    rows = [[f"[{u['edge']}](#{u['edge']})", i['what'], i['then'], ', '.join(f"`{w['symbol']}`" for w in i['where']) + ' in ' +
             ', '.join(dict.fromkeys(f"`{w['file']}`" for w in i['where']))] for u in data['unsupported'] for i in u['items']]
    free = data['nothing_refused']
    return out + table(['Edge', 'What', 'Then', 'Decided by'], rows) + \
        ['No refusal of a program was found at ' + ', '.join(f'[{e}](#{e})' for e in free['edges']) + f". {free['why']}", '']


def categories() -> list[str]:
    return ['## Categories', '', 'Five are classes of an edge, here from strong to weak. Two are lists beside the edges.', ''] + \
        [f'- **{k}**' + (f' ({name})' if name != k else '') + f': {says}' for k, (name, says) in CATEGORIES.items()] + \
        [f'- **{k}**: {says}' for k, says in LISTS.items()] + ['']


def check(root: Path, data: dict, rows: list[dict], source, measured: dict) -> list[str]:
    """`rows`: those of the register of runtime laws. `source`: `proof_map.Source`. `measured`: `levels.json`."""
    return violation_errors(root, data, rows, source) + unsupported_errors(root, data, source) + \
        pass_errors(root, data, source) + executable_errors(root, data, source) + measured_errors(root, data, measured, source)


# ---- coverage: the numbers of `levels.json` and the rows of `map.json`

# `countsOK` and `readsOK` with `readBounds` and the same `W`, as `pipeline_emit_llvm_rt_counts` asks. `readsOK` alone is measured with other tables.
JOINT = 'countsOK and readsOK with the same bounds'
OWNERSHIP = ('ownership', 'ownership, empty table', 'ownership, loop passes may act', 'ownership, loop passes may act, empty table')
MEASURED = {'native', 'ingest', 'words', 'emission', 'objects', *OWNERSHIP, 'rtEmitOK',
            'callsLawful for it', 'countsOK', 'countsOK with bounds read in C', 'readsOK', JOINT}


def has(*names: str):
    return lambda p, f: all(n in f['holds'] for n in names)


def module(key: str, *names: str):
    """A condition on the module, and the conditions `names` on the function."""
    return lambda p, f: not p['fails_for_module'][key] and has('native', *names)(p, f)


WORDS = module('opt_from', 'emission')
CALLS = module('opt_from', 'rtEmitOK', JOINT)
# The rows of the tables of functions and of kernels: the edges, the condition, and how it is read out of `levels.json`.
CONDITIONS = [
    ('', 'in the program', has()),
    ('cone', '**native**: LLVM code of its own, not stock C', has('native')),
    ('ingest', '**ingestion only**: `ingest_sound_closed_world`', has('native', 'ingest')),
    ('opt', '`callsLawful`, laws `ext-rename` and `ext-dead`', module('opt')),
    ('opt', '`callsLawful`, laws with `-from`, **assumed** for `apply_*` and `l_*`', module('opt_from')),
    ('opt', 'laws with `-from`, `apply_*` and `l_*` refused', module('opt_from_strict')),
    ('opt', '`pipeOwnFrontOK`, rows of `ownership.json`', has('native', 'ownership, loop passes may act')),
    ('opt', '`pipeOwnFrontOK`, rows of `ownership.json`, and `callsLawful` for the module', module('opt', 'ownership, loop passes may act')),
    ('opt', '`pipeOwnFrontOK`, empty table', has('native', 'ownership, loop passes may act, empty table')),
    ('opt', '`pipeOwnOK`, rows of `ownership.json`', has('native', 'ownership')),
    ('opt', '`pipeOwnOK`, rows of `ownership.json`, and `callsLawful` for the module', module('opt', 'ownership')),
    ('opt', '`pipeOwnOK`, empty table', has('native', 'ownership, empty table')),
    ('lower', 'words only', has('native', 'words')),
    ('heap', 'the theorems with `HeapMem`', has('native', 'objects')),
    ('heap', '`rtEmitOK`', has('native', 'rtEmitOK')),
    ('heap', '`rtEmitOK`, `countsOK`', has('native', 'rtEmitOK', 'countsOK')),
    ('heap', '`rtEmitOK`, `countsOK` with bounds', has('native', 'rtEmitOK', 'countsOK with bounds read in C')),
    ('heap', '`rtEmitOK`, `readsOK` alone', has('native', 'rtEmitOK', 'readsOK')),
    ('opt lower cone attrs print', '**later edges**: `pipeline_emit_llvm_sim_fn_from`, laws assumed for `apply_*` and `l_*`', WORDS),
    ('opt lower heap cone attrs print', '**later edges**: `pipeline_emit_llvm_rt_counts` with bounds, the same for both checks; laws assumed for `apply_*` and `l_*`', CALLS),
    ('opt lower heap cone attrs print', 'one of these two, `apply_*` and `l_*` refused',
     lambda p, f: not p['fails_for_module']['opt_from_strict'] and (WORDS(p, f) or CALLS(p, f))),
    ('ingest opt lower heap cone attrs print', '**both sides**: `ingest_sound_closed_world`, and `pipeline_emit_llvm_sim_fn_from` or `pipeline_emit_llvm_rt_counts` with bounds; laws assumed for `apply_*` and `l_*`',
     lambda p, f: 'ingest' in f['holds'] and (WORDS(p, f) or CALLS(p, f))),
]
# Two graphs of syntax: `fap` and `pap` in the source; direct calls in the optimized module, before `closeNativeCone` chooses.
REACHED = {'of these, in the source graph of `main`': 'source', 'by direct calls of `main` in the optimized module': 'optimized'}


def reaches(f: dict, where: str) -> bool:
    return where in f['main']


def count(measured: dict, keep) -> str:
    found = [f['size'] for p in measured['programs'].values() for f in p['functions'] if keep(p, f)]
    return f'{len(found)} ({sum(found)})'


def edge_links(edges: str) -> str:
    return ', '.join(f'[{e}](#{e})' for e in edges.split())


def coverage_rows(measured: dict, which) -> list[list[str]]:
    return [[says, count(measured, lambda p, f: which(f) and test(p, f))] +
            [count(measured, lambda p, f: which(f) and reaches(f, where) and test(p, f)) for where in REACHED.values()]
            for edges, says, test in CONDITIONS]


def reached_by_main(measured: dict) -> str:
    """Which functions with both sides direct calls of `main` reach in the optimized module, by name."""
    said = []
    for theorem, test in (('pipeline_emit_llvm_sim_fn_from', WORDS), ('pipeline_emit_llvm_rt_counts` with bounds', CALLS)):
        both = [(n, f) for n, p in measured['programs'].items() for f in p['functions'] if 'ingest' in f['holds'] and test(p, f)]
        found = [f"`{f['name']}` in {n} (size {f['size']})" for n, f in both if reaches(f, 'optimized')]
        said.append(f"of the {len(both)} with `{theorem}" + '`' * (not theorem.endswith('bounds')) +
                    (f", {len(found)}: {', '.join(found)}" if found else ', **none**'))
    return ('Of the functions that meet the conditions of both sides, direct calls of `main` in the optimized module reach: ' + '; '.join(said) +
            '. A call through a closure or through code outside the program is not seen.')


def distinct_words(measured: dict) -> str:
    """How many of the native functions of words are copies of one helper: the same name and size."""
    def said(test) -> str:
        found: dict[tuple, int] = {}
        for p in measured['programs'].values():
            for f in p['functions']:
                if 'words' in f['holds'] and test(p, f):
                    found[f['name'], f['size']] = found.get((f['name'], f['size']), 0) + 1
        return f'{sum(found.values())} functions are {len(found)} distinct helpers (' + ', '.join(f'`{n}`, size {s}: {k} times' for (n, s), k in sorted(found.items())) + ')'
    return ('A program brings its own copy of a helper, told apart here by name and size. "Words only": ' + said(has('native')) +
            '. Of these, with `pipeline_emit_llvm_sim_fn_from`: ' + said(WORDS) + '.')


def functions(data: dict, measured: dict) -> list[str]:
    return ['### Functions', '', *data['coverage']['functions'], ''] + \
        table(['Edge', 'Condition', 'functions (size)', *REACHED],
              [[edge_links(edges), *row] for (edges, _, _), row in zip(CONDITIONS, coverage_rows(measured, lambda f: True))]) + \
        [distinct_words(measured), '', reached_by_main(measured), '', 'How to read the rows:', '', *data['coverage']['functions_notes'], '']


def kernels(data: dict, measured: dict) -> list[str]:
    loops = [main for p in measured['programs'].values() for _, main in p['loops']]
    rows = coverage_rows(measured, lambda f: f['kernel'])
    none = [r[0] for r in rows if r[1] == '0 (0)']
    return ['### Computational kernels', '', *data['coverage']['kernels'], ''] + \
        table(['Condition', 'kernels (size)', *REACHED], [r for r in rows if r[0] not in none]) + \
        ['No kernel meets these conditions: ' + '; '.join(none) + '.', ''] * bool(none) + \
        [f'In the optimized modules {len(loops)} functions are on a cycle of direct calls, with those that a pass added; direct calls lead from `main` to {sum(loops)} of them.', '']


# ---- complete programs

def blocked(keep):
    return lambda p: [f for f in p['functions'] if keep(p, f)]


def not_all(where: str, *names: str, beside: str = ''):
    """The native functions that fail one of `names`; not those that hold `beside`, which need none of them."""
    return blocked(lambda p, f: reaches(f, where) and 'native' in f['holds'] and beside not in f['holds'] and not has(*names)(p, f))


def whole(test):
    """A reason that holds for the program, not for single functions."""
    return lambda p: test(p) or None


# What keeps a program from the theorems. Each gives the functions in the way, or True, or nothing.
BLOCKS = {
    'a': ('cone', '`main` itself stays in stock C', whole(lambda p: p['main'] != 'native')),
    'b': ('cone', 'another function in the source graph of `main` stays in stock C',
          blocked(lambda p, f: reaches(f, 'source') and 'native' not in f['holds'] and f['name'] != '_lean_main')),
    'c': ('ingest', 'a native function in the source graph of `main` fails the conditions of `ingest_sound_closed_world`', not_all('source', 'ingest')),
    'd': ('opt', 'the module calls a function for which `ext-rename` or `ext-dead` is not assumed (`callsLawful`), or `UnpackLawful` fails', whole(lambda p: bool(p['fails_for_module']['opt']))),
    'e': ('opt', 'the same with `ext-rename-from` and `ext-dead-from`, assumed for `apply_*` and `l_*`', whole(lambda p: bool(p['fails_for_module']['opt_from']))),
    'f': ('opt', 'both conditions hold with these laws only because they are assumed for `apply_*` or `l_*`, whose code nobody looked at',
          whole(lambda p: not p['fails_for_module']['opt_from'] and bool(p['fails_for_module']['opt_from_strict']))),
    'g': ('lower', 'a native function that direct calls of `main` reach in the optimized module is outside the fragment of words', not_all('optimized', 'words')),
    'h': ('heap', 'one of the functions of `g` fails `rtEmitOK`', not_all('optimized', 'rtEmitOK', beside='words')),
    'i': ('heap', 'one of the functions of `g` fails `countsOK`, also with bounds read in C', not_all('optimized', 'countsOK with bounds read in C', beside='words')),
    'j': ('heap', 'one of the functions of `g` fails `readsOK`', not_all('optimized', 'readsOK', beside='words')),
}


def weakest(data: dict, route: str) -> tuple[str, list[str]]:
    """The weakest class on a route, and the edges that have it."""
    on = [e for e in data['edges'] if route in e['routes']]
    low = max((e['class'] for e in on), key=list(CATEGORIES).index)
    return low, [e['id'] for e in on if e['class'] == low]


def complete(data: dict, measured: dict) -> list[str]:
    low, edges = weakest(data, 'hybrid')
    programs, rows, reasons = measured['programs'], [], []
    for name, p in programs.items():
        part = {w: [f for f in p['functions'] if reaches(f, w)] for w in REACHED.values()}
        why = [(k, found) for k, (_, _, test) in BLOCKS.items() if (found := test(p))]
        rows.append([name, low] + [str(sum(test(p, f) for f in part[where])) for where, test in
                     (('source', has()), ('source', has('native')), ('source', has('native', 'ingest')), ('optimized', has('native')),
                      ('optimized', lambda p, f: WORDS(p, f) or CALLS(p, f)))] +
                    [' '.join(k if found is True else f'{k}{len(found)}' for k, found in why)])
    for key, (edge, says, test) in BLOCKS.items():
        found = [x for p in programs.values() if (x := test(p))]
        number = '' if all(x is True for x in found) else str(sum(map(len, found)))
        reasons.append([key, edge_links(edge), says, str(len(found)), number])
    inside = [f for p in programs.values() for f in BLOCKS['g'][2](p)]
    syntax = sorted({o for f in inside for o in f['objects']}, key=lambda o: -sum(o in f['objects'] for f in inside))
    return ['### Complete programs', '', *data['coverage']['programs'], '',
            f"The weakest edges, {low} for every program on the route `hybrid`: {edge_links(' '.join(edges))}.", ''] + \
        table(['Program', 'Weakest category', 'In the source graph of `main`', 'of these native', 'of these under the theorem of `ingest` alone',
               'native, by direct calls of `main` in the optimized module', 'of these under one theorem of the later edges', 'What blocks'], rows) + \
        table(['', 'Edge', 'What blocks', 'Programs', 'Functions'], reasons) + \
        ['What the functions of `g` have, by syntax: ' + ', '.join(f"{o} {sum(o in f['objects'] for f in inside)}" for o in syntax) + '.', '']


# ---- transformations

PIPELINE = 'LeanNative/Transform/Pipeline.lean'
# The passes beside `defaultPasses`, with the place in `levels.json` that says what they changed.
OUTSIDE_PIPELINE = ('source-rewrite', 'const-fold', 'unpack-loops', 'closeNativeCone')


def pipeline(root: Path, source) -> list[tuple[str, str]]:
    """Name and function of each stage of `defaultPasses`, in order."""
    found = source.of(root / PIPELINE).find('defaultPasses')
    if len(found) != 1:
        return []
    stages = re.findall(r'name := "([^"]+)", runModule := ([^}]+?) }', found[0][2])
    # A stage in another form must not vanish.
    return stages if len(stages) == found[0][2].count('runModule :=') else []


# What a pass must have to be called proved: this conclusion, for the function that the pipeline runs, and these premises, letter by letter as
# Lean prints them. `ext` and `Adm` are arguments of the theorem; each condition on them would be a premise of its own.
MODREFINES = 'LeanNative.Proofs.Passes.ModRefines.'
SOUND = MODREFINES + 'PassSound ext Adm (fun x => True) {}'
ONLY = [('(fun x => True) m', MODREFINES + 'PassSound'),
        ('List.find? (fun x => x.name == fn) m.decls = some d', MODREFINES + 'ModRefines'),
        ('Adm fn d.params roots env h', 'LeanNative.Semantics.RefinesOn'),
        ('LeanNative.Semantics.ObsClosed roots Q', 'LeanNative.Semantics.RefinesOn'),
        (f'LeanNative.Semantics.OmniEval ({MODREFINES}progOf ext m) env [] h d.body Q', 'LeanNative.Semantics.RefinesOn')]


def runs(root: Path, source, name: str) -> str:
    """The full name of the function behind a name of the pipeline. `unpackLoops` is an abbreviation; its definition says of what."""
    found = source.of(root / PIPELINE).find(name)
    if len(found) == 1 and (body := re.search(r':= ([\w.]+)', found[0][2])):
        name = body[1]
    return 'LeanNative.Transform.' + name.split()[0]


def proved(theorem: dict, function: str) -> bool:
    return theorem['gives'] == SOUND.format(function) and [(p['type'], p['in']) for p in theorem['premises']] == ONLY


def changed(p: dict, name: str) -> list[int]:
    """What a pass changed in a program, for each time that it runs."""
    if name in ('source-rewrite', 'const-fold'):
        return [len(p['rewrites' if name == 'source-rewrite' else 'folded'])]
    return [n for stage, n in p['passes'] if stage == name]


def pass_errors(root: Path, data: dict, source) -> list[str]:
    errors, rows = [], data['coverage']['passes']
    stages = pipeline(root, source)
    if [tuple(s) for s in data['coverage']['stages']] != stages:
        errors.append(f'coverage: stages is not the list of names and functions of defaultPasses in {PIPELINE}, in order and with repetitions: {stages}')
    want = list(dict.fromkeys([*OUTSIDE_PIPELINE[:3], *(n for n, _ in stages), OUTSIDE_PIPELINE[3]]))
    if [r['pass'] for r in rows] != want:
        errors.append(f'passes: the rows are not the passes of the build in their order: {want}')
    for r in rows:
        at = f"pass {r['pass']}"
        edge = next((e for e in data['edges'] if e['id'] == r['edge']), None)
        if edge is None:
            errors.append(f"{at}: unknown edge {r['edge']}")
        elif r['pass'] in OUTSIDE_PIPELINE and r['runs'] not in [s['symbol'] for s in edge['steps']]:
            errors.append(f"{at}: {r['runs']} is no step of the edge {r['edge']}")
        errors += [f"{at}: the pipeline runs {f} at stage {i}, not {r['runs']}" for i, (n, f) in enumerate(stages, 1) if n == r['pass'] and f != r['runs']]
        if r['class'] not in CATEGORIES:
            errors.append(f"{at}: unknown category {r['class']}")
        elif edge and r['pass'] in OUTSIDE_PIPELINE and r['edge'] != 'opt' and r['class'] != edge['class']:
            errors.append(f"{at}: called {r['class']}, but its edge {r['edge']} is {edge['class']}")
        errors += [f"{at}: has {k} of its own; the premises are those that Lean reads of its theorems" for k in r.keys() - {'pass', 'runs', 'edge', 'class', 'theorems', 'note'}]
        if bool(r['theorems']) != (r['class'] in ('proved', 'conditionally proved')):
            errors.append(f"{at}: called {r['class']}, with {len(r['theorems'])} theorems")
        cited = {t['name']: t['role'] for t in edge.get('theorems', [])} if edge else {}
        known = [n for n in r['theorems'] if n in data['theorems'] and n in cited]
        errors += [f"{at}: {n} is not among the theorems of the edge {r['edge']}, so no check reads its premises" for n in r['theorems'] if n not in known]
        if r['edge'] != 'opt':
            # The premises of these rows are the open ones of the edge, which the page takes from there.
            errors += [f"{at}: {n} is no general theorem of the edge {r['edge']}" for n in known if cited[n] != 'general']
            continue
        function = runs(root, source, r['runs'])
        errors += [f"{at}: what {n} gives does not name {function}, which the build runs" for n in known
                   if not re.search(rf"(?<![\w.]){re.escape(function)}(?![\w.'])", data['theorems'][n]['gives'])]
        free = len(known) == len(r['theorems']) == 1 and proved(data['theorems'][known[0]], function)
        if r['class'] == 'proved' and not free:
            errors.append(f'{at}: called proved, but no theorem of it is `PassSound` for every `ext` and `Adm` without another premise')
        if r['class'] == 'conditionally proved' and free:
            errors.append(f'{at}: called conditionally proved, but its theorem has no premise of its own')
    return errors


def asked(data: dict, name: str) -> list[str]:
    """The open premises of a theorem about a pass, as links; the condition at entry also by its Lean name. `ONLY` has the one of the contract."""
    out = []
    for p in data['theorems'][name]['premises']:
        if data['laws'][p['law']]['by'] not in ('step', 'run'):
            entry = re.findall(r'(?:startsFrom \S+ )?\b[a-z]\w*Adm\b', re.sub(r'\b(?:\w+\.)+(?=\w)', '', p['type']))
            out.append(f"[{p['law']}](#law-{p['law']})" + (f" (`{' ∧ '.join(entry)}`)" if entry else '') +
                       (' (of the contract)' if p['law'] == 'obs-closed' else ''))
    return list(dict.fromkeys(out))


def passes(data: dict, measured: dict, opened: dict[str, list[str]]) -> list[str]:
    """`opened`: the open premises of each edge."""
    programs, rows = measured['programs'].values(), []
    for r in data['coverage']['passes']:
        found = [changed(p, r['pass']) for p in programs]
        stages = [i for i, (n, _) in enumerate(data['coverage']['stages'], 1) if n == r['pass']]
        tried = all(found)
        rows.append([f"{r['pass']}" + (f" (stage {' and '.join(map(str, stages))})" if stages else ''), edge_links(r['edge']),
                     ', '.join(f"`{n.split('.')[-1]}` in `{data['theorems'][n]['file'].removeprefix('LeanNative/Proofs/')}`" for n in r['theorems']) or 'none',
                     f"**{r['class']}**",
                     ', '.join(x for n in r['theorems'] for x in asked(data, n)) if r['edge'] == 'opt' else
                     ', '.join(f'[{x}](#law-{x})' for x in opened[r['edge']]) or f"no theorem; see [{r['edge']}](#{r['edge']})",
                     f'{sum(any(x) for x in found)} of {len(found)}' if tried else 'not measured',
                     str(sum(map(sum, found))) if tried else '', r.get('note', '')])
    return ['### Transformations', '', *data['coverage']['transformations'], ''] + \
        table(['Pass', 'Edge', 'Theorem about the pass', 'Category', 'Open premises', 'Changes something in', 'Declarations', 'Note'], rows)


# ---- executables

PROPERTIES = {'receipt': 'In the receipt', 'inputs': 'Read before the link', 'bytes': 'Checked in the linked file', 'ci': 'In CI only'}
NOTHING = 'nothing'


def executable_errors(root: Path, data: dict, source) -> list[str]:
    errors, rows = [], data['coverage']['executables']
    listed = [x for r in rows for x in r['routes']]
    errors += [f'executables: unknown route {x}' for x in listed if x not in data['routes']]
    errors += [f'executables: route {x} stands {listed.count(x)} times, not once' for x in data['routes'] if listed.count(x) != 1]
    for r in rows:
        for key in PROPERTIES:
            at, what = f"executables, {'/'.join(r['routes'])}, {key}", r.get(key)
            if what == NOTHING:
                continue
            if not isinstance(what, dict) or not what.get('says') or not what.get('by'):
                errors.append(f'{at}: needs what is checked and by what, or the word "{NOTHING}"')
                continue
            errors += [f'{at}: {why}' for ref in what['by'] if (why := place(root, source, ref))]
    return errors


def executables(data: dict) -> list[str]:
    def shown(what) -> str:
        return what if what == NOTHING else f"{what['says']}: " + ', '.join(f"`{x['symbol']}` in `{x['file']}`" for x in what['by'])
    return ['### Executables', '', *data['coverage']['executables_intro'], ''] + \
        table(['Route', *PROPERTIES.values()], [[', '.join(f'`{x}`' for x in r['routes'])] + [shown(r[k]) for k in PROPERTIES]
                                                for r in data['coverage']['executables']])


# ---- the appendix

FAILS = {'refusedUnsafe': 'code that `ingest` refuses because of `unsafe`', 'simFragW': 'a construct without a rule (`simFragW`)',
         'declInFragB': 'a construct outside the fragment (`declInFragB`)', 'CalleesCovered': 'a callee without an entry (`CalleesCovered`)',
         'declCallsOK': 'a call that does not fit its callee (`declCallsOK`)'}


def blockers(data: dict, measured: dict) -> list[str]:
    """What `MeasureIngestBlockers.lean` found, by construct, zeros included."""
    found = [b | {'size': f['size']} for p in measured['programs'].values() for f in p['functions'] if (b := p['blockers'].get(f['name']))]

    def shown(keep) -> str:
        sizes = [b['size'] for b in found if keep(b)]
        return f'{len(sizes)} ({sum(sizes)})'
    at = measured['blockers']
    return [*data['coverage']['blockers'], '', f"Measured at commit `{at['commit'][:12]}` on {at['date']}.", ''] + \
        table(['What keeps a native function out of `ingest`', 'own body has it (size)', 'it or a function that it reaches has it', 'nothing else is in the way'],
              [[c, shown(lambda b: c in b['body']), shown(lambda b: c in b['needs']), shown(lambda b: b['needs'] == [c] and not b['other'])] for c in CONSTRUCTS] +
              [['another reason', '', shown(lambda b: b['other']), shown(lambda b: b['other'] and not b['needs'])]]) + \
        [*data['coverage']['blockers_gone'], '']


def appendix(data: dict, measured: dict) -> list[str]:
    """Where the conditions stop: in the body itself or in what it reaches."""
    def native(*names: str, own: str = ''):
        return lambda p, f: has('native', *names)(p, f) and (not own or own in f['own'])
    rows = [[f'`{says}`', count(measured, native(own=key)), count(measured, native(key))] for key, says in
            (('ingest', 'ingest_sound_closed_world'), ('rtEmitOK', 'rtEmitOK'))]
    out = ['## Appendix: where the conditions stop', '', *data['coverage']['appendix'], ''] + \
        table(['Condition, native functions (size)', 'own body passes', 'it and all it reaches pass'], rows)
    blocked = [(p, f) for p in measured['programs'].values() for f in p['functions'] if native()(p, f) and 'ingest' not in f['holds']]
    kinds = sorted({tuple(f['reached_fails']) for _, f in blocked})
    out += table(['What fails for `ingest` in the body or in a function that it reaches', 'Native functions (size)', 'of these, own body passes', 'Programs'],
                 [['; '.join(FAILS.get(x, f'`{x}`') for x in kind) or 'another condition of `closedPartOKW`',
                   count(measured, lambda p, f: native()(p, f) and 'ingest' not in f['holds'] and tuple(f['reached_fails']) == kind),
                   count(measured, lambda p, f: native(own='ingest')(p, f) and 'ingest' not in f['holds'] and tuple(f['reached_fails']) == kind),
                   ', '.join(n for n, p in measured['programs'].items() if any(q is p and tuple(f['reached_fails']) == kind for q, f in blocked))]
                  for kind in kinds])
    words = [f['name'] for p in measured['programs'].values() for f in p['functions'] if native('words')(p, f)]
    out += [f'The {len(words)} native functions of words alone have {len(set(words))} names: ' +
            ', '.join(f'`{n}` in {words.count(n)} programs' for n in sorted(set(words), key=lambda n: (-words.count(n), n))) + '.', '']
    lists = data['coverage']['refused_names']
    both = [n for n in lists['Measure'] if n in lists['MeasureRuntimeCalls']]
    out += blockers(data, measured)
    return out + ['The lists of refused names in the two scripts differ. Both refuse ' + ', '.join(f'`{n}`' for n in both) + '. `Measure.lean` also refuses ' +
                  ', '.join(f'`{n}`' for n in lists['Measure'] if n not in both) + '. ' + data['coverage']['appendix_lists'], '']


# ---- the five tables

def load() -> dict:
    return json.loads(DATA.read_text(encoding='utf-8'))


def changed_since(root: Path, measured: dict) -> list[str]:
    """The groups of files that are not those of the measure."""
    now = inputs(root)
    return [k for k, v in now.items() if measured['inputs'].get(k) != v]


def coverage(data: dict, measured: dict, opened: dict[str, list[str]]) -> list[str]:
    seconds = {m: [p['seconds'][m] for p in measured['programs'].values()] for m in (*MEASURES, BLOCKERS)}
    return ['## Coverage at five levels', '',
            f"Measured at commit `{measured['commit'][:12]}` on {measured['date']}, for the {len(measured['programs'])} programs in `{PROGRAMS}`, on the route `hybrid`, by", '',
            '```sh', 'lake build LeanNativeProofs && python3 -I verification/continuity/levels.py --measure', '```', '',
            'It runs for each program ' + ', '.join(f'`{m}.lean` ({sum(s)} s in all, at most {max(s)} s)' for m, s in seconds.items()) +
            ' and writes [`levels.json`](../verification/continuity/levels.json), which has a row for each function.', '',
            'The page does not say whether files have changed since then. `levels.json` has a digest for each group of files on which the numbers '
            'depend; `proof_map.py --check` compares them with the tree and prints a warning.', '', *data['coverage']['intro'], ''] + \
        passes(data, measured, opened) + functions(data, measured) + kernels(data, measured) + complete(data, measured) + executables(data)


def measured_errors(root: Path, data: dict, measured: dict, source) -> list[str]:
    errors, here = [], set(programs(root))
    now = inputs(root)
    fresh = {k for k, v in measured['inputs'].items() if now.get(k) == v}
    errors += [f'levels.json: no program {p}' for p in measured['programs'] if p not in here and 'the programs' in fresh]
    errors += [f'levels.json: program {p} is not measured' for p in sorted(here - set(measured['programs'])) if 'the programs' in fresh]
    stages = [OUTSIDE_PIPELINE[2], *(n for n, _ in pipeline(root, source)), OUTSIDE_PIPELINE[3]]
    for script, names in data['coverage']['refused_names'].items():
        found = source.of(root / HERE / f'{script}.lean').find('looksAtAddresses')
        if len(found) != 1 or names != re.findall(r'"lean_native_rt_(\w+)"', found[0][2]):
            errors.append(f'coverage: refused_names of {script} is not its list looksAtAddresses')
    text = (root / HERE / f'{BLOCKERS}.lean').read_text(encoding='utf-8')
    if tuple(re.findall(r'^  \| \.\w+ => "([^"]+)"$', text, re.M)) != CONSTRUCTS:
        errors.append(f'levels.py: CONSTRUCTS is not the list of {BLOCKERS}.lean')
    for name, p in measured['programs'].items():
        out = {f['name'] for f in p['functions'] if 'native' in f['holds'] and 'ingest' not in f['holds']}
        if p.get('blockers', {}).keys() != out:
            errors.append(f'levels.json, {name}: the blockers are not those of the native functions outside `ingest`; run levels.py --measure')
        errors += [f'levels.json, {name}, {n}: nothing blocks it, or an unknown construct' for n, b in p.get('blockers', {}).items()
                   if not (b['needs'] or b['other']) or not set(b['body']) <= set(b['needs']) <= set(CONSTRUCTS)]
        if 'rewrites_refused' not in p or any(k not in f for f in p['functions'] for k in ('own', 'reached_fails')):
            errors.append(f'levels.json, {name}: made by an older script; run levels.py --measure')
        if 'the compiler and the theorems' in fresh and [n for n, _ in p['passes']] != stages:
            errors.append(f'levels.json, {name}: the passes are not those of {PIPELINE}')
        errors += [f'levels.json, {name}: unknown condition {k} of a module' for k in
                   {'ownership', 'opt', 'opt_from', 'opt_from_strict'} ^ p['fails_for_module'].keys()]
        for f in p['functions']:
            errors += [f"levels.json, {name}, {f['name']}: unknown condition {h}" for h in f['holds'] if h not in MEASURED]
            errors += [f"levels.json, {name}, {f['name']}: main reaches it in {w}, which is no column" for w in f['main'] if w not in REACHED.values()]
    ids = {e['id'] for e in data['edges']}
    errors += [f'coverage: unknown edge {e}' for es in [c[0] for c in CONDITIONS] + [b[0] for b in BLOCKS.values()] for e in es.split() if e not in ids]
    return errors


# ---- what is measured

def imported(root: Path, start: str) -> list[str]:
    """The files of this project that the module `start` imports, and its own."""
    seen, todo = set(), [start]
    while todo:
        path = todo.pop().replace('.', '/') + '.lean'
        if path not in seen and (root / path).is_file():
            seen.add(path)
            todo += re.findall(r'^(?:public )?(?:meta )?import (?:all )?([\w.]+)', (root / path).read_text(), re.M)
    return sorted(seen)


def inputs(root: Path) -> dict[str, str]:
    """A digest of each group of files on which the measured numbers depend."""
    def digest(paths: list[str]) -> str:
        return hashlib.sha256(b''.join(f'{p}\0'.encode() + hashlib.sha256((root / p).read_bytes()).digest() for p in paths)).hexdigest()
    return {'the compiler and the theorems': digest(imported(root, 'LeanNativeProofs')),
            'the programs': digest([f'{PROGRAMS}/{p}.lean' for p in programs(root)]),
            'the scripts': digest([f'{HERE}/{m}.lean' for m in MEASURES] + [f'{HERE}/ownership.json']),
            BLOCKERS_GROUP: digest([f'{HERE}/{BLOCKERS}.lean']),
            'the toolchain': digest(['lean-toolchain', 'lake-manifest.json'])}


def programs(root: Path) -> list[str]:
    return sorted(p.stem for p in (root / PROGRAMS).glob('*.lean'))


def joined(found: dict[str, list[dict]]) -> dict:
    """One row per function, out of what the three scripts say. `holds` has the conditions of the theorems that hold."""
    levels, measure = found['MeasureLevels'][0], found['Measure'][0]
    runtime = {r['name']: r for r in found['MeasureRuntimeCalls'] if 'name' in r}
    bodies = {r['name']: r for r in measure['functions']}
    if sorted(bodies) != sorted(r['name'] for r in levels['functions']) or set(runtime) != {r['name'] for r in levels['functions'] if r['native']}:
        raise SystemExit(f"{measure['file']}: the scripts do not count the same functions")
    rows = []
    for r in levels['functions']:
        m, c = bodies[r['name']], runtime.get(r['name'], {})
        reach = ('source', 'optimized')
        if r['native'] and [w for w in reach if r[w]] != [w for w in reach if w in c['counted']] or r['native'] != ('native' not in m['missing']):
            raise SystemExit(f"{r['name']}: the scripts do not agree on what is native or reached")
        holds = {n: n not in m['missing'] for n in ('native', 'ingest', 'words', 'emission', 'objects', *OWNERSHIP)}
        holds |= {'rtEmitOK': c.get('ok'), 'callsLawful for it': c.get('addresses'), 'countsOK': c.get('boundAlone') is not None,
                  'countsOK with bounds read in C': c.get('boundRead') is not None, 'readsOK': c.get('reads'), JOINT: c.get('countsAndReads')}
        # What the body alone passes, without the functions that it reaches, and the conditions of `ingest` that fail in any of them.
        own = {'ingest': not m['body'], 'rtEmitOK': r['native'] and not c['body']}
        rows.append({'name': r['name'], 'size': m['size'], 'main': [w for w in reach if r[w]], 'kernel': r['kernel'],
                     'holds': [n for n, h in holds.items() if h], 'own': [n for n, h in own.items() if h], 'reached_fails': m['reached'], 'objects': r['objects'], 'stock': r['stock']})
    return {'fails_for_module': measure['fails_for_module'], 'rewrites': levels['rewrites'], 'rewrites_refused': levels['rewritesRefused'], 'folded': levels['folded'],
            'passes': [[n, len(c)] for n, c in levels['passes']], 'loops': levels['loops'],
            'main': dict(levels['fallbacks']).get('_lean_main', 'native'), 'functions': rows}


def dump(data: dict) -> str:
    """One line for each function: the file is read in diffs."""
    lines = []
    for name, p in data['programs'].items():
        rows = ',\n'.join('    ' + json.dumps(r, ensure_ascii=False) for r in p['functions'])
        rest = json.dumps({k: v for k, v in p.items() if k != 'functions'}, ensure_ascii=False)
        lines.append(f'  {json.dumps(name)}: {rest[:-1]}, "functions": [\n{rows}]}}')
    head = json.dumps({k: v for k, v in data.items() if k != 'programs'}, indent=1, ensure_ascii=False)
    return head[:-2] + ',\n "programs": {\n' + ',\n'.join(lines) + '}}\n'


def run(script: str, name: str) -> tuple[list[dict], int]:
    """The JSON values that a script prints for a program, and its seconds. What follows them, for people, is left out."""
    start = time.time()
    text = subprocess.run(['lake', 'env', 'lean', '--run', f'{HERE}/{script}.lean', f'{PROGRAMS}/{name}.lean'],
                          cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True).stdout
    reader, at, found = json.JSONDecoder(), 0, []
    while text.startswith('{', at):
        value, at = reader.raw_decode(text, at)
        found.append(value)
        at += len(text[at:]) - len(text[at:].lstrip())
    if script != BLOCKERS and at < len(text):
        raise SystemExit(f'{script}, {name}: prints something that is not JSON')
    return found, round(time.time() - start)


def blocked_by(name: str, p: dict, rows: list[dict]) -> dict:
    """What blocks each native function outside `ingest`. The script must agree with `Measure.lean` on the functions, sizes and on `ingest`."""
    if sorted((r['name'], r['size'], r['covered']) for r in rows) != \
            sorted((f['name'], f['size'], 'ingest' in f['holds']) for f in p['functions'] if 'native' in f['holds']):
        raise SystemExit(f'{name}: {BLOCKERS}.lean and Measure.lean do not agree')
    return {r['name']: {k: r[k] for k in ('body', 'needs', 'other')} for r in rows if not r['covered']}


def start_from(old: dict, now: dict, stamp: dict) -> dict:
    """What stays of an old measure: nothing if a group of files changed, all but the blockers if only their script did."""
    had = old.get('inputs', {})
    if any(had.get(k) != v for k, v in now.items() if k != BLOCKERS_GROUP):
        return {**stamp, 'inputs': now, 'blockers': stamp, 'programs': {}}
    if had.get(BLOCKERS_GROUP) == now[BLOCKERS_GROUP]:
        return old
    programs = {n: {k: v for k, v in p.items() if k != 'blockers'} for n, p in old['programs'].items()}
    return {**{k: v for k, v in old.items() if k not in ('programs', 'blockers')}, 'inputs': now, 'blockers': stamp, 'programs': programs}


def measure(names: list[str]) -> None:
    commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    data = start_from(json.loads(DATA.read_text()) if DATA.is_file() else {}, inputs(ROOT),
                      {'commit': commit, 'date': datetime.datetime.now(datetime.timezone.utc).date().isoformat()})
    whole_again = names or [p for p in programs(ROOT) if p not in data['programs']]
    only_blockers = [] if names else [p for p in data['programs'] if 'blockers' not in data['programs'][p]]
    for name in sorted({*whole_again, *only_blockers}) or programs(ROOT):
        p = data['programs'].get(name)
        if name not in only_blockers:
            found = {m: run(m, name) for m in MEASURES}
            p = {'seconds': {m: s for m, (_, s) in found.items()}} | joined({m: rows for m, (rows, _) in found.items()})
        rows, p['seconds'][BLOCKERS] = run(BLOCKERS, name)
        p['blockers'] = blocked_by(name, p, rows)
        data['programs'][name] = p
        data['programs'] = dict(sorted(data['programs'].items()))
        DATA.write_text(dump(data))
        print(name, p['seconds'], flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--measure', nargs='*', metavar='PROGRAM', required=True)
    measure(parser.parse_args().measure)
