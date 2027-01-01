"""What the map of proof continuity says by category and by level: the definitions, the known violations, what each edge
refuses, and the coverage of passes, functions, kernels, programs and executables.

What is read from the code is in `map.json`, what is measured in `levels.json`. `proof_map.py` checks both and writes the page.

  python3 -I verification/continuity/levels.py --measure [PROGRAM ...]

needs a build of `LeanNativeProofs`. It runs the three `Measure*.lean` of `MEASURES` on each program, one after the other, and writes
`levels.json`. Programs that were measured on the same files stay as they are, so it can be stopped and started again."""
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

# The seven categories, from strong to weak. The first five are the classes of an edge; `proof_map.CLASSES` has the same order.
CATEGORIES = {
    'proved': ('proved for all inputs', 'a theorem covers all inputs, and no premise of it is open.'),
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
           'project is false by the row, but those with this premise say nothing about such a program.', '']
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
        ['Nothing is refused at ' + ', '.join(f'[{e}](#{e})' for e in free['edges']) + f". {free['why']}", '']


def categories() -> list[str]:
    return ['## Categories', '', 'Five are classes of an edge, here from strong to weak. Two are lists beside the edges.', ''] + \
        [f'- **{k}**' + (f' ({name})' if name != k else '') + f': {says}' for k, (name, says) in CATEGORIES.items()] + \
        [f'- **{k}**: {says}' for k, says in LISTS.items()] + ['']


def check(root: Path, data: dict, rows: list[dict], source, measured: dict) -> list[str]:
    """`rows`: those of the register of runtime laws. `source`: `proof_map.Source`. `measured`: `levels.json`."""
    return violation_errors(root, data, rows, source) + unsupported_errors(root, data, source) + \
        pass_errors(root, data, source) + executable_errors(root, data, source) + measured_errors(root, data, measured, source)


# ---- coverage: the numbers of `levels.json` and the rows of `map.json`

OWNERSHIP = ('ownership', 'ownership, empty table', 'ownership, loop passes may act', 'ownership, loop passes may act, empty table')
MEASURED = {'native', 'ingest', 'words', 'emission', 'objects', *OWNERSHIP, 'rtEmitOK',
            'callsLawful for it', 'countsOK', 'countsOK with bounds read in C', 'readsOK'}


def has(*names: str):
    return lambda p, f: all(n in f['holds'] for n in names)


def module(key: str, *names: str):
    """A condition on the module, and the conditions `names` on the function."""
    return lambda p, f: not p['fails_for_module'][key] and has('native', *names)(p, f)


WORDS = module('opt_from', 'emission')
CALLS = module('opt_from', 'rtEmitOK', 'countsOK with bounds read in C', 'readsOK')
# The rows of the tables of functions and of kernels: the edges, the condition, and how it is read out of `levels.json`.
CONDITIONS = [
    ('', 'in the program', has()),
    ('cone', '**native**: LLVM code of its own, not stock C', has('native')),
    ('ingest', '**ingestion only**: `ingest_sound_closed_world`', has('native', 'ingest')),
    ('opt', '`callsLawful`, laws `ext-rename` and `ext-dead`', module('opt')),
    ('opt', '`callsLawful`, laws with `-from`', module('opt_from')),
    ('opt', 'laws with `-from`, `apply_*` and `l_*` refused', module('opt_from_strict')),
    ('opt', '`pipeOwnFrontOK`, rows of `ownership.json`', has('native', 'ownership, loop passes may act')),
    ('opt', '`pipeOwnFrontOK`, empty table', has('native', 'ownership, loop passes may act, empty table')),
    ('opt', '`pipeOwnOK`, rows of `ownership.json`', has('native', 'ownership')),
    ('opt', '`pipeOwnOK`, empty table', has('native', 'ownership, empty table')),
    ('lower', 'words only', has('native', 'words')),
    ('heap', 'the theorems with `HeapMem`', has('native', 'objects')),
    ('heap', '`rtEmitOK`', has('native', 'rtEmitOK')),
    ('heap', '`rtEmitOK`, `countsOK`', has('native', 'rtEmitOK', 'countsOK')),
    ('heap', '`rtEmitOK`, `countsOK` with bounds', has('native', 'rtEmitOK', 'countsOK with bounds read in C')),
    ('heap', '`rtEmitOK`, `readsOK`', has('native', 'rtEmitOK', 'readsOK')),
    ('opt lower print', '**later edges**: `pipeline_emit_llvm_sim_fn_from`', WORDS),
    ('opt heap print', '**later edges**: `pipeline_emit_llvm_rt_counts` with bounds', CALLS),
    ('ingest opt lower heap print', '**both sides**: `ingest` and one of the two rows above',
     lambda p, f: 'ingest' in f['holds'] and (WORDS(p, f) or CALLS(p, f))),
]
REACHED = {'of these, `main` reaches in the source': 'source', 'in the optimized module': 'optimized'}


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


def functions(data: dict, measured: dict) -> list[str]:
    return ['### Functions', '', *data['coverage']['functions'], ''] + \
        table(['Edge', 'Condition', 'functions (size)', *REACHED],
              [[edge_links(edges), *row] for (edges, _, _), row in zip(CONDITIONS, coverage_rows(measured, lambda f: True))]) + \
        ['How to read the rows:', '', *data['coverage']['functions_notes'], '']


def kernels(data: dict, measured: dict) -> list[str]:
    loops = [main for p in measured['programs'].values() for _, main in p['loops']]
    rows = coverage_rows(measured, lambda f: f['kernel'])
    none = [r[0] for r in rows if r[1] == '0 (0)']
    return ['### Computational kernels', '', *data['coverage']['kernels'], ''] + \
        table(['Condition', 'kernels (size)', *REACHED], [r for r in rows if r[0] not in none]) + \
        ['No kernel meets these conditions: ' + '; '.join(none) + '.', ''] * bool(none) + \
        [f'In the optimized modules {len(loops)} functions reach themselves, with those that `unpackLoops` made; `main` reaches {sum(loops)} of them there.', '']


# ---- complete programs

def blocked(keep):
    return lambda p: [f for f in p['functions'] if keep(p, f)]


def not_all(where: str, *names: str):
    return blocked(lambda p, f: reaches(f, where) and 'native' in f['holds'] and not has(*names)(p, f))


def whole(test):
    """A reason that holds for the program, not for single functions."""
    return lambda p: test(p) or None


# What keeps a program from the theorems. Each gives the functions in the way, or True, or nothing.
BLOCKS = {
    'a': ('cone', '`main` itself stays in stock C', whole(lambda p: p['main'] != 'native')),
    'b': ('cone', 'another function that `main` reaches in the source stays in stock C',
          blocked(lambda p, f: reaches(f, 'source') and 'native' not in f['holds'] and f['name'] != '_lean_main')),
    'c': ('ingest', 'a native function that `main` reaches in the source fails the conditions of `ingest_sound_closed_world`', not_all('source', 'ingest')),
    'd': ('opt', '`callsLawful` fails with `ext-rename` and `ext-dead`', whole(lambda p: bool(p['fails_for_module']['opt']))),
    'e': ('opt', '`callsLawful` fails with `ext-rename-from` and `ext-dead-from`', whole(lambda p: bool(p['fails_for_module']['opt_from']))),
    'f': ('opt', 'it holds with these only because they are assumed for `apply_*` or `l_*`',
          whole(lambda p: not p['fails_for_module']['opt_from'] and bool(p['fails_for_module']['opt_from_strict']))),
    'g': ('lower', 'a native function that `main` reaches in the optimized module is outside the fragment of words', not_all('optimized', 'words')),
    'h': ('heap', 'such a function fails `rtEmitOK`', not_all('optimized', 'rtEmitOK')),
    'i': ('heap', 'such a function fails `countsOK`, also with bounds read in C', not_all('optimized', 'countsOK with bounds read in C')),
    'j': ('heap', 'such a function fails `readsOK`', not_all('optimized', 'readsOK')),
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
        table(['Program', 'Weakest category', '`main` reaches in the source', 'of these native', 'of these under the theorem of `ingest` alone',
               'native in the optimized module', 'of these under one theorem of the later edges', 'What blocks'], rows) + \
        table(['', 'Edge', 'What blocks', 'Programs', 'Functions'], reasons) + \
        ['What the functions of `g` have, by syntax: ' + ', '.join(f"{o} {sum(o in f['objects'] for f in inside)}" for o in syntax) + '.', '']


# ---- transformations

PIPELINE = 'LeanNative/Transform/Pipeline.lean'
# The passes beside `defaultPasses`, with the place in `levels.json` that says what they changed.
OUTSIDE_PIPELINE = ('source-rewrite', 'const-fold', 'unpack-loops', 'closeNativeCone')


def pipeline(root: Path, source) -> list[tuple[str, str]]:
    """Name and function of each stage of `defaultPasses`, in order."""
    found = source.of(root / PIPELINE).find('defaultPasses')
    return re.findall(r'name := "([^"]+)", runModule := ([^}]+?) }', found[0][2]) if len(found) == 1 else []


def statement(text: str) -> str:
    """A theorem up to the `:=` of its proof. A `:=` in brackets gives a default."""
    depth = 0
    for i, c in enumerate(text):
        depth += (c in '([{⟨') - (c in ')]}⟩')
        if depth == 0 and text.startswith(':=', i):
            return text[:i]
    return text


def premises(text: str) -> tuple[set[str], set[str]]:
    """The laws that a statement names, and the conditions at entry."""
    return set(re.findall(r'\b(?:Ext(?!Oracle\b)[A-Z]\w*|\w+Spec|ObjExt|UnpackLawful)\b', text)), set(re.findall(r'\b[a-z]\w*Adm\b', text))


def changed(p: dict, name: str) -> list[int]:
    """What a pass changed in a program, for each time that it runs."""
    if name in ('source-rewrite', 'const-fold'):
        return [len(p['rewrites' if name == 'source-rewrite' else 'folded'])]
    return [n for stage, n in p['passes'] if stage == name]


def pass_errors(root: Path, data: dict, source) -> list[str]:
    errors, rows = [], data['coverage']['passes']
    stages = pipeline(root, source)
    want = list(dict.fromkeys([*OUTSIDE_PIPELINE[:3], *(n for n, _ in stages), OUTSIDE_PIPELINE[3]]))
    if [r['pass'] for r in rows] != want:
        errors.append(f'passes: the rows are not the passes of the build in their order: {want}')
    runs = {n: f for n, f in stages}
    for r in rows:
        at = f"pass {r['pass']}"
        edge = next((e for e in data['edges'] if e['id'] == r['edge']), None)
        if edge is None:
            errors.append(f"{at}: unknown edge {r['edge']}")
        elif r['pass'] in OUTSIDE_PIPELINE and r['runs'] not in [s['symbol'] for s in edge['steps']]:
            errors.append(f"{at}: {r['runs']} is no step of the edge {r['edge']}")
        if r['runs'] != runs.get(r['pass'], r['runs']):
            errors.append(f"{at}: the pipeline runs {runs[r['pass']]}, not {r['runs']}")
        if r['class'] not in CATEGORIES:
            errors.append(f"{at}: unknown category {r['class']}")
        elif edge and r['pass'] in OUTSIDE_PIPELINE and r['edge'] != 'opt' and r['class'] != edge['class']:
            errors.append(f"{at}: called {r['class']}, but its edge {r['edge']} is {edge['class']}")
        named, entry, binders = set(), set(), []
        for ref in r['theorems']:
            if (why := place(root, source, ref)):
                errors.append(f'{at}: theorem: {why}')
                continue
            text = statement(source.of(root / ref['file']).find(ref['symbol'])[0][2])
            laws, adm = premises(text)
            named, entry = named | laws, entry | adm
            binders += re.findall(r'[({]\s*[^(){}:]+:\s*(\w+|\S)', text.split(') :\n')[0])
        if r['edge'] == 'opt' and (named != set(r['laws']) or entry != set(r['entry'])):
            errors.append(f"{at}: its theorems name the laws {sorted(named)} and the entry conditions {sorted(entry)}, "
                          f"the row {sorted(r['laws'])} and {sorted(r['entry'])}")
        if bool(r['theorems']) != (r['class'] in ('proved', 'conditionally proved')):
            errors.append(f"{at}: called {r['class']}, with {len(r['theorems'])} theorems")
        if r['class'] == 'proved' and (named or entry or not set(binders) <= {'ExtOracle', 'DeclAdmitted'}):
            errors.append(f'{at}: called proved, but its theorem has a premise')
    return errors


def passes(data: dict, measured: dict, laws: set[str]) -> list[str]:
    """`laws`: the names in the register of runtime laws."""
    programs, rows = measured['programs'].values(), []
    for r in data['coverage']['passes']:
        found = [changed(p, r['pass']) for p in programs]
        stages = [i for i, n in enumerate(data['coverage']['stages'], 1) if n == r['pass']]
        tried = all(found)
        rows.append([f"{r['pass']}" + (f" (stage {' and '.join(map(str, stages))})" if stages else ''), edge_links(r['edge']),
                     ', '.join(f"`{t['symbol']}` in `{t['file'].removeprefix('LeanNative/Proofs/')}`" for t in r['theorems']) or 'none', f"**{r['class']}**",
                     ', '.join([f"[{x}](runtime-laws.md#{x})" if x in laws else f'`{x}`' for x in r['laws']] + [f'`{x}` at entry' for x in r['entry']])
                     or '-' if r['edge'] == 'opt' else f"see [{r['edge']}](#{r['edge']})",
                     f'{sum(any(x) for x in found)} of {len(found)}' if tried else 'not measured',
                     str(sum(map(sum, found))) if tried else '', r.get('note', '')])
    return ['### Transformations', '', *data['coverage']['transformations'], ''] + \
        table(['Pass', 'Edge', 'Theorem about the pass', 'Category', 'Premises', 'Changes something in', 'Declarations', 'Note'], rows)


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


# ---- the five tables

STATUS = re.compile(r'^Files on which the numbers depend: .*$', re.M)


def load() -> dict:
    return json.loads(DATA.read_text(encoding='utf-8'))


def changed_since(root: Path, measured: dict) -> list[str]:
    """The groups of files that are not those of the measure."""
    now = inputs(root)
    return [k for k, v in now.items() if measured['inputs'].get(k) != v]


def status(root: Path, measured: dict) -> str:
    old = changed_since(root, measured)
    return 'Files on which the numbers depend: ' + (f"**changed since: {', '.join(old)}. The numbers may be out of date.**" if old else
                                                    'not changed since.')


def coverage(root: Path, data: dict, measured: dict, laws: set[str]) -> list[str]:
    seconds = {m: [p['seconds'][m] for p in measured['programs'].values()] for m in MEASURES}
    return ['## Coverage at five levels', '',
            f"Measured at commit `{measured['commit'][:12]}` on {measured['date']}, for the {len(measured['programs'])} programs in `{PROGRAMS}`, on the route `hybrid`, by", '',
            '```sh', 'lake build LeanNativeProofs && python3 -I verification/continuity/levels.py --measure', '```', '',
            'It runs for each program ' + ', '.join(f'`{m}.lean` ({sum(s)} s in all, at most {max(s)} s)' for m, s in seconds.items()) +
            ' and writes [`levels.json`](../verification/continuity/levels.json), which has a row for each function.', '',
            status(root, measured), '', *data['coverage']['intro'], ''] + \
        passes(data, measured, laws) + functions(data, measured) + kernels(data, measured) + complete(data, measured) + executables(data)


def measured_errors(root: Path, data: dict, measured: dict, source) -> list[str]:
    errors, here = [], set(programs(root))
    now = inputs(root)
    fresh = {k for k, v in measured['inputs'].items() if now.get(k) == v}
    errors += [f'levels.json: no program {p}' for p in measured['programs'] if p not in here and 'the programs' in fresh]
    errors += [f'levels.json: program {p} is not measured' for p in sorted(here - set(measured['programs'])) if 'the programs' in fresh]
    stages = [OUTSIDE_PIPELINE[2], *(n for n, _ in pipeline(root, source)), OUTSIDE_PIPELINE[3]]
    if data['coverage']['stages'] != stages[1:-1]:
        errors.append(f'coverage: stages is not the list of defaultPasses in {PIPELINE}')
    for name, p in measured['programs'].items():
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
            'the toolchain': digest(['lean-toolchain', 'lake-manifest.json'])}


def programs(root: Path) -> list[str]:
    return sorted(p.stem for p in (root / PROGRAMS).glob('*.lean'))


def joined(found: dict[str, list[dict]]) -> dict:
    """One row per function, out of what the three scripts say. `holds` has the conditions of the theorems that hold."""
    levels, measure = found['MeasureLevels'][0], found['Measure'][0]
    runtime = {r['name']: r for r in found['MeasureRuntimeCalls'] if 'name' in r}
    own = {r['name']: r for r in measure['functions']}
    if sorted(own) != sorted(r['name'] for r in levels['functions']) or set(runtime) != {r['name'] for r in levels['functions'] if r['native']}:
        raise SystemExit(f"{measure['file']}: the scripts do not count the same functions")
    rows = []
    for r in levels['functions']:
        m, c = own[r['name']], runtime.get(r['name'], {})
        reach = ('source', 'optimized')
        if r['native'] and [w for w in reach if r[w]] != [w for w in reach if w in c['counted']] or r['native'] != ('native' not in m['missing']):
            raise SystemExit(f"{r['name']}: the scripts do not agree on what is native or reached")
        holds = {n: n not in m['missing'] for n in ('native', 'ingest', 'words', 'emission', 'objects', *OWNERSHIP)}
        holds |= {'rtEmitOK': c.get('ok'), 'callsLawful for it': c.get('addresses'), 'countsOK': c.get('boundAlone') is not None,
                  'countsOK with bounds read in C': c.get('boundRead') is not None, 'readsOK': c.get('reads')}
        rows.append({'name': r['name'], 'size': m['size'], 'main': [w for w in reach if r[w]], 'kernel': r['kernel'],
                     'holds': [n for n, h in holds.items() if h], 'objects': r['objects'], 'stock': r['stock']})
    return {'fails_for_module': measure['fails_for_module'], 'rewrites': levels['rewrites'], 'folded': levels['folded'],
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


def measure(names: list[str]) -> None:
    now = inputs(ROOT)
    old = json.loads(DATA.read_text()) if DATA.is_file() else {}
    same = old.get('inputs') == now
    commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    data = old if same else {
        'commit': commit, 'date': datetime.datetime.now(datetime.timezone.utc).date().isoformat(), 'inputs': now, 'programs': {}}
    for name in names or [p for p in programs(ROOT) if p not in data['programs']] or programs(ROOT):
        found, seconds = {}, {}
        for script in MEASURES:
            start = time.time()
            text = subprocess.run(['lake', 'env', 'lean', '--run', f'{HERE}/{script}.lean', f'{PROGRAMS}/{name}.lean'],
                                  cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True).stdout
            seconds[script] = round(time.time() - start)
            reader, at, found[script] = json.JSONDecoder(), 0, []
            while at < len(text.rstrip()):
                value, at = reader.raw_decode(text, at)
                found[script].append(value)
                at += len(text[at:]) - len(text[at:].lstrip())
        data['programs'][name] = {'seconds': seconds} | joined(found)
        data['programs'] = dict(sorted(data['programs'].items()))
        DATA.write_text(dump(data))
        print(name, seconds, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--measure', nargs='*', metavar='PROGRAM', required=True)
    measure(parser.parse_args().measure)
