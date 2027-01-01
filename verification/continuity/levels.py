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
           'runtime laws lists those. Where another page or row tells the case, the table only links to it. "An assumption": no theorem of this '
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


def check(root: Path, data: dict, rows: list[dict], source) -> list[str]:
    """`rows`: those of the register of runtime laws. `source`: `proof_map.Source`."""
    return violation_errors(root, data, rows, source) + unsupported_errors(root, data, source)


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
        holds = {n: n not in m['missing'] for n in ('native', 'ingest', 'words', 'emission', 'objects', 'ownership', 'ownership, empty table')}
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
    for name in names or [p for p in programs(ROOT) if p not in data['programs']]:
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
