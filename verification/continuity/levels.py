"""What the map of proof continuity says by category: the definitions, the known violations, and what each edge refuses.

The data is in `map.json`, as for the edges; `proof_map.py` checks it and writes the page. This file has no command of its own."""
from __future__ import annotations

import re
from pathlib import Path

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
