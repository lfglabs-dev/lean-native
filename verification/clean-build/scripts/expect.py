# expect.py <lines of a script> <expected.txt>: fails if a file has another outcome than the expected one, or is missing on one side.
# A line of `expected.txt` is `name | outcome # why`; the outcome has to be the beginning of the line that the script gave, and all of it
# if it says `accepted`.
import re, sys
def table(path, expected):
    out = {}
    for line in open(path, encoding='utf-8', errors='replace'):
        if ' | ' not in line or line.startswith('# ') or line.startswith('ordinary') or ' | ordinary build | ' in line: continue
        line = line.rstrip('\n')
        why = None
        if expected:
            line, sep, why = line.partition(' # ')
            if not sep or not why.strip(): sys.exit(f'{path}: no reason beside {line}')
        name, _, rest = line.partition(' | ')
        if name in out:
            if expected: sys.exit(f'{path}: {name} is there twice')
            name = f'{name}, another line: {rest}'
        out[name] = re.sub(r'^rc=1 \| REFUSED ', '', ' '.join(rest.split()))
    return out
got, want = table(sys.argv[1], False), table(sys.argv[2], True)
bad = 0
for name in sorted(got.keys() | want.keys()):
    g, w = got.get(name), want.get(name)
    if g is None or w is None or not (g == w or g.startswith(w) and not re.search(r'\baccepted\b|\bOK\b', w)):
        bad += 1; print(f'NOT AS EXPECTED: {name}\n  expected: {w}\n  now:      {g}')
print(f'{len(got)} files, {len(want)} expected, {bad} not as expected')
sys.exit(bad > 0 or not got)
