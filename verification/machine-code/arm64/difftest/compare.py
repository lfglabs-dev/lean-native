"""usage: compare.py qemu.txt model.txt cases.txt REPORT.tsv : per snippet, cases equal / different / model error.
Stops with an error unless the three files hold the same cases, each once, and every answer has its full length."""
import sys, collections
FIELDS = [('x', 448), ('nzcv/fpsr', 32), ('p', 64), ('z', 1024), ('mem', 2048), ('other mem', 6144 * 2)]  # hex digits
def rows(p):
    d = {}
    for l in open(p):
        k, v = l.rstrip('\n').split('|', 1)
        assert k not in d, f'{p}: {k} twice'
        d[k] = v
    return d
q, m, c = rows(sys.argv[1]), rows(sys.argv[2]), rows(sys.argv[3])
assert c and q.keys() == m.keys() == c.keys(), f'not the same cases: {len(q)} answers, {len(m)} model, {len(c)} cases'
R = collections.OrderedDict()
for k, v in q.items():
    n = k.rsplit('#', 1)[0]; r = R.setdefault(n, [0, 0, 0, '']); w = m[k]
    if v.startswith('qemu'): r[2] += 1; r[3] = v; continue
    assert len(v) == 16384, f'{k}: answer has {len(v)} digits'
    if '|' not in w: r[2] += 1; r[3] = w; continue
    # the program's data block: x0..x27 at 0, flags at 240, p at 256, z at 512, memory window at 4096
    exp = [v[:448], v[480:512], v[512:576], v[1024:2048], v[8192:10240], v[2048:8192] + v[10240:]]
    got = w.split('|')
    assert [len(a) for a in got] == [n for _, n in FIELDS] == [len(a) for a in exp], f'{k}: model row has {[len(a) for a in got]} digits'
    bad = [f for (f, _), a, b in zip(FIELDS, exp, got) if a != b]
    if bad: r[1] += 1; r[3] = 'differs in ' + ','.join(bad) + ' e.g. ' + k
    else: r[0] += 1
with open(sys.argv[4], 'w') as f:
    f.write('snippet\tequal\tdifferent\terror\tnote\n')
    for n, r in R.items(): f.write('\t'.join([n] + list(map(str, r))) + '\n')
print('snippets', len(R), 'all-equal', sum(r[1] + r[2] == 0 for r in R.values()), 'cases equal', sum(r[0] for r in R.values()))
for n, r in R.items():
    if r[1] or r[2]: print(n, r)
