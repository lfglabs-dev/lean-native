"""usage: compare-test.py : damage a small valid input in many ways; compare.py must notice each one."""
import os, random, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
rnd = random.Random(1)
hexes = lambda n: ''.join(rnd.choice('0123456789abcdef') for _ in range(n))
flip = lambda s, i: s[:i] + ('1' if s[i] == '0' else '0') + s[i + 1:]
def model(v): return '|'.join([v[:448], v[480:512], v[512:576], v[1024:2048], v[8192:10240], v[2048:8192] + v[10240:]])
C, Q, M = {}, {}, {}
for k in 'a#0', 'a#1', 'b#0':
    d = hexes(16384); v = hexes(2048) + d[2048:8192] + hexes(2048) + d[10240:]
    C[k], Q[k], M[k] = f'4194304|4194308|{hexes(16)}|{d}', v, model(v)
def run(c, q, m):
    """exit code and report; a file is a dict or a list of lines"""
    with tempfile.TemporaryDirectory() as t:
        for n, x in ('q', q), ('m', m), ('c', c):
            open(f'{t}/{n}', 'w').writelines(l + '\n' for l in ([f'{k}|{v}' for k, v in x.items()] if isinstance(x, dict) else x))
        p = subprocess.run([sys.executable, '-I', f'{HERE}/compare.py', f'{t}/q', f'{t}/m', f'{t}/c', f'{t}/r'], capture_output=True, text=True)
        return p.returncode, open(f'{t}/r').read() if os.path.exists(f'{t}/r') else ''
lines = lambda x: [f'{k}|{v}' for k, v in x.items()]
put = lambda x, v: {**x, 'a#0': v}
drop = lambda x: {k: v for k, v in x.items() if k != 'a#0'}
c, q, m = C['a#0'], Q['a#0'], M['a#0']
bad = {}
for n, i in ('cases', 0), ('qemu', 1), ('model', 2):
    def with_(x, i=i): f = [C, Q, M]; f[i] = x; return f
    X = [C, Q, M][i]; v = X['a#0']
    bad |= {f'{n}: row deleted': with_(drop(X)), f'{n}: row twice': with_(lines(X) + lines(X)[:1]), f'{n}: empty file': with_({}),
            f'{n}: extra row': with_({**X, 'c#0': v}), f'{n}: last digit cut': with_(put(X, v[:-1])), f'{n}: digit added': with_(put(X, v + '0')),
            f'{n}: not hex': with_(put(X, v[:-1] + 'g')), f'{n}: payload empty': with_(put(X, '')), f'{n}: line cut': with_(put(X, v[:300]))}
bad['cases: 2048 digits cut'] = [put(C, c[:-2048]), Q, M]
bad['cases: code cut'] = [put(C, c.replace('|' + c.split('|')[2] + '|', '|' + c.split('|')[2][:-1] + '|')), Q, M]
bad['cases: end before start'] = [put(C, '4194308|4194304|' + c.split('|', 2)[2]), Q, M]
bad['qemu: only the word qemu'] = [C, put(Q, 'qemu'), M]
f = m.split('|')
bad['model: cut after the registers'] = [C, Q, put(M, f[0])]
bad['model: unknown error text'] = [C, Q, put(M, 'error')]
for i in range(6):
    bad[f'model: field {i} removed'] = [C, Q, put(M, '|'.join(f[:i] + f[i + 1:]))]
    bad[f'model: field {i} differs'] = [C, Q, put(M, '|'.join(f[:i] + [flip(f[i], 0)] + f[i + 1:]))]
for i in 2048, 8191, 10240, 16383:
    w = flip(q, i); bad[f'both wrote the same value outside the window, digit {i}'] = [C, put(Q, w), put(M, model(w))]
failed = [n for n, x in bad.items() if run(*x)[0] == 0]
ok = [run(C, Q, M), run(C, dict(reversed(Q.items())), M)]
err = run(C, Q, put(M, 'UNDECODABLE 45026823'))
if [r[0] for r in ok] != [0, 0] or err[0] != 0 or 'a\t1\t0\t1\t' not in err[1]: failed.append('valid input refused or miscounted')
print(f'{len(bad)} damaged inputs, not noticed: {failed or "none"}')
sys.exit(bool(failed))
