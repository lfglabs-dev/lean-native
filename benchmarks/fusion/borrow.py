"""Source annotation audit for the pinned Nat-named direct runtime forwarders.
Not a C parser, caller analysis, or proof. Run from repository root.
"""
import json
from pathlib import Path
import re
import subprocess


# Intentionally narrow: refuse unexpected syntax or a change to the inventory.
NAMES = set('add dec_eq dec_le sub mul div mod dec_lt land lor lxor shiftl shiftr abs gcd log2 pow to_int'.split())


def params(text):
    slots = []
    for arg in text.split(','):
        m = re.fullmatch(r'\s*((?:b_|u_)?lean_obj_arg)\s+(\w+)\s*', arg)
        if not m:
            raise ValueError(f'unsupported parameter: {arg}')
        slots.append(m.groups())
    return slots


def audit(shims, header):
    names = set(re.findall(r'\blean_native_rt_nat_(\w+)\s*\(', shims))
    if names != NAMES:
        raise ValueError(f'revisit forwarder inventory: {names ^ NAMES}')
    rows = []
    for name in sorted(names):
        shim, stock = 'lean_native_rt_nat_' + name, 'lean_nat_' + name
        pattern = rf'^LEAN_EXPORT (?:LEAN_ALWAYS_INLINE )?(\w+) {shim}\(([^)]*)\)'
        decl = re.findall(pattern + r';$', shims, re.M)
        body = re.findall(pattern + rf' \{{ return {stock}\(([^)]*)\); \}}$', shims, re.M)
        target = re.findall(rf'^(?:LEAN_EXPORT|static inline) (?:LEAN_ALWAYS_INLINE )?(\w+) {stock}\(([^)]*)\)(?:;| \{{)$', header, re.M)
        if not (len(decl) == len(body) == len(target) == 1):
            raise ValueError(f'unrecognized declaration or forwarding body: {shim}')
        actual = params(body[0][1])
        expected = params(target[0][1])
        if (decl[0] != body[0][:2] or body[0][0] != target[0][0] or len(actual) != len(expected)
                or [x.strip() for x in body[0][2].split(',')] != [x for _, x in actual]):
            raise ValueError(f'inconsistent signature or argument order: {shim}')
        rows.append({'shim': shim, 'stock': stock, 'shimArgs': [x for x, _ in actual],
                     'stockArgs': [x for x, _ in expected]})
    return rows


def check(shims, header):
    rows = audit(shims, header)
    for old, new in [('return lean_nat_mul(a0, a1)', 'return lean_nat_mul(a1, a0)'),
                     ('lean_native_rt_nat_add(b_lean_obj_arg', 'lean_native_rt_nat_add(lean_obj_arg')]:
        try:
            audit(shims.replace(old, new, 1), header)
        except ValueError:
            continue
        raise ValueError('mutation was not detected')
    altered = audit(shims.replace('lean_native_rt_nat_add(b_lean_obj_arg',
                                  'lean_native_rt_nat_add(lean_obj_arg'), header)
    if not any(r['stock'] == 'lean_nat_add' and r['shimArgs'] != r['stockArgs'] for r in altered):
        raise ValueError('consistent annotation drift went undetected')
    return rows


if __name__ == '__main__':
    prefix = Path(subprocess.check_output(['lean', '--print-prefix'], text=True).strip())
    rows = check(Path('runtime/lean_native_rt.c').read_text(), (prefix / 'include/lean/lean.h').read_text())
    print(json.dumps({'version': subprocess.check_output(['lean', '--version'], text=True).strip(),
                      'checked': len(rows), 'differences': [r for r in rows if r['shimArgs'] != r['stockArgs']]}))
