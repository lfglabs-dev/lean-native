"""Inspect the #493 stock fixture against saved --patterns JSON. No timing runs."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

from regimes import build, tools


def require(ok, message):
    if not ok:
        raise ValueError(message)


def output(directory, *cmd):
    return subprocess.check_output(cmd, cwd=directory, text=True, timeout=120)


def ir_summary(text, root):
    # Only follow direct local calls. Both versions exist in each pre-link module.
    functions = dict(re.findall(r'^define [^@\n]*@(\w+)\([^\n]*\n(.*?)^}', text, re.M | re.S))
    seen = {}
    todo = [root]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        body = functions[name]
        todo.extend(re.findall(r'\bcall [^\n@]*@(l_\w+)\(', body))
        seen[name] = body
    return {name: [line.strip() for line in body.splitlines() if re.search(
        r'and i64 .*?, 255$|icmp ult i64|@lean_array_push\(|mul i64 .*?, 33$', line)]
        for name, body in seen.items()}


def disassembly(directory, name):
    asm = output(directory, 'objdump', '-d', '--no-show-raw-insn', '--disassemble=' + name, 'bench')
    require(f'<{name}>:' in asm, name)
    return [s.strip() for s in asm.splitlines() if re.match(r'^\s*[0-9a-f]+:', s)]


def snippet(lines, patterns):
    hits = [i for i in range(len(lines) - len(patterns) + 1)
            if all(re.search(p, lines[i+j]) for j, p in enumerate(patterns))]
    require(len(hits) == 1, (patterns, hits))
    return lines[hits[0]:hits[0]+len(patterns)]


def inspect(directory, trial):
    root = 'l_thresholdHash' + ('_trialFold' if trial else '') + '___boxed'
    symbols = output(directory, 'nm', '-S', 'bench').splitlines()
    roots = [s.split() for s in symbols if 'thresholdHash' in s]
    require(len(roots) == 1 and roots[0][-1] == root, roots)
    output(directory, 'leanc', '-O3', '-flto=thin', '-S', '-emit-llvm', 'main.c', '-o', 'main.ll')
    ir = ir_summary((directory / 'main.ll').read_text(), root)
    lines = disassembly(directory, root)
    predicate = snippet(lines, [r'\bmovzbl\s+0x8\(', r'\bcmp\s+%', r'\bjae\s+'])
    pushes = [s for s in lines if re.search(r'\bcall\s+\w+ <lean_array_push>', s)]
    reductions = [n for n, body in ir.items() if any('mul i64' in s for s in body)]
    filters = [n for n, body in ir.items() if any('and i64' in s for s in body)]
    require(len(filters) == len(reductions) == 1 and (filters == reductions) == trial, ir)
    filter_body = ir[filters[0]]
    mask = snippet(filter_body, [r'and i64 .*?, 255$'])[0].split()[0]
    snippet(filter_body, [r'icmp ult i64 ' + re.escape(mask) + r', %0$'])
    push_bodies = [n for n, body in ir.items() for s in body if '@lean_array_push(' in s]
    require(push_bodies == ([] if trial else filters) and len(pushes) == int(not trial), pushes)
    helper = reductions[0]
    if not trial:
        snippet(lines, [r'\bcall\s+\w+ <' + re.escape(helper) + '>'])
        lines = disassembly(directory, helper)
    update = snippet(lines, [r'\bshl\s+\$0x5,', r'\badd\s+%', r'\badd\s+0x8\('])
    return dict(prelink=ir, boxed=root, boxedBytes=int(roots[0][1], 16),
                predicate=predicate, pushSites=pushes, hashBody=root if trial else helper,
                update=update)


def audit(work, receipt):
    require((platform.system(), platform.machine()) == ('Linux', 'x86_64'), 'Linux x86_64 only')
    os.environ['ELAN_TOOLCHAIN'] = Path('lean-toolchain').read_text().strip()
    require(output(work, 'lean', '--version').strip() == receipt['lean'], 'Lean mismatch')
    for name in ['Regimes.lean', 'regimes.py']:
        digest = hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
        require(digest == receipt['sourceHashes'][name], name)
    tools(work)
    results = {}
    for key in ['A', 'B']:
        digest = build(work, key)['sha256']
        require(digest == receipt['builds'][key]['sha256'], f'{key} executable mismatch')
        results[key] = dict(sha256=digest, **inspect(work / key, key == 'B'))
    return results


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('expected a saved regimes.py --patterns JSON file')
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(audit(Path(work), json.loads(Path(sys.argv[1]).read_text())), indent=2))
