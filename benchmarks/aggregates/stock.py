#!/usr/bin/env python3
"""stock.py REPO OUT NAME SRC -- ARGS...: allocations of stock Lean's own C for the same program (same macros as count.py)."""
import json, subprocess, sys
from pathlib import Path
repo, out, name, src = sys.argv[1:5]; args = sys.argv[6:]
work = Path(out).resolve()/name; work.mkdir(parents=True, exist_ok=True)
here = Path(__file__).resolve().parent
ns = (here/"count.py").read_text()
def run(c, **k):
    p = subprocess.run([str(x) for x in c], capture_output=True, text=True, **k)
    if p.returncode: sys.exit(f"{name}: {p.stdout[-800:]}{p.stderr[-1500:]}")
    return p
prefix = run(["lake","env","lean","--print-prefix"], cwd=repo).stdout.strip()
run(["lake","env","lean","--root", Path(src).parent, src, "-c", work/"s.c"], cwd=repo)
macros = "#include <lean/lean.h>\nstruct f5_stock { const char *fn; int line; const char *kind; unsigned long n; struct f5_stock *next; int seen; };\nvoid f5_stock_hit(struct f5_stock *);\n"
for f, ps in (("lean_alloc_ctor","a,b,c"),("lean_alloc_closure","a,b,c"),("lean_box_uint64","a"),("lean_box_usize","a"),("lean_box_float","a")):
    macros += f'#define {f}({ps}) ({{ static struct f5_stock s_ = {{0, __LINE__, "{f}"}}; s_.fn = __func__; f5_stock_hit(&s_); ({f})({ps}); }})\n'
(work/"sc.c").write_text((work/"s.c").read_text().replace("#include <lean/lean.h>", macros, 1))
(work/"f5rt.c").write_text((here/"f5rt.c").read_text().replace("RUNTIME_C", f"{repo}/runtime/lean_native_rt.c").replace("F5_SITES","1"))
run(["lake","env","leanc","-O2","-DNDEBUG","-DF5_STOCK","-o",work/"b",work/"sc.c",work/"f5rt.c"], cwd=repo)
import os
p = subprocess.run([work/"b",*args], capture_output=True, text=True, env=dict(os.environ,F5_OUT=str(work/"raw.txt")))
rows=[l.split("\t") for l in (work/"raw.txt").read_text().splitlines()]
(work.parent/f"{name}.stock.json").write_text(json.dumps(dict(program=name,args=args,answer=p.stdout.strip()[:200],sites=[dict(fn=r[1],line=int(r[2]),kind=r[3],n=int(r[4])) for r in rows if r[0]=="C"]),indent=1))
print(name,"stock Lean allocations",sum(int(r[4]) for r in rows if r[0]=="C"))
