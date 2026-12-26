#!/usr/bin/env python3
"""count.py CENSUS_BIN REPO WORK NAME SRC -- ARGS...
Builds SRC with the census tool, relinks it with a counter at every allocation site, checks that it prints
the same line as the plain binary, and writes WORK/NAME.counts.json."""
import json, os, re, shutil, subprocess, sys
from pathlib import Path

census, repo, work, name, src = sys.argv[1:6]
args = sys.argv[7:]
work = Path(work).resolve() / name
shutil.rmtree(work, ignore_errors=True)
work.mkdir(parents=True)
HERE = Path(__file__).resolve().parent
prefix = subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=repo, capture_output=True, text=True, check=True).stdout.strip()
out = work / "a.out"
env = dict(os.environ, LEAN_NATIVE_TELEMETRY="off", LEAN_NATIVE_CACHE_DISABLE="1", TMPDIR=str(work),
           LEAN_NATIVE_KEEP_WORK_DIR=str(work / "keep"))


def run(cmd, **kw):
    p = subprocess.run([str(c) for c in cmd], capture_output=True, text=True, **kw)
    if p.returncode:
        sys.exit(f"{name}: {' '.join(map(str, cmd))[:300]}\n{p.stdout[-1500:]}\n{p.stderr[-3000:]}")
    return p


log = run(["lake", "env", census, src, out], cwd=repo, env=env)
(work / "build.log").write_text(log.stdout + log.stderr)
if "own module" in log.stderr:
    sys.exit(f"{name}: flat loops were not applied: the census binary must lie in <repo>/.lake/build/bin")
keep = work / "keep"

sites = []  # (function, variable, kind)
CALLS = {"lean_native_rt_alloc_ctor": "f5_alloc", "lean_native_rt_reuse_or_alloc_ctor": "f5_reuse",
         "lean_native_rt_alloc_closure": "f5_closure", "lean_native_rt_box_uint64": "f5_box64", "lean_native_rt_box_usize": "f5_boxus"}
SIG = {"f5_alloc": "i32, i32, i32, i32", "f5_reuse": "i32, ptr, i32, i32, i32", "f5_closure": "i32, ptr, i32, i32",
       "f5_box64": "i32, i64", "f5_boxus": "i32, i64"}
fn, lines = None, []
for line in Path(f"{out}.lnir.ll").read_text().splitlines():
    m = re.match(r'define .*?@"?([^"(\s]+)"?\(', line)
    if m:
        fn = m.group(1)
    else:
        m = re.match(r'\s*%"?v(\d+)_\d+"? = (?:tail )?call ptr (?:addrspace\(0\) )?@"?(lean_native_rt_\w+)"?\(', line)
        if m and m.group(2) in CALLS:
            new = CALLS[m.group(2)]
            line = re.sub(r'@"?' + m.group(2) + r'"?\(', f"@{new}(i32 {len(sites)}, ", line, count=1)
            sites.append((fn, int(m.group(1)), new))
        elif any(c in line for c in CALLS) and "declare" not in line:
            sys.exit(f"{name}: allocation call not understood: {line}")
    lines.append(line)
lines += [f"declare ptr @{f}({s})" for f, s in SIG.items()]
ll = work / "counted.ll"
ll.write_text("\n".join(lines) + "\n")

stock = (keep / "stock.c").read_text()
macros = "#include <lean/lean.h>\nstruct f5_stock { const char *fn; int line; const char *kind; unsigned long n; struct f5_stock *next; int seen; };\nvoid f5_stock_hit(struct f5_stock *);\n"
for f, ps in (("lean_alloc_ctor", "a,b,c"), ("lean_alloc_closure", "a,b,c"), ("lean_box_uint64", "a"), ("lean_box_usize", "a"), ("lean_box_float", "a")):
    macros += f'#define {f}({ps}) ({{ static struct f5_stock s_ = {{0, __LINE__, "{f}"}}; s_.fn = __func__; f5_stock_hit(&s_); ({f})({ps}); }})\n'
assert "#include <lean/lean.h>" in stock
(work / "stock_counted.c").write_text(stock.replace("#include <lean/lean.h>", macros, 1))

clang = f"{prefix}/bin/clang"
cflags = ["-O2", "-DNDEBUG", "-I", f"{prefix}/include"]
if Path(f"{prefix}/include/clang").exists():
    cflags += ["-isystem", f"{prefix}/include/clang"]
f5 = work / "f5rt.c"
f5.write_text((HERE / "f5rt.c").read_text().replace("RUNTIME_C", f"{repo}/runtime/lean_native_rt.c").replace("F5_SITES", str(len(sites) + 1)))
rt = work / "rt.bc"
run([clang, "-c", "-emit-llvm", "-O2", "-Xclang", "-disable-llvm-passes", *cflags, f"{repo}/runtime/lean_native_rt.c", "-o", rt])
empty = work / "empty.c"
empty.write_text("")
run([clang, "-c", "-emit-llvm", "-O2", "-Xclang", "-disable-llvm-passes", "-x", "ir", ll, "-o", work / "c.bc"])
run([clang, "-c", "-O2", "-Xclang", "-mlink-bitcode-file", "-Xclang", work / "c.bc", "-Xclang", "-mlink-builtin-bitcode", "-Xclang", rt,
     "-x", "c", empty, "-o", work / "lnir.o"])
run([clang, "-c", *cflags, f5, "-o", work / "f5.o"])
run([clang, "-c", *cflags, work / "stock_counted.c", "-o", work / "stock.o"])
objs = [work / "lnir.o", work / "stock.o", work / "f5.o"]
if "\nint main(" not in stock:
    run([clang, "-c", *cflags, keep / "driver_main.c", "-o", work / "main.o"])
    objs.append(work / "main.o")
run([clang, "-O2", *objs, f"-L{prefix}/lib/lean", f"-Wl,-rpath,{prefix}/lib/lean", "-lleanshared", "-lm", "-lpthread", "-ldl", "-o", work / "counted"])

plain = subprocess.run([out, *args], capture_output=True, text=True)
counted = subprocess.run([work / "counted", *args], capture_output=True, text=True, env=dict(os.environ, F5_OUT=str(work / "raw.txt")))
# the last column of a native-benchmarks line is a time
cut = (lambda s: s.split()[:3]) if len(plain.stdout.split()) == 4 and plain.stdout.split()[0].isdigit() else (lambda s: s)
if plain.returncode != counted.returncode or cut(plain.stdout) != cut(counted.stdout):
    sys.exit(f"{name}: answers differ\n{plain.returncode} {plain.stdout[:300]}\n{counted.returncode} {counted.stdout[:300]}\n{counted.stderr[:500]}")

info = {}
for row in Path(f"{out}.sites.tsv").read_text().splitlines()[1:]:
    decl, var, kind, tag, objs_n, scalars, uses = row.split("\t")
    info.setdefault((decl, int(var)), dict(kind=kind, tag=int(tag), objs=int(objs_n), scalars=scalars.split(), uses=uses.split()))
result = {"program": name, "args": args, "answer": plain.stdout.strip()[:200], "fallback": Path(f"{out}.fallback.txt").read_text().split(), "sites": [], "stock": []}
raw = {}
for row in (work / "raw.txt").read_text().splitlines():
    p = row.split("\t")
    if p[0] == "S":
        raw[int(p[1])] = (int(p[2]), int(p[3]))
    else:
        result["stock"].append(dict(fn=p[1], line=int(p[2]), kind=p[3], n=int(p[4])))
for i, (f, v, call) in enumerate(sites):
    if (f, v) not in info:
        sys.exit(f"{name}: no LNIR site for {f} v{v}")
    n, hit = raw.get(i, (0, 0))
    result["sites"].append(dict(decl=f, var=v, n=n, reused=hit, **info[(f, v)]))
(work.parent / f"{name}.counts.json").write_text(json.dumps(result, indent=1))
heap = sum(s["n"] - s["reused"] for s in result["sites"])
print(f"{name}: sites {len(sites)}, native allocations {heap}, reused {sum(s['reused'] for s in result['sites'])}, stock-C allocations {sum(s['n'] for s in result['stock'])}, fallbacks {len(result['fallback'])}")
