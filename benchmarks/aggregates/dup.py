#!/usr/bin/env python3
"""dup.py COUNTS_DIR REPO OUT build|time [ROUNDS] [CPU] [RESULT NAME] [PROGRAM...]
Upper limit of a gain, by experiment: at every site of ONE reason the program makes and frees one more cell of the same
size. The slowdown is about what the cell costs, so about what a perfect removal of these cells would gain."""
import json, os, re, statistics, subprocess, sys, time
from pathlib import Path

counts, repo, out, mode = Path(sys.argv[1]).resolve(), sys.argv[2], Path(sys.argv[3]).resolve(), sys.argv[4]
R = {"join": ["crosses a join, then only taken apart", "taken apart in the same straight code"],
     "result": ["returned, and every caller only takes it apart"],
     "argument": ["argument that the callee only takes apart"],
     "loop": ["goes to the next round of a loop"]}
out.mkdir(parents=True, exist_ok=True)
rs = json.loads((counts / "sites.json").read_text())
prefix = subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=repo, capture_output=True, text=True, check=True).stdout.strip()
clang, cflags = f"{prefix}/bin/clang", ["-O2", "-DNDEBUG", "-I", f"{prefix}/include"]
if Path(f"{prefix}/include/clang").exists():
    cflags += ["-isystem", f"{prefix}/include/clang"]
total = {}
for r in rs:
    total[r["program"]] = total.get(r["program"], 0) + r["n"]
plan = {}
for prog in sorted(total):
    for k, names in R.items():
        n = sum(r["n"] for r in rs if r["program"] == prog and r["reason"] in names)
        if n >= 50000 and n >= 0.02 * total[prog]:
            plan.setdefault(prog, {})[k] = n


def run(c):
    p = subprocess.run([str(x) for x in c], capture_output=True, text=True)
    if p.returncode:
        sys.exit(f"{' '.join(map(str, c))[:200]}\n{p.stderr[-2000:]}")


EXTRA = '''#include <lean/lean.h>
__attribute__((noinline)) void f5_extra(unsigned n, unsigned sz) {
    lean_object *o = lean_alloc_ctor(0, n, sz);
    for (unsigned i = 0; i < n; i++) lean_ctor_set(o, i, lean_box(0));
    __asm__ volatile("" : : "r"(o) : "memory");
    lean_dec_ref(o);
}
'''


def build(prog, key):
    w = counts / prog
    d = out / prog
    d.mkdir(exist_ok=True)
    pick = {(r["fn"], r["var"], r["where"]) for r in rs if r["program"] == prog and r["reason"] in R.get(key, [])}
    fn, lines, hits = None, [], 0
    for line in (w / "a.out.lnir.ll").read_text().splitlines():
        m = re.match(r'define .*?@"?([^"(\s]+)"?\(', line)
        if m:
            fn = m.group(1)
        m = re.match(r'\s*%"?v(\d+)_\d+"? = .*?call ptr .*?@"?lean_native_rt_(alloc_ctor|reuse_or_alloc_ctor)"?\((.*)\)', line)
        if m and (fn, f"v{m.group(1)}", "native") in pick:
            a = [x.split()[-1] for x in m.group(3).split(",")][-2:]
            lines.append(f"  call void @f5_extra(i32 {a[0]}, i32 {a[1]})")
            hits += 1
        lines.append(line)
    (d / f"{key}.ll").write_text("\n".join(lines) + "\ndeclare void @f5_extra(i32, i32)\n")
    stock = (w / "stock_counted.c").read_text().splitlines()
    first = next(i for i, l in enumerate(stock) if l.startswith("struct f5_stock"))
    cl, fn = [], None
    from reasons import CProgram
    cp = CProgram("\n".join(stock))
    for no, l in enumerate(stock, 1):
        if first < no <= first + 8 and ("f5_stock" in l):
            cl.append("void f5_extra(unsigned, unsigned);" if l.startswith("struct") else "")
            continue
        m = re.match(r"(\w+) = (lean_alloc_ctor|lean_box_uint64|lean_box_usize|lean_box_float)\((.*)\);", l)
        if m and (cp.line_fn.get(no), m.group(1), "stock C") in pick:
            a = m.group(3).split(",")
            l = (f"f5_extra({a[1]}, {a[2]}); " if m.group(2) == "lean_alloc_ctor" else "f5_extra(0, 8); ") + l
            hits += 1
        cl.append(l)
    (d / f"{key}.c").write_text("\n".join(cl) + "\n")
    (d / "extra.c").write_text(EXTRA)
    (d / "empty.c").write_text("")
    run([clang, "-c", "-emit-llvm", "-O2", "-Xclang", "-disable-llvm-passes", "-x", "ir", d / f"{key}.ll", "-o", d / f"{key}.bc"])
    run([clang, "-c", "-O2", "-Xclang", "-mlink-bitcode-file", "-Xclang", d / f"{key}.bc", "-Xclang", "-mlink-builtin-bitcode", "-Xclang", w / "rt.bc",
         "-x", "c", d / "empty.c", "-o", d / f"{key}.n.o"])
    run([clang, "-c", *cflags, d / f"{key}.c", "-o", d / f"{key}.s.o"])
    run([clang, "-c", *cflags, d / "extra.c", "-o", d / "extra.o"])
    objs = [d / f"{key}.n.o", d / f"{key}.s.o", d / "extra.o"]
    if (w / "main.o").exists():
        objs.append(w / "main.o")
    run([clang, "-O2", *objs, f"-L{prefix}/lib/lean", f"-Wl,-rpath,{prefix}/lib/lean", "-lleanshared", "-lm", "-lpthread", "-ldl", "-o", d / f"{key}.exe"])
    return hits


if mode == "build":
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    for prog, ks in plan.items():
        print(prog, build(prog, "base"), {k: (build(prog, k), n) for k, n in ks.items()}, flush=True)
    (out / "plan.json").write_text(json.dumps(plan))
else:
    rounds, cpu = int(sys.argv[5]), int(sys.argv[6])
    plan = json.loads((out / "plan.json").read_text())
    res = {}
    name, only = (sys.argv[7] if len(sys.argv) > 7 else "times"), sys.argv[8:]
    fast = lambda v: statistics.median(sorted(v)[:max(1, len(v) // 4)])  # this shared host has two speeds; this is the undisturbed one
    for prog, ks in plan.items():
        if only and prog not in only:
            continue
        args = json.loads((counts / f"{prog}.counts.json").read_text())["args"]
        names = ["base", *ks]
        t = {k: [] for k in names}
        ans = set()
        for i in range(rounds + 1):
            for k in (names if i % 2 else names[::-1]):
                t0 = time.perf_counter()
                p = subprocess.run(["taskset", "-c", str(cpu), out / prog / f"{k}.exe", *args], capture_output=True, text=True, check=True)
                if i:
                    t[k].append(time.perf_counter() - t0)
                ans.add(p.stdout if len(p.stdout.split()) != 4 or not p.stdout.split()[0].isdigit() else " ".join(p.stdout.split()[:3]))
        assert len(ans) == 1, prog
        res[prog] = dict(args=args, times=t)
        b = statistics.median(t["base"])
        spread = (max(t["base"]) - min(t["base"])) / b
        print(prog, f"base {b * 1000:.0f} ms (spread {spread:.1%})", {k: f"median {100 * (statistics.median(t[k]) / b - 1):+.1f}%, fastest quarter {100 * (fast(t[k]) / fast(t['base']) - 1):+.1f}%" for k in ks}, flush=True)
        (out / f"{name}.json").write_text(json.dumps(res, indent=1))
    print("DONE")
