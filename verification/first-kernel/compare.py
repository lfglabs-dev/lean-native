#!/usr/bin/env python3
"""Every given program built with and without the kernel route: same output, and which functions were replaced.
Usage: compare.py <result.json> <workdir> <jobs> <file or directory>...
The work directory must not exist yet. A directory in the list stands for its `.lean` files with a `def main` at the start of a
line. A program runs with the `TEST_ARGS` and the standard input of its `.init.sh`, if there is one (test suite of Lean).
It is not part of CI."""
import collections, concurrent.futures, hashlib, json, os, re, resource, shutil, subprocess, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent.parent
CC = ROOT / ".lake/build/bin/lean-native"
RESULT, WORK, JOBS = Path(sys.argv[1]).resolve(), Path(sys.argv[2]), int(sys.argv[3])
MAIN = re.compile(r"^(partial |unsafe |public )*def main\b", re.M)
LIMIT = 30

def programs(arg):
    p = Path(arg).resolve()
    files = sorted(p.rglob("*.lean")) if p.is_dir() else [p]
    return [f for f in files if f.is_file() and MAIN.search(f.read_text(errors="replace"))]
def limits():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0)); resource.setrlimit(resource.RLIMIT_FSIZE, (2 ** 30, 2 ** 30))
def run(cmd, cwd, env, limit, stdin=None):
    p = subprocess.Popen([str(c) for c in cmd], cwd=cwd, env=env, stdin=open(stdin) if stdin else subprocess.DEVNULL,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True, preexec_fn=limits)
    try: o, e = p.communicate(timeout=limit); return [o.decode(errors="replace"), e.decode(errors="replace"), p.returncode]
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, 9); p.communicate(); return ["", "", "timeout"]
def settings(src):
    init = Path(f"{src}.init.sh")
    args, stdin = [], Path(f"{src}.in")
    if init.exists():
        r = subprocess.run(["bash", "-c", 'source "$1" >&2; printf "%s\\0" "${TEST_ARGS[@]}"', "_", init], cwd=src.parent, capture_output=True)
        args = [a for a in r.stdout.decode().split("\0") if a]
    return args, stdin if stdin.exists() else None

def one(job):
    i, src = job
    d = WORK / f"{i:03d}"; d.mkdir(parents=True)
    shutil.copy(ROOT / "lean-toolchain", d)
    name = re.sub(r"\W", "_", src.stem, flags=re.A); shutil.copy(src, d / f"{name}.lean")
    env = dict(os.environ, LEAN_NATIVE_TELEMETRY="off", LEAN_NATIVE_CACHE_DIR=str(d / "cache"), LEAN_NATIVE_RUNTIME_DIR=str(ROOT / "runtime"))
    args, stdin = settings(src)
    row = {"program": str(src), "args": args}
    outs = {}
    for mode, flags in (("without", ["--no-kernel"]), ("with", [])):
        exe, rec = d / "prog", d / f"{mode}.json"
        r = run([CC, "build-exe", f"{name}.lean", "--backend=hybrid", f"--backend-receipt={rec}", "-o", exe, *flags], d, env, 900)
        if r[2] != 0:
            row[mode] = {"build": r[2], "message": (r[0] + r[1]).strip()[-300:]}
            continue
        k = json.loads(rec.read_text()).get("kernel", {})
        ll = Path(f"{exe}.lnir.ll")
        row[mode] = {"build": 0, "kernel": k, "binary": hashlib.sha256(exe.read_bytes()).hexdigest(),
            "llvm": hashlib.sha256(ll.read_bytes()).hexdigest() if ll.exists() else None}
        runs = d / f"run-{mode}"; runs.mkdir()
        outs[mode] = run([exe, *args], runs, env, LIMIT, stdin)
        if mode == "without": outs["again"] = run([exe, *args], runs, env, LIMIT, stdin)
        exe.unlink()
    if len(outs) == 3:
        row["exit"] = outs["without"][2]
        row["same_output"] = outs["with"] == outs["without"]
        row["stable"] = outs["again"] == outs["without"]
        row["same_binary"] = row["with"]["binary"] == row["without"]["binary"]
        if not row["same_output"]: row["outputs"] = {m: [str(x)[:400] for x in o] for m, o in outs.items()}
    shutil.rmtree(d / "cache", ignore_errors=True)
    return row

WORK.mkdir(parents=True)  # an error if it exists, also as a link that leads nowhere: so before `resolve`
WORK = WORK.resolve()
todo = [f for a in sys.argv[4:] for f in programs(a)]
with concurrent.futures.ThreadPoolExecutor(JOBS) as pool: rows = list(pool.map(one, enumerate(todo)))
RESULT.write_text(json.dumps(rows, indent=1))
ok = [r for r in rows if "same_output" in r]
apart = [r for r in rows if r["with"]["build"] != r["without"]["build"]]
differ = [r for r in ok if not r["same_output"] and r["stable"] and not r["same_binary"]]
print(f"{len(rows)} programs, {len(ok)} built both ways, {len(rows) - len(ok) - len(apart)} built neither way, {len(apart)} built only one way")
print(f"same output: {sum(r['same_output'] for r in ok)}; same binary: {sum(r['same_binary'] for r in ok)}; stopped after {LIMIT} s: {sum(r['exit'] == 'timeout' for r in ok)}")
print("other output:", [(Path(r["program"]).name, "same binary" if r["same_binary"] else "other binary", "stable" if r["stable"] else "not stable") for r in ok if not r["same_output"]])
print("route:", collections.Counter(r["with"]["kernel"].get("path") for r in ok))
print("replaced:", [(Path(r["program"]).name, r["with"]["kernel"].get("decl")) for r in ok if r["with"]["kernel"].get("path") == "kernel"])
for r in apart: print("FAIL", r["program"], r["with"], r["without"])
sys.exit(1 if apart or differ else 0)
