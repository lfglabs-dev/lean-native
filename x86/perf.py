#!/usr/bin/env python3
"""Cumulative performance comparison of lean-native revisions, stock Lean and expert C.

  perf.py WORK setup                 toolchain copy with a linker wrapper, pinned native-benchmarks
  perf.py WORK build [PROG ...]      build every variant, its 8 function orders, check every answer
  perf.py WORK time  [PROG ...]      timed rounds (resumable)
  perf.py WORK buildtime             build time of the 24 ordinary programs
  perf.py WORK report OUT            results.json and REPORT.md into OUT
"""
import statistics
import hashlib, json, os, platform, resource, shutil, signal, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARM = platform.machine() in ("aarch64", "arm64")
TOOLCHAIN_NAME = "leanprover--lean4---v4.37.1"
COMMITS = {"d918": "d918b0120405281d218a20fafde21a0037234847", "r8954": "8954f5bd48bd1502c85a725e532c5a48ba10a8e4",
           "main": "673e96b9b2a77957dc2104fe984d542d8ee7f7d3", "feat": "f37749a18ec66ce7fb275d8d2f110d61b309a5a2"}
NB_COMMIT = "07b3a06f67ec73dab13b543903ee57e16b0aa499"
LLVM_VERSION = "23.1.5"
CHECK_JOBS = min(8, max(1, (os.cpu_count() or 2) - 1))
CELL_SECONDS = 1200  # a cell that would take longer at ROUNDS gets MIN_ROUNDS
MIN_ROUNDS = 11
LLVM_X64_SHA256 = "f72edb0b36580ece7f52e23858f00c18fad4e87395ea7ad05d7e55c39f8fc78a"
SEEDS = list(range(1, 9))
ROUNDS = int(os.environ.get("ROUNDS", 16))
NATIVE = "-mcpu=native" if ARM else "-march=native"
# for a shorter run: SKIP="bit_count nb_life.large" (programs or cells), SKIP_VARIANTS="D1 D2 ..."
SKIP = os.environ.get("SKIP", "").split()
SKIP_VARIANTS = os.environ.get("SKIP_VARIANTS", "").split()
# variant -> (revision, extra build-exe arguments)
LN = {
    "d918": ("d918", []), "d918-thin": ("d918", ["--lto=thin"]),
    "r8954": ("r8954", []), "r8954-thin": ("r8954", ["--lto=thin"]),
    "C1": ("main", ["--no-kernel"]), "C1-ltooff": ("main", ["--no-kernel", "--lto=off"]),
    "C1-cpunative": ("main", ["--no-kernel", "--cpu=native"]),
    "C2": ("main", []), "C2-ltooff": ("main", ["--lto=off"]), "C2-cpunative": ("main", ["--cpu=native"]),
    "D1": ("feat", ["--no-kernel"]), "D1-ltooff": ("feat", ["--no-kernel", "--lto=off"]),
    "D1-cpunative": ("feat", ["--no-kernel", "--cpu=native"]),
    "D2": ("feat", []), "D2-ltooff": ("feat", ["--lto=off"]), "D2-cpunative": ("feat", ["--cpu=native"]),
}
# native-benchmarks builds its production lane with --enable-dataflow; used only to see whether it changes the code.
DF = {"C1-dataflow": ("main", ["--enable-dataflow", "--no-kernel"])}
EDGE_ORD = [("0", "1"), ("1", "2"), ("15", "2"), ("16", "2"), ("17", "3"), ("1000", "3")]
NB_ENV = {"GLIBC_TUNABLES": "glibc.malloc.mmap_threshold=1073741824:glibc.malloc.trim_threshold=2147483647:glibc.malloc.hugetlb=1",
          "THREADS": "1", "LEAN_NUM_THREADS": "1", "LEAN_NATIVE_GPU": "off"}


class W:
    def __init__(self, root):
        self.root = Path(root).resolve()
        self.tc = self.root / "toolchain"
        self.wrap18 = self.root / "wrap18"
        self.wrap23 = self.root / "wrap23"
        self.nb = self.root / "native-benchmarks"
        self.revs = self.root / "revs"
        self.build = self.root / "build"
        self.times = self.root / "times"

    def rev(self, name):
        return self.revs / name


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def write_atomic(path, obj):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(json.dumps(obj, indent=1) + "\n")
    tmp.replace(path)


# ---------------------------------------------------------------- setup

WRAPPER = '''#!/usr/bin/python3 -I
# Stands in for ld.lld: links as asked, then once more per seed with the .text sections shuffled.
import os, subprocess, sys
real, args = %r, sys.argv[1:]
r = subprocess.run([real, *args])
tmp = os.environ.get("TMPDIR", "")
if r.returncode or "-r" in args or "-o" not in args or not os.path.isdir(os.path.join(tmp, "layouts")):
    sys.exit(r.returncode)
i = args.index("-o")
if "lean-native-probe" in args[i + 1]:
    sys.exit(0)
for seed in range(1, 9):
    a = list(args)
    a[i + 1] = os.path.join(tmp, "layouts", "L%%d" %% seed)
    a += ["--shuffle-sections=.text*=%%d" %% seed, "--thinlto-cache-dir=" + os.path.join(tmp, "thincache")]
    s = subprocess.run([real, *a])
    if s.returncode:
        sys.exit(s.returncode)
'''


def toolchain_source():
    elan = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    return elan / "toolchains" / TOOLCHAIN_NAME


def setup(w):
    src = toolchain_source()
    if not (w.tc / "bin/ld.lld.wrapped").exists():
        shutil.rmtree(w.tc, ignore_errors=True)
        if subprocess.run(["cp", "-al", str(src), str(w.tc)]).returncode:
            shutil.rmtree(w.tc, ignore_errors=True)
            subprocess.run(["cp", "-a", str(src), str(w.tc)], check=True)
        # unlink before writing: the copy shares inodes with the installed toolchain
        ld = w.tc / "bin/ld.lld"
        ld.unlink()
        ld.write_text(WRAPPER % str(src / "bin/ld.lld"))
        ld.chmod(0o755)
        (w.tc / "bin/clang.cfg").write_text("-ffunction-sections\n")
        (w.tc / "bin/ld.lld.wrapped").write_text("ok\n")
    w.wrap18.mkdir(parents=True, exist_ok=True)
    (w.wrap18 / "ld.lld").write_text(WRAPPER % shutil.which("ld.lld"))
    (w.wrap18 / "ld.lld").chmod(0o755)
    llvm = llvm23(w)
    if not (llvm / "bin/clang").exists():
        fetch_llvm(w)
    w.wrap23.mkdir(parents=True, exist_ok=True)
    (w.wrap23 / "ld.lld").write_text(WRAPPER % str(llvm / "bin/ld.lld"))
    (w.wrap23 / "ld.lld").chmod(0o755)
    if not w.nb.exists():
        subprocess.run(["git", "clone", "-q", "https://github.com/Th0rgal/native-benchmarks", str(w.nb)], check=True)
    subprocess.run(["git", "-C", str(w.nb), "checkout", "-q", NB_COMMIT], check=True)
    for name, commit in COMMITS.items():
        have = subprocess.run(["git", "-C", str(w.rev(name)), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
        assert have == commit, f"{name} is at {have}, expected {commit}"
        if not (w.rev(name) / ".lake/build/bin/lean-native").exists():
            assert name != "main", "main: lean-native not built (see logs/build-main.log)"
            print(f"!! {name}: lean-native not built; its variants will be listed as not building", flush=True)


def llvm23(w):
    return w.root / "tools" / f"LLVM-{LLVM_VERSION}-Linux-{'ARM64' if ARM else 'X64'}"


def fetch_llvm(w):
    """The official LLVM release native-benchmarks pins; on x86-64 checked against the suite's checksum."""
    name = llvm23(w).name + ".tar.xz"
    dl = w.root / "dl"
    dl.mkdir(exist_ok=True)
    llvm23(w).parent.mkdir(exist_ok=True)
    if not (dl / name).exists():
        url = f"https://github.com/llvm/llvm-project/releases/download/llvmorg-{LLVM_VERSION}/{name}"
        subprocess.run(["curl", "-sSfL", "-o", str(dl / (name + ".part")), url], check=True)
        (dl / (name + ".part")).rename(dl / name)
    with open(dl / name, "rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    print(f"{name}: sha256 {digest}", flush=True)
    assert ARM or digest == LLVM_X64_SHA256, f"{name}: sha256 mismatch"
    subprocess.run(["tar", "-xJf", str(dl / name), "-C", str(llvm23(w).parent)], check=True)


# ---------------------------------------------------------------- programs

def ordinary_programs(w):
    d = w.rev("main") / "benchmarks/ordinary"
    for p in json.loads((d / "suite.json").read_text())["programs"]:
        yield {"key": p["name"], "suite": "ordinary", "name": p["name"], "held_out": p["held_out"],
               "same_loop": p.get("same_loop", False), "cells": {"std": [str(p["n"]), str(p["r"])]}}


def nb_programs(w):
    """Sizes and which cells the naive algorithm can run are read from the pinned suite."""
    text = (w.nb / "runner/suite.py").read_text()
    table = text[text.index("PROGRAMS = {"):]
    table = table[:table.index("\n}") + 2]
    scope = {}
    exec(table, scope)
    for name, (small, large, naive) in scope["PROGRAMS"].items():
        cells = {"small": [str(small), "8"]}
        if naive:
            cells["large"] = [str(large), "3"]
        yield {"key": "nb_" + name, "suite": "nb", "name": name, "cells": cells}


def programs(w, only):
    ps = [p for p in [*ordinary_programs(w), *nb_programs(w)] if p["key"] not in SKIP]
    for p in ps:
        p["cells"] = {c: a for c, a in p["cells"].items() if f"{p['key']}.{c}" not in SKIP}
    if only:
        ps = [p for p in ps if p["key"] in only]
        assert len(ps) == len(only), f"unknown program in {only}"
    return ps


def lean_source(w, p):
    if p["suite"] == "ordinary":
        return (w.rev("main") / f"benchmarks/ordinary/programs/{p['name']}.lean").read_text()
    return "".join((w.nb / q).read_text() for q in
                   ("common/harness.lean.head", f"programs/{p['name']}/naive.lean", "common/harness.lean.tail"))


def variants(p):
    out = ["stock"]
    if p["suite"] == "ordinary":
        out += ["C18-v1", "C18-v2", "C23-v1", "C23-v2"]
        if p["same_loop"]:
            out += ["C18-loop", "C23-loop"]
        out += list(LN)
    else:
        out += ["expert"] + list(LN) + list(DF)
    return [v for v in out if v not in SKIP_VARIANTS]


# ---------------------------------------------------------------- build

def build_env(w, tmp, pristine):
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN_NATIVE_")}
    tc = toolchain_source() if pristine else w.tc
    env.update(PATH=f"{tc}/bin:/usr/bin:/bin", ELAN_TOOLCHAIN=str(tc), LEAN_NATIVE_TELEMETRY="off",
               LEAN_NATIVE_CACHE_DISABLE="1", TMPDIR=str(tmp))
    env.pop("LEAN_SYSROOT", None)
    return env, tc


def run(cmd, cwd, env, log):
    p = subprocess.run([str(c) for c in cmd], cwd=cwd, env=env, capture_output=True, text=True, timeout=1800)
    log.append("$ " + " ".join(map(str, cmd)) + "\n" + p.stdout + p.stderr)
    if p.returncode:
        raise RuntimeError(f"exit {p.returncode}: {(p.stdout + p.stderr).strip()[-700:]}")


def c_command(w, p, variant, tc, out, pristine):
    llvm = llvm23(w)

    def linker(wrap, plain):
        return ([f"--ld-path={plain}"] if pristine else [f"--ld-path={wrap}/ld.lld", "-ffunction-sections"])

    if variant == "expert":
        d = w.nb / "programs" / p["name"]
        src = d / "expert_x86.c" if not ARM and (d / "expert_x86.c").exists() else d / "expert.c"
        return [llvm / "bin/clang", "-O3", NATIVE, "-pthread", src, "-lm",
                *linker(w.wrap23, llvm / "bin/ld.lld"), "-o", out], None
    d = w.rev("main") / "benchmarks/ordinary"
    compiler, _, kind = variant.partition("-")
    flags = ["-O3", NATIVE, "-flto"] + (["-ffp-contract=off"] if p["name"] == "kmeans" else []) + [f"-DP_{p['name']}"]
    flags += {"v1": [], "v2": ["-DV2"], "loop": ["-DSAME_LOOP"]}[kind]
    if compiler == "C18":
        cc, link = "/usr/bin/clang", linker(w.wrap18, shutil.which("ld.lld"))
    else:
        cc, link = llvm / "bin/clang", linker(w.wrap23, llvm / "bin/ld.lld")
    return [cc, *flags, *link, "-o", out, d / "programs.c"], None


def build_one(w, p, variant, slot, pristine):
    """Builds into `slot` (the same path for every variant, so that paths cannot make executables differ)."""
    shutil.rmtree(slot, ignore_errors=True)
    tmp = slot / "tmp"
    tmp.mkdir(parents=True)
    if not pristine:
        (tmp / "layouts").mkdir()
    env, tc = build_env(w, tmp, pristine)
    log, out = [], slot / "a.out"
    src = slot / f"{p['name']}.lean"
    src.write_text(lean_source(w, p))
    lake = [tc / "bin/lake", "env"]
    if variant == "stock":
        run([*lake, tc / "bin/lean", "-R", slot, src, "-c", slot / "stock.c"], w.rev("main"), env, log)
        run([*lake, tc / "bin/leanc", "-O3", "-DNDEBUG", "-o", out, slot / "stock.c"], w.rev("main"), env, log)
    elif variant in LN or variant in DF:
        rev, extra = (LN | DF)[variant]
        cmd = [*lake, w.rev(rev) / ".lake/build/bin/lean-native", "build-exe", src, "--backend=hybrid", "-o", out,
               "--backend-receipt", slot / "receipt.json", *extra]
        run(cmd, w.rev(rev), env, log)
    else:
        run(c_command(w, p, variant, tc, out, pristine)[0], slot, env, log)
    return "\n".join(log)


def execute(binary, args, env, cpus=None):
    with tempfile.TemporaryFile() as out:
        try:
            r = subprocess.run([str(binary), *args], stdout=out, stderr=subprocess.DEVNULL, env=env, timeout=300)
            code = r.returncode
        except subprocess.TimeoutExpired:
            code = "timeout"
        out.seek(0)
        return code, out.read().decode(errors="replace").strip()


def run_env(p):
    env = {"PATH": "/usr/bin:/bin", "LEAN_NATIVE_TELEMETRY": "off"}
    if p["suite"] == "nb":
        env.update(NB_ENV)
    return env


def fields(p, code, out):
    """What has to be equal. native-benchmarks prints its own timing as a fourth field."""
    return [code, out.split()[:3] if p["suite"] == "nb" else out]


def check_args(p):
    if p["suite"] == "ordinary":
        return [list(a) for a in EDGE_ORD] + [p["cells"]["std"]]
    small = p["cells"]["small"][0]
    out = [["1", "2"], ["2", "2"], ["3", "3"], [small, "2"], [str(int(small) + 1), "2"]]
    return out + list(p["cells"].values())


def build(w, only):
    for p in programs(w, only):
        d = w.build / p["key"]
        manifest = d / "manifest.json"
        if manifest.exists():
            continue
        shutil.rmtree(d, ignore_errors=True)
        d.mkdir(parents=True)
        slot = w.build / "slot"
        info = {"key": p["key"], "suite": p["suite"], "cells": p["cells"], "variants": {}}
        env = run_env(p)
        reference = {}
        for v in variants(p):
            rec = info["variants"][v] = {}
            vd = d / v
            vd.mkdir()
            try:
                log = build_one(w, p, v, slot, pristine=True)
                rec["sha"] = sha(slot / "a.out")
                rec["size"] = (slot / "a.out").stat().st_size
                shutil.copy(slot / "a.out", vd / "L0")
                subprocess.run(["strip", "-o", str(slot / "stripped"), str(slot / "a.out")], check=True)
                rec["stripped_size"] = (slot / "stripped").stat().st_size
                ll = slot / "a.out.lnir.ll"
                if ll.exists():
                    rec["ll_sha"] = sha(ll)
                    shutil.copy(ll, vd / "lnir.ll")
                    text = ll.read_text()
                    rec["kernel_in_ll"] = "e2_fallback_" in text
                if (slot / "receipt.json").exists():
                    r = json.loads((slot / "receipt.json").read_text())
                    rec["receipt"] = {k: r.get(k) for k in
                                      ("lto_mode", "compiled_count", "fallback_count", "kernel", "static_runtime", "cpu")}
                (vd / "build.log").write_text(log)
                log = build_one(w, p, v, slot, pristine=False)
                for s in SEEDS:
                    f = slot / "tmp/layouts" / f"L{s}"
                    if not f.exists():
                        raise RuntimeError(f"no shuffled link L{s}")
                    shutil.copy(f, vd / f"L{s}")
                rec["layout_sha"] = [sha(vd / f"L{s}") for s in SEEDS]
            except (RuntimeError, subprocess.TimeoutExpired) as e:
                rec["error"] = str(e)[-900:]
                print(f"!! {p['key']} {v}: {rec['error'][:300]}", flush=True)
                if v == "stock":
                    break  # nothing to compare against: the program is listed as not building
                continue
            # answers: every layout at every argument list; stock (first) is the reference
            bad = []
            jobs = [(a, layout) for a in check_args(p) for layout in [0] + SEEDS]
            # nothing is timed while building, so the checks may use the other cores
            with ThreadPoolExecutor(CHECK_JOBS) as pool:
                outs = list(pool.map(lambda j: fields(p, *execute(vd / f"L{j[1]}", j[0], env)), jobs))
            for (a, layout), got in zip(jobs, outs):
                if v == "stock" and layout == 0:
                    reference[tuple(a)] = got
                elif v == "expert" and got != reference[tuple(a)] and a not in p["cells"].values():
                    # the hand-written C is written for the suite's sizes (e.g. whole 64-byte blocks, powers of two);
                    # elsewhere a disagreement is reported but does not remove the column
                    if a not in [x["args"] for x in rec.setdefault("offgrid", [])]:
                        rec["offgrid"].append({"args": a, "expected": reference[tuple(a)], "got": got})
                elif got != reference[tuple(a)] and reference[tuple(a)][0] == 0:
                    bad.append({"args": a, "layout": layout, "expected": reference[tuple(a)], "got": got})
            measured = list(p["cells"].values())
            assert all(reference[tuple(a)][0] == 0 for a in measured), f"{p['key']}: stock fails at a measured size"
            if bad:
                rec["wrong"] = bad[:4]
                print(f"!! WRONG ANSWER {p['key']} {v}: {bad[0]}", flush=True)
        info["answers"] = {" ".join(a): r for a, r in reference.items()}
        write_atomic(manifest, info)
        shutil.rmtree(slot, ignore_errors=True)
        ok = [v for v, r in info["variants"].items() if "error" not in r]
        print(f"built {p['key']}: {len(ok)}/{len(info['variants'])}", flush=True)


# ---------------------------------------------------------------- timing

def groups(info):
    """Variants with byte-identical executables are timed once: {timed variant: [all names]}."""
    seen, out = {}, {}
    for v, r in info["variants"].items():
        if "error" in r or "wrong" in r or v in DF and r.get("ll_sha") == info["variants"]["C1"].get("ll_sha"):
            continue
        key = (r["sha"], tuple(r["layout_sha"]))
        if key not in seen:
            seen[key] = v
            out[v] = []
        out[seen[key]].append(v)
    return out


def steal(cpu):
    for line in open("/proc/stat"):
        if line.startswith(f"cpu{cpu} "):
            return int(line.split()[8])


class Timeout(Exception):
    pass


def on_alarm(*_):
    raise Timeout


def measure(binary, args, env, cpu, out):
    out.seek(0)
    out.truncate()
    s0 = steal(cpu)
    t0 = time.perf_counter()
    pid = os.posix_spawn(str(binary), [str(binary), *args], env,
                         file_actions=[(os.POSIX_SPAWN_DUP2, out.fileno(), 1),
                                       (os.POSIX_SPAWN_OPEN, 2, "/dev/null", os.O_WRONLY, 0)])
    signal.alarm(600)
    try:
        _, status, u = os.wait4(pid, 0)
    except Timeout:
        os.kill(pid, signal.SIGKILL)
        _, status, u = os.wait4(pid, 0)
    signal.alarm(0)
    wall = time.perf_counter() - t0
    out.seek(0)
    text = out.read().decode(errors="replace").strip()
    return os.waitstatus_to_exitcode(status), text, {
        "wall": wall, "user": u.ru_utime, "sys": u.ru_stime, "steal": steal(cpu) - s0, "nivcsw": u.ru_nivcsw}


def pinned_cpu():
    cpus = sorted(os.sched_getaffinity(0))
    if os.environ.get("CPU"):
        return int(os.environ["CPU"])
    if ARM:  # the fastest cores of a big.LITTLE machine
        freq = lambda c: int(Path(f"/sys/devices/system/cpu/cpu{c}/cpufreq/cpuinfo_max_freq").read_text() or 0) \
            if Path(f"/sys/devices/system/cpu/cpu{c}/cpufreq/cpuinfo_max_freq").exists() else 0
        return max(cpus, key=lambda c: (freq(c), c))
    return cpus[-1]


def timing(w, only):
    cpu = pinned_cpu()
    signal.signal(signal.SIGALRM, on_alarm)
    os.sched_setaffinity(0, {cpu})
    out = tempfile.TemporaryFile()
    for p in programs(w, only):
        if not (w.build / p["key"] / "manifest.json").exists():
            continue
        info = json.loads((w.build / p["key"] / "manifest.json").read_text())
        gs = groups(info)
        if "stock" not in gs:
            continue
        a_a = next((k for k, names in gs.items() if "C1" in names), "stock")  # AA: this binary once more
        entries = list(gs) + ["AA"]
        for cell, args in p["cells"].items():
            d = w.times / f"{p['key']}.{cell}"
            done = d / "done.json"
            if done.exists():
                continue
            env, want = run_env(p), info["answers"][" ".join(args)]
            samples = {(e, s): [] for e in entries for s in SEEDS}
            start = time.time()
            rounds, rnd = ROUNDS, 0
            while rnd <= rounds:  # round 0 warms up; it is recorded and not used
                seed = SEEDS[(rnd - 1) % len(SEEDS)]
                order = entries[rnd % len(entries):] + entries[:rnd % len(entries)]
                if rnd % 2:
                    order.reverse()
                for e in order:
                    b = w.build / p["key"] / (a_a if e == "AA" else e) / f"L{seed}"
                    code, text, m = measure(b, args, env, cpu, out)
                    got = fields(p, code, text)
                    if got != want:
                        sys.exit(f"ANSWER CHANGED {p['key']}/{cell} {e} L{seed}: {got} expected {want}")
                    if p["suite"] == "nb":
                        m["kernel"] = int(text.split()[3]) / 1e9
                    m.update(round=rnd, position=order.index(e))
                    samples[(e, seed)].append(m)
                if rnd == 0 and (time.time() - start) * ROUNDS > CELL_SECONDS:
                    rounds = min(ROUNDS, MIN_ROUNDS)
                rnd += 1
            for (e, s), xs in samples.items():
                write_atomic(d / f"{e}.L{s}.json", {"program": p["key"], "cell": cell, "variant": e, "layout": s,
                                                    "args": args, "samples": xs})
            write_atomic(done, {"program": p["key"], "cell": cell, "cpu": cpu, "rounds": rounds, "args": args,
                                "groups": gs, "seconds": round(time.time() - start, 1), "load": os.getloadavg()})
            print(f"timed {p['key']}/{cell} in {time.time() - start:.0f} s ({len(entries)} entries)", flush=True)


# ---------------------------------------------------------------- does the time grow with the work?

EMPTY_C = """#include "common/common.h"
static void setup(u64 n, u64 k) { (void)n; (void)k; }
static void run(void) {}
static u64 digest(void) { return 0; }
static void teardown(void) {}
"""
MANY_CALLS = 100001  # one extra run of E in cells whose timed call is under 20 us


def work_args(suite, args, factor):
    """Same input size, `factor` times the timed work. native-benchmarks does not time iteration 0."""
    n, reps = args[0], int(args[1])
    return [n, str((reps - 1) * factor + 1 if suite == "nb" else reps * factor)]


def scale(w, only):
    sys.path.insert(0, str(HERE))
    import report
    cpu = pinned_cpu()
    signal.signal(signal.SIGALRM, on_alarm)
    out = tempfile.TemporaryFile()
    d = w.root / "scale"
    d.mkdir(exist_ok=True)
    empty = d / "empty"
    subprocess.run([str(llvm23(w) / "bin/clang"), "-O3", NATIVE, "-I", str(w.nb), "-x", "c", "-", "-o", str(empty)],
                   input=EMPTY_C, text=True, check=True)
    os.sched_setaffinity(0, {cpu})
    if not (d / "overhead.json").exists():
        calls, procs = [], []
        for _ in range(21):
            code, text, m = measure(empty, ["1", str(MANY_CALLS)], run_env({"suite": "nb"}), cpu, out)
            assert code == 0
            calls.append(int(text.split()[3]) / (MANY_CALLS - 1) / 1e9)
            code, text, m = measure(empty, ["1", "1"], run_env({"suite": "nb"}), cpu, out)
            procs.append(m["wall"])
        write_atomic(d / "overhead.json", {"empty_call_s": sorted(calls)[10], "empty_process_s": sorted(procs)[10]})
    for p in programs(w, only):
        if not (w.build / p["key"] / "manifest.json").exists():
            continue
        info = json.loads((w.build / p["key"] / "manifest.json").read_text())
        if "stock" not in groups(info):
            continue
        for cell, args in p["cells"].items():
            f = d / f"{p['key']}.{cell}.json"
            done = w.times / f"{p['key']}.{cell}" / "done.json"
            if f.exists() or not done.exists():
                continue
            c = report.Cell(w, p, cell, json.loads(done.read_text()), info)
            roles = [v for v in (c.E, "C1") if v and c.has(v)]
            env, nb = run_env(p), p["suite"] == "nb"

            def one(v, a):
                code, text, m = measure(w.build / p["key"] / c.alias[v] / "L0", a, env, cpu, out)
                if code:
                    sys.exit(f"{p['key']}/{cell} {v} {a}: exit {code}")
                answer = text.split()[:3] if nb else text
                return (int(text.split()[3]) / 1e9 if nb else m["wall"]), answer

            rec = {"program": p["key"], "cell": cell, "E": c.E, "args": args, "args_of_timed_runs": c.done["args"],
                   "runs": {v: {str(k): [] for k in (1, 2, 4)} for v in roles}}
            reps = 7
            for i in range(7):
                if i >= reps:
                    break
                start = time.time()
                for k in (1, 2, 4):
                    answers = []
                    for v in (roles if (i + k) % 2 else roles[::-1]):
                        t, answer = one(v, work_args(p["suite"], args, k))
                        rec["runs"][v][str(k)].append(t)
                        answers.append(answer)
                    if any(x != answers[0] for x in answers):
                        sys.exit(f"ANSWERS DIFFER {p['key']}/{cell} at {k}x: {answers}")
                if time.time() - start > 20:
                    reps = 3
            calls = int(args[1]) - 1
            if nb and c.E and statistics.median(rec["runs"][c.E]["1"]) / calls < 2e-5:
                t, _ = one(c.E, [args[0], str(MANY_CALLS)])
                rec["many"] = {"calls": MANY_CALLS - 1, "per_call_s": t / (MANY_CALLS - 1)}
            write_atomic(f, rec)
            print(f"scale {p['key']}/{cell}", flush=True)
        # the suite's naive.c is the Lean program's algorithm written in C
        src = w.nb / "programs" / p["name"] / "naive.c"
        f = d / f"naive.{p['key']}.json"
        done = w.times / f"{p['key']}.small" / "done.json"
        if p["suite"] != "nb" or f.exists() or not done.exists() or not src.exists():
            continue
        exe = d / f"naive_{p['name']}"
        subprocess.run([str(llvm23(w) / "bin/clang"), "-O3", NATIVE, "-pthread", str(src), "-lm", "-o", str(exe)], check=True)
        args, c = p["cells"]["small"], report.Cell(w, p, "small", json.loads(done.read_text()), info)
        paths = {"naive_c": exe, "expert": w.build / p["key"] / c.alias["expert"] / "L0",
                 "C1": w.build / p["key"] / c.alias["C1"] / "L0"}
        runs = {v: [] for v in paths}
        for i in range(7):
            answers = []
            for v in list(paths)[::1 if i % 2 else -1]:
                code, text, m = measure(paths[v], args, run_env(p), cpu, out)
                if code:
                    sys.exit(f"{p['key']} {v}: exit {code}")
                answers.append(text.split()[:3])
                runs[v].append(int(text.split()[3]) / 1e9 / (int(args[1]) - 1))
            if any(x != answers[0] for x in answers):
                sys.exit(f"ANSWERS DIFFER {p['key']} naive.c: {answers}")
        write_atomic(f, {"program": p["key"], "args": args, "per_call_s": runs})


# ---------------------------------------------------------------- build time

def buildtime(w, only, reps=3):
    """Unmodified toolchain, one build after the other, nothing else running."""
    out = w.root / "buildtime"
    for p in programs(w, only):
        if p["suite"] != "ordinary":
            continue
        for v in ["stock", "d918", "d918-thin", "r8954", "r8954-thin", "C1", "C2", "D1", "D2"]:
            if v in SKIP_VARIANTS:
                continue
            f = out / f"{p['key']}.{v}.json"
            if f.exists():
                continue
            xs = []
            for _ in range(reps):
                r0 = resource.getrusage(resource.RUSAGE_CHILDREN)
                t0 = time.perf_counter()
                try:
                    build_one(w, p, v, w.build / "slot", pristine=True)
                except RuntimeError as e:
                    xs = [{"error": str(e)[-300:]}]
                    break
                wall = time.perf_counter() - t0
                r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
                xs.append({"wall": wall, "cpu": r1.ru_utime + r1.ru_stime - r0.ru_utime - r0.ru_stime})
            write_atomic(f, {"program": p["key"], "variant": v, "reps": xs})
        print(f"build time {p['key']}", flush=True)
    shutil.rmtree(w.build / "slot", ignore_errors=True)


def main():
    w = W(sys.argv[1])
    cmd, rest = sys.argv[2], sys.argv[3:]
    if cmd == "setup":
        setup(w)
    elif cmd == "build":
        build(w, rest)
    elif cmd == "time":
        timing(w, rest)
    elif cmd == "scale":
        scale(w, rest)
    elif cmd == "buildtime":
        buildtime(w, rest)
    elif cmd == "report":
        sys.path.insert(0, str(HERE))
        import report
        report.main(w, Path(rest[0]))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
