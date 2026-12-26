#!/usr/bin/env python3
"""Ordinary-program benchmark: stock Lean, lean-native configurations and expert C.

  bench.py run     --rev NAME=CHECKOUT [--rev ...] --out result.json
  bench.py report  result.json
  bench.py compare before.json after.json --before-rev NAME --after-rev NAME
  bench.py self-test
"""
import argparse, hashlib, json, math, os, platform, re, shutil, statistics, subprocess, sys, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCHEMA = "lean-native.ordinary.v1"
EDGE_ARGS = [("0", "1"), ("1", "2"), ("15", "2"), ("16", "2"), ("17", "3"), ("1000", "3")]
CFLAGS = ["-O3", "-march=native", "-flto"]
# kmeans must keep the Lean program's rounding: no fused multiply-add.
CFLAGS_PER_PROGRAM = {"kmeans": ["-ffp-contract=off"]}
STOCK_FLAGS = ["-O3", "-DNDEBUG"]
KERNEL_ENV = {"LEAN_NATIVE_E2": "1", "LEAN_NATIVE_RULES": "1"}
TIMEOUT = 600
SAME_LOOP = "C, same loop"  # extra column, never part of C or of a geomean
C_TARGETS = ("c/1", "c/2")
X86_ENTRY = "verification/machine-code/x86-64/entry/.lake/build/bin/x86-entry"


def sh(cmd, cwd=None, env=None, check=True):
    p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=TIMEOUT * 3)
    if check and p.returncode != 0:
        raise RuntimeError(f"{' '.join(map(str, cmd))}: exit {p.returncode}\n{p.stdout[-2000:]}\n{p.stderr[-2000:]}")
    return p


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def clean_env(work, extra=None):
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN_NATIVE_")}
    env["LEAN_NATIVE_CACHE_DISABLE"] = "1"
    env["TMPDIR"] = str(work)
    env.update(extra or {})
    return env


def rev_names(specs):
    """Names of `NAME=CHECKOUT`. A name must not be mistaken for another target such as `c/1` or `stock`."""
    names = [spec.partition("=")[0] for spec in specs]
    for spec, name in zip(specs, names):
        if "=" not in spec or not re.fullmatch(r"[A-Za-z0-9_.-]+", name) or name in ("c", "stock"):
            sys.exit(f"bad --rev {spec!r}: need NAME=CHECKOUT, NAME not `c` or `stock`")
    if len(set(names)) != len(names):
        sys.exit(f"--rev names repeat: {names}")
    return names


def rev_info(name, path):
    path = Path(path).resolve()
    binary = path / ".lake/build/bin/lean-native"
    if not binary.exists():
        sys.exit(f"{name}: {binary} is missing; run `lake build lean-native` there (kernels also need LeanNativeProofs)")
    driver = "".join(f.read_text() for f in sorted((path / "LeanNative/Driver").glob("*.lean")))
    return {
        "name": name,
        "path": str(path),
        "commit": sh(["git", "rev-parse", "HEAD"], cwd=path).stdout.strip(),
        "dirty": bool(sh(["git", "status", "--porcelain", "--untracked-files=no"], cwd=path).stdout.strip()),
        "binary_sha256": sha(binary),
        "has_kernel_switch": all(k in driver for k in KERNEL_ENV),
        "has_no_kernel_flag": '"--no-kernel"' in driver,
        "has_machine_code": (path / "LeanNative/Driver/ImageRoute.lean").exists(),
        "x86_entry_sha256": sha(path / X86_ENTRY) if (path / X86_ENTRY).exists() else None,
        "lean": sh(["lake", "env", "lean", "--version"], cwd=path).stdout.strip(),
    }


def configs_for(rev):
    """Configurations a revision offers. A route is never guessed: a missing switch is reported."""
    no_image = ["--x86-entry", "off"] if rev["has_machine_code"] else []
    no_kernel = ["--no-kernel"] if rev["has_no_kernel_flag"] else []
    out = {"llvm": {"env": {}, "args": no_image + no_kernel}}
    missing = {}
    if not rev["has_machine_code"]:
        missing["hybrid-experimental"] = "the driver of this revision emits no proved machine code"
    elif rev["x86_entry_sha256"]:
        out["hybrid-experimental"] = {"env": {}, "args": []}
    else:
        missing["hybrid-experimental"] = f"{X86_ENTRY} is not built"
    if rev["has_kernel_switch"] or rev["has_no_kernel_flag"]:
        out["llvm+kernels"] = {"env": KERNEL_ENV if rev["has_kernel_switch"] else {}, "args": no_image}
    else:
        missing["llvm+kernels"] = "this revision has no specialised kernels (no LEAN_NATIVE_E2/RULES, no --no-kernel)"
    return out, missing


def parse_route(log, llvm_text):
    """What replaced user code, from the emitted LLVM (renamed originals) and the build log."""
    kernels = sorted(set(re.findall(r'^define [^\n]*?@"?e2_fallback_([^"(\s]+)', llvm_text, re.M)))
    rules_failed = "rules: build failed, building without rules" in log
    rules = [] if rules_failed else sorted(set(re.findall(r"^\[route\] (.+?): R, rules$", log, re.M)))
    return {"kernels": kernels, "rules": rules, "rules_build_failed": rules_failed,
            "specialised": bool(kernels or rules)}


def build_lean_native(rev, config, env_extra, src, work, extra_args=()):
    out = work / "a.out"
    receipt_path = work / "receipt.json"
    cmd = ["lake", "env", str(Path(rev["path"]) / ".lake/build/bin/lean-native"), "build-exe", str(src),
           "--backend=hybrid", "-o", str(out), "--backend-receipt", str(receipt_path), *extra_args]
    start = time.monotonic()
    p = sh(cmd, cwd=rev["path"], env=clean_env(work, env_extra), check=False)
    log = p.stdout + "\n" + p.stderr
    (work / "build.log").write_text(log)
    result = {"compile_s": round(time.monotonic() - start, 2), "flags": {"args": cmd[4:6] + list(extra_args), "env": env_extra}}
    if p.returncode != 0 or not out.exists():
        result["error"] = log.strip()[-600:]
        return result
    ll = Path(f"{out}.lnir.ll")
    if not ll.exists():
        result["error"] = f"no emitted LLVM text at {ll.name}: replaced code cannot be ruled out"
        return result
    route = parse_route(log, ll.read_text())
    receipt = json.loads(receipt_path.read_text()) if receipt_path.exists() else None
    if receipt is None:
        result["error"] = "no build receipt"
        return result
    kernel = receipt.get("kernel") or {}
    if kernel.get("path") == "kernel":
        route["kernels"].append(kernel.get("decl"))
        route["specialised"] = True
    image = receipt.get("image") or {}
    if image.get("path") == "image":
        route["machine_code"] = [f.get("decl") for f in image.get("functions", [])]
        route["specialised"] = True
    if receipt.get("dataflow_rewritten"):
        route["specialised"] = True
    result.update(binary=str(out), route=route, receipt={
        k: receipt.get(k) for k in ("backend", "lto_mode", "compiled_count", "fallback_count", "proved_count",
                                    "fallback_decls", "dataflow_rewritten", "enable_dataflow", "kernel", "image")})
    result["route_lines"] = [l for l in log.splitlines() if l.startswith(("[route]", "[K1]", "[E8]"))][:60]
    if config == "llvm" and route["specialised"]:
        result["error"] = f"specialised replacement in the llvm configuration: {route}"
    if config == "llvm+kernels" and route.get("machine_code"):
        result["error"] = f"machine code in the llvm+kernels configuration: {route}"
    return result


def build_stock(rev, src, work):
    c, out = work / "stock.c", work / "a.out"
    start = time.monotonic()
    sh(["lake", "env", "lean", "-R", str(work), str(src), "-c", str(c)], cwd=rev["path"], env=clean_env(work))
    sh(["lake", "env", "leanc", *STOCK_FLAGS, "-o", str(out), str(c)], cwd=rev["path"], env=clean_env(work))
    return {"binary": str(out), "compile_s": round(time.monotonic() - start, 2), "flags": STOCK_FLAGS}


def build_c(program, variant, work, extra=()):
    out = work / "a.out"
    flags = CFLAGS + CFLAGS_PER_PROGRAM.get(program, []) + [f"-DP_{program}"] + (["-DV2"] if variant == 2 else []) + list(extra)
    start = time.monotonic()
    sh(["clang", *flags, "-o", str(out), str(HERE / "programs.c")])
    return {"binary": str(out), "compile_s": round(time.monotonic() - start, 2), "flags": flags}


def execute(binary, args, cpus):
    """(seconds, exit code, stdout, peak RSS KiB) of one run restricted to `cpus`."""
    os.sched_setaffinity(0, cpus)
    with tempfile.TemporaryFile() as out:
        start = time.perf_counter()
        p = subprocess.Popen([binary, *args], stdout=out, stderr=subprocess.DEVNULL)
        timer_deadline = start + TIMEOUT
        while True:
            pid, status, usage = os.wait4(p.pid, os.WNOHANG)
            if pid:
                break
            if time.perf_counter() > timer_deadline:
                p.kill()
            time.sleep(0.0002)
        elapsed = time.perf_counter() - start
        p.returncode = os.waitstatus_to_exitcode(status)
        out.seek(0)
        return elapsed, p.returncode, out.read().decode(errors="replace"), usage.ru_maxrss


def median_ci(xs, level=0.95):
    """Distribution-free confidence interval of the median from order statistics."""
    s, n = sorted(xs), len(xs)
    k = 0
    cdf = 0.0
    for i in range(n // 2):
        cdf += math.comb(n, i) / 2 ** n
        if 1 - 2 * cdf >= level:
            k = i
    covered = 1 - 2 * sum(math.comb(n, i) for i in range(k + 1)) / 2 ** n >= level
    return {"median": statistics.median(s), "lo": s[k], "hi": s[n - 1 - k], "min": s[0], "max": s[-1],
            "n": n, "covers_95": covered}


def geomean(xs):
    return math.exp(sum(map(math.log, xs)) / len(xs)) if xs else None


def host():
    cpu = next((l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), "?")
    return {"cpu": cpu, "logical_cpus": os.cpu_count(), "kernel": platform.release(), "arch": platform.machine(),
            "clang": sh(["clang", "--version"]).stdout.splitlines()[0], "load_before": os.getloadavg()}


def cmd_run(a):
    suite = json.loads((HERE / "suite.json").read_text())["programs"]
    if a.programs:
        wanted = a.programs.split(",")
        unknown = set(wanted) - {p["name"] for p in suite}
        if unknown:
            sys.exit(f"unknown programs: {sorted(unknown)}")
        suite = [p for p in suite if p["name"] in wanted]
    revs = []
    for name, spec in zip(rev_names(a.rev), a.rev):
        path = spec.partition("=")[2]
        revs.append(rev_info(name, path))
    work = Path(a.work_dir or tempfile.mkdtemp(prefix="ordinary-")).resolve()
    all_cpus = os.sched_getaffinity(0)
    pin = {a.cpu if a.cpu is not None else max(all_cpus)}
    modes = {"one": pin, "all": all_cpus}
    cores = a.cores.split(",")
    result = {"schema": SCHEMA, "started": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "host": host(),
              "rounds": a.rounds, "pinned_cpu": min(pin), "cores": cores, "revisions": revs,
              "c_flags": CFLAGS, "stock_flags": STOCK_FLAGS,
              "harness_sha256": {f: sha(HERE / f) for f in ("bench.py", "programs.c", "suite.json")},
              "unavailable": {r["name"]: configs_for(r)[1] for r in revs}, "programs": {}}
    stock_rev = revs[0]
    for p in suite:
        name = p["name"]
        src_src = HERE / "programs" / f"{name}.lean"
        args = [str(p["n"]), str(p["r"])]
        targets = {}

        def add(key, build):
            d = work / name / key.replace("/", "_").replace("+", "_")
            shutil.rmtree(d, ignore_errors=True)
            d.mkdir(parents=True)
            shutil.copy(src_src, d / f"{name}.lean")
            try:
                targets[key] = build(d, d / f"{name}.lean")
            except (RuntimeError, subprocess.TimeoutExpired) as e:
                targets[key] = {"error": str(e)[-600:]}

        add("stock", lambda d, src: build_stock(stock_rev, src, d))
        add("c/1", lambda d, src: build_c(name, 1, d))
        add("c/2", lambda d, src: build_c(name, 2, d))
        if p.get("same_loop"):
            add(SAME_LOOP, lambda d, src: build_c(name, 1, d, ["-DSAME_LOOP"]))
        wanted = a.configs.split(",")
        for rev in revs:
            for config, spec in configs_for(rev)[0].items():
                if config in wanted:
                    add(f"{rev['name']}/{config}",
                        lambda d, src: build_lean_native(rev, config, spec["env"], src, d, spec.get("args", [])))
        # equal answers: stock is the reference, at edge sizes and at the measured size
        answers = {}
        for key, t in targets.items():
            if "error" in t:
                continue
            got = [execute(t["binary"], list(e), all_cpus)[1:3] for e in EDGE_ARGS + [tuple(args)]]
            answers[key] = got
        if "stock" not in answers or any(code != 0 for code, _ in answers["stock"]):
            sys.exit(f"{name}: stock Lean reference failed: {answers.get('stock') or targets['stock']}")
        for key, got in answers.items():
            bad = [{"args": list(e), "expected": x, "got": y}
                   for e, x, y in zip(EDGE_ARGS + [tuple(args)], answers["stock"], got) if x != y]
            if bad:
                targets[key]["error"] = "wrong answer"
                targets[key]["wrong_answer"] = bad[:3]
        for key, t in targets.items():
            if "error" in t:
                print(f"!! {name} {key}: {t['error'][:200]}", file=sys.stderr, flush=True)
        result["programs"][name] = {"held_out": p["held_out"], "args": args, "answer": answers["stock"][-1][1].strip(),
                                    "source_sha256": sha(src_src), "targets": targets}
        print(f"built {name}: " + " ".join(k for k, t in targets.items() if "error" not in t), file=sys.stderr, flush=True)

    samples = {}
    for mode in cores:
        for rnd in range(a.rounds + 1):  # round 0 warms up and is dropped
            for name, prog in result["programs"].items():
                live = [(k, t) for k, t in prog["targets"].items() if "error" not in t]
                if rnd % 2:
                    live.reverse()
                for key, t in live:
                    sec, code, out, rss = execute(t["binary"], prog["args"], modes[mode])
                    if code != 0 or out.strip() != prog["answer"]:
                        t["error"] = f"unstable answer in round {rnd}: exit {code} {out[:100]}"
                        print(f"!! {name} {key}: {t['error']}", file=sys.stderr)
                    elif rnd:
                        samples.setdefault((name, key, mode), []).append((sec, rss))
            print(f"{mode}-core round {rnd}/{a.rounds}", file=sys.stderr, flush=True)
    os.sched_setaffinity(0, all_cpus)
    for name, prog in result["programs"].items():
        for key, t in prog["targets"].items():
            t.pop("binary_path", None)
            if "binary" in t:
                t["binary_sha256"] = sha(t.pop("binary"))
            for mode in cores:
                xs = samples.get((name, key, mode))
                if xs and "error" not in t:
                    t.setdefault("time", {})[mode] = median_ci([s for s, _ in xs])
                    t["time"][mode]["samples_ms"] = [round(s * 1000, 3) for s, _ in xs]
                    t.setdefault("peak_rss_kib", {})[mode] = max(r for _, r in xs)
    result["host"]["load_after"] = os.getloadavg()
    Path(a.out).write_text(json.dumps(result, indent=1) + "\n")
    print(report(result))


def best_c(prog, mode):
    cs = [(t["time"][mode]["median"], k) for k, t in prog["targets"].items() if k in C_TARGETS and "time" in t]
    return min(cs) if cs else None


def columns(result):
    keys = []
    for prog in result["programs"].values():
        for k in prog["targets"]:
            if k not in C_TARGETS and k not in keys:
                keys.append(k)
    return keys


def report(result):
    lines = []
    for mode in result["cores"]:
        cols = columns(result)
        lines += [f"### {'1 pinned core' if mode == 'one' else 'all cores'}: median ms (times C); "
                  "K = kernel replaced, R = rules rewrote, M = machine code, * = held out", "",
                  "| program | C | " + " | ".join(cols) + " |", "|---|---:|" + "---:|" * len(cols)]
        ratios = {}
        for name, prog in result["programs"].items():
            c = best_c(prog, mode)
            row = [name + ("*" if prog["held_out"] else ""), f"{c[0] * 1000:.1f}" if c else "-"]
            for k in cols:
                if k == SAME_LOOP and k not in prog["targets"]:
                    row.append("")
                    continue
                t = prog["targets"].get(k, {})
                if "time" not in t or not c:
                    row.append("WRONG" if t.get("wrong_answer") else "FAIL")
                    continue
                m = t["time"][mode]["median"]
                route = t.get("route", {})
                tag = (" K" if route.get("kernels") else "") + (" R" if route.get("rules") else "") + (" M" if route.get("machine_code") else "")
                row.append(f"{m * 1000:.1f} ({m / c[0]:.2f}x){tag}")
                ratios.setdefault((k, "all"), []).append(m / c[0])
                ratios.setdefault((k, "held" if prog["held_out"] else "open"), []).append(m / c[0])
            lines.append("| " + " | ".join(row) + " |")
        for group, label in (("all", "geomean"), ("open", "geomean open"), ("held", "geomean held out")):
            lines.append(f"| {label} | 1 | " + " | ".join(
                f"{geomean(ratios[(k, group)]):.2f}x (n={len(ratios[(k, group)])})" if (k, group) in ratios and k != SAME_LOOP else "-"
                for k in cols) + " |")
        lines.append("")
    return "\n".join(lines)


def pick(result, rev, config):
    return {name: prog["targets"].get(f"{rev}/{config}") for name, prog in result["programs"].items()}


def compare(before, after, before_rev, after_rev, pairs, threshold=0.02):
    """Gains and regressions per (before config, after config). Within one run the rounds are paired:
    the change is the median of the per-round ratios and it is significant if its interval excludes 1.
    Across two runs the two median intervals must be disjoint. Either way the change must be at least
    `threshold`. A program is `specialised` if either side replaced its code."""
    one_run = before.get("started") is not None and before.get("started") == after.get("started")
    lines = []
    for bcfg, acfg in pairs:
        b, a = pick(before, before_rev, bcfg), pick(after, after_rev, acfg)
        for mode in [m for m in after["cores"] if m in before["cores"]]:
            rows, broken = [], []
            for name in a:
                x, y = b.get(name), a[name]
                if not x or not y:
                    continue
                if "time" not in x or "time" not in y:
                    broken.append(f"{name}: before {x.get('error', 'ok')[:60]!r}, after {y.get('error', 'ok')[:60]!r}")
                    continue
                if before["programs"][name]["args"] != after["programs"][name]["args"] or \
                        before["programs"][name]["source_sha256"] != after["programs"][name]["source_sha256"]:
                    broken.append(f"{name}: source or size differs, not comparable")
                    continue
                u, v = x["time"][mode], y["time"][mode]
                xs, ys = u.get("samples_ms"), v.get("samples_ms")
                if one_run and xs and ys and len(xs) == len(ys):
                    ci = median_ci([i / j for i, j in zip(xs, ys)])
                    speed, apart = ci["median"], ci["lo"] > 1 or ci["hi"] < 1
                else:
                    speed = u["median"] / v["median"]
                    apart = v["hi"] < u["lo"] or v["lo"] > u["hi"]
                sig = apart and abs(speed - 1) >= threshold
                kind = "specialised" if x["route"]["specialised"] or y["route"]["specialised"] else "general"
                rows.append((name, speed, sig, kind, u["median"], v["median"]))
            if not rows and not broken:
                continue
            how = "paired rounds" if one_run else "separate runs"
            lines.append(f"## {before_rev}/{bcfg} -> {after_rev}/{acfg}, {mode} core(s), {len(rows)} programs, {how}")
            for kind in ("general", "specialised"):
                sel = [r for r in rows if r[3] == kind]
                if not sel:
                    lines.append(f"{kind}: no programs")
                    continue
                gains = sorted((r for r in sel if r[2] and r[1] > 1), key=lambda r: -r[1])
                regs = sorted((r for r in sel if r[2] and r[1] < 1), key=lambda r: r[1])
                lines.append(f"{kind}: geomean speedup {geomean([r[1] for r in sel]):.3f}x over {len(sel)}; "
                             f"{len(gains)} gains, {len(regs)} regressions, {len(sel) - len(gains) - len(regs)} unchanged")
                for label, group in (("gain", gains), ("REGRESSION", regs)):
                    lines += [f"  {label} {n}: {s:.2f}x ({u * 1000:.1f} -> {v * 1000:.1f} ms)"
                              for n, s, _, _, u, v in group]
            lines += [f"  not compared: {x}" for x in broken]
            lines.append("")
    return "\n".join(lines) if lines else "nothing to compare"


def cmd_compare(a):
    before, after = (json.loads(Path(p).read_text()) for p in (a.before, a.after))
    br = a.before_rev or before["revisions"][0]["name"]
    ar = a.after_rev or after["revisions"][-1]["name"]
    if a.pair:
        pairs = [tuple(p.split(":", 1)) for p in a.pair]
    else:
        have = lambda res, rev: {k.split("/", 1)[1] for p in res["programs"].values() for k in p["targets"]
                                 if k.startswith(rev + "/")}
        common = sorted(have(before, br) & have(after, ar))
        pairs = [(c, c) for c in common]
        pairs += [("llvm", c) for c in sorted(have(after, ar) - have(before, br))]
    if before["host"]["cpu"] != after["host"]["cpu"]:
        print("WARNING: the two results come from different CPUs")
    print(compare(before, after, br, ar, pairs, a.threshold))


def cmd_self_test(_):
    ci = median_ci([float(i) for i in range(1, 12)])
    assert (ci["median"], ci["lo"], ci["hi"], ci["covers_95"]) == (6, 2, 10, True), ci
    assert not median_ci([1.0, 2.0, 3.0])["covers_95"]
    ll = "define ptr @l_f(ptr %a) {\n}\ndefine ptr @e2_fallback_l_f(ptr %a) {\n}\n"
    log = "[route] g: R, rules\n[route] neither: h\n"
    assert parse_route(log, ll) == {"kernels": ["l_f"], "rules": ["g"], "rules_build_failed": False, "specialised": True}
    assert not parse_route(log + "rules: build failed, building without rules", "")["specialised"]
    rev = lambda **k: {"has_kernel_switch": False, "has_no_kernel_flag": False, "has_machine_code": False,
                       "x86_entry_sha256": None, **k}
    assert configs_for(rev())[0] == {"llvm": {"env": {}, "args": []}}
    both = configs_for(rev(has_kernel_switch=True, has_no_kernel_flag=True, has_machine_code=True, x86_entry_sha256="0"))[0]
    assert both == {"llvm": {"env": {}, "args": ["--x86-entry", "off", "--no-kernel"]},
                    "llvm+kernels": {"env": KERNEL_ENV, "args": ["--x86-entry", "off"]},
                    "hybrid-experimental": {"env": {}, "args": []}}, both
    assert rev_names(["main=/a", "new=/b"]) == ["main", "new"]
    for bad in (["c=/a"], ["stock=/a"], ["c/1=/a"], ["=/a"], ["main"], ["x=/a", "x=/b"]):
        try:
            rev_names(bad)
        except SystemExit:
            continue
        raise AssertionError(f"accepted --rev {bad}")
    t = lambda ms, spec: {"route": {"specialised": spec}, "time": {"one": {"median": ms, "lo": ms * .99, "hi": ms * 1.01}}}
    res = lambda rev, xs: {"cores": ["one"], "programs": {
        n: {"args": [], "source_sha256": "", "targets": {f"{rev}/llvm": v}} for n, v in xs.items()}}
    text = compare(res("a", {"p": t(2.0, False), "q": t(1.0, False), "s": t(4.0, False)}),
                   res("b", {"p": t(1.0, False), "q": t(2.0, False), "s": t(1.0, True)}), "a", "b", [("llvm", "llvm")])
    assert "gain p: 2.00x" in text and "REGRESSION q: 0.50x" in text, text
    assert "specialised: geomean speedup 4.000x over 1" in text, text
    drift = [100, 200, 400, 100, 200, 400, 100, 200, 400, 100, 200]
    one = lambda rev, k: {"cores": ["one"], "started": "t", "programs": {"p": {
        "args": [], "source_sha256": "", "targets": {f"{rev}/llvm": {"route": {"specialised": False}, "time": {
            "one": {**median_ci([x * k for x in drift]), "samples_ms": [x * k for x in drift]}}}}}}}
    assert "gain p: 1.25x" in compare(one("a", 1.0), one("b", 0.8), "a", "b", [("llvm", "llvm")])
    suite = json.loads((HERE / "suite.json").read_text())["programs"]
    names = [p["name"] for p in suite]
    assert sorted(names) == sorted(f.stem for f in (HERE / "programs").glob("*.lean"))
    assert 20 <= len(names) <= 24 and 6 <= sum(p["held_out"] for p in suite) <= 8
    print("self-test ok")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--rev", action="append", required=True, help="NAME=built checkout of lean-native")
    r.add_argument("--out", required=True)
    r.add_argument("--rounds", type=int, default=11)
    r.add_argument("--cpu", type=int, help="pinned core (default: the last one)")
    r.add_argument("--cores", default="one,all")
    r.add_argument("--configs", default="llvm,llvm+kernels,hybrid-experimental")
    r.add_argument("--programs", help="comma-separated subset")
    r.add_argument("--work-dir")
    r.set_defaults(f=cmd_run)
    s = sub.add_parser("report")
    s.add_argument("result")
    s.set_defaults(f=lambda a: print(report(json.loads(Path(a.result).read_text()))))
    c = sub.add_parser("compare")
    c.add_argument("before")
    c.add_argument("after")
    c.add_argument("--before-rev")
    c.add_argument("--after-rev")
    c.add_argument("--pair", action="append", help="BEFORE_CONFIG:AFTER_CONFIG")
    c.add_argument("--threshold", type=float, default=0.02)
    c.set_defaults(f=cmd_compare)
    t = sub.add_parser("self-test")
    t.set_defaults(f=cmd_self_test)
    a = ap.parse_args()
    a.f(a)


if __name__ == "__main__":
    main()
