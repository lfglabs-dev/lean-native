#!/usr/bin/env python3
"""WL-PAR-SUMSQ 64-cell compiler-integrated scaling harness.

Compiles benchmarks/G10Pool.lean through production `lean-native build-exe`
(`--backend=hybrid --enable-dataflow`) and measures the bounded pthread pool
against the sequential reference. Compile time is recorded once, separate
from every execution sample.

Protocol (WL-PAR-SUMSQ):
  sizes   = [1024, 65536, 4194304, 100000000]
  workers = 1..16
  warmup_runs = 1, aa_runs >= 11 (seq vs seq), ab_runs >= 11
  (seq vs par-W, order flipped on odd rounds).

Every run must match
  ((n - 1) * n * (2 * n - 1) // 6) & ((1 << 64) - 1)
and n = 4194304 must equal 6148905895144194048.
work_units = n and error_count = 0.

`--self-test` checks the Python digest, one end-to-end build, seq / par W=2 /
fallback at n = 1024 and n = 4194304, and the mutation-refusal controls.
"""
import argparse
import json
import os
import re
import resource
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

MASK = (1 << 64) - 1
CANON_N = 4194304
CANON_DIGEST = 6148905895144194048
DEFAULT_SIZES = [1024, 65536, 4194304, 100000000]
DEFAULT_WORKERS = list(range(1, 17))
LINE = re.compile(
    r"^digest=(\d+) work_units=(\d+) error_count=(\d+) fallback=(\d+)$"
)


def ground_truth(n):
    if n <= 0:
        return 0
    return ((n - 1) * n * (2 * n - 1) // 6) & MASK


def repo_root():
    return Path(__file__).resolve().parent.parent


def find_driver(explicit):
    if explicit:
        path = Path(explicit)
        if not path.is_file():
            sys.exit("lean-native binary not found: %s" % path)
        return path
    path = repo_root() / ".lake" / "build" / "bin" / "lean-native"
    if path.is_file():
        return path
    # PATH often holds lean-native-core, which has no build-exe. An explicit
    # LEAN_NATIVE_DRIVER still counts; `shutil.which` does not.
    env_driver = os.environ.get("LEAN_NATIVE_DRIVER", "")
    if env_driver and Path(env_driver).is_file():
        return Path(env_driver)
    sys.exit("lean-native binary not found (pass --driver)")


def compile_fixture(driver, src, out_bin):
    receipt = out_bin.with_suffix(".receipt.json")
    argv = [
        str(driver), "build-exe", str(src), "-o", str(out_bin),
        "--backend=hybrid", "--lto=off", "--enable-dataflow",
        "--backend-receipt", str(receipt),
    ]
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env.setdefault("LEAN_NATIVE_TELEMETRY", "off")
    t0 = time.perf_counter()
    proc = subprocess.run(argv, capture_output=True, text=True, env=env)
    compile_ms = int((time.perf_counter() - t0) * 1000)
    if proc.returncode != 0 or not out_bin.is_file():
        detail = (proc.stderr or proc.stdout or "").strip()
        raise SystemExit("build-exe failed (%s): %s" % (proc.returncode, detail[-2000:]))
    return compile_ms


def parse_line(text):
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    if len(lines) != 1:
        raise SystemExit("expected one stdout line, got %r" % text)
    m = LINE.match(lines[0])
    if not m:
        raise SystemExit("unparsed stdout: %r" % lines[0])
    digest, units, err, fb = (int(g) for g in m.groups())
    return {"digest": digest, "work_units": units, "error_count": err, "fallback": fb}


def run_once(binary, mode, n, workers, iters=1):
    argv = [str(binary), mode, str(n), str(workers), str(iters)]
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    t0 = time.perf_counter_ns()
    proc = subprocess.run(argv, capture_output=True, text=True)
    wall = time.perf_counter_ns() - t0
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if proc.returncode != 0:
        raise SystemExit("binary failed (%s): %s" % (
            proc.returncode, (proc.stderr or "").strip()[-500:]))
    row = parse_line(proc.stdout)
    row["wall_time_ns"] = wall
    row["peak_rss_bytes"] = max(0, after.ru_maxrss - before.ru_maxrss) * 1024
    return row


def check_row(row, n, expect_fallback):
    problems = []
    if row["digest"] != ground_truth(n):
        problems.append("digest %s != %s" % (row["digest"], ground_truth(n)))
    if row["work_units"] != n:
        problems.append("work_units %s != %s" % (row["work_units"], n))
    if row["error_count"] != 0:
        problems.append("error_count %s" % row["error_count"])
    if row["fallback"] != (1 if expect_fallback else 0):
        problems.append("fallback %s" % row["fallback"])
    if n == CANON_N and row["digest"] != CANON_DIGEST:
        problems.append("canonical digest mismatch")
    return problems


def permille(num, den):
    if den <= 0:
        return 0
    return (num * 1000) // den


def cell(binary, n, workers, aa_runs, ab_runs, warmup, compile_ms):
    for _ in range(warmup):
        run_once(binary, "seq", n, 1)
        if workers >= 2:
            run_once(binary, "par", n, workers)
    aa, ab = [], []
    for i in range(aa_runs):
        a = run_once(binary, "seq", n, 1)
        b = run_once(binary, "seq", n, 1)
        aa.append([a, b])
    for i in range(ab_runs):
        seq = run_once(binary, "seq", n, 1)
        if workers == 1:
            par = run_once(binary, "seq", n, 1)
            expect_fb = False
        else:
            par = run_once(binary, "par", n, workers)
            expect_fb = False
        pair = [par, seq] if i % 2 else [seq, par]
        ab.append(pair)
        for row, fb in ((seq, False), (par, expect_fb)):
            bad = check_row(row, n, fb)
            if bad:
                raise SystemExit("cell n=%s W=%s: %s" % (n, workers, "; ".join(bad)))
    for a, b in aa:
        for row in (a, b):
            bad = check_row(row, n, False)
            if bad:
                raise SystemExit("AA n=%s: %s" % (n, "; ".join(bad)))
    # Stored pairs are already in run order. Sequential sample is the seq-mode row.
    seq_samples = []
    par_samples = []
    for i, pair in enumerate(ab):
        if i % 2 == 0:
            seq_samples.append(pair[0]["wall_time_ns"])
            par_samples.append(pair[1]["wall_time_ns"])
        else:
            par_samples.append(pair[0]["wall_time_ns"])
            seq_samples.append(pair[1]["wall_time_ns"])
    aa_spread = statistics.median(
        permille(abs(a["wall_time_ns"] - b["wall_time_ns"]), a["wall_time_ns"]) for a, b in aa
    )
    seq_med = statistics.median(seq_samples)
    par_med = statistics.median(par_samples)
    return {
        "n": n,
        "workers": workers,
        "wall_time_ns": par_med,
        "seq_wall_time_ns": seq_med,
        "compile_time_ms": compile_ms,
        "peak_rss_bytes": max(r["peak_rss_bytes"] for pair in aa + ab for r in pair),
        "work_units": n,
        "digest": ground_truth(n),
        "error_count": 0,
        "aa_spread_permille": aa_spread,
        "ab_gain_permille": permille(seq_med - par_med, seq_med),
        "aa_samples": aa,
        "ab_samples": ab,
    }


def fallback_receipt(binary):
    cases = [
        ("fallback", 1024, 2, True),
        ("par", 1024, 0, True),
        ("par", 1024, 65, True),
        ("par", 16, 4, True),
        ("seq", 1024, 1, False),
        ("par", CANON_N, 2, False),
    ]
    rows = []
    for mode, n, w, fb in cases:
        row = run_once(binary, mode, n, w)
        bad = check_row(row, n, fb)
        if bad:
            raise SystemExit("fallback %s n=%s W=%s: %s" % (mode, n, w, "; ".join(bad)))
        rows.append({"mode": mode, "n": n, "workers": w, "expect_fallback": fb, **row})
    return rows


def validate_sample(row, n, expect_fallback):
    return check_row(row, n, expect_fallback)


def self_test(driver, src):
    failures = []

    def check(name, ok, detail):
        print("%s: %s %s" % (name, "PASS" if ok else "FAIL", detail))
        if not ok:
            failures.append(name)

    for n in (0, 1, 1024, 65536, CANON_N, 100000000):
        got = ground_truth(n)
        ok = True
        if n == CANON_N:
            ok = got == CANON_DIGEST
        if n == 0:
            ok = got == 0
        if n == 1:
            ok = got == 0
        check("digest n=%s" % n, ok, str(got))

    with tempfile.TemporaryDirectory(prefix="g10pool-") as tmp:
        out = Path(tmp) / "g10pool"
        compile_ms = compile_fixture(driver, src, out)
        check("compile", out.is_file() and compile_ms >= 0, "%s ms" % compile_ms)
        for n, mode, w, fb in (
            (1024, "seq", 1, False),
            (1024, "par", 2, False),
            (1024, "fallback", 2, True),
            (CANON_N, "seq", 1, False),
            (CANON_N, "par", 2, False),
            (CANON_N, "fallback", 2, True),
        ):
            row = run_once(out, mode, n, w)
            bad = check_row(row, n, fb)
            extra = ""
            if n == CANON_N:
                extra = " canon" if row["digest"] == CANON_DIGEST else " CANON MISMATCH"
            check("run %s n=%s W=%s" % (mode, n, w), not bad, "digest=%s fallback=%s%s" % (
                row["digest"], row["fallback"], extra))
        for mode, n, w in (("par", 1024, 0), ("par", 1024, 65), ("par", 7, 4)):
            row = run_once(out, mode, n, w)
            bad = check_row(row, n, True)
            check("forced-fallback %s n=%s W=%s" % (mode, n, w), not bad,
                  "fallback=%s digest=%s" % (row["fallback"], row["digest"]))

        good = run_once(out, "seq", 1024, 1)
        mutated = dict(good)
        mutated["digest"] = good["digest"] ^ 1
        check("mutated digest refused", bool(validate_sample(mutated, 1024, False)),
              "digest %s" % mutated["digest"])
        erred = dict(good)
        erred["error_count"] = 1
        check("nonzero error_count refused", bool(validate_sample(erred, 1024, False)),
              "error_count=1")
        missing = dict(good)
        missing["fallback"] = 0
        check("missing fallback marker refused", bool(validate_sample(missing, 1024, True)),
              "fallback=0 against expect 1")

    if failures:
        print("SELF-TEST FAILED: %s" % ", ".join(failures))
        return 1
    print("SELF-TEST PASSED")
    return 0


def main():
    ap = argparse.ArgumentParser(description="WL-PAR-SUMSQ 64-cell pool scaling harness")
    ap.add_argument("--driver", default=None)
    ap.add_argument("--sizes", default=",".join(str(s) for s in DEFAULT_SIZES))
    ap.add_argument("--workers", default=",".join(str(w) for w in DEFAULT_WORKERS))
    ap.add_argument("--aa-runs", type=int, default=11)
    ap.add_argument("--ab-runs", type=int, default=11)
    ap.add_argument("--warmup", type=int, default=1)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--out", default="benchmarks/results/WL-PAR-SUMSQ_pool_scaling.json")
    args = ap.parse_args()
    if args.aa_runs < 11 or args.ab_runs < 11:
        if not args.self_test:
            sys.exit("aa_runs and ab_runs must be >= 11")
    src = repo_root() / "benchmarks" / "G10Pool.lean"
    driver = find_driver(args.driver)
    if args.self_test:
        return self_test(driver, src)
    sizes = [int(s) for s in args.sizes.split(",") if s]
    workers = [int(w) for w in args.workers.split(",") if w]
    with tempfile.TemporaryDirectory(prefix="g10pool-") as tmp:
        out = Path(tmp) / "g10pool"
        compile_ms = compile_fixture(driver, src, out)
        cells = [cell(out, n, w, args.aa_runs, args.ab_runs, args.warmup, compile_ms)
                 for n in sizes for w in workers]
        receipt = fallback_receipt(out)
    report = {
        "workload": "WL-PAR-SUMSQ",
        "protocol": {
            "sizes": sizes,
            "workers": workers,
            "warmup_runs": args.warmup,
            "aa_runs": args.aa_runs,
            "ab_runs": args.ab_runs,
            "interleaved": True,
        },
        "compile_time_ms": compile_ms,
        "error_count": 0,
        "cells": cells,
        "fallback_receipt": receipt,
    }
    dest = repo_root() / args.out
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(report, indent=2) + "\n")
    print("cells=%s compile_ms=%s out=%s" % (len(cells), compile_ms, dest))
    return 0


if __name__ == "__main__":
    sys.exit(main())
