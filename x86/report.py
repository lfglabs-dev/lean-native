"""Turns build manifests and timed samples into results.json and REPORT.md (called by `perf.py WORK report OUT`)."""
import json, math, os, platform, statistics, subprocess
from pathlib import Path

import perf

E_ORD = ["C18-v1", "C18-v2", "C23-v1", "C23-v2"]
LIMIT99 = 1 / 0.99
GROWTH = (1.8, 2.2)        # accepted time factor per doubling of the timed work
MIN_CALL_S = 100e-9        # native-benchmarks: E's timed call, 5 times an empty timed interval
MIN_PROCESS_S = 3e-3       # ordinary: E's process, 10 times an empty process
MAIN_NOW = "aeff7292"
OTHER_ALGORITHMS = ("The expert C uses other algorithms and data layouts than the Lean programs (in native-benchmarks as the "
                    "split under its table shows; among the ordinary programs at least in `bit_count`, `knapsack` and "
                    "`state_monad`), so a ratio against it measures more than the compiler.")
# (new, old, title)
PAIRS = [
    ("C1", "d918", "C (LLVM only) against d918b012 as it defaults (LTO off)"),
    ("C1", "d918-thin", "C (LLVM only) against d918b012 with --lto=thin"),
    ("C1", "r8954", "C (LLVM only) against 8954f5bd as it defaults (LTO off)"),
    ("C1", "r8954-thin", "C (LLVM only) against 8954f5bd with --lto=thin"),
    ("C1-ltooff", "d918", "C (LLVM only, LTO off) against d918b012 (LTO off)"),
    ("C1-ltooff", "r8954", "C (LLVM only, LTO off) against 8954f5bd (LTO off)"),
    ("C2", "C1", "Kernel gain: C hybrid against C LLVM only"),
    ("C2-ltooff", "C1-ltooff", "Kernel gain with --lto=off"),
    ("C1-ltooff", "C1", "--lto=off against ThinLTO (C, LLVM only)"),
    ("C1-cpunative", "C1", "--cpu=native against the default CPU level (C, LLVM only)"),
    ("D1", "C1", "D against C (LLVM only)"),
    ("D2", "C2", "D against C (hybrid)"),
]


def median_ci(xs, level=0.95):
    s, n = sorted(xs), len(xs)
    k, cdf = 0, 0.0
    for i in range(n // 2):
        cdf += math.comb(n, i) / 2 ** n
        if 1 - 2 * cdf >= level:
            k = i
    return statistics.median(s), s[k], s[n - 1 - k]


def geomean(xs):
    return math.exp(sum(map(math.log, xs)) / len(xs))


class Cell:
    def __init__(self, w, p, cell, done, info):
        self.key, self.suite, self.cell, self.info, self.done = p["key"], p["suite"], cell, info, done
        self.name = p["key"] if p["suite"] == "ordinary" else f"{p['key']}/{cell}"
        self.metric = "wall" if p["suite"] == "ordinary" else "kernel"
        d = w.times / f"{p['key']}.{cell}"
        self.data = {}  # timed entry -> {round: sample}, round 0 excluded
        for f in sorted(d.glob("*.L*.json")):
            j = json.loads(f.read_text())
            for s in j["samples"]:
                if s["round"]:
                    self.data.setdefault(j["variant"], {})[s["round"]] = {**s, "layout": j["layout"]}
        self.alias = {v: k for k, names in done["groups"].items() for v in names}
        self.alias["AA"] = "AA"
        if "C1-dataflow" in info["variants"] and "C1-dataflow" not in self.alias and \
                info["variants"]["C1-dataflow"].get("ll_sha") == info["variants"]["C1"].get("ll_sha"):
            self.alias["C1-dataflow"] = self.alias.get("C1")
        cands = E_ORD if p["suite"] == "ordinary" else ["expert"]
        cands = [c for c in cands if c in self.alias]
        self.E = min(cands, key=lambda c: self.med(c, self.metric)) if cands else None

    def has(self, v):
        return self.alias.get(v) in self.data

    def samples(self, v):
        return self.data[self.alias[v]]

    def med(self, v, metric):
        return statistics.median(s[metric] for s in self.samples(v).values())

    def ratios(self, a, b, metric=None):
        """Per-round a/b."""
        metric = metric or self.metric
        x, y = self.samples(a), self.samples(b)
        return {r: max(x[r][metric], 1e-9) / max(y[r][metric], 1e-9) for r in x}

    def compare(self, a, b, metric=None):
        rs = self.ratios(a, b, metric)
        m, lo, hi = median_ci(list(rs.values()))
        by_layout = {}
        for r, v in rs.items():
            by_layout.setdefault(self.samples(a)[r]["layout"], []).append(v)
        per = [statistics.median(v) for v in by_layout.values()]
        return {"ratio": m, "lo": lo, "hi": hi, "layout_min": min(per), "layout_max": max(per),
                "layouts_above_1": sum(v > 1 for v in per), "layouts": len(per),
                "same_binary": self.alias[a] == self.alias[b]}

    def spread(self, v):
        by = {}
        for s in self.samples(v).values():
            by.setdefault(s["layout"], []).append(s[self.metric])
        per = [statistics.median(x) for x in by.values()]
        return max(per) / min(per)


def verdict(c):
    """'slower', 'faster', 'not proven slower/faster' or 'same' for new/old time ratio c."""
    if c["same_binary"]:
        return "same binary"
    r = c["ratio"]
    if abs(r - 1) < 0.02:
        return "same"
    side = "slower" if r > 1 else "faster"
    agree = c["layouts_above_1"] if r > 1 else c["layouts"] - c["layouts_above_1"]
    excludes = c["lo"] > 1 if r > 1 else c["hi"] < 1
    if excludes and (agree == c["layouts"] or abs(r - 1) >= 0.10 and agree >= c["layouts"] - 1):
        return side
    return "not proven " + side


def fmt(c):
    return "-" if c is None else f"{c['ratio']:.3f} [{c['lo']:.3f}, {c['hi']:.3f}]"


def per_round_geomean(cells, a, b, metric=None):
    cells = [c for c in cells if c.has(a) and b(c) and c.has(b(c))]
    if not cells:
        return None
    tables = [c.ratios(a, b(c), metric) for c in cells]
    rounds = sorted(set.intersection(*[set(t) for t in tables]))
    m, lo, hi = median_ci([geomean([t[r] for t in tables]) for r in rounds])
    return {"ratio": m, "lo": lo, "hi": hi, "n": len(cells)}


def check_cell(c, root):
    """Whether E and C1 take twice as long for twice the work, and E is long enough to measure."""
    f = root / "scale" / f"{c.key}.{c.cell}.json"
    if not c.E or not f.exists():
        return {"ok": False, "why": ["no expert C" if not c.E else "growth not checked (run the scale step)"]}
    j = json.loads(f.read_text())
    res, why = {"runs": j["runs"], "many": j.get("many"), "args": j["args"]}, []
    for role, v in (("E", j["E"]), ("C1", "C1")):
        if v not in j["runs"]:
            why.append(f"{role} not checked")
            continue
        t = [statistics.median(j["runs"][v][k]) for k in "124"]
        r = res[role] = {"t_s": t, "x2": t[1] / t[0], "x4": t[2] / t[1], "exponent": math.log2(t[2] / t[0]) / 2}
        if not GROWTH[0] <= 2 ** r["exponent"] <= GROWTH[1]:
            why.append(f"{role}'s time is multiplied by {r['x2']:.2f} and then {r['x4']:.2f} when the work is doubled twice")
    if c.suite == "nb":
        per = c.med(c.E, "kernel") / (int(c.done["args"][1]) - 1)
        if per < MIN_CALL_S:
            why.append(f"E's timed call is {per * 1e9:.0f} ns, under the {MIN_CALL_S * 1e9:.0f} ns bound")
    elif c.med(c.E, "wall") < MIN_PROCESS_S:
        why.append(f"E's process takes {c.med(c.E, 'wall') * 1000:.1f} ms, under the {MIN_PROCESS_S * 1000:.0f} ms bound")
    res["ok"], res["why"] = not why, why
    return res


def published(w):
    """native-benchmarks' own single-core small-input figures in microseconds (first machine in its RESULTS.md)."""
    lines = (w.nb / "RESULTS.md").read_text().splitlines()
    i = next(i for i, x in enumerate(lines) if x.startswith("### Small inputs, 1 core"))
    head, out = None, {}
    for x in lines[i + 1:]:
        if x.startswith("#"):
            break
        if x.startswith("|"):
            row = [y.strip() for y in x.strip("|").split("|")]
            if head is None:
                head = row
            elif not x.startswith("|:"):
                out[row[0]] = dict(zip(head[2:], row[2:]))
    return out


def split_table(w, cells, checks):
    """naive C / expert C / lean-native per program; goes under the native-benchmarks table against expert C."""
    def num(x):
        try:
            return float(x.replace(",", "").rstrip("x"))
        except (ValueError, AttributeError):
            return None

    pub = published(w)
    rows, part = [], []
    for c in cells:
        f = w.root / "scale" / f"naive.{c.key}.json"
        if c.suite != "nb" or c.cell != "small" or not c.E or not f.exists():
            continue
        name = c.key[3:]
        calls = int(c.done["args"][1]) - 1
        e, c1 = c.med(c.E, "kernel") / calls, c.med("C1", "kernel") / calls
        n = {k: statistics.median(v) for k, v in json.loads(f.read_text())["per_call_s"].items()}
        p = pub.get(name, {})
        ex = num(p.get("expert C"))
        llvm, special = num(p.get("LLVM only / expert")), num(p.get("special kernels (prototype)"))
        mark = "" if checks[c.name]["ok"] else " (left out of means)"
        rows.append(f"| {name}{mark} | {n['naive_c'] * 1e6:.1f} | {e * 1e6:.3f} | {c1 * 1e6:.1f} | "
                    f"{n['naive_c'] / n['expert']:,.1f} | {n['C1'] / n['naive_c']:.2f} | {c1 / e:,.1f} | "
                    f"{'-' if not llvm else format(llvm, ',.1f')} | "
                    f"{'-' if not (special and ex) else format(special / ex, ',.2f')} |")
        if checks[c.name]["ok"]:
            part.append((n["naive_c"] / n["expert"], n["C1"] / n["naive_c"]))
    if not rows:
        return []
    L = ["#### The split: naive C, expert C, lean-native (small size)", "",
         "Time per call in microseconds. `naive C` is the suite's `naive.c`, the naive algorithm written in C (clang, one "
         "function order, 7 alternating runs). `lean-native` is main with `--no-kernel` (C1). lean-native / expert = "
         "(naive / expert) x (lean-native / naive) up to measurement noise. The two `published` columns are the suite's own "
         "figures from its x86-64 machine (lean.ci), against the same expert C.", "",
         "| program (small) | naive C | expert C | lean-native | naive C / expert | lean-native / naive C | lean-native / expert | published LLVM only / expert | published special kernels / expert |",
         "|---|---:|---:|---:|---:|---:|---:|---:|---:|", *rows, ""]
    if part:
        L += [f"Geometric means over the {len(part)} programs that pass the check: naive C / expert "
              f"{geomean([a for a, _ in part]):.1f} (algorithm and hand-written C), lean-native / naive C "
              f"{geomean([b for _, b in part]):.2f} (the compiler on the same algorithm). {OTHER_ALGORITHMS}", ""]
    return L


def scale_section(w, cells, checks):
    over = json.loads((w.root / "scale" / "overhead.json").read_text())
    L = ["## The large ratios against the expert C: cause and check", "",
         "**Cause: the expert C uses a different algorithm and data layout from the program Lean compiles.** "
         "Examples: `divisor_sum` factorizes n (trial division, then Pollard's rho) where the Lean program divides by "
         "every number up to n; `walsh_hadamard` uses butterflies (n log n) where it sums n terms for each of n outputs; "
         "`max_subarray` makes one SIMD pass where it tries every start; `life` packs one cell per bit where it stores a "
         "byte per cell. native-benchmarks publishes factors of the same size for lean-native LLVM only against its expert "
         "C. Its factors of about 1 to 3 are in the column `special kernels (prototype)`, a lean-native branch that is not "
         "among the revisions compared here.", "",
         "The three other explanations were tested and do not hold: the expert C does more work when asked for more (table "
         "below); E and C1 get the same arguments; and the native-benchmarks times are not process times but the program's "
         "own clock readings around each call, summed over the calls after the first and divided by their number, which "
         "is that suite's method (8 calls at small sizes, 3 at large ones, the same rule for Lean and C, a volatile "
         "function pointer in C so that no call can be dropped).", "",
         "The split per program into naive C, expert C and lean-native is under the native-benchmarks table of the "
         "geometric means.", ""]
    L += ["### Check: twice the work, twice the time", "",
          "E and C1 were run with 1, 2 and 4 times the timed work at the same input size (native-benchmarks: 1x, 2x, 4x "
          "the timed calls; ordinary: 1x, 2x, 4x the repetition argument, which also leaves any one-time setup in place). "
          "7 alternating runs each (3 when a set of six takes over 20 s), function order 0.", "",
          f"A cell passes when, for both E and C1, the average factor per doubling is {GROWTH[0]} to {GROWTH[1]} (exponent "
          f"{math.log2(GROWTH[0]):.2f} to {math.log2(GROWTH[1]):.2f}; 1.00 is proportional), and E is at or above the "
          "lower bound. This rule was fixed after seeing the data.", "",
          f"**Lower bound per cell:** native-benchmarks, {MIN_CALL_S * 1e9:.0f} ns for one timed call of E (an empty timed "
          f"interval measures {over['empty_call_s'] * 1e9:.0f} ns here); ordinary, {MIN_PROCESS_S * 1000:.0f} ms for the "
          f"process of E (an empty process takes {over['empty_process_s'] * 1000:.2f} ms). The clock is still inside each "
          "timed call, so just above the bound E reads up to 20 % high and the ratio against E reads low.", ""]
    bad = [(n, k) for n, k in checks.items() if not k["ok"]]
    L += [f"**{len(checks) - len(bad)} of {len(checks)} cells pass.** Left out of every geometric mean and count:", ""]
    L += [f"- `{n}`: {'; '.join(k['why'])}." for n, k in bad] or ["- none"]
    wob = []
    for n, k in checks.items():
        for role in ("E", "C1"):
            if k["ok"] and role in k and not all(GROWTH[0] <= k[role][x] <= GROWTH[1] for x in ("x2", "x4")):
                wob.append(f"`{n}` {role} {k[role]['x2']:.2f} then {k[role]['x4']:.2f}")
    if wob:
        L += ["", "Cells that pass on the average although one of the two doublings is outside the range: "
              + "; ".join(wob) + "."]
    many = checks.get("nb_divisor_sum/small", {})
    if many.get("many") and "E" in many:
        L += ["", f"`divisor_sum` small: E takes {many['E']['t_s'][0] / 7 * 1e9:.0f} ns per call over 7 timed calls and "
              f"{many['many']['per_call_s'] * 1e9:.0f} ns over {many['many']['calls']:,} calls (each call has another n). "
              "With so few calls the suite's method measures a processor that is still warming up and a clock reading of "
              "comparable size. With the lower figure the ratio would be larger, not smaller."]
    L += ["", "Times are those of one whole run's timed work at 1x (native-benchmarks: sum of the timed calls; ordinary: "
          "the process).", "",
          "| cell | E at 1x, ms | E 2x/1x | E 4x/2x | E exponent | C1 2x/1x | C1 4x/2x | C1 exponent | passes |",
          "|---|---:|---:|---:|---:|---:|---:|---:|---|"]
    for n, k in checks.items():
        if "E" in k and "C1" in k:
            e, c1 = k["E"], k["C1"]
            L.append(f"| {n} | {e['t_s'][0] * 1000:.4f} | {e['x2']:.2f} | {e['x4']:.2f} | {e['exponent']:.2f} | "
                     f"{c1['x2']:.2f} | {c1['x4']:.2f} | {c1['exponent']:.2f} | {'yes' if k['ok'] else '**no**'} |")
    return L + [""]


def host():
    info = {"arch": platform.machine(), "kernel": platform.release(), "logical_cpus": os.cpu_count()}
    lines = subprocess.run(["lscpu"], capture_output=True, text=True).stdout.splitlines()
    for key in ("Model name", "CPU family", "Model", "Stepping", "Hypervisor vendor", "Flags"):
        for line in lines:
            if line.startswith(key + ":"):
                info[key] = line.split(":", 1)[1].strip()
                break
    return info


def version(cmd):
    return subprocess.run(cmd, capture_output=True, text=True).stdout.splitlines()[0]


def main(w, out):
    out.mkdir(parents=True, exist_ok=True)
    progs = perf.programs(w, [])
    cells, missing, wrong, failed, infos = [], [], [], [], {}
    for p in progs:
        mf = w.build / p["key"] / "manifest.json"
        if not mf.exists():
            missing.append(f"{p['key']}: not built yet")
            continue
        info = infos[p["key"]] = json.loads(mf.read_text())
        for v, r in info["variants"].items():
            if "wrong" in r:
                wrong.append((p["key"], v, r["wrong"]))
            if "error" in r:
                failed.append((p["key"], v, r["error"]))
        if "error" in info["variants"]["stock"]:
            continue
        for cell in p["cells"]:
            f = w.times / f"{p['key']}.{cell}" / "done.json"
            if f.exists():
                cells.append(Cell(w, p, cell, json.loads(f.read_text()), info))
            else:
                missing.append(f"{p['key']}/{cell}: not timed")
    timed = {c.key for c in cells}
    suites = [s for s in ("ordinary", "nb") if any(c.suite == s for c in cells)]
    names = {"ordinary": "ordinary programs", "nb": "native-benchmarks"}
    order = ["E", "stock", "d918", "d918-thin", "r8954", "r8954-thin", "C1", "C1-ltooff", "C1-cpunative", "C1-dataflow",
             "C2", "C2-ltooff", "C2-cpunative", "D1", "D1-ltooff", "D1-cpunative", "D2", "D2-ltooff", "D2-cpunative",
             "C18-v1", "C18-v2", "C23-v1", "C23-v2", "C18-loop", "C23-loop", "expert", "AA"]
    result = {"host": host(), "commits": perf.COMMITS, "native_benchmarks": perf.NB_COMMIT,
              "clang": {"lean_bundled": version([str(w.tc / "bin/clang"), "--version"]),
                        "system": version(["/usr/bin/clang", "--version"]),
                        "expert": version([str(perf.llvm23(w) / "bin/clang"), "--version"])},
              "flags": {"variants": {k: {"revision": r, "args": ["--backend=hybrid", *a]} for k, (r, a) in perf.LN.items()},
                        "stock": "lean -c, leanc -O3 -DNDEBUG",
                        "C ordinary": f"-O3 {perf.NATIVE} -flto (+ -ffp-contract=off for kmeans); C18 system clang, C23 official LLVM {perf.LLVM_VERSION}",
                        "expert native-benchmarks": f"LLVM {perf.LLVM_VERSION} clang -O3 {perf.NATIVE} -pthread -lm"},
              "rounds": sorted({c.done["rounds"] for c in cells}), "pinned_cpu": sorted({c.done["cpu"] for c in cells}),
              "layouts": perf.SEEDS, "missing": missing, "cells": {}}

    checks = {c.name: check_cell(c, w.root) for c in cells}
    result["check"] = {"growth_per_doubling": GROWTH, "min_call_s": MIN_CALL_S, "min_process_s": MIN_PROCESS_S,
                       "cells": checks}
    result["main_now_not_measured"] = MAIN_NOW
    result["geomeans_against_expert_c_note"] = OTHER_ALGORITHMS
    result["left_out_by_choice"] = {"programs_or_cells": perf.SKIP, "variants": perf.SKIP_VARIANTS}
    aa = []
    for c in cells:
        entry = {"metric": c.metric, "args": c.done["args"], "E": c.E, "groups": c.done["groups"], "variants": {},
                 "load": c.done["load"]}
        for v in order[1:]:
            if not c.has(v):
                continue
            s = c.samples(v)
            entry["variants"][v] = {
                "median_s": {m: c.med(v, m) for m in ("wall", "user", "sys", "kernel") if m in next(iter(s.values()))},
                "vs_E": c.compare(v, c.E) if c.E else None,
                "vs_stock": c.compare(v, "stock"),
                "user_vs_E": c.compare(v, c.E, "user") if c.E else None,
                "wall_vs_E": c.compare(v, c.E, "wall") if c.E else None,
                "layout_spread": c.spread(v),
                "samples_s": [round(s[r][c.metric], 7) for r in sorted(s)],
                "user_s": [round(s[r]["user"], 6) for r in sorted(s)],
                "wall_s": [round(s[r]["wall"], 6) for r in sorted(s)],
                "steal_ticks": sum(x["steal"] for x in s.values()),
                "preemptions": sum(x["nivcsw"] for x in s.values())}
        result["cells"][c.name] = entry
        aa.append((c.name, {**c.compare("AA", "C1" if c.has("C1") else "stock"), "same_binary": False}))

    L = ["# lean-native cumulative performance report", ""]
    where = "one shared VM" if "Hypervisor vendor" in host() else "one machine"
    L += [f"**Author timings, {where}, commit {perf.COMMITS['main'][:8]}, not today's main** ({MAIN_NOW} was not measured). "
          "They are not independent results.", ""]
    if perf.SKIP or perf.SKIP_VARIANTS:
        L += [f"**Shortened run.** Left out by choice: programs or cells {', '.join(perf.SKIP) or 'none'}; variants "
              f"{', '.join(perf.SKIP_VARIANTS) or 'none'}.", ""]
    if missing:
        L += [f"**Partial run.** Not included: {len(missing)} items ({'; '.join(missing[:6])}{' ...' if len(missing) > 6 else ''}).", ""]

    h = result["host"]
    feats = [f for f in h.get("Flags", h.get("Features", "")).split()
             if f.startswith(("avx", "sse4", "bmi", "fma", "popcnt", "asimd", "sve", "atomics"))]
    loads = [float(str(x).split()[0] if isinstance(x, str) else x[0]) for c in cells for x in [c.done["load"]] if x]
    L += ["## Method", "",
          f"- Machine: {h.get('Model name')} ({h['arch']}, family {h.get('CPU family', '-')}, model {h.get('Model', '-')}), "
          f"{h['logical_cpus']} logical CPUs, hypervisor {h.get('Hypervisor vendor', 'none reported')}, Linux {h['kernel']}.",
          f"- CPU features (full list in results.json): {', '.join(feats)}.",
          "- Commits: " + ", ".join(f"{k} `{v}`" for k, v in perf.COMMITS.items()) + f", native-benchmarks `{perf.NB_COMMIT}`.",
          "- Compilers: Lean 4.37.1 (" + result["clang"]["lean_bundled"].split(" (")[0] + " bundled); system "
          + result["clang"]["system"] + "; " + result["clang"]["expert"].split(" (")[0] + " (official release).",
          "- Flags: every lean-native build is `--backend=hybrid` plus the variant's options (LLVM only = `--no-kernel`); "
          f"stock is `{result['flags']['stock']}`; ordinary C is `{result['flags']['C ordinary']}`; "
          f"native-benchmarks C is `{result['flags']['expert native-benchmarks']}`. `LEAN_NATIVE_TELEMETRY=off`.",
          "- Function order: in a private copy of the toolchain `ld.lld` is a wrapper that does the normal link and then "
          f"one more per seed ({len(perf.SEEDS)} seeds) with `--shuffle-sections=.text*=SEED`; code is built with "
          "`-ffunction-sections`. C builds go through the same wrapper. Each round uses the next order.",
          f"- Timing: one pinned core (CPU {', '.join(map(str, result['pinned_cpu']))}), variants alternate within a round; "
          f"{' or '.join(map(str, result['rounds']))} rounds per cell (11 where 16 would pass 20 minutes), after one warm-up round."
          + (f" 1-minute load when cells finished: {min(loads):.2f} to {max(loads):.2f}." if loads else ""),
          f"- main has since moved to `{MAIN_NOW}` (#502, #505, #506; no speed change expected). It was not measured: "
          "every figure for main here is 673e96b9.",
          ""]

    L += ["## Answers", ""]
    if wrong:
        L += ["**Binaries that print something else than stock Lean:**", ""]
        L += [f"- {p} {v}: args {b[0]['args']}, layout {b[0]['layout']}, expected {b[0]['expected']}, got {b[0]['got']}"
              for p, v, b in wrong]
    else:
        L += [f"Every binary built and checked printed what stock Lean printed, at every checked size and in all 8 orders "
              f"({len(infos)} programs)."]
    nbk = [i for i in infos.values() if i["suite"] == "nb"]
    nbfail = [k for k, i in infos.items() if i["suite"] == "nb" and any("error" in r for r in i["variants"].values())]
    if nbk and not nbfail:
        L += ["", f"All {len(nbk)} programs of native-benchmarks build from unchanged source in every variant; none had to be left out."]
    L += [""]
    off = [(k, i["variants"]["expert"]["offgrid"]) for k, i in infos.items() if "offgrid" in i["variants"].get("expert", {})]
    if off:
        L += ["**The expert C of native-benchmarks disagrees with stock Lean outside the suite's sizes** (this is that C, not "
              "lean-native; at every measured size it agrees, so it is still used as E). Smallest checked example of each:", ""]
        for k, xs in off:
            x = xs[0]
            how = f"prints {' '.join(x['got'][1])}" if x["got"][0] == 0 else f"exits with status {x['got'][0]}"
            L.append(f"- {k} `{' '.join(x['args'])}`: stock prints {' '.join(x['expected'][1])}, the expert C {how}.")
        L += [""]
    if failed:
        L += ["Did not build:", ""] + [f"- {p} {v}: `{e.strip().splitlines()[-1][:200]}`" for p, v, e in failed] + [""]

    if (w.root / "scale" / "overhead.json").exists():
        L += scale_section(w, cells, checks)

    L += ["## Variants", "",
          "| name | meaning |", "|---|---|",
          "| E | fastest expert C of the cell (by median) |", "| stock | stock Lean 4.37.1, `leanc -O3` (the A reference) |",
          "| d918, r8954 | B: d918b012 and 8954f5bd, LLVM, their default link (LTO off); `-thin` = `--lto=thin` |",
          "| C1 | main 673e96b9, `--no-kernel`, ThinLTO (default) |", "| C2 | main, hybrid with proved kernels (default build) |",
          "| D1, D2 | feat/eligibility f37749a1, same two configurations |",
          "| -ltooff, -cpunative | `--lto=off`, `--cpu=native` |", "| AA | the C1 binary run a second time |", "",
          "All ratios are time over time: **above 1 is slower**. Ordinary programs: wall time of the process. "
          "native-benchmarks: the time the program itself measures around the computation, as that suite does. "
          "User CPU and wall ratios of every cell are in results.json. Intervals are 95 % order-statistic intervals of the "
          "median of per-round ratios.", ""]

    L += ["Link difference between revisions: d918b012 and 8954f5bd executables load Lean's runtime from the shared "
          "`libleanshared.so`; stock Lean and main link it statically. This is part of what B against C measures, it makes "
          "B's executables far smaller, and the function order of B does not move the runtime's functions.", ""]

    L += ["## Noise (A/A)", ""]
    if aa:
        dev = [abs(c["ratio"] - 1) for _, c in aa]
        over = [f"{n} {fmt(c)}" for n, c in aa if abs(c["ratio"] - 1) > 0.03]
        steal_total = sum(x["steal"] for c in cells for v in c.data.values() for x in v.values())
        wall_total = sum(x["wall"] for c in cells for v in c.data.values() for x in v.values())
        L += [f"Same binary twice, per cell: median |ratio-1| {statistics.median(dev):.2%}, largest {max(dev):.2%}; "
              f"{len(over)} of {len(aa)} cells above 3 %.",
              f"Steal time on the pinned core during timed runs: {steal_total / os.sysconf('SC_CLK_TCK'):.2f} s "
              f"of {wall_total:.0f} s. No timed round was dropped; round 0 of each cell is a warm-up and is not used.", ""]
        if over:
            L += ["Cells above 3 % (in these, only differences well above the A/A figure mean anything): " + "; ".join(over), ""]

    L += ["## Geometric means", "",
          "Per round the geometric mean over the cells, then median and interval over rounds. Only cells that pass the "
          "check (twice the work, twice the time, and long enough) are averaged; **the pass rule was fixed after seeing "
          "the data**.", ""]
    for s in suites:
        total = sum(c.suite == s for c in cells)
        sel = [c for c in cells if c.suite == s and checks[c.name]["ok"]]
        out_of = [c.name for c in cells if c.suite == s and not checks[c.name]["ok"]]
        L += [f"### {names[s]} ({len(sel)} of {total} cells)", "", OTHER_ALGORITHMS, "",
              "| variant | time / E | time / stock | cells with whole interval >= 99 % of E | cells |", "|---|---|---|---:|---:|"]
        for v in order[1:]:
            have = [c for c in sel if c.has(v) and c.E]
            if not have or v.startswith(("C18", "C23")) or v == "expert":
                continue
            e = per_round_geomean(have, v, lambda c: c.E)
            a = per_round_geomean(have, v, lambda c: "stock")
            n99 = sum(c.compare(v, c.E)["hi"] <= LIMIT99 for c in have)
            result.setdefault("geomeans", {}).setdefault(s, {})[v] = {"vs_E": e, "vs_stock": a, "at_99": n99, "n": len(have)}
            L.append(f"| {v} | {fmt(e)} | {fmt(a)} | {n99} | {len(have)} |")
        L += [""]
        if s == "nb" and (w.root / "scale" / "overhead.json").exists():
            L += split_table(w, cells, checks)
        if out_of:
            L += [f"Left out, failed the check above: {', '.join(out_of)}.", ""]
        L += ["General gains and kernel gains (new time / old time):", "",
              "| comparison | geometric mean | cells faster | cells slower | not proven | same |", "|---|---|---:|---:|---:|---:|"]
        for new, old, title in PAIRS:
            have = [c for c in sel if c.has(new) and c.has(old)]
            if not have:
                continue
            g = per_round_geomean(have, new, lambda c: old)
            vs = [verdict(c.compare(new, old)) for c in have]
            result.setdefault("pair_geomeans", {}).setdefault(s, {})[f"{new}/{old}"] = g
            L.append(f"| {title} | {fmt(g)} | {vs.count('faster')} | {vs.count('slower')} | "
                     f"{sum(x.startswith('not proven') for x in vs)} | {sum(x.startswith('same') for x in vs)} |")
        L += [""]
        if s == "ordinary":
            for label, flag in (("open", False), ("held out", True)):
                held = {p["key"] for p in progs if p["suite"] == "ordinary" and p["held_out"] == flag}
                part = [c for c in sel if c.key in held]
                if part:
                    bits = [f"{v} {fmt(per_round_geomean(part, v, lambda c: c.E))}" for v in ("stock", "C1", "C2")]
                    L += [f"{label} ({len(part)}): time / E: " + ", ".join(bits) + " (the expert C uses other algorithms, see above)", ""]

    L += ["## Regressions", "",
          "A regression is proven when the interval excludes 1 and all 8 function orders agree (7 are enough from 10 % on). "
          "Differences under 2 % are not listed. With this many comparisons at 95 %, a few false entries are expected.", ""]
    comparisons = [(a, b, t) for a, b, t in PAIRS if b in ("d918", "d918-thin", "r8954", "r8954-thin", "C1", "C2")
              and a not in ("C1-ltooff", "C1-cpunative") or (a, b) in (("C1-ltooff", "d918"), ("C1-ltooff", "r8954"))]
    comparisons += [(v, "stock", f"{v} slower than stock Lean") for v in order[2:]
               if v.startswith(("d918", "r8954", "C1", "C2-", "C2", "D"))]
    result["regressions"] = []
    for new, old, title in comparisons:
        rows = []
        for c in cells:
            if c.has(new) and c.has(old):
                cmp = c.compare(new, old)
                v = verdict(cmp)
                if v.endswith("slower"):
                    rows.append((v != "slower", -cmp["ratio"], c.name, v, cmp))
        if rows:
            L += [f"### {title}", "", "| cell | new/old | across the 8 orders | verdict |", "|---|---|---|---|"]
            for _, _, name, v, cmp in sorted(rows, key=lambda r: r[:3]):
                L.append(f"| {name} | {fmt(cmp)} | {cmp['layout_min']:.3f} to {cmp['layout_max']:.3f} | {v} |")
                result["regressions"].append({"comparison": f"{new}/{old}", "cell": name, "verdict": v, **cmp})
            L += [""]
    if not result["regressions"]:
        L += ["None found.", ""]

    L += ["## C against D", ""]
    for d, c in (("D1", "C1"), ("D2", "C2"), ("D1-ltooff", "C1-ltooff"), ("D2-ltooff", "C2-ltooff"),
                 ("D1-cpunative", "C1-cpunative"), ("D2-cpunative", "C2-cpunative")):
        pairs = [(k, i["variants"][d], i["variants"][c]) for k, i in infos.items()
                 if "sha" in i["variants"].get(d, {}) and "sha" in i["variants"].get(c, {})]
        ll = [k for k, x, y in pairs if x.get("ll_sha") != y.get("ll_sha")]
        exe = [k for k, x, y in pairs if x["sha"] != y["sha"]]
        if not pairs:
            L.append(f"- {d} vs {c}: not built in this run.")
            continue
        L.append(f"- {d} vs {c}: {len(pairs)} programs; LLVM text differs in {len(ll)}{' (' + ', '.join(ll) + ')' if ll else ''}; "
                 f"executable differs in {len(exe)}{' (' + ', '.join(exe) + ')' if exe else ''}.")
        result.setdefault("c_vs_d", {})[d] = {"programs": len(pairs), "ll_differs": ll, "exe_differs": exe}
    L += ["", "Identical executables are timed once and share the figures.", ""]
    kern = sorted(k for k, i in infos.items() if i["variants"].get("C2", {}).get("sha") != i["variants"].get("C1", {}).get("sha"))
    result["kernel_programs"] = kern
    L += [f"Programs where the hybrid build differs from LLVM only: {', '.join(kern) if kern else 'none'}.", ""]
    df = sorted(k for k, i in infos.items() if "C1-dataflow" in i["variants"]
                and i["variants"]["C1-dataflow"].get("ll_sha") != i["variants"]["C1"].get("ll_sha"))
    if "C1-dataflow" not in perf.SKIP_VARIANTS:
        L += [f"native-benchmarks passes `--enable-dataflow` for its LLVM-only lane; it changes the LLVM text in: "
          f"{', '.join(df) if df else 'no program'}.", ""]

    L += ["## Build time and size (24 ordinary programs)", "",
          "| variant | build wall s (sum of medians) | build CPU s | executable bytes (sum) | stripped | programs |",
          "|---|---:|---:|---:|---:|---:|"]
    bt = {}
    for f in sorted((w.root / "buildtime").glob("*.json")):
        j = json.loads(f.read_text())
        if "error" not in j["reps"][0]:
            bt.setdefault(j["variant"], {})[j["program"]] = {
                m: statistics.median(r[m] for r in j["reps"]) for m in ("wall", "cpu")}
    result["build"] = {}
    ordk = [k for k, i in infos.items() if i["suite"] == "ordinary"]
    for v in ("stock", "d918", "d918-thin", "r8954", "r8954-thin", "C1", "C2", "D1", "D2"):
        ks = [k for k in ordk if "size" in infos[k]["variants"].get(v, {})]
        if not ks:
            continue
        t = bt.get(v, {})
        row = {"size": sum(infos[k]["variants"][v]["size"] for k in ks),
               "stripped": sum(infos[k]["variants"][v]["stripped_size"] for k in ks), "programs": len(ks),
               "wall": sum(x["wall"] for x in t.values()) if len(t) == len(ks) else None,
               "cpu": sum(x["cpu"] for x in t.values()) if len(t) == len(ks) else None, "by_program": t}
        result["build"][v] = row
        L.append(f"| {v} | {'-' if row['wall'] is None else format(row['wall'], '.1f')} | "
                 f"{'-' if row['cpu'] is None else format(row['cpu'], '.1f')} | {row['size']} | {row['stripped']} | {len(ks)} |")
    L += ["", "Built with the unmodified toolchain, one at a time, median of 3, not pinned. Sizes are of those executables "
          "(they differ from the timed ones only by the function order).", ""]

    L += ["## What these figures do not show", "",
          "- They are author timings. Nobody independent has reproduced them.",
          f"- One {platform.machine()} machine; on a shared virtual machine the host can change clocks and caches without showing steal time.",
          "- One pinned core. Nothing about parallel speed-up, memory use, or larger inputs.",
          "- 8 function orders sample placement; they do not cover data layout, stack or environment effects.",
          "- The timed binaries are built with `-ffunction-sections` and a shuffled `.text`, so that order can be varied. "
          "Lean's precompiled runtime is shuffled too where it is linked statically; a shared `libleanshared` is not.",
          "- Speed says nothing about whether the proofs cover a program; kernel installs are as the build receipt says.",
          f"- native-benchmarks' expert C is built with the official LLVM 23.1.5 release it pins on lean.ci, with {perf.NATIVE}.",
          ""]

    L += ["## Per program", "",
          "`spread` is the slowest function order over the fastest (each from the rounds that used it). "
          "`= X` means the same executable as X.", ""]
    for c in cells:
        L += [f"### {c.name} (args {' '.join(c.done['args'])}; E = {c.E})", "",
              "| variant | median ms | user ms | wall ms | time / E | time / stock | spread |", "|---|---:|---:|---:|---|---|---:|"]
        ok = checks[c.name]["ok"]
        if not ok:
            L[-2:-2] = [f"No ratio against E: {'; '.join(checks[c.name]['why'])}.", ""]
        shown = {}
        for v in order[1:]:
            if not c.has(v):
                continue
            key = c.alias[v]
            if key in shown:
                L.append(f"| {v} | = {shown[key]} | | | | | |")
                continue
            shown[key] = v
            r = result["cells"][c.name]["variants"][v]
            L.append(f"| {v} | {r['median_s'][c.metric] * 1000:.3f} | {r['median_s']['user'] * 1000:.1f} | "
                     f"{r['median_s']['wall'] * 1000:.1f} | {fmt(r['vs_E']) if ok else 'left out'} | {fmt(r['vs_stock'])} | {r['layout_spread']:.2f} |")
        L += [""]
    (out / "results.json").write_text(json.dumps(result, indent=1) + "\n")
    (out / "REPORT.md").write_text("\n".join(L) + "\n")
    print(f"report: {len(cells)} cells, {len(wrong)} wrong answers, {len(failed)} failed builds, {len(missing)} missing")
