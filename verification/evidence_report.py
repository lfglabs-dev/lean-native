#!/usr/bin/env python3
"""Lane F developer-evidence report (read-only): for one unchanged Lean definition at a pinned
revision, which implementation actually ran, what is proved about it, what remains assumed, and
what did it cost. Every claim carries revision, command, assumptions, observed outcome, coverage
tier and delivery label; main is kept separate from isolated branches and draft PRs. Reads git
objects only and writes nothing inside the repository."""
import argparse, datetime, hashlib, json, os, re, subprocess, sys

ISOLATED = {
    "ir15/gate0-countdown": ("d6d1acea", "diagnostic-only countdown proofs; Gate 0 production and timing held"),
    "pr-300": ("19365599", "Tier-0 green, HotPoly failed; never merge 168949da"),
    "pr-297": ("4ddaae85", "Tier-0 green, HotPoly failed and missed allocation target"),
    "pr-307": ("24e092f5", "Lean 4.37.1 port, Tier-0 failed; 4.36.0 stays pinned"),
}
EVIDENCE = "artifacts/roadmap-dec19/HANDOFF.md"
TIERS = {"machine-checked", "modeled", "measured", "assumed", "unknown"}
LABELS = {"integrated", "checked component", "isolated experiment", "research objective"}
ENTRY = r"``([^\s,\]\[]+)"
ASM = ("ASM-01 ISA and relocation correspondence; ASM-02 runtime C ABI and heap laws; ASM-03 source and attribute "
       "closure; ASM-04 pthread pool visibility; ASM-05 fixed constructor count and no extra axioms")
NEEDED = ("lean-toolchain", "LeanNative/IR/LNIR0.lean", "LeanNative/Proofs/AxiomAudit.lean", "README.md")

def git(repo, *args):
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_TERMINAL_PROMPT="0")
    return subprocess.run(["git", "-C", repo, *args], capture_output=True, text=True, env=env)

def blob(repo, rev, path):
    p = git(repo, "show", "%s:%s" % (rev, path))
    return p.stdout if p.returncode == 0 else None

def resolve(repo, rev):
    p = git(repo, "rev-parse", "--verify", "--quiet", "%s^{commit}" % rev)
    return p.stdout.strip() if p.returncode == 0 else None

def ancestor(repo, a, b):
    return git(repo, "merge-base", "--is-ancestor", a, b).returncode == 0

def parse_ctors(src):
    lines = src.splitlines()
    for i, line in enumerate(lines):
        if re.match(r"^inductive\s+Code\b", line):
            names, j = [], i + 1
            while j < len(lines) and not (re.match(r"^\s*deriving\b", lines[j]) or
                                           (lines[j].strip() and not lines[j].startswith("  "))):
                names += re.findall(r"^\s*\|\s*([A-Za-z_][\w']*)", lines[j])
                j += 1
            return i + 1, names
    return None, []

def parse_theorems(src):
    lines = src.splitlines()
    for i, line in enumerate(lines):
        if re.search(r"def\s+pureKernelTheorems\s*:\s*List\s+Name\s*:=", line):
            for j in range(i + 1, len(lines)):
                if lines[j].strip() == "]":
                    return i + 1, [re.sub(r"--.*$", "", s) for s in lines[i + 1:j]]
    return None, None

def readme_scan(src, pattern):
    return [(n, m.group(1)) for n, line in enumerate(src.splitlines(), 1) for m in re.finditer(pattern, line)]

def receipt_facts(path):
    if not path or not os.path.isfile(path):
        return None
    text, runs = open(path, encoding="utf-8", errors="replace").read(), []
    for line in text.splitlines():
        try:
            d = json.loads(line) if line.strip().startswith("{") else {}
        except ValueError:
            d = {}
        if "backend" in d:
            runs.append({k: d.get(k) for k in ("backend", "proved_count", "compiled_count", "fallback_count")})
    head = re.search(r"^HEAD:\s*([0-9a-f]{40})", text, re.M)
    return {"runs": runs, "head": head.group(1) if head else None, "untimed_note": "no timing" in text.lower()}

def claim(lane, cid, text, source, rev, command, assumptions, outcome, tier, label, drift=None):
    assert tier in TIERS and label in LABELS, (cid, tier, label)
    return {"claim_id": cid, "lane": lane, "claim_text": text, "source": source, "revision": rev, "command": command,
            "assumptions": assumptions, "observed_outcome": outcome, "coverage_tier": tier,
            "delivery_label": label, "drift": drift}

def main():
    ap = argparse.ArgumentParser(description="Lane F evidence report (read-only)")
    ap.add_argument("--repo", required=True)
    ap.add_argument("--rev", default="HEAD")
    ap.add_argument("--out-dir", default=".")
    ap.add_argument("--receipt", help="recorded build/run receipt to cite; never executed by this report")
    a = ap.parse_args()
    repo, out = os.path.realpath(a.repo), os.path.realpath(a.out_dir)
    if out == repo or out.startswith(repo + os.sep):
        sys.exit("refusing to write inside the inspected repository")
    full = resolve(repo, a.rev) or sys.exit("revision %r does not resolve in %s" % (a.rev, repo))
    short = full[:8]
    srcs = {p: blob(repo, full, p) for p in NEEDED}
    if None in srcs.values():
        sys.exit("missing %s at %s" % (", ".join(p for p, v in srcs.items() if v is None), short))
    tc, ir, aa, rm = (srcs[p] for p in NEEDED)
    toolchain, om = tc.strip(), resolve(repo, "origin/main")
    ir_line, ctors = parse_ctors(ir)
    aa_line, body = parse_theorems(aa)
    thms = sum(len(re.findall(ENTRY, s)) for s in body)
    unparsed = [s.strip() for s in body if re.sub(ENTRY, "", s).strip(" \t[],")]
    pins = []
    for line, sha in readme_scan(rm, r"`([0-9a-f]{7,40})`"):
        res = resolve(repo, sha)
        cnt = git(repo, "rev-list", "--count", "%s..%s" % (res, full)).stdout.strip() if res else ""
        status = "unresolvable" if not res else "current" if res == full else ("stale" if ancestor(repo, res, full)
                                                                                else "not-an-ancestor")
        pins.append({"line": line, "sha": sha, "resolved": res, "status": status,
                     **({"behind": int(cnt)} if status == "stale" and cnt.isdigit() else {})})
    facts = receipt_facts(a.receipt)
    rec_drift = None if not facts or not facts["head"] or facts["head"] == full else "receipt revision %s differs" % facts["head"][:8]
    has_runs, untimed = bool(facts and facts["runs"]), bool(facts and facts["untimed_note"])
    stale = [p for p in pins if p["status"] != "current"]
    c = [claim("main", "MAIN-rev-identity", "The inspected revision is origin/main", "git refs", short,
               "git rev-parse --verify %s^{commit}; git rev-parse origin/main" % short, [],
               {"status": "observed", "rev": full, "origin_main": om, "match": om == full}, "machine-checked",
               "integrated", None if om == full else "origin/main differs from --rev"),
         claim("main", "MAIN-toolchain-pin", "The revision declares a Lean toolchain pin", "lean-toolchain@%s" % short,
               short, "git show %s:lean-toolchain" % short,
               ["pin read from the tree; no toolchain was executed or built by this report"],
               {"status": "observed", "toolchain": toolchain}, "machine-checked", "integrated"),
         claim("main", "MAIN-lnir0-code-constructors", "LNIR0.Code constructor count at the pinned revision",
               "LeanNative/IR/LNIR0.lean:%s" % ir_line, short, "git show %s:LeanNative/IR/LNIR0.lean" % short,
               ["ASM-05 fixed constructor count and no extra axioms"],
               {"status": "observed", "count": len(ctors), "constructors": ctors}, "machine-checked", "integrated",
               None if ctors else "no inductive Code found"),
         claim("main", "MAIN-purekernel-theorems", "pureKernelTheorems entries registered for the axiom audit",
               "LeanNative/Proofs/AxiomAudit.lean:%s" % aa_line, short,
               "git show %s:LeanNative/Proofs/AxiomAudit.lean" % short,
               ["kernel hygiene only, not a semantic correctness measure", "ASM-05"],
               {"status": "observed", "count": thms, "unparsed_lines": len(unparsed)}, "machine-checked", "integrated",
               None if not unparsed else "%d unparsed list lines" % len(unparsed)),
         claim("main", "README-main-pin-freshness", "README pins main at the inspected revision",
               "README.md@%s" % short, short, "git show %s:README.md; git rev-list --count <pin>..%s" % (short, short),
               [], {"status": "observed", "pins": pins}, "machine-checked", "integrated",
               None if not stale else "stale pin: " + "; ".join("README:%d %s %s" % (p["line"], p["sha"], p["status"])
                                                               for p in stale)),
         claim("main", "MAIN-native-path", "Which implementation actually ran for the unchanged definition",
               a.receipt if has_runs else None, short,
               "recorded build-exe run; not executed by this report" if has_runs else
               "none - no run recorded and none executed by this report", ["ASM-01", "ASM-02", "ASM-03", "ASM-05"],
               {"status": "recorded", "evidence_ref": a.receipt, "runs": facts["runs"]} if has_runs else
               {"status": "not-run"}, "measured" if has_runs else "unknown", "checked component",
               rec_drift if has_runs else "no recorded run"),
         claim("main", "COST-authorized-timing", "What the run cost: latency, RSS, allocations, compile overhead",
               a.receipt if untimed else None, short, "none - no authorized measurement at this revision",
               ["timing gates held; no benchmark gate ran"],
               {"status": "recorded" if untimed else "not-run", "evidence_ref": a.receipt if untimed else None,
                "note": "receipt states no timing and no benchmark gate ran" if untimed else None}, "unknown",
               "research objective", rec_drift or "no measurement")]
    for cid, what, pat, derived in (("README-purekernel-count", "pure-kernel theorems",
                                     r"([\d][\d,]*)\s+pure-kernel theorems", thms),
                                    ("README-lnir0-constructor-count", "LNIR0 constructors", r"(\d+)-constructor",
                                     len(ctors))):
        found = [(n, int(v.replace(",", ""))) for n, v in readme_scan(rm, pat)]
        ok = found and all(v == derived for _, v in found)
        c.append(claim("main", cid, "README states the same %s count this report derived" % what, "README.md@%s" % short,
                       short, "git show %s:README.md" % short, [], {"status": "observed", "derived": derived,
                       "readme": [{"line": n, "value": v} for n, v in found]}, "machine-checked", "integrated",
                       None if ok else "README states %s, tree has %d" % ([v for _, v in found] or "nothing", derived)))
    iso = {}
    for lane, (sha, note) in ISOLATED.items():
        res = resolve(repo, sha)
        on_main = bool(res) and ancestor(repo, res, full)
        iso[lane] = res
        c.append(claim("isolated", "ISO-%s" % lane.replace("/", "-"), "Kept out of main: %s" % lane, "git refs", sha,
                       "git merge-base --is-ancestor %s %s" % (sha, short), ["not part of main; no user-visible change"],
                       {"status": "observed", "resolved": res, "ancestor_of_main": on_main, "recorded_note": note,
                        "evidence_ref": EVIDENCE}, "machine-checked", "isolated experiment",
                       None if res and not on_main else "claimed isolated but unresolvable or on main"))
    ran = "LNIR0 pipeline (%d Code constructors) at %s" % (len(ctors), short)
    if has_runs:
        ran += "; recorded runs: " + ", ".join("%s proved=%s compiled=%s fallback=%s" % (
            r["backend"], r["proved_count"], r["compiled_count"], r["fallback_count"]) for r in facts["runs"])
    report = {"schema": "lean-native.evidence-report.v1", "claims": c,
              "generated_at": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
              "generator": {"tool": "evidence_report.py", "network": False, "writes": False, "script_sha256": hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest()},
              "conventions": {"coverage_tier": sorted(TIERS), "delivery_label": sorted(LABELS), "status": ["observed", "recorded", "not-run"],
                              "note": "machine-checked means a deterministic artifact check at the pinned revision, not a semantic proof; recorded always carries evidence_ref; not-run is never a pass"},
              "question": {"implementation_ran": ran, "proved": "%d registered pure-kernel theorems (kernel hygiene only)" % thms,
                           "assumed": ASM + "; kernel hygiene is not semantic correctness",
                           "cost": "no authorized measurement at this revision; timing gates held"},
              "revisions": {"main": full, "isolated": iso},
              "verification": {"lean_toolchain": toolchain, "readme_pins": pins,
                               "lnir0_code_constructors": {"count": len(ctors), "names": ctors, "source": "LeanNative/IR/LNIR0.lean:%s" % ir_line},
                               "pure_kernel_theorems": {"count": thms, "unparsed_lines": len(unparsed), "source": "LeanNative/Proofs/AxiomAudit.lean:%s" % aa_line}}}
    os.makedirs(out, exist_ok=True)
    open(os.path.join(out, "evidence-report.json"), "w", encoding="utf-8").write(json.dumps(report, indent=2) + "\n")
    open(os.path.join(out, "evidence-report.md"), "w", encoding="utf-8").write(render(report, short))
    print("rev=%s toolchain=%s ctors=%d theorems=%d pins=%d claims=%d" % (short, toolchain, len(ctors), thms, len(pins), len(c)))

def cell(x):
    if isinstance(x, (dict, list)):
        x = json.dumps(x, sort_keys=True)
    return "—" if x is None else str(x).replace("|", "\\|").replace("\n", " ").strip() or "—"

def render(r, short):
    q = r["question"]
    out = ["# Developer evidence report — main `%s`" % short, "",
           "Generated %s by `%s` (read-only, no network, no repo writes)." % (r["generated_at"], r["generator"]["tool"]), "",
           "**Which implementation actually ran:** %s  " % q["implementation_ran"],
           "**What is proved:** %s  " % q["proved"], "**What remains assumed:** %s  " % q["assumed"],
           "**What it cost:** %s" % q["cost"], ""]
    head = "| claim_id | source | revision | command | assumptions | observed_outcome | coverage_tier | delivery_label | drift |\n|---|---|---|---|---|---|---|---|---|"
    for lane, title in (("main", "## main (integrated)"), ("isolated", "## isolated branches and draft PRs (not on main)")):
        out += [title, "", head]
        for cl in [x for x in r["claims"] if x["lane"] == lane]:
            o = cl["observed_outcome"]
            rest = {k: v for k, v in o.items() if k != "status" and v is not None}
            out.append("| %s | %s | `%s` | `%s` | %s | %s | %s | %s | %s |" % (
                cl["claim_id"], cell(cl["source"]), cl["revision"], cell(cl["command"]), cell("; ".join(cl["assumptions"])),
                cell(o["status"] + (": " + json.dumps(rest, sort_keys=True) if rest else "")), cl["coverage_tier"],
                cl["delivery_label"], cell(cl["drift"])))
        out.append("")
    return "\n".join(out)

if __name__ == "__main__":
    main()
