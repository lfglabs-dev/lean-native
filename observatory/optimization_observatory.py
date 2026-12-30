#!/usr/bin/env python3
"""Optimization Coverage Observatory, Sealed Holdout Firewall & Consolidation Ledger.

Modes:
  --self-test              run determinism, firewall-mutant, and epistemic checks (fail closed)
  --write                  write observatory/evidence/optimization_observatory.json & OPTIMIZATION_REPORT.md
  --check                  verify committed JSON/Markdown match fresh deterministic collection
  --measure-live [FILE..]  run live 4-stage funnel (IR fire -> LLVM -O3 survival -> objdump code -> A/B time)
  --collect-decisions      build the compiler of this revision, run `emit-llvm --opt-facts` over the corpus and write
                           observatory/evidence/optimization_decisions.json (needs --ordinary, --native-benchmarks)
"""
from __future__ import annotations

import argparse, hashlib, json, os, platform, re, shutil, subprocess, sys, tempfile, unittest.mock
from fractions import Fraction
from pathlib import Path

OBS_DIR = Path(__file__).resolve().parent
REPO_ROOT = OBS_DIR.parent
OUT_JSON = OBS_DIR / "evidence" / "optimization_observatory.json"
OUT_MD = OBS_DIR / "OPTIMIZATION_REPORT.md"
SCHEMA = "lean-native.optimization_observatory.v1"
DECISIONS_JSON = OBS_DIR / "evidence" / "optimization_decisions.json"
DECISIONS_SCHEMA = "lean-native.optimization_decisions.v5"
FACTS_SCHEMA = "lean-native-opt-facts/4"
CLANG_SCHEMA = "lean-native-clang-remarks/2"
CLANG_PASSES = ("loop-vectorize", "slp-vectorizer")
CLANG_LTO = ("off", "thin")
CLANG_CALLS = ("CantVectorizeLibcall",)

SEALED_HOLDOUT_IDS = (
    "calculator", "edit_distance", "hashmap_churn", "priority_queue",
    "records", "rle", "text_format", "union_find",
)
BENCHMARK_IDENTITY_TOKENS = SEALED_HOLDOUT_IDS + (
    "divisor_sum", "walsh_hadamard", "max_subarray", "chacha20", "nqueens",
    "crc32c", "expr_trees", "lower_bound", "compaction", "bignum_fib",
    "knapsack", "EqualArgsBenchmark", "HotPolyBenchmark", "AllocRcBench",
)
REAL_WORLD_MODULES = (
    "LeanNative/Backend/LLVMAst/PP.lean", "LeanNative/Transform/CongruenceDag.lean",
    "LeanNative/Analysis/AiPcc.lean",
    "verification/c2-lake-packages/C2CryptoSipHash/C2CryptoSipHash/SipRound.lean",
    "benchmarks/Wave3Dogfood/JsonTape.lean", "benchmarks/Wave3Dogfood/Xxh64Slice.lean",
    "benchmarks/Wave3Dogfood/SdfLayout.lean",
)
CORPUS_GROUPS = ("ordinary", "ordinary_held_out", "native_benchmarks", "real_world")
COMPILER_PASS_DIRS = (
    "LeanNative/IR", "LeanNative/Transform", "LeanNative/Analysis",
    "LeanNative/Dataflow", "LeanNative/Backend", "LeanNative/Certs",
)
COMPILER_PASS_FILES = ("LeanNative/Driver/Optimize.lean", "LeanNative/Driver/BuildExe.lean")
ALLOWED_DECL_LITERALS = {"_lean_main", "main", "pthread_create", "pthread_join", "abort", "l_"}
ALLOWED_DECL_PREFIXES = (
    "lean_native_rt_", "__lnir_", "lean_inc", "lean_dec", "lean_box", "lean_unbox",
    "lean_alloc_", "lean_ctor_", "lean_apply_", "lean_array_", "lean_sarray_",
    "lean_string_", "lean_mk_", "lean_io_", "lean_uint", "lean_usize",
)


def _camel_variant(tok: str) -> str:
    parts = tok.split("_")
    return parts[0] + "".join(p.capitalize() for p in parts[1:])


def scan_snippet_for_specialization(rel_path: str, text: str) -> list[str]:
    clean = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
    clean = re.sub(r"--[^\n]*", "", clean)
    issues: list[str] = []
    for tok in BENCHMARK_IDENTITY_TOKENS:
        variants = {tok, _camel_variant(tok), _camel_variant(tok)[:1].upper() + _camel_variant(tok)[1:]}
        for v in sorted(variants):
            end_b = r"(?![a-z0-9])" if len(v) >= 6 else r"(?![A-Za-z0-9])"
            if v and re.search(rf"(?<![A-Za-z0-9]){re.escape(v)}{end_b}", clean):
                issues.append(f"{rel_path}: forbidden workload/holdout identifier {v!r}")
                break
    for m in re.finditer(r"structuralHash\s*(?:==|!=|=)\s*(0x[0-9a-fA-F]+|\d+)", clean):
        issues.append(f"{rel_path}: forbidden structuralHash specialization {m.group(1)}")
    name_pats = (
        r'\.name\s*(?:==|=)\s*"([^"]+)"',
        r'"([^"]+)"\s*(?:==|=)\s*[A-Za-z0-9_.]+\.name\b',
        r'\.name\.(?:startsWith|endsWith)\s+"([^"]+)"',
    )
    for pat in name_pats:
        for m in re.finditer(pat, clean):
            lit = m.group(1)
            if lit not in ALLOWED_DECL_LITERALS and not lit.startswith(ALLOWED_DECL_PREFIXES):
                issues.append(f"{rel_path}: forbidden declaration-name trigger {lit!r}")
    return issues


def scan_anti_specialization(root: Path = REPO_ROOT) -> list[str]:
    issues: list[str] = []
    for d in COMPILER_PASS_DIRS:
        base = root / d
        if base.exists():
            for p in sorted(base.rglob("*.lean")):
                issues.extend(scan_snippet_for_specialization(p.relative_to(root).as_posix(), p.read_text()))
    for rel in COMPILER_PASS_FILES:
        p = root / rel
        if p.exists():
            issues.extend(scan_snippet_for_specialization(rel, p.read_text()))
    return issues


def parse_tcb_footprint(root: Path = REPO_ROOT) -> dict:
    trusted_part = (root / "TRUSTED.md").read_text().split("## Not trusted", 1)[0]
    entries = re.findall(r"^###\s+(.+)$", trusted_part, flags=re.M)
    file_rows = re.findall(r"`([^`]+)`\s*,\s*(\d+)\s+lines", trusted_part)
    return {
        "trusted_entry_count": len(entries), "trusted_entry_cap": 6, "within_cap": len(entries) <= 6,
        "trusted_files": len(file_rows), "trusted_loc": sum(int(n) for _, n in file_rows),
    }


def collect_consolidation_ledger(root: Path = REPO_ROOT) -> dict:
    wp = (root / "LeanNative/Transform/WordPeephole.lean").read_text()
    cd = (root / "LeanNative/Transform/CongruenceDag.lean").read_text()
    opt = (root / "LeanNative/Driver/Optimize.lean").read_text()
    ai = (root / "LeanNative/Analysis/AiPcc.lean").read_text()
    pipe_ref = (root / "LeanNative/Proofs/Passes/PipelineRefines.lean").read_text()
    unbox = (root / "LeanNative/Transform/UnboxScalarTuple.lean").read_text()
    join_args = "".join((root / f"LeanNative/Transform/{n}.lean").read_text() for n in ("ScalarJoinArgs", "JoinSink"))
    countdown = (root / "LeanNative/Transform/NatCountdownSpec.lean").read_text()

    # Scan the entire pure rewrite section (from RewrittenStep through opFacts), including binary,
    # unary-involution (bitNot/arithNeg), ternary, and comparison (eq/ne) operator arms across helpers.
    rewrite_op_block = wp.split("inductive RewrittenStep", 1)[1].split("def opFacts", 1)[0]
    wp_arms = len(re.findall(
        r"^\s*\|\s*\.(add|sub|mul|udiv|urem|band|bor|bxor|shl|lshr|not|neg|select|eq|ne|bitNot|arithNeg)\b",
        rewrite_op_block, flags=re.M))
    dag_block = cd.split("inductive DagStep where", 1)[1].split("def factAt", 1)[0]
    dag_steps = len([l for l in re.findall(r"^\s*\|\s*([a-zA-Z0-9_]+)", dag_block, flags=re.M)
                     if l not in ("refl", "symm", "trans", "cong")])
    str_proofs = len(re.findall(r'"private theorem lnir_', opt))
    mono_adm = max(0, len(re.findall(r"ModRefines\.mono_adm\b", pipe_ref)) - 1)
    islands = {
        "word_peephole_monolithic": wp_arms > 0,
        "congruence_dag_ad_hoc_steps": dag_steps > 0,
        "optimize_raw_string_theorems": str_proofs > 0,
        "aipcc_fixed_64bit_nat_model": "def wordBits : Nat := 64" in ai and "((Tnum64.ofTnum a).and (Tnum64.ofTnum b)).toTnum" not in ai,
        "dataflow_separate_monoid_laws": (root / "LeanNative/Dataflow/Algebra.lean").exists(),
    }
    return {
        "active_algebra_islands": sum(1 for v in islands.values() if v),
        "islands": islands,
        "word_peephole_op_dispatch_arms": wp_arms,
        "congruence_dag_hardcoded_rule_constructors": dag_steps,
        "optimize_raw_string_theorems": str_proofs,
        "manual_pipeline_mono_adm_calls": mono_adm,
        "tcb_footprint": parse_tcb_footprint(root),
        "brittle_specializers": {
            "unbox_32bit_cap": "s.bits ≤ 32" in unbox or "s.bits <= 32" in unbox,
            "scalar_join_2field_cap": "s0, s1" in join_args or "[(_, s1), (_, s2)]" in join_args,
            "countdown_fixed_pattern": "lean_native_rt_nat_sub" in countdown,
        },
    }


def collect_knowledge_tiers(root: Path = REPO_ROOT, ledger: dict | None = None) -> dict:
    ledger = ledger or collect_consolidation_ledger(root)
    cands = list((root / "registry/candidates").glob("*.json"))
    wls = list((root / "registry/workloads").glob("*.json"))
    opts = [json.loads(p.read_text()) for p in sorted((root / "registry/optimizations").glob("*.json"))]
    benches = [json.loads(p.read_text()) for p in sorted((root / "registry/benchmark_results").glob("*.json"))]
    ax_txt = (root / "LeanNative/Proofs/AxiomAudit.lean").read_text()
    ax_reg = ax_txt.split("def pureKernelTheoremsPart1", 1)[1].split("def pureKernelTheorems :", 1)[0]
    verified_stmts = len(set(re.findall(r"``[A-Za-z0-9_.?']+", ax_reg)))
    default_stages = len(re.findall(r'\{\s*name\s*:=\s*"[^"]+"', (root / "LeanNative/Transform/Pipeline.lean").read_text()))
    has_dag_gate = int("def landDagModule" in (root / "LeanNative/Transform/DagLand.lean").read_text())
    df_txt = "\n".join(p.read_text() for p in sorted((root / "LeanNative/Dataflow").glob("*.lean")))
    has_df_gate = int("checkScheduleLegal" in df_txt)
    dogfood_csimps = len(re.findall(r"@\[csimp\]", "\n".join(
        p.read_text() for p in sorted((root / "benchmarks/Wave3Dogfood").glob("*.lean"))
    )))
    fam_files = (
        list((root / "LeanNative/Proofs/Passes").glob("*Rules*.lean"))
        + list((root / "LeanNative/Proofs/Passes").glob("AiPcc*.lean"))
        + list((root / "LeanNative/Proofs/Passes").glob("F2Simd*.lean"))
        + list((root / "LeanNative/Proofs/Dataflow").glob("*Soundness.lean"))
    )
    passed_opt_ids = {
        oid for b in benches if bool((b.get("gate") or {}).get("passed"))
        for oid in (b.get("optimizations") or [])
    }
    profitable = sum(1 for o in opts if o["id"] in passed_opt_ids)
    return {
        "extracted_examples": len(cands) + len(wls),
        "distinct_rules": ledger["word_peephole_op_dispatch_arms"] + ledger["congruence_dag_hardcoded_rule_constructors"] + dogfood_csimps,
        "generalized_theorem_families": len(fam_files),
        "verified_mathematical_statements": verified_stmts,
        "integrated_certified_transformations": default_stages + has_dag_gate + has_df_gate,
        "empirically_profitable_transformations": profitable,
    }


def collect_partitions_and_funnel(root: Path = REPO_ROOT) -> dict:
    discovery = sorted(p.relative_to(root).as_posix() for p in [
        root / "benchmarks/EqualArgsBenchmark.lean", root / "benchmarks/HotPolyBenchmark.lean",
        root / "benchmarks/PPModuleBench.lean", root / "benchmarks/workloads/AllocRcBench.lean",
    ] if p.exists())
    holdouts = list(SEALED_HOLDOUT_IDS)
    ord_suite = root / "benchmarks/ordinary/suite.json"
    if ord_suite.exists():
        for row in json.loads(ord_suite.read_text()).get("programs", []):
            rel = f"benchmarks/ordinary/programs/{row['name']}.lean"
            if row.get("held_out") and row["name"] not in holdouts:
                holdouts.append(row["name"])
            elif not row.get("held_out") and (root / rel).exists():
                discovery.append(rel)
    real_apps = [p for p in REAL_WORLD_MODULES if (root / p).exists()]
    disc_stems = {Path(p).stem.lower() for p in discovery} | set(discovery)
    hold_stems = {h.lower() for h in holdouts} | set(holdouts)
    assert not (disc_stems & hold_stems), "discovery and holdout sets overlap"

    funnel_rows = []
    for p in sorted((root / "benchmarks/lab/results").glob("WL-*.json")):
        d = json.loads(p.read_text())
        pk, app = d.get("pair_kind"), bool(d.get("applicable"))
        if pk == "optimize":
            s1: bool | None = bool((d.get("optimize_receipt") or {}).get("cert_candidate_count", 0) > 0)
        elif pk == "csimp_stock" and d.get("ref_compiled_source_sha256") and d.get("opt_compiled_source_sha256"):
            s1 = d["ref_compiled_source_sha256"] != d["opt_compiled_source_sha256"]
        else:
            s1 = False if not app else None
        if s1 is False or not app:
            s2: bool | None = False
            s3: bool | None = False
        else:
            cs_ref, cs_opt = d.get("code_size_ref_bytes"), d.get("code_size_opt_bytes")
            s2 = True if (cs_ref is not None and cs_opt is not None and cs_ref != cs_opt) else None
            s3 = None  # static lab results do not record disassembled instruction/RC deltas
        funnel_rows.append({
            "id": p.stem, "workload_id": d.get("workload_id", p.stem), "partition": "discovery_open",
            "stage1_ir_fires": s1, "stage2_survives_lowering": s2,
            "stage3_improves_machine_code": s3,
            "stage4_improves_execution_time": bool(d.get("gate_passed")),
            "evidence_path": p.relative_to(root).as_posix(),
        })
    return {
        "partitions": {
            "discovery_open": sorted(set(discovery)), "held_out_sealed_ids": sorted(set(holdouts)),
            "real_world_applications": real_apps, "firewall_clean": len(scan_anti_specialization(root)) == 0,
        },
        "committed_survival_funnel": funnel_rows,
    }


def decision_catalog(root: Path = REPO_ROOT) -> list[dict]:
    """The stages of `defaultPasses` with the closed reason list of each pass, read from the Lean sources."""
    strip = lambda p: re.sub(r"/-.*?-/|--[^\n]*", "", (root / p).read_text(), flags=re.S)
    default = strip("LeanNative/Transform/Pipeline.lean").split("def defaultPasses", 1)[1].split("\ndef ", 1)[0]
    # A walk that stopped has one reason. The evidence splits it by the instruction, whose names stand in `place`.
    stops = re.findall(r'instruction := "([^"]+)"', strip("LeanNative/Transform/Decision/Basic.lean"))
    recorded = {name: re.findall(r"Explains\.codes (?:Transform\.)?(\w+)\.", reasons) for name, reasons in re.findall(
        r'name := "([^"]+)"[^}]*\}\s*reasons := (.*?)\n  trace', strip("LeanNative/Transform/Decision/Pipeline.lean"), re.S)}
    stages = []
    for name, runs in re.findall(r'name := "([^"]+)", runModule := ([^}]+?) *\}', default):
        if not recorded.get(name):
            raise ValueError(f"default pass {name} has no decision records")
        reasons, walks = [], False
        for source in recorded[name]:
            listed = re.search(r"\n *codes :=\s*\[(.*?)(, stopped)?\]\n", strip(f"LeanNative/Transform/Decision/{source}.lean"), re.S)
            if not listed:
                raise ValueError(f"no reason list found for {name}")
            reasons += re.findall(r'"([^"]+)"', listed.group(1))
            walks = walks or bool(listed.group(2))
        stages.append({"pass": name, "runs": runs, "reasons": list(dict.fromkeys(reasons)), "stops": [f"stopped-at-{x}" for x in stops] if walks else []})
    return stages


def check_decisions(ev: dict, catalog: list[dict]) -> None:
    """Fails on an unknown reason, a missing pass, counts that do not add up, or a row naming a held-out program."""
    if ev.get("schema_version") != DECISIONS_SCHEMA:
        raise ValueError("decision evidence has another schema")
    if {k: len(v) for k, v in ev["collected_from"].items() if re.fullmatch("[0-9a-f]+", v)} != ORIGIN:
        raise ValueError("decision evidence does not say what it was collected from")
    if set(ev["groups"]) != set(CORPUS_GROUPS):
        raise ValueError("decision evidence misses a corpus group")
    for group, rows in ev["groups"].items():
        for row in rows:
            sealed = group == "ordinary_held_out"
            if (row["id"] != "aggregate") if sealed else (Path(row["id"]).stem in SEALED_HOLDOUT_IDS):
                raise ValueError("a held-out program has a row of its own")
            if [s["pass"] for s in row["stages"]] != [c["pass"] for c in catalog]:
                raise ValueError(f"{row['id']}: stages differ from defaultPasses")
            # `signed-div-branch` finds its own division again, so the compiler does not try it a second time.
            if set(row["once_more"]) != {c["pass"] for c in catalog} - {"signed-div-branch"}:
                raise ValueError(f"{row['id']}: the second look misses a pass")
            if any(not 0 <= c["programs"] <= min(c["declarations"], row["programs"]) for c in row["once_more"].values()):
                raise ValueError(f"{row['id']}: more programs than declarations or programs in the second look")
            check_clang(row, group != "real_world")
            if sealed == ("hot" in row):
                raise ValueError(f"{row['id']}: only an open program names its functions, and each one does")
            if set(row["stock_functions"]) != set(STOCK_KINDS):
                raise ValueError(f"{row['id']}: a kind of stock function is missing")
            cells = [c for k in row["stock_functions"].values() for by in k.values() for c in by.values()]
            if any(not 0 < c["programs"] <= min(c["functions"], row["programs"]) for c in cells):
                raise ValueError(f"{row['id']}: a stock function without a program")
            for k, by in row["stock_functions"].items():
                if {r: sum(c["functions"] for c in t.values()) for r, t in by.items()} != {r: c["functions"] for r, c in row["stock_reasons"][k].items()}:
                    raise ValueError(f"{row['id']}: the functions of a reason do not add up")
            # Every function has one reason, so the shares add up, but for the rounding of each cell.
            share = sum(c.get("time_permille", 0) for c in cells)
            if abs(share - row["stock_time"]["permille"]) > len(cells) * row["programs"] or share > 1000 * row["profiled"] + len(cells):
                raise ValueError(f"{row['id']}: the time in stock functions does not add up")
            for i, (s, c) in enumerate(zip(row["stages"], catalog)):
                where = f"{row['id']}, stage {i} ({s['pass']})"
                for reason in s["reasons"]:
                    if reason not in c["reasons"] + c["stops"]:
                        raise ValueError(f"{where}: unknown reason {reason}")
                if s["not_applied"] != sum(cell["sites"] for cell in s["reasons"].values()):
                    raise ValueError(f"{where}: reasons do not add up to the sites without a rewrite")
                if s["considered"] != s["applied"] + s["not_applied"]:
                    raise ValueError(f"{where}: applied + not applied is not considered")


STOCK_KINDS = ("never_reached_a_pass", "fell_back_after_the_passes")
HOT_PERMILLE = 10


def template_of(symbol: str) -> str:
    """The generic function that a specialised symbol is a copy of, such as `repeatM_erased`; else "own code"."""
    head, at, _ = symbol.partition("___at___")
    return re.sub(r"^l_(__private_.*?_0__)?", "", head) if at else "own code"


def stock_functions(facts: dict, profile: dict | None) -> dict:
    """The functions that stock Lean compiles, by reason and template. `hot` names those with 1 % of the samples or more."""
    samples = (profile or {}).get("samples", 0)
    table: dict = {k: {} for k in STOCK_KINDS}
    unresolved: dict = {}
    per_reason: dict = {k: {} for k in STOCK_KINDS}
    hot, held = [], 0
    for kind in STOCK_KINDS:
        for d in facts[kind]:
            reason, n = d["reason"].split(":")[0].strip(), (profile or {}).get("decls", {}).get(d["decl"], 0)
            c = table[kind].setdefault(reason, {}).setdefault(template_of(d["decl"]), {"functions": 0, "programs": 1, "samples": 0})
            total = per_reason[kind].setdefault(reason, {"functions": 0, "programs": 1, "samples": 0})
            blockers = [unresolved.setdefault(callee, {"functions": 0, "programs": 1, "samples": 0}) for callee in d.get("unresolved", [])]
            for x in (c, total, *blockers):
                x["functions"] += 1
                x["samples"] += n
            held += n
            if samples and 1000 * n >= HOT_PERMILLE * samples:
                hot.append({"function": d["decl"], "when": kind, "reason": reason, "time_permille": round(1000 * n / samples)})
    for cells in (*(c for r in table.values() for c in r.values()), *per_reason.values(), unresolved):
        for c in cells.values():
            n = c.pop("samples")
            if samples:
                c["time_permille"] = round(1000 * n / samples)
    return {"stock_functions": table, "stock_reasons": per_reason, "unresolved_callees": unresolved, "stock_time": {"permille": round(1000 * held / samples) if samples else 0,
            "programs_over_half": int(bool(samples) and 2 * held > samples)},
            "hot": sorted(hot, key=lambda h: (-h["time_permille"], h["function"]))}


def seal_stock(row: dict, open_rows: list[dict]) -> dict:
    """The sum of the held-out programs without function names; a template that no open program has becomes "other"."""
    known = {t for r in open_rows for k in r["stock_functions"].values() for cells in k.values() for t in cells}
    for reasons in row["stock_functions"].values():
        for reason, cells in reasons.items():
            parts = [{"other" if t not in known else t: c} for t, c in cells.items()]
            reasons[reason] = {k: v for k, v in add_rows("", parts).items() if k != "id"} if parts else {}
    callees = {c for r in open_rows for c in r["unresolved_callees"]}
    parts = [{"other" if t not in callees else t: c} for t, c in row["unresolved_callees"].items()]
    row["unresolved_callees"] = {k: v for k, v in add_rows("", parts).items() if k != "id"} if parts else {}
    return row


def decision_row(name: str, facts: dict, profile: dict | None) -> dict:
    """One program. `time_permille`: Callgrind Ir share (permille) in declarations that hold at least one such site."""
    if facts.get("schema") != FACTS_SCHEMA:
        raise ValueError(f"{name}: unexpected --opt-facts schema")
    samples = (profile or {}).get("samples", 0)

    def cell(sites: list[dict]) -> dict:
        out = {"sites": len(sites), "programs": int(bool(sites))}
        if samples:
            out["time_permille"] = round(1000 * sum(profile["decls"].get(d, 0) for d in {x["decl"] for x in sites}) / samples)
        return out

    stages = []
    for s in facts["stages"]:
        by_reason: dict[str, list[dict]] = {}
        for x in s["decisions"]:
            reason = x.get("reason", "")
            by_reason.setdefault(f"stopped-at-{x['at']['instruction']}" if reason == "stopped" else reason, []).append(x)
        applied = cell(by_reason.pop("", []))
        stages.append({"pass": s["pass"], "considered": s["considered"], "applied": s["applied"],
                       "not_applied": s["not_applied"], "applied_in": applied,
                       "reasons": {r: cell(v) for r, v in sorted(by_reason.items())}})
    again = {x["pass"]: {"declarations": len(x["declarations"]), "programs": int(bool(x["declarations"]))} for x in facts["once_more"]}
    return {"id": name, "programs": 1, "profiled": int(bool(samples)), "stages": stages, "once_more": again, **stock_functions(facts, profile)}


def clang_row(name: str, remarks: dict, lto: str, profile: dict | None) -> dict:
    """What clang's vectorizers did in one program. A function counts once per reason, and once in `call_functions`
    whatever the reasons of its loops are. The profiles are of builds without LTO, where a function keeps its own loops, so only
    those get a time."""
    if remarks.get("schema") != CLANG_SCHEMA or remarks.get("lto") != lto:
        raise ValueError(f"{name}: unexpected --clang-remarks schema or LTO mode")
    if "note" in remarks:
        raise ValueError(f"{name}: {remarks['note']}, which does not say that the program has no loops")
    samples = (profile or {}).get("samples", 0) if lto == "off" else 0
    out = {}
    for s in remarks["stages"]:
        by_reason: dict[str, list[str]] = {}
        named: dict[str, int] = {}
        sole = 0
        untold = [x["decl"] for x in s["decisions"] if x.get("outcome") == "cannot-tell"]
        if s["cannot_tell"] != len(untold):
            raise ValueError(f"{name}: the sites that cannot be told do not add up")
        for x in s["decisions"]:
            if x.get("outcome") == "cannot-tell":
                continue
            by_reason.setdefault(x.get("reason", ""), []).append(x["decl"])
            if "reason" in x:
                sole += len(x["obstacles"]) == 1
                for r in x["obstacles"]:
                    named[r] = named.get(r, 0) + 1
        applied = by_reason.pop("", [])

        def cell(decls: list[str]) -> dict:
            c = {"sites": len(decls), "functions": len(set(decls)), "programs": int(bool(decls))}
            if samples:
                c["time_permille"] = round(1000 * sum(profile["decls"].get(d, 0) for d in set(decls)) / samples)
            return c
        out[s["pass"]] = {"considered": s["considered"], "applied": cell(applied), "refused": cell(sum(by_reason.values(), [])),
                          "cannot_tell": cell(untold),
                          "call_functions": len({d for r in CLANG_CALLS for d in by_reason.get(r, [])}),
                          "sole": sole, "named": dict(sorted(named.items())),
                          "reasons": {r: cell(v) for r, v in sorted(by_reason.items())}}
    return out


def check_clang(row: dict, runs: bool) -> None:
    """The reasons are clang's own names, so there is no closed list; the counts must still add up."""
    if set(row.get("clang", ())) != (set(CLANG_LTO) if runs else set()):
        raise ValueError(f"{row['id']}: clang's remarks are there for each LTO mode if and only if the program can be linked")
    for lto, passes in row["clang"].items():
        if set(passes) != set(CLANG_PASSES):
            raise ValueError(f"{row['id']}, LTO {lto}: clang's remarks miss a pass")
        for name, s in passes.items():
            where, cells = f"{row['id']}, LTO {lto}, {name}", list(s["reasons"].values())
            if any(not re.fullmatch(r"[A-Za-z0-9]+", r) for r in (*s["reasons"], *s["named"])):
                raise ValueError(f"{where}: a reason that is no name of a remark")
            if s["refused"]["sites"] != sum(c["sites"] for c in cells) or s["considered"] != s["applied"]["sites"] + s["refused"]["sites"]:
                raise ValueError(f"{where}: clang's sites do not add up")
            if any(not c["sites"] <= s["named"].get(r, 0) for r, c in s["reasons"].items()) or \
                    not max(s["named"].values(), default=0) <= s["refused"]["sites"] or not 0 <= s["sole"] <= s["refused"]["sites"]:
                raise ValueError(f"{where}: what clang names does not fit the refused sites")
            if any(not (c["programs"] <= min(c["functions"], row["programs"]) and c["functions"] <= c["sites"]) for c in (s["applied"], s["refused"], s["cannot_tell"], *cells)):
                raise ValueError(f"{where}: more programs than functions or more functions than sites")
            if not max((c["functions"] for c in cells), default=0) <= s["refused"]["functions"] <= sum(c["functions"] for c in cells):
                raise ValueError(f"{where}: the functions of clang's reasons do not fit")
            calls = [s["reasons"][r]["functions"] for r in CLANG_CALLS if r in s["reasons"]]
            if not max(calls, default=0) <= s["call_functions"] <= min(sum(calls), s["refused"]["functions"]):
                raise ValueError(f"{where}: the functions with a call do not fit")


def add_rows(name: str, rows: list[dict]) -> dict:
    """The sum of rows. Permilles are summed too; divide by `profiled` for the mean over programs."""
    def add(x, y):
        if isinstance(x, dict):
            return {k: add(x[k], y[k]) if k in x and k in y else x.get(k, y.get(k)) for k in sorted({*x, *y})}
        if isinstance(x, list):
            return [add(a, b) for a, b in zip(x, y, strict=True)]
        return x if isinstance(x, str) else x + y
    rows = [{k: v for k, v in r.items() if k != "hot"} for r in rows]
    out = rows[0]
    for r in rows[1:]:
        out = add(out, r)
    return {**out, "id": name}


# What the evidence says about its origin, and the length of each name. The tree is the same when a commit is signed again,
# which gives the commit another name.
ORIGIN = {"lean_native": 40, "lean_native_tree": 40, "lean_native_sha256": 64, "ordinary": 40, "native_benchmarks": 40}
COMPILER = ".lake/build/bin/lean-native"


def origin(ordinary: Path, native: Path, root: Path = REPO_ROOT) -> dict[str, str]:
    """The revisions of all sources, none with a change or a new file, but for what this script writes; and the compiler's digest."""
    def revision(d: Path, name: str = "HEAD") -> str:
        git = lambda *a: subprocess.check_output(["git", "-C", str(d), *a], text=True).strip()
        if git("status", "--porcelain", "--untracked-files=all", "--", ".", ":(exclude)observatory/evidence",
               ":(exclude)observatory/OPTIMIZATION_REPORT.md"):
            raise SystemExit(f"{d} has uncommitted changes; the evidence names a revision")
        return git("rev-parse", name)
    digest = hashlib.sha256((root / COMPILER).read_bytes()).hexdigest()
    return {"lean_native": revision(root), "lean_native_tree": revision(root, "HEAD^{tree}"), "lean_native_sha256": digest,
            "ordinary": revision(ordinary), "native_benchmarks": revision(native)}


def built_origin(ordinary: Path, native: Path, root: Path = REPO_ROOT) -> dict[str, str]:
    """`origin` with a compiler that is built here from the sources it names. The binary that is there goes away first: Lake
    calls it up to date without reading it."""
    (root / COMPILER).unlink(missing_ok=True)
    if subprocess.run(["lake", "build", "lean-native"], cwd=root, stdout=sys.stderr).returncode or not (root / COMPILER).exists():
        raise SystemExit("lake build lean-native failed; no evidence without a compiler of this revision")
    return origin(ordinary, native, root)


NATIVE_BENCH_SMALL_N = {
    "chacha20": 16384, "compaction": 100_000, "crc32c": 16384, "divisor_sum": 100_000,
    "expr_trees": 10, "histogram": 16384, "life": 64, "lower_bound": 4096,
    "matmul": 64, "max_subarray": 2000, "nqueens": 7, "pipeline": 100_000, "walsh_hadamard": 1024,
}


def _is_nonneg_int(v: object) -> bool:
    return isinstance(v, int) and not isinstance(v, bool) and v >= 0


def is_forbidden_holdout_name(prog: str, held_ids: set[str] | None = None) -> bool:
    forbidden = {x.lower() for x in SEALED_HOLDOUT_IDS} | {x.lower() for x in (held_ids or set())}
    p = Path(prog)
    tokens = {
        prog.lower(),
        p.name.lower(),
        p.stem.lower(),
        p.name.split(".", 1)[0].lower(),
    }
    for part in p.parts:
        tokens.add(part.lower())
        tokens.add(Path(part).stem.lower())
        tokens.add(part.split(".", 1)[0].lower())
    return bool(tokens & forbidden)


def validate_profiles_dict(prof: dict, held_ids: set[str] | None = None) -> None:
    """Fail-closed check: no held-out program may appear in profiles, types are strict ints, and Ir mass is conserved."""
    if not isinstance(prof, dict):
        raise ValueError("profiles payload must be a JSON object")
    for prog, entry in prof.items():
        if not isinstance(prog, str) or is_forbidden_holdout_name(prog, held_ids):
            raise ValueError(f"sealed holdout program {prog!r} is forbidden in profiles")
        if not isinstance(entry, dict):
            raise ValueError(f"{prog}: profile entry must be a JSON object")
        samples = entry.get("samples", 0)
        decls = entry.get("decls", {})
        if not _is_nonneg_int(samples) or samples <= 0:
            raise ValueError(f"{prog}: profile samples must be a positive integer")
        if not isinstance(decls, dict):
            raise ValueError(f"{prog}: profile decls must be a JSON object")
        if any(not isinstance(k, str) or not _is_nonneg_int(v) for k, v in decls.items()):
            raise ValueError(f"{prog}: negative, boolean, or non-integer declaration Ir count")
        unattr = entry.get("unattributed_ir", 0)
        if not _is_nonneg_int(unattr):
            raise ValueError(f"{prog}: unattributed_ir must be a non-negative integer")
        if sum(decls.values()) + unattr != samples:
            raise ValueError(
                f"{prog}: declaration Ir ({sum(decls.values())}) + unattributed_ir ({unattr}) != samples ({samples})"
            )


def _solve_linear_system_exact(mat: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    """Exact sparse-aware Gaussian elimination over Q for nonsingular M-matrix (I - P_C^T) of any SCC size."""
    k = len(rhs)
    aug = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    for col in range(k):
        piv = next((r for r in range(col, k) if aug[r][col] != 0), None)
        if piv is None:
            raise ValueError("singular cyclic runtime component")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = Fraction(1, 1) / aug[col][col]
        aug[col][col] = Fraction(1, 1)
        nz_cols = []
        for j in range(col + 1, k + 1):
            if aug[col][j] != 0:
                aug[col][j] *= inv_p
                nz_cols.append(j)
        for r in range(k):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                aug[r][col] = Fraction(0, 1)
                for j in nz_cols:
                    aug[r][j] -= factor * aug[col][j]
    return [aug[i][k] for i in range(k)]


def parse_callgrind_profile(text: str, local_decls: set[str]) -> dict:
    """Exact iterative Tarjan-SCC rational Callgrind `Ir` attribution: absorbs non-local C/runtime callees
    (including arbitrary-depth chains and arbitrary-size recursive runtime SCCs over Q) into their nearest
    calling module declarations (`local_decls`) without losing mass or double-counting."""
    ir_idx, pos_cols = 0, 1
    cur_fn: str | None = None
    pending_callee: str | None = None
    awaiting_call = False
    self_ir: dict[str, int] = {}
    call_ir: dict[tuple[str, str], int] = {}
    summary_ir: int | None = None
    for raw in text.splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("positions:"):
            pos_cols = max(1, len(line.split()) - 1)
        elif line.startswith("events:"):
            evs = line.split()[1:]
            if "Ir" not in evs:
                raise ValueError("Callgrind profile lacks Ir event column")
            ir_idx = evs.index("Ir")
        elif line.startswith("summary:"):
            summary_ir = int(line.split()[1 + ir_idx])
        elif line.startswith("fn="):
            if awaiting_call:
                raise ValueError(f"dangling calls= record before {line}")
            cur_fn = line[3:].strip()
            pending_callee = None
            awaiting_call = False
        elif line.startswith("cfn="):
            if awaiting_call:
                raise ValueError(f"dangling calls= record before {line}")
            pending_callee = line[4:].strip()
            awaiting_call = False
        elif line.startswith("calls="):
            if cur_fn is None or pending_callee is None:
                raise ValueError("calls= record without preceding fn= and cfn=")
            if awaiting_call:
                raise ValueError("consecutive calls= records without call cost line")
            awaiting_call = True
        elif cur_fn and line[0] in "0123456789+-*":
            parts = line.split()
            if len(parts) <= pos_cols + ir_idx:
                continue
            val = int(parts[pos_cols + ir_idx])
            if val < 0:
                raise ValueError(f"negative Callgrind Ir count ({val})")
            if awaiting_call:
                assert pending_callee is not None
                if cur_fn != pending_callee and val > 0:
                    call_ir[(cur_fn, pending_callee)] = call_ir.get((cur_fn, pending_callee), 0) + val
                awaiting_call = False
            elif val > 0:
                self_ir[cur_fn] = self_ir.get(cur_fn, 0) + val
    if awaiting_call:
        raise ValueError("dangling calls= record at end of Callgrind profile")

    sum_self = sum(self_ir.values())
    if summary_ir is not None and sum_self > summary_ir:
        raise ValueError(f"parsed self Ir ({sum_self}) exceeds summary Ir ({summary_ir})")
    total = summary_ir if summary_ir is not None else sum_self
    if total <= 0:
        raise ValueError("callgrind profile recorded 0 instructions")

    base = lambda fn: fn.split("'", 1)[0]
    is_local = lambda fn: base(fn) in local_decls
    all_nodes = sorted(set(self_ir) | {a for a, _ in call_ir} | {b for _, b in call_ir})
    incoming: dict[str, list[tuple[str, int]]] = {fn: [] for fn in all_nodes}
    forward_from_caller: dict[str, list[str]] = {fn: [] for fn in all_nodes}
    for (caller, callee), inc in sorted(call_ir.items()):
        if inc > 0 and caller != callee:
            incoming[callee].append((caller, inc))
            forward_from_caller[caller].append(callee)
    in_sum = {fn: sum(w for _, w in incoming[fn]) for fn in all_nodes}

    reaches_local: set[str] = {fn for fn in all_nodes if is_local(fn)}
    queue = list(reaches_local)
    while queue:
        caller = queue.pop()
        for callee in forward_from_caller.get(caller, ()):
            if not is_local(callee) and callee not in reaches_local:
                reaches_local.add(callee)
                queue.append(callee)

    active_nonlocal = [fn for fn in all_nodes if not is_local(fn) and fn in reaches_local]
    active_set = set(active_nonlocal)
    adj_back: dict[str, list[str]] = {
        fn: [caller for caller, _ in incoming[fn] if caller in active_set]
        for fn in active_nonlocal
    }

    idx_counter = 0
    indices: dict[str, int] = {}
    lowlink: dict[str, int] = {}
    stack: list[str] = []
    on_stack: set[str] = set()
    sccs: list[list[str]] = []

    for start_v in active_nonlocal:
        if start_v in indices:
            continue
        indices[start_v] = lowlink[start_v] = idx_counter
        idx_counter += 1
        stack.append(start_v)
        on_stack.add(start_v)
        dfs_stack: list[tuple[str, int]] = [(start_v, 0)]
        while dfs_stack:
            v, ei = dfs_stack[-1]
            nbrs = adj_back[v]
            if ei < len(nbrs):
                dfs_stack[-1] = (v, ei + 1)
                w = nbrs[ei]
                if w not in indices:
                    indices[w] = lowlink[w] = idx_counter
                    idx_counter += 1
                    stack.append(w)
                    on_stack.add(w)
                    dfs_stack.append((w, 0))
                elif w in on_stack and indices[w] < lowlink[v]:
                    lowlink[v] = indices[w]
            else:
                dfs_stack.pop()
                if dfs_stack:
                    parent = dfs_stack[-1][0]
                    if lowlink[v] < lowlink[parent]:
                        lowlink[parent] = lowlink[v]
                if lowlink[v] == indices[v]:
                    comp: list[str] = []
                    while True:
                        w = stack.pop()
                        on_stack.remove(w)
                        comp.append(w)
                        if w == v:
                            break
                    sccs.append(comp)

    mass_frac: dict[str, Fraction] = {fn: Fraction(self_ir.get(fn, 0), 1) for fn in all_nodes}
    for comp in reversed(sccs):
        if len(comp) == 1:
            v = comp[0]
            mv = mass_frac[v]
            mass_frac[v] = Fraction(0, 1)
            tot_w = in_sum[v]
            if mv > 0 and tot_w > 0:
                for caller, w in incoming[v]:
                    if is_local(caller) or caller in active_set:
                        mass_frac[caller] += mv * Fraction(w, tot_w)
        else:
            k = len(comp)
            pos = {fn: i for i, fn in enumerate(comp)}
            mat = [[Fraction(1 if i == j else 0, 1) for j in range(k)] for i in range(k)]
            rhs = [mass_frac[fn] for fn in comp]
            for fn in comp:
                j = pos[fn]
                tot_w = in_sum[fn]
                for caller, w in incoming[fn]:
                    if caller in pos:
                        mat[pos[caller]][j] -= Fraction(w, tot_w)
            sol = _solve_linear_system_exact(mat, rhs)
            for fn, xv in zip(comp, sol):
                mass_frac[fn] = Fraction(0, 1)
                if xv > 0:
                    tot_w = in_sum[fn]
                    for caller, w in incoming[fn]:
                        if caller not in pos and (is_local(caller) or caller in active_set):
                            mass_frac[caller] += xv * Fraction(w, tot_w)

    decl_frac: dict[str, Fraction] = {}
    for fn, val in mass_frac.items():
        b = base(fn)
        if b in local_decls and val > 0:
            decl_frac[b] = decl_frac.get(b, Fraction(0, 1)) + val

    decls: dict[str, int] = {d: int(v) for d, v in decl_frac.items() if int(v) > 0}
    target_sum = min(total, int(sum(decl_frac.values(), Fraction(0, 1))))
    rem = sorted(
        ((v - int(v), d) for d, v in decl_frac.items() if v - int(v) > 0),
        reverse=True,
    )
    budget = min(len(rem), max(0, target_sum - sum(decls.values())))
    for _, d in rem[:budget]:
        decls[d] = decls.get(d, 0) + 1

    attr_sum = sum(decls.values())
    out = {
        "profile_kind": "valgrind_callgrind_Ir",
        "samples": total,
        "unattributed_ir": max(0, total - attr_sum),
        "decls": dict(sorted(decls.items())),
    }
    validate_profiles_dict({"_sample": out})
    return out


def local_decls_from_build(facts: dict, ll_path: Path) -> set[str]:
    decls = {x["decl"] for s in facts.get("stages", []) for x in s.get("decisions", [])}
    for kind in STOCK_KINDS:
        decls.update(d["decl"] for d in facts.get(kind, []))
    if ll_path.exists():
        decls.update(re.findall(r'^define\s+[^\n@]*@"?([^"(\s]+)"?\s*\(', ll_path.read_text(), flags=re.M))
    return decls


def collect_open_profiles(ordinary: Path, native: Path) -> dict:
    """Deterministic Callgrind (`Ir`) profile collection across the 29 open programs (`--lto=off --no-kernel`).
    Never reads, compiles, or executes any sealed holdout program."""
    if not shutil.which("valgrind"):
        raise SystemExit("valgrind (callgrind) is required for --collect-open-profiles")
    bin_ln = REPO_ROOT / COMPILER
    if not bin_ln.exists():
        if subprocess.run(["lake", "build", "lean-native"], cwd=REPO_ROOT, stdout=sys.stderr).returncode or not bin_ln.exists():
            raise SystemExit("lake build lean-native failed")
    suite = json.loads((ordinary / "suite.json").read_text())["programs"]
    held = {r["name"] for r in suite if r["held_out"]} | set(SEALED_HOLDOUT_IDS)
    head, tail = ((native / f"common/harness.lean.{p}").read_text() for p in ("head", "tail"))
    arch = platform.machine()
    setarch = [shutil.which("setarch"), arch, "-R"] if shutil.which("setarch") else []
    clean = {k: v for k, v in os.environ.items() if not k.startswith("LEAN_NATIVE_")}
    clean["LEAN_NATIVE_TELEMETRY"] = "off"
    profiles: dict[str, dict] = {}
    with tempfile.TemporaryDirectory(prefix="ln-open-prof-") as td:
        tdir = Path(td)

        def profile_one(name: str, src: Path, run_args: list[str]) -> None:
            if is_forbidden_holdout_name(name, held) or is_forbidden_holdout_name(str(src), held):
                raise SystemExit(f"refusing to profile sealed holdout {name}")
            exe = tdir / f"{name}.bin"
            facts_path = tdir / f"{name}.facts.json"
            cg_path = tdir / f"{name}.cg"
            exe.unlink(missing_ok=True)
            facts_path.unlink(missing_ok=True)
            cg_path.unlink(missing_ok=True)
            r = subprocess.run(
                [str(bin_ln), "build-exe", str(src), "-o", str(exe), "--backend=hybrid", "--no-kernel", "--lto=off",
                 "--opt-facts", str(facts_path)],
                cwd=REPO_ROOT, env=clean, capture_output=True, text=True,
            )
            if r.returncode:
                raise SystemExit(f"build-exe failed while profiling {name}: {r.stderr[-500:]}")
            local_decls = local_decls_from_build(json.loads(facts_path.read_text()), Path(f"{exe}.lnir.ll"))
            cmd = [*setarch, "valgrind", "--tool=callgrind", "--compress-strings=no", "--compress-pos=no",
                   "--separate-callers=2", f"--callgrind-out-file={cg_path}", str(exe), *run_args]
            rc = subprocess.run(cmd, cwd=tdir, env=clean, capture_output=True, text=True)
            if rc.returncode:
                raise SystemExit(f"callgrind run failed on {name}: {rc.stderr[-500:]}")
            parsed = parse_callgrind_profile(cg_path.read_text(errors="replace"), local_decls)
            parsed["profile_args"] = list(run_args)
            profiles[name] = parsed
            sys.stderr.write(f"[profiles] {name}: {profiles[name]['samples']} Ir across {len(profiles[name]['decls'])} decls\n")

        for row in sorted(suite, key=lambda r: r["name"]):
            if row.get("held_out") or is_forbidden_holdout_name(row["name"], held):
                continue
            n_scaled = max(1000, min(int(row["n"]), 20_000))
            profile_one(row["name"], ordinary / "programs" / f"{row['name']}.lean", [str(n_scaled), "1"])
        for src in sorted((native / "programs").glob("*/naive.lean")):
            prog = src.parent.name
            if is_forbidden_holdout_name(prog, held) or is_forbidden_holdout_name(str(src), held):
                continue
            wrapped = tdir / f"{prog}.lean"
            wrapped.write_text(head + src.read_text() + tail)
            n_small = NATIVE_BENCH_SMALL_N.get(prog, 1024)
            profile_one(prog, wrapped, [str(n_small), "1"])
    validate_profiles_dict(profiles, held)
    return dict(sorted(profiles.items()))


def collect_decisions(ordinary: Path, native: Path, profiles: Path | None) -> dict:
    bin_ln = REPO_ROOT / COMPILER
    prof = json.loads(profiles.read_text()) if profiles else {}
    held_check = {r["name"] for r in json.loads((ordinary / "suite.json").read_text())["programs"] if r["held_out"]} | set(SEALED_HOLDOUT_IDS)
    if prof:
        validate_profiles_dict(prof, held_check)
    collected_from = built_origin(ordinary, native)

    held = {r["name"] for r in json.loads((ordinary / "suite.json").read_text())["programs"] if r["held_out"]} | set(SEALED_HOLDOUT_IDS)
    head, tail = ((native / f"common/harness.lean.{p}").read_text() for p in ("head", "tail"))
    groups: dict[str, list[dict]] = {g: [] for g in CORPUS_GROUPS}
    with tempfile.TemporaryDirectory(prefix="ln-opt-dec-") as td:
        def ask(name: str, command: str, src: Path, flag: str, *options: str) -> dict:
            out = Path(td) / "facts.json"
            out.unlink(missing_ok=True)
            r = subprocess.run([str(bin_ln), command, str(src), "-o", str(Path(td) / "out"), flag, str(out), *options],
                               cwd=REPO_ROOT, env={**os.environ, "LEAN_NATIVE_TELEMETRY": "off"}, capture_output=True, text=True)
            if r.returncode:
                raise SystemExit(f"{command} failed on a corpus program: {'(held out)' if name in held else name + ': ' + r.stderr[-500:]}")
            return json.loads(out.read_text())

        def run(name: str, src: Path, links: bool = True) -> dict:
            row = decision_row(name, ask(name, "emit-llvm", src, "--opt-facts"), prof.get(name))
            # The Lean code itself is the subject, so no kernel replaces it.
            row["clang"] = {lto: clang_row(name, ask(name, "build-exe", src, "--clang-remarks", "--backend=hybrid", "--no-kernel", f"--lto={lto}"),
                                           lto, prof.get(name)) for lto in CLANG_LTO if links}
            return row
        for src in sorted((ordinary / "programs").glob("*.lean")):
            groups["ordinary_held_out" if src.stem in held else "ordinary"].append(run(src.stem, src))
        for src in sorted((native / "programs").glob("*/naive.lean")):
            wrapped = Path(td) / f"{src.parent.name}.lean"
            wrapped.write_text(head + src.read_text() + tail)
            groups["native_benchmarks"].append(run(src.parent.name, wrapped))
        for rel in REAL_WORLD_MODULES:
            groups["real_world"].append(run(rel, REPO_ROOT / rel, links=False))
    seen = [r for g, rows in groups.items() if g != "ordinary_held_out" for r in rows]
    groups["ordinary_held_out"] = [seal_stock(add_rows("aggregate", groups["ordinary_held_out"]), seen)]
    if origin(ordinary, native) != collected_from:
        raise SystemExit("the compiler or the sources changed during the collection")
    return {"schema_version": DECISIONS_SCHEMA, "groups": groups, "collected_from": collected_from}


def summarize_decisions(ev: dict, catalog: list[dict]) -> dict:
    check_decisions(ev, catalog)
    sums = {g: add_rows(g, ev["groups"][g]) for g in CORPUS_GROUPS}
    total = add_rows("total", list(sums.values()))
    # Without the key every program with such a site lacks a profile; a mean of 0 would say more than is known.
    mean = lambda c: round(c["time_permille"] / total["profiled"]) if "time_permille" in c else None
    stages = []
    for i, c in enumerate(catalog):
        s, rows = total["stages"][i], []
        for reason in c["reasons"] + [r for r in c["stops"] if r in s["reasons"]]:
            cell = s["reasons"].get(reason, {"sites": 0, "programs": 0})
            rows.append({"reason": reason, "sites": cell["sites"], "programs": cell["programs"],
                         "share_of_sites_permille": round(1000 * cell["sites"] / s["considered"]) if s["considered"] else 0,
                         "programs_by_group": {g: sums[g]["stages"][i]["reasons"].get(reason, {"programs": 0})["programs"]
                                               for g in CORPUS_GROUPS},
                         "mean_time_permille": mean(cell)})
        stages.append({"stage": i, "pass": c["pass"], "runs": c["runs"], **{k: s[k] for k in ("considered", "applied", "not_applied")},
                       "programs_applied": s["applied_in"]["programs"], "mean_time_permille_applied": mean(s["applied_in"]),
                       "reasons": sorted(rows, key=lambda r: (-r["sites"], r["reason"]))})
    return {"collected_from": ev["collected_from"], "programs": {g: sums[g]["programs"] for g in CORPUS_GROUPS},
            "profile_kind": "valgrind_callgrind_Ir" if total["profiled"] else None,
            "profiled": {g: sums[g]["profiled"] for g in CORPUS_GROUPS}, "stages": stages,
            "once_more": total["once_more"], "clang": summarize_clang(ev),
            "stock_time": {"mean_permille": round(total["stock_time"]["permille"] / max(1, total["profiled"])),
                           "programs_over_half": total["stock_time"]["programs_over_half"]},
            "stock_reasons": [{"when": k, "reason": r, "functions": c["functions"], "programs": c["programs"], "mean_time_permille": mean(c)}
                              for k in STOCK_KINDS for r, c in sorted(total["stock_reasons"][k].items())],
            "unresolved_callees": [{"callee": t, "functions": c["functions"], "programs": c["programs"], "mean_time_permille": mean(c)}
                                   for t, c in sorted(total["unresolved_callees"].items())],
            "stock_functions": [
                {"when": k, "reason": reason, "template": t, "functions": c["functions"], "programs": c["programs"],
                 "programs_by_group": {g: sums[g]["stock_functions"][k].get(reason, {}).get(t, {"programs": 0})["programs"]
                                       for g in CORPUS_GROUPS}, "mean_time_permille": mean(c)}
                for k in STOCK_KINDS for reason, by in sorted(total["stock_functions"][k].items()) for t, c in sorted(by.items())],
            "hot_stock_functions": [{"program": r["id"], **h} for g in CORPUS_GROUPS for r in ev["groups"][g] for h in r.get("hot", [])]}


def summarize_clang(ev: dict) -> list[dict]:
    """One entry per LTO mode, pass and set of programs. The two suites stay apart: a claim made on one is tested on the other."""
    sets = {"ordinary": ("ordinary", "ordinary_held_out"), "native_benchmarks": ("native_benchmarks",)}
    out = []
    for suite, groups in sets.items():
        total = add_rows(suite, [r for g in groups for r in ev["groups"][g]])
        mean = lambda c: round(c["time_permille"] / total["profiled"]) if "time_permille" in c else None
        for lto in CLANG_LTO:
            for name in CLANG_PASSES:
                s = total["clang"][lto][name]
                show = lambda c: {**{k: c[k] for k in ("sites", "functions", "programs")}, "mean_time_permille": mean(c)}
                out.append({"suite": suite, "suite_programs": total["programs"], "lto": lto, "pass": name, "considered": s["considered"],
                            "applied": show(s["applied"]), "refused": show(s["refused"]), "cannot_tell": show(s["cannot_tell"]),
                            "call_functions": s["call_functions"], "sole": s["sole"],
                            "named": [{"reason": r, "sites": n} for r, n in sorted(s["named"].items(), key=lambda x: (-x[1], x[0]))],
                            "reasons": sorted(({"reason": r, "call": r in CLANG_CALLS, **show(c)} for r, c in s["reasons"].items()),
                                              key=lambda r: (-r["sites"], r["reason"]))})
    return out


def render_clang(rows: list[dict]) -> list[str]:
    time = lambda v: "not measured" if v is None else f"{v / 10:.1f} %"
    label = {"ordinary": "ordinary", "native_benchmarks": "native-benchmarks"}
    lines = ["", "### What clang's vectorizers did with this code", "",
             "`build-exe --clang-remarks` (hybrid, `--no-kernel`), Lean functions only, those compiled by stock Lean included; the runtime "
             "is left out. `loop-vectorize`: a site is a loop. `slp-vectorizer`: a site is a group of scalar operations. `thin` is the default "
             "of a hybrid build; there the linker inlines first, so the loops are not the same ones as with `off`.", "",
             "**These are counts of code sites, not speed.** The reasons are clang's names. A loop with several reasons has the call as its "
             "reason if one is there, else the first that clang gives. **So a call as the reason does not mean "
             "that the loop would be vectorized without it**: the second table counts every obstacle that clang names at a refused loop. The programs of "
             "native-benchmarks share a harness, and its functions count in each.", "",
             "clang writes remarks and not loops. Where the remarks of a function do not say which loop they belong to, the group is under "
             "`Cannot tell` and in no other column. A loop about which clang writes nothing is not counted at all.", "",
             "| Suite | LTO | Pass | Sites | Vectorized | Cannot tell | Functions with a refusal | Of these with a call | Refused sites with one obstacle only | Callgrind Ir in functions with a refusal |",
             "| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"]
    for r in rows:
        calls = r["call_functions"]
        with_call = f"{calls} ({100 * calls / max(1, r['refused']['functions']):.0f} %)" if r["pass"] == "loop-vectorize" else "does not apply"
        lines.append(f"| {label[r['suite']]} ({r['suite_programs']}) | {r['lto']} | `{r['pass']}` | {r['considered']} | {r['applied']['sites']} | "
                     f"{r['cannot_tell']['sites']} | {r['refused']['functions']} | {with_call} | {r['sole']} of {r['refused']['sites']} | {time(r['refused']['mean_time_permille'])} |")
    lines += ["", "| Suite | LTO | Pass | Refused sites | Obstacles named, with the number of sites |", "| :--- | :--- | :--- | ---: | :--- |"]
    for r in rows:
        lines.append(f"| {label[r['suite']]} | {r['lto']} | `{r['pass']}` | {r['refused']['sites']} | "
                     + ", ".join(f"`{x['reason']}` {x['sites']}" for x in r["named"]) + " |")
    lines += ["", "By the one reason of each site:", "", "| Suite | LTO | Pass | Reason | Sites | Functions | Programs | Callgrind Ir in such functions |",
              "| :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: |"]
    for r in rows:
        for x in r["reasons"]:
            lines.append(f"| {label[r['suite']]} | {r['lto']} | `{r['pass']}` | `{x['reason']}` | {x['sites']} | {x['functions']} | "
                         f"{x['programs']} | {time(x['mean_time_permille'])} |")
    return lines


def render_decisions(d: dict) -> list[str]:
    pr, n, src, profiled = d["programs"], sum(d["programs"].values()), d["collected_from"], sum(d["profiled"].values())
    time = lambda v: "no profile" if v is None else f"{v / 10:.1f} %"
    lines = [
        "", "## 4. Sites with and without a Rewrite", "",
        f"`emit-llvm --opt-facts` over {n} programs: {pr['ordinary'] + pr['ordinary_held_out']} ordinary programs "
        f"({pr['ordinary_held_out']} held out, only in the sums), {pr['native_benchmarks']} of native-benchmarks (with its harness), "
        f"{pr['real_world']} real modules. Compiler built from `{src['lean_native'][:12]}` (tree `{src['lean_native_tree'][:12]}`, "
        f"SHA-256 of the binary `{src['lean_native_sha256'][:12]}`), ordinary suite `{src['ordinary'][:12]}`, "
        f"native-benchmarks `{src['native_benchmarks'][:12]}`. Later compiler changes show only after a new `--collect-decisions`.", "",
        "**These are counts of code sites, not speed.** A reason is the answer of the pass's own decision, not an "
        "interpretation; `stopped-at-…` names the instruction where its walk ended. A pass that runs twice has two stages and counts a site in both.", "",
        "The Callgrind Ir columns say `no profile`: no Callgrind Ir profile was supplied for this collection." if not profiled else
        f"Callgrind Ir column: mean share of dynamic instructions (Valgrind Callgrind `Ir`, not wall-clock CPU sampling) in declarations that hold at least one such site, absorbed runtime calls included, over "
        f"{sum(d['profiled'].values())} profiled open programs. It measures deterministic instruction-fetch weight, is no wall-clock latency or gain estimate, and does not add up. "
        f"No profile exists for {n - sum(d['profiled'].values())} programs"
        + (" (the 8 sealed holdouts and the real modules, which have no `main`)." if d["profiled"]["real_world"] == 0 and d["profiled"]["ordinary_held_out"] == 0 else "."), "",
        "| Stage | Pass | Runs | Considered | Applied | Not applied | Programs with a rewrite | Callgrind Ir in rewritten declarations |",
        "| ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: |",
    ]
    for s in d["stages"]:
        lines.append(f"| {s['stage']} | `{s['pass']}` | `{s['runs']}` | {s['considered']} | {s['applied']} | {s['not_applied']} | "
                     f"{s['programs_applied']} of {n} | {time(s['mean_time_permille_applied'])} |")
    lines += ["", "Programs: all (ordinary open / ordinary held out / native-benchmarks / real modules).", "",
              "| Stage | Pass | Reason | Sites | Share of the stage's sites | Programs | Callgrind Ir in such declarations |",
              "| ---: | :--- | :--- | ---: | ---: | :--- | ---: |"]
    shown: dict[str, dict] = {}
    for s in d["stages"]:
        seen = [r for r in s["reasons"] if r["sites"]]
        if seen and s["pass"] in shown and shown[s["pass"]]["reasons"] == s["reasons"]:
            lines.append(f"| {s['stage']} | `{s['pass']}` | same rows as stage {shown[s['pass']]['stage']} | | | | |")
            continue
        shown[s["pass"]] = s
        for r in seen:
            split = " / ".join(str(r["programs_by_group"][g]) for g in CORPUS_GROUPS)
            lines.append(f"| {s['stage']} | `{s['pass']}` | `{r['reason']}` | {r['sites']} | "
                         f"{r['share_of_sites_permille'] / 10:.1f} % | {r['programs']} ({split}) | {time(r['mean_time_permille'])} |")
    unseen: dict[str, set] = {}
    for s in d["stages"]:
        unseen.setdefault(s["pass"], {r["reason"] for r in s["reasons"]}).intersection_update(r["reason"] for r in s["reasons"] if not r["sites"])
    lines += ["", "Reasons on the closed lists that no site had: "
              + "; ".join(f"`{p}`: " + ", ".join(f"`{r}`" for r in sorted(rs)) for p, rs in unseen.items() if rs) + ".", "",
              "Missed optimizations: every pass once more on the finished module. `signed-div-branch` is left out, because it finds its own "
              "division again behind its branch.", "",
              "| Pass | Declarations it still changes | Programs |", "| :--- | ---: | ---: |",
              *(f"| `{p}` | {c['declarations']} | {c['programs']} of {n} |" for p, c in d["once_more"].items()), "",
              "### Functions left to stock Lean", "",
              "No rewrite of any pass is in their machine code. Each function has one reason."
              + (f" They hold {d['stock_time']['mean_permille'] / 10:.1f} % of the dynamic instructions (`Callgrind Ir`, "
              f"mean over the {profiled} profiled open programs) and more than half in {d['stock_time']['programs_over_half']} "
              "of them. These shares add up. They bound dynamic instruction share, not wall-clock time or what a rewrite would gain." if profiled else ""), "",
              "`never reached`: refused before the first pass. `fell back`: the passes ran, then the result was dropped.", "",
              "| When | Reason | Functions | Programs | Callgrind Ir in them |", "| :--- | :--- | ---: | ---: | ---: |"]
    label = {"never_reached_a_pass": "never reached", "fell_back_after_the_passes": "fell back"}
    hottest = lambda v: -1 if v is None else v
    for r in sorted(d["stock_reasons"], key=lambda r: (-hottest(r["mean_time_permille"]), r["reason"])):
        lines.append(f"| {label[r['when']]} | `{r['reason']}` | {r['functions']} | {r['programs']} | {time(r['mean_time_permille'])} |")
    lines += ["", "What the functions that fell back call and nothing provides. One can lack several, so these shares do not add up:", "",
              "| Callee | Functions | Programs | Callgrind Ir in them |", "| :--- | ---: | ---: | ---: |"]
    for r in sorted(d["unresolved_callees"], key=lambda r: (-hottest(r["mean_time_permille"]), r["callee"])):
        lines.append(f"| `{r['callee']}` | {r['functions']} | {r['programs']} | {time(r['mean_time_permille'])} |")
    clang = render_clang(d["clang"])
    if not profiled:  # the two tables below list functions by their Ir weight
        return lines + clang
    lines += ["", "By the library function they are copies of (0.1 % of Callgrind Ir or more; programs: all, then the four groups as above):", "",
              "| Copy of | When | Reason | Functions | Programs | Callgrind Ir in them |", "| :--- | :--- | :--- | ---: | :--- | ---: |"]
    for r in sorted(d["stock_functions"], key=lambda r: (-hottest(r["mean_time_permille"]), r["reason"], r["template"])):
        if r["mean_time_permille"]:
            split = " / ".join(str(r["programs_by_group"][g]) for g in CORPUS_GROUPS)
            lines.append(f"| `{r['template']}` | {label[r['when']]} | `{r['reason']}` | {r['functions']} | {r['programs']} ({split}) | {time(r['mean_time_permille'])} |")
    lines += ["", f"Each such function with {HOT_PERMILLE / 10:.0f} % or more of its program's Callgrind Ir (open programs only):", "",
              "| Program | Function | When | Reason | Callgrind Ir |", "| :--- | :--- | :--- | :--- | ---: |"]
    for h in sorted(d["hot_stock_functions"], key=lambda h: (-h["time_permille"], h["program"], h["function"])):
        lines.append(f"| `{h['program']}` | `{h['function']}` | {label[h['when']]} | `{h['reason']}` | {time(h['time_permille'])} |")
    return lines + clang


def build_snapshot(root: Path = REPO_ROOT) -> dict:
    issues = scan_anti_specialization(root)
    if issues:
        raise ValueError("Anti-specialization firewall violated:\n" + "\n".join(issues))
    ledger = collect_consolidation_ledger(root)
    if not ledger["tcb_footprint"]["within_cap"]:
        raise ValueError("TRUSTED.md entry cap (> 6) exceeded")
    pf = collect_partitions_and_funnel(root)
    return {
        "schema_version": SCHEMA, "firewall_violations": [],
        "knowledge_tiers": collect_knowledge_tiers(root, ledger),
        "consolidation_ledger": ledger,
        "partitions": pf["partitions"], "committed_survival_funnel": pf["committed_survival_funnel"],
        "optimization_decisions": summarize_decisions(
            json.loads((root / DECISIONS_JSON.relative_to(REPO_ROOT)).read_text()), decision_catalog(root)),
    }


def dump_compact_json(doc: dict) -> str:
    items = [f'  {json.dumps(k)}: {json.dumps(doc[k], sort_keys=True)}' for k in sorted(doc)]
    return "{\n" + ",\n".join(items) + "\n}\n"


def render_markdown(doc: dict) -> str:
    kt, cl, pt = doc["knowledge_tiers"], doc["consolidation_ledger"], doc["partitions"]
    tcb = cl["tcb_footprint"]
    lines = [
        "# Optimization Coverage Observatory & Consolidation Ledger", "",
        f"Schema: `{doc['schema_version']}` · Anti-specialization firewall: `PASS` (`0` violations)", "",
        "## 1. Six-Tier Optimization Knowledge Counts (Non-Conflated)", "",
        "| Tier | Count |", "| :--- | ---: |",
        f"| 1. Extracted examples | {kt['extracted_examples']} |",
        f"| 2. Distinct rules | {kt['distinct_rules']} |",
        f"| 3. Generalized theorem families | {kt['generalized_theorem_families']} |",
        f"| 4. Verified mathematical statements (`AxiomAudit`) | {kt['verified_mathematical_statements']} |",
        f"| 5. Integrated certified transformations | {kt['integrated_certified_transformations']} |",
        f"| 6. Empirically profitable transformations (`benchmarkGate` passed) | {kt['empirically_profitable_transformations']} |", "",
        "## 2. Consolidation & Via-Negativa Debt Ledger", "",
        "| Metric | Current Value |", "| :--- | ---: |",
        f"| Active algebra representations (target: consolidate 5 -> 1 shared bridge) | {cl['active_algebra_islands']} |",
        f"| `WordPeephole.rewriteOp` monolithic dispatch arms | {cl['word_peephole_op_dispatch_arms']} |",
        f"| `CongruenceDag.DagStep` hardcoded algebraic constructors | {cl['congruence_dag_hardcoded_rule_constructors']} |",
        f"| `Driver/Optimize.lean` raw string-emitted helper theorems | {cl['optimize_raw_string_theorems']} |",
        f"| `PipelineRefines.lean` manual `ModRefines.mono_adm` calls | {cl['manual_pipeline_mono_adm_calls']} |",
        f"| Trusted entries (`TRUSTED.md`, hard cap `<= {tcb['trusted_entry_cap']}`) | {tcb['trusted_entry_count']} |",
        f"| Trusted files / total trusted LOC | {tcb['trusted_files']} files / {tcb['trusted_loc']} LOC |", "",
        "## 3. Partitioned Corpus & 4-Stage Survival Funnel", "",
        f"- **Open discovery workloads**: `{len(pt['discovery_open'])}`",
        f"- **Sealed held-out workload IDs (firewall-enforced)**: `{len(pt['held_out_sealed_ids'])}` (`{', '.join(pt['held_out_sealed_ids'])}`)",
        f"- **Real-world application modules**: `{len(pt['real_world_applications'])}`", "",
        "| Artifact | Workload | 1. IR Fires | 2. Survives Lowering | 3. Improves Code | 4. Improves Time |",
        "| :--- | :--- | :---: | :---: | :---: | :---: |",
    ]
    fmt = lambda v: "unmeasured" if v is None else ("yes" if v else "no")
    for r in doc["committed_survival_funnel"]:
        lines.append(
            f"| `{r['id']}` | `{r['workload_id']}` | {fmt(r['stage1_ir_fires'])} | "
            f"{fmt(r['stage2_survives_lowering'])} | {fmt(r['stage3_improves_machine_code'])} | {fmt(r['stage4_improves_execution_time'])} |"
        )
    lines += render_decisions(doc["optimization_decisions"])
    return "\n".join(lines) + "\n"


def measure_live(files: list[str], runs: int = 11, bin_override: str | None = None) -> dict:
    bin_ln = Path(bin_override).resolve() if bin_override else (REPO_ROOT / ".lake/build/bin/lean-native")
    if not bin_ln.exists():
        raise SystemExit(f"missing {bin_ln}; run lake build lean-native or pass --lean-native-bin")
    work_root = bin_ln.parents[3] if len(bin_ln.parents) > 3 and (bin_ln.parents[3] / ".lake").exists() else REPO_ROOT
    env = {**os.environ, "LEAN_NATIVE_TELEMETRY": "off"}
    rows = []
    with tempfile.TemporaryDirectory(prefix="ln-opt-obs-") as td:
        tdir = Path(td)
        for rel in (files or ["benchmarks/EqualArgsBenchmark.lean"]):
            src = (REPO_ROOT / rel).resolve()
            stem = src.stem
            r_opt = subprocess.run([str(bin_ln), "optimize", str(src), "--out-dir", str(tdir / f"opt_{stem}"), "--runs", str(runs)],
                                   cwd=work_root, env=env, check=True, capture_output=True, text=True)
            rec = json.loads(r_opt.stdout.strip().splitlines()[-1]) if r_opt.stdout.strip().endswith("}") else {}
            changed_decls = {c["decl"] for c in rec.get("cones", []) if c.get("changed_by_passes") or c.get("dag_landed")}
            ir_fires = len(changed_decls) > 0
            bin_ref, bin_hyb = tdir / f"{stem}.ref", tdir / f"{stem}.hyb"
            subprocess.run([str(bin_ln), "build-exe", str(src), "-o", str(bin_ref), "--backend=lake-llvm", "--lto=thin"],
                           cwd=work_root, env=env, check=True, capture_output=True)
            subprocess.run([str(bin_ln), "build-exe", str(src), "-o", str(bin_hyb), "--backend=hybrid", "--lto=thin"],
                           cwd=work_root, env=env, check=True, capture_output=True)
            def disasm_stats(bpath: Path, syms: set[str]) -> tuple[str, int, int]:
                if not shutil.which("objdump"):
                    return hashlib.sha256(bpath.read_bytes()).hexdigest(), bpath.stat().st_size, 0
                out = subprocess.check_output(["objdump", "-d", str(bpath)], text=True)
                keep, active = [], False
                for l in out.splitlines():
                    m = re.match(r"^[0-9a-f]+\s+<([^>]+)>:$", l)
                    if m:
                        active = (m.group(1) in syms) if syms else m.group(1).startswith("l_")
                    elif active and re.match(r"^\s+[0-9a-f]+:\t", l):
                        keep.append(l)
                rc_expensive = sum(1 for l in keep if any(k in l for k in ("lean_inc", "lean_dec", "alloc_ctor", "lean_box", "\tdiv", "\tidiv")))
                return hashlib.sha256("\n".join(l.split("\t")[-1] for l in keep).encode()).hexdigest(), len(keep), rc_expensive
            h_ref, ins_ref, rc_ref = disasm_stats(bin_ref, changed_decls)
            h_hyb, ins_hyb, rc_hyb = disasm_stats(bin_hyb, changed_decls)
            survives = ir_fires and (h_ref != h_hyb)
            improves_code = survives and (ins_hyb < ins_ref or rc_hyb < rc_ref)
            rows.append({
                "source": rel, "changed_decl_count": len(changed_decls),
                "stage1_ir_fires": ir_fires, "stage2_survives_lowering": survives,
                "stage3_improves_machine_code": improves_code,
                "stage4_improves_execution_time": bool(rec.get("gate_passed")),
                "aa_spread_permille": rec.get("aa_spread_permille"), "ab_gain_permille": rec.get("ab_gain_permille"),
                "changed_insns_ref": ins_ref, "changed_insns_hybrid": ins_hyb,
                "changed_rc_div_ref": rc_ref, "changed_rc_div_hybrid": rc_hyb,
            })
    return {"schema_version": SCHEMA + ".live", "runs": runs, "results": rows}


def run_self_test() -> None:
    d1, d2 = dump_compact_json(build_snapshot()), dump_compact_json(build_snapshot())
    assert d1 == d2, "non-deterministic snapshot"
    doc = json.loads(d1)
    assert doc["knowledge_tiers"]["empirically_profitable_transformations"] >= 1
    assert doc["consolidation_ledger"]["word_peephole_op_dispatch_arms"] == 0
    assert doc["consolidation_ledger"]["active_algebra_islands"] == 1
    assert doc["consolidation_ledger"]["tcb_footprint"]["within_cap"] is True
    by_id = {r["id"]: r for r in doc["committed_survival_funnel"]}
    assert by_id["WL-CRYPTO-SIPROUND.optimize-pipeline"]["stage1_ir_fires"] is False
    assert by_id["WL-CRYPTO-SIPROUND.backend-lnir"]["stage2_survives_lowering"] is False
    assert by_id["WL-NUM-HOTPOLY.optimize-pipeline"]["stage4_improves_execution_time"] is False
    assert scan_snippet_for_specialization("LeanNative/Transform/Foo.lean", 'if d.name == "nqueens" then x')
    assert scan_snippet_for_specialization("LeanNative/Transform/Foo.lean", 'if "lean_user_fn" = d.name then x')
    assert scan_snippet_for_specialization("LeanNative/Analysis/Bar.lean", "def editDistanceHack := 1")
    assert scan_snippet_for_specialization("LeanNative/Transform/Baz.lean", "if d.structuralHash == 42 then y")
    assert not scan_snippet_for_specialization("LeanNative/Transform/Ok.lean", '-- nqueens in comment\nif fn.name == "lean_native_rt_box" then x')
    decision_self_test()
    profile_self_test()
    origin_self_test()
    print("optimization_observatory self-test: PASS (62 checks, including epistemic, firewall, profile & decision-record mutants)")


def decision_self_test() -> None:
    catalog, text = decision_catalog(), DECISIONS_JSON.read_text()
    check_decisions(json.loads(text), catalog)

    def caught(message: str, fault) -> None:
        ev = json.loads(text)
        ev = fault(ev, ev["groups"]["ordinary"][0]) or ev
        try:
            summarize_decisions(ev, catalog)
        except ValueError as e:
            assert message in str(e), f"wrong finding for a planted fault: {e}"
        else:
            raise AssertionError(f"planted fault not caught: {message}")

    def rename(ev: dict, row: dict) -> None:
        reasons = next(s["reasons"] for s in row["stages"] if s["reasons"])
        reasons["free-text"] = reasons.pop(next(iter(reasons)))

    def misfile(ev: dict, row: dict) -> None:
        s = next(s for s in row["stages"] if s["not_applied"])
        s["not_applied"] -= 1
        s["applied"] += 1

    def misplace(ev: dict, row: dict) -> None:
        reasons = next(s["reasons"] for s, c in zip(row["stages"], catalog) if s["reasons"] and not c["stops"])
        reasons["stopped-at-return"] = reasons.pop(next(iter(reasons)))

    caught("what it was collected from", lambda ev, row: ev["collected_from"].pop("lean_native_sha256") and None)
    caught("what it was collected from", lambda ev, row: ev["collected_from"].update(lean_native="HEAD"))
    caught("unknown reason free-text", rename)
    caught("unknown reason stopped-at-return", misplace)
    caught("stages differ from defaultPasses", lambda ev, row: row["stages"].pop() and None)
    caught("stages differ from defaultPasses", lambda ev, row: row["stages"].insert(0, row["stages"].pop()))
    caught("is not considered", lambda ev, row: row["stages"][0].update(considered=row["stages"][0]["considered"] + 1))
    caught("is not considered", lambda ev, row: row["stages"][0].update(applied=row["stages"][0]["applied"] + 1))
    caught("reasons do not add up", misfile)
    caught("names its functions", lambda ev, row: ev["groups"]["ordinary_held_out"][0].update(hot=[]))
    caught("of a reason do not add up", lambda ev, row: next(c for r in ev["groups"]["ordinary"] for k in r["stock_reasons"].values()
                                                             for c in k.values()).update(functions=99))
    caught("kind of stock function", lambda ev, row: row["stock_functions"].popitem() and None)
    caught("time in stock functions", lambda ev, row: row["stock_time"].update(permille=row["stock_time"]["permille"] + 500))
    caught("without a program", lambda ev, row: next(c for r in ev["groups"]["ordinary"] for k in r["stock_functions"].values()
                                                     for by in k.values() for c in by.values()).update(functions=0))
    assert template_of("l___private_Init_While_0__repeatM_erased___at___00f_spec__0___redArg") == "repeatM_erased"
    assert template_of("l_f") == "own code"
    caught("misses a pass", lambda ev, row: row["once_more"].popitem() and None)
    caught("more programs than", lambda ev, row: row["once_more"]["inline-cases"].update(declarations=0, programs=1))
    caught("row of its own", lambda ev, row: row.update(id=SEALED_HOLDOUT_IDS[0]))
    caught("row of its own", lambda ev, row: ev["groups"]["ordinary_held_out"][0].update(id=SEALED_HOLDOUT_IDS[0]))
    caught("misses a corpus group", lambda ev, row: ev["groups"].pop("real_world") and None)
    loops = lambda row: row["clang"]["off"]["loop-vectorize"]
    caught("if and only if the program can be linked", lambda ev, row: row["clang"].pop("thin") and None)
    caught("if and only if the program can be linked", lambda ev, row: ev["groups"]["real_world"][0].update(clang=row["clang"]))
    caught("clang's remarks miss a pass", lambda ev, row: row["clang"]["thin"].pop("slp-vectorizer") and None)
    caught("clang's sites do not add up", lambda ev, row: loops(row).update(considered=loops(row)["considered"] + 1))
    caught("clang's sites do not add up", lambda ev, row: loops(row)["reasons"].popitem() and None)
    caught("no name of a remark", lambda ev, row: loops(row)["reasons"].update({"loop not vectorized": loops(row)["reasons"].popitem()[1]}))
    caught("more functions than sites", lambda ev, row: loops(row)["refused"].update(functions=loops(row)["refused"]["sites"] + 1))
    caught("what clang names does not fit", lambda ev, row: loops(row)["named"].popitem() and loops(row)["named"].clear())
    caught("what clang names does not fit", lambda ev, row: loops(row).update(sole=loops(row)["refused"]["sites"] + 1))
    caught("clang's reasons do not fit", lambda ev, row: loops(row)["refused"].update(functions=0, programs=0))
    caught("the functions with a call do not fit", lambda ev, row: loops(row).update(call_functions=loops(row)["refused"]["functions"] + 1))
    caught("more functions than sites", lambda ev, row: loops(row)["cannot_tell"].update(functions=loops(row)["cannot_tell"]["sites"] + 1))
    # Two loops of one function are two sites and one function, also in the count of functions with a call when there are two
    # names for one; what cannot be told is in no other count; an unknown format is refused.
    call = CLANG_CALLS[0]
    remark = {"schema": CLANG_SCHEMA, "lto": "off", "stages": [{"pass": "loop-vectorize", "considered": 3, "cannot_tell": 1, "decisions": [
        {"decl": "l_f", "reason": call, "obstacles": {call: 2}}, {"decl": "l_g"},
        {"decl": "l_h", "outcome": "cannot-tell", "remarks": {"UnsafeDep": 1}},
        {"decl": "l_f", "reason": "OtherCall", "obstacles": {"OtherCall": 1, "UnsafeDep": 1}}]}]}
    with unittest.mock.patch.dict(globals(), CLANG_CALLS=(call, "OtherCall")):
        got = clang_row("x", remark, "off", {"samples": 10, "decls": {"l_f": 5}})["loop-vectorize"]
    assert got["refused"] == {"sites": 2, "functions": 1, "programs": 1, "time_permille": 500} and got["applied"]["sites"] == 1
    assert got["sole"] == 1 and got["named"] == {call: 1, "OtherCall": 1, "UnsafeDep": 1}
    assert got["call_functions"] == 1 and got["cannot_tell"]["sites"] == 1
    shown = {"suite": "ordinary", "suite_programs": 1, "lto": "off", "pass": "loop-vectorize", "considered": 3, "sole": 1, "named": [],
             "applied": got["applied"], "refused": {**got["refused"], "mean_time_permille": 500}, "cannot_tell": got["cannot_tell"],
             "call_functions": 1, "reasons": [{"reason": r, "call": True, "mean_time_permille": 500, **c} for r, c in got["reasons"].items()]}
    assert "| 3 | 1 | 1 | 1 | 1 (100 %) | 1 of 2 | 50.0 % |" in "\n".join(render_clang([shown]))
    for bad in ({**remark, "schema": "lean-native-clang-remarks/1"}, {**remark, "lto": "thin"}, {**remark, "note": "clang wrote no remarks"},
                {**remark, "stages": [{**remark["stages"][0], "cannot_tell": 0}]}):
        try:
            clang_row("x", bad, "off", None)
        except ValueError:
            continue
        raise AssertionError("another format of the remarks, or a file without any, was accepted")
    # Held-out names appear in the evidence nowhere, and the report calls the numbers counts.
    assert not any(f'"{h}"' in text for h in SEALED_HOLDOUT_IDS)
    summary = summarize_decisions(json.loads(text), catalog)
    assert "not speed" in "\n".join(render_decisions(summary))
    # The table names the function that the stage runs: the first one is `InlineCases` behind its check.
    assert "| 0 | `inline-cases` | `InlineGuard.runModule` | " in "\n".join(render_decisions(summary))
    # Without a profile the report claims no share of dynamic instructions.
    bare = "\n".join(render_decisions({**summary, "profiled": dict.fromkeys(CORPUS_GROUPS, 0)}))
    assert "no Callgrind Ir profile was supplied" in bare and "of the dynamic instructions" not in bare
    # What clang said is counted, not timed, so it is there without a profile too.
    assert "\n".join(render_clang(summary["clang"])) in bare


def profile_self_test() -> None:
    cg = "\n".join([
        "positions: line", "events: Ir",
        "fn=_start", "1 100", "cfn=l_outer", "calls=1 1", "1 900",
        "fn=l_outer", "10 200", "cfn=lean_apply_1", "calls=1 12", "12 700",
        "fn=lean_apply_1", "5 50", "cfn=l_inner", "calls=1 6", "6 650",
        "fn=l_inner", "20 250", "cfn=lean_nat_add", "calls=10 21", "21 400",
        "fn=lean_nat_add", "3 400", "summary: 1000",
    ])
    got = parse_callgrind_profile(cg, {"l_outer", "l_inner"})
    assert got == {"profile_kind": "valgrind_callgrind_Ir", "samples": 1000, "unattributed_ir": 100,
                   "decls": {"l_inner": 650, "l_outer": 250}}, got
    # Slowly escaping cyclic runtime SCC (exact rational absorption, 0 mass lost)
    cg_cycle = "\n".join([
        "events: Ir", "summary: 1003",
        "fn=L", "1 1", "cfn=A'L", "calls=1 1", "1 1002",
        "fn=A'L", "1 1", "cfn=B'A'L", "calls=1 1", "1 1001",
        "fn=B'A'L", "1 1", "cfn=A'B'A", "calls=1 1", "1 1000",
        "fn=A'B'A", "1 500", "cfn=B'A'B", "calls=100 1", "1 100000",
        "fn=B'A'B", "1 500", "cfn=A'B'A", "calls=100 1", "1 99000",
    ])
    assert parse_callgrind_profile(cg_cycle, {"L"})["decls"] == {"L": 1003}
    # 5,000-deep runtime chain in both lexical name orders (iterative Tarjan SCC, zero RecursionError)
    depth = 5000
    for rev in (False, True):
        nm = (lambda i: f"R{depth - 1 - i:05d}") if rev else (lambda i: f"R{i:05d}")
        chain_lines = ["events: Ir", f"summary: {depth + 1}", "fn=L", "1 1", f"cfn={nm(0)}", "calls=1 1", f"1 {depth}"]
        for i in range(depth):
            chain_lines += [f"fn={nm(i)}", "1 1"]
            if i + 1 < depth:
                chain_lines += [f"cfn={nm(i + 1)}", "calls=1 1", f"1 {depth - 1 - i}"]
        g_chain = parse_callgrind_profile("\n".join(chain_lines), {"L"})
        assert g_chain["decls"] == {"L": depth + 1} and g_chain["unattributed_ir"] == 0, g_chain
    # 55-node (> 48) cyclic runtime ring with 10^15 back-edge weights (exact Q Gaussian elimination, 0 Ir lost)
    k_ring = 55
    ring_lines = [
        "events: Ir", f"summary: {2 + k_ring * 100}",
        "fn=L", "1 1", "cfn=R00", "calls=1 1", "1 1000",
        "fn=M", "1 1", "cfn=R00", "calls=1 1", "1 3000",
    ]
    for i in range(k_ring):
        nxt = f"R{(i + 1) % k_ring:02d}"
        ring_lines += [f"fn=R{i:02d}", "1 100", f"cfn={nxt}", "calls=1000 1", f"1 {10**15}"]
    g_ring = parse_callgrind_profile("\n".join(ring_lines), {"L", "M"})
    assert g_ring["decls"] == {"L": 1 + 25 * k_ring, "M": 1 + 75 * k_ring} and g_ring["unattributed_ir"] == 0, g_ring
    # Closed unreachable runtime cycle + repeated calls= under one cfn=
    cg_closed = "\n".join([
        "events: Ir", "summary: 300", "fn=L", "1 100",
        "fn=C1", "1 100", "cfn=C2", "calls=1 1", "1 200",
        "fn=C2", "1 100", "cfn=C1", "calls=1 1", "1 200",
    ])
    g_closed = parse_callgrind_profile(cg_closed, {"L"})
    assert g_closed["decls"] == {"L": 100} and g_closed["unattributed_ir"] == 200
    cg_rep = "\n".join([
        "events: Ir", "summary: 100",
        "fn=L", "1 10", "cfn=R", "calls=1 1", "1 50", "calls=1 1", "2 40",
        "fn=R", "1 90",
    ])
    assert parse_callgrind_profile(cg_rep, {"L"})["decls"] == {"L": 100}
    for bad_cg in (
        "events: Ir\nsummary: 50\nfn=L\n1 60\n",
        "events: Ir\nfn=L\ncalls=1 1\n1 10\n",
        "positions: line\nevents: Dw\nsummary: 10\nfn=L\n1 10\n",
    ):
        try:
            parse_callgrind_profile(bad_cg, {"L"})
        except ValueError:
            continue
        raise AssertionError(f"bad callgrind text accepted: {bad_cg}")
    for bad in (
        {SEALED_HOLDOUT_IDS[0]: {"samples": 10, "decls": {"l_f": 5}}},
        {SEALED_HOLDOUT_IDS[0].upper(): {"samples": 10, "decls": {"l_f": 5}}},
        {"programs/rle/naive.lean": {"samples": 10, "decls": {"l_f": 5}}},
        {"rle.bin.cg": {"samples": 10, "decls": {"l_f": 5}}},
        {"open_prog": {"samples": True, "decls": {"l_f": 1}}},
        {"open_prog": {"samples": 10, "decls": {"l_f": True}}},
        {"open_prog": {"samples": 0, "decls": {}}},
        {"open_prog": {"samples": 10, "decls": {"l_f": 11}}},
        {"open_prog": {"samples": 10, "decls": {"l_f": 5}}},
        {"open_prog": {"samples": 10, "unattributed_ir": 10, "decls": {"l_f": 10}}},
        {"open_prog": {"samples": 10, "decls": {"l_f": -1}}},
    ):
        try:
            validate_profiles_dict(bad)
        except ValueError:
            continue
        raise AssertionError(f"bad profile accepted: {bad}")


def origin_self_test() -> None:
    """The evidence names the revision that its compiler was built from, whatever binary was there before."""
    with tempfile.TemporaryDirectory(prefix="ln-opt-origin-") as td:
        root, tools = Path(td) / "repo", Path(td) / "tools"
        source, compiler = root / "source", root / COMPILER
        compiler.parent.mkdir(parents=True)
        tools.mkdir()
        git = lambda *a: subprocess.run(["git", "-C", str(root), "-c", "user.name=x", "-c", "user.email=x", "-c", "commit.gpgsign=false", *a],
                                        check=True, capture_output=True, text=True).stdout.strip()
        # like Lake, it leaves a binary that is there as it is
        (tools / "lake").write_text(f"#!/bin/sh\n[ -e {COMPILER} ] || cp source {COMPILER}\n")
        (tools / "lake").chmod(0o755)
        source.write_text("committed")
        (root / ".gitignore").write_text(".lake\n")
        git("init", "-q")
        git("add", "-A")
        git("commit", "-q", "-m", "x")

        def refused(message: str, action=lambda: built_origin(root, root, root)) -> None:
            try:
                action()
            except SystemExit as e:
                assert message in str(e), e
            else:
                raise AssertionError(f"not refused: {message}")
        with unittest.mock.patch.dict(os.environ, PATH=f"{tools}:{os.environ['PATH']}"):
            compiler.write_text("of another revision")
            got = built_origin(root, root, root)
            assert compiler.read_text() == "committed" and got["lean_native_sha256"] == hashlib.sha256(b"committed").hexdigest()
            assert got["lean_native"] == git("rev-parse", "HEAD") and got["lean_native_tree"] == git("rev-parse", "HEAD^{tree}")
            assert {k: len(v) for k, v in got.items()} == ORIGIN
            (root / "observatory/evidence").mkdir(parents=True)
            (root / "observatory/evidence/x.json").write_text("generated")
            assert origin(root, root, root) == got
            compiler.write_text("changed")
            assert origin(root, root, root) != got
            for changed in (source, root / "new", root / "observatory/script.py"):
                before = changed.read_text() if changed.exists() else None
                changed.write_text("changed")
                refused("uncommitted changes")
                changed.unlink() if before is None else changed.write_text(before)
            (tools / "lake").write_text("#!/bin/sh\nexit 1\n")
            refused("lake build lean-native failed")
            (tools / "lake").write_text("#!/bin/sh\n")
            refused("lake build lean-native failed")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--measure-live", nargs="*")
    ap.add_argument("--collect-decisions", action="store_true")
    ap.add_argument("--collect-open-profiles", type=Path, help="Write deterministic Callgrind Ir profiles for the 29 open programs")
    ap.add_argument("--ordinary", type=Path, help="benchmarks/ordinary of a checkout that has it")
    ap.add_argument("--native-benchmarks", type=Path, help="checkout of native-benchmarks")
    ap.add_argument("--profiles", type=Path, help='JSON {program: {"samples": n, "decls": {declaration: samples}}}')
    ap.add_argument("--runs", type=int, default=11)
    ap.add_argument("--lean-native-bin", default=None)
    args = ap.parse_args()
    if args.self_test:
        run_self_test()
        return 0
    if args.measure_live is not None:
        print(json.dumps(measure_live(args.measure_live, args.runs, args.lean_native_bin), indent=2))
        return 0
    if args.collect_open_profiles:
        if not (args.ordinary and args.native_benchmarks):
            ap.error("--collect-open-profiles needs --ordinary and --native-benchmarks")
        prof = collect_open_profiles(args.ordinary.resolve(), args.native_benchmarks.resolve())
        args.collect_open_profiles.parent.mkdir(parents=True, exist_ok=True)
        args.collect_open_profiles.write_text(dump_compact_json(prof))
        print(f"wrote {args.collect_open_profiles} ({len(prof)} open programs profiled)")
        return 0
    if args.collect_decisions:
        if not (args.ordinary and args.native_benchmarks):
            ap.error("--collect-decisions needs --ordinary and --native-benchmarks")
        if args.lean_native_bin:
            ap.error("--collect-decisions builds its own compiler: the evidence names the revision of it")
        ev = collect_decisions(args.ordinary.resolve(), args.native_benchmarks.resolve(), args.profiles)
        check_decisions(ev, decision_catalog())
        DECISIONS_JSON.write_text(dump_compact_json(ev))
        print(f"wrote {DECISIONS_JSON.relative_to(REPO_ROOT)}; now run --write")
        return 0
    doc = build_snapshot()
    jtxt, mtxt = dump_compact_json(doc), render_markdown(doc)
    if args.write:
        OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
        OUT_JSON.write_text(jtxt)
        OUT_MD.write_text(mtxt)
        print(f"wrote {OUT_JSON.relative_to(REPO_ROOT)} and {OUT_MD.relative_to(REPO_ROOT)}")
        return 0
    if args.check:
        if not OUT_JSON.exists() or not OUT_MD.exists() or OUT_JSON.read_text() != jtxt or OUT_MD.read_text() != mtxt:
            sys.stderr.write("optimization observatory missing or drifted; run --write\n")
            return 1
        print("optimization_observatory --check: OK")
        return 0
    print(json.dumps({"knowledge_tiers": doc["knowledge_tiers"], "consolidation_ledger": doc["consolidation_ledger"]}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
