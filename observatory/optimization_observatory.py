#!/usr/bin/env python3
"""Optimization Coverage Observatory, Sealed Holdout Firewall & Consolidation Ledger.

Modes:
  --self-test              run determinism, firewall-mutant, and epistemic checks (fail closed)
  --write                  write observatory/evidence/optimization_observatory.json & OPTIMIZATION_REPORT.md
  --check                  verify committed JSON/Markdown match fresh deterministic collection
  --measure-live [FILE..]  run live 4-stage funnel (IR fire -> LLVM -O3 survival -> objdump code -> A/B time)
"""
from __future__ import annotations

import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

OBS_DIR = Path(__file__).resolve().parent
REPO_ROOT = OBS_DIR.parent
OUT_JSON = OBS_DIR / "evidence" / "optimization_observatory.json"
OUT_MD = OBS_DIR / "OPTIMIZATION_REPORT.md"
SCHEMA = "lean-native.optimization_observatory.v1"

SEALED_HOLDOUT_IDS = (
    "calculator", "edit_distance", "hashmap_churn", "priority_queue",
    "records", "rle", "text_format", "union_find",
)
BENCHMARK_IDENTITY_TOKENS = SEALED_HOLDOUT_IDS + (
    "divisor_sum", "walsh_hadamard", "max_subarray", "chacha20", "nqueens",
    "crc32c", "expr_trees", "lower_bound", "compaction", "bignum_fib",
    "knapsack", "EqualArgsBenchmark", "HotPolyBenchmark", "AllocRcBench",
)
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

    rewrite_op_block = wp.split("def rewriteOp", 1)[1].split("def opFacts", 1)[0]
    wp_arms = len(re.findall(r"^\s*\|\s*\.(add|sub|mul|udiv|urem|band|bor|bxor|shl|lshr|not|neg|select)\b",
                             rewrite_op_block, flags=re.M))
    dag_block = cd.split("inductive DagStep where", 1)[1].split("def factAt", 1)[0]
    dag_steps = len([l for l in re.findall(r"^\s*\|\s*([a-zA-Z0-9_]+)", dag_block, flags=re.M)
                     if l not in ("refl", "symm", "trans", "cong")])
    str_proofs = len(re.findall(r'"private theorem lnir_', opt))
    mono_adm = max(0, len(re.findall(r"ModRefines\.mono_adm\b", pipe_ref)) - 1)
    islands = {
        "word_peephole_monolithic": "def rewriteOp" in wp,
        "congruence_dag_ad_hoc_steps": dag_steps > 0,
        "optimize_raw_string_theorems": str_proofs > 0,
        "aipcc_fixed_64bit_nat_model": "def wordBits : Nat := 64" in ai and "structure Tnum64" not in ai,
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
    verified_stmts = len(re.findall(r"``[A-Za-z0-9_'.]+", (root / "LeanNative/Proofs/AxiomAudit.lean").read_text()))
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
    real_apps = [p for p in (
        "LeanNative/Backend/LLVMAst/PP.lean", "LeanNative/Transform/CongruenceDag.lean",
        "LeanNative/Analysis/AiPcc.lean",
        "verification/c2-lake-packages/C2CryptoSipHash/C2CryptoSipHash/SipRound.lean",
        "benchmarks/Wave3Dogfood/JsonTape.lean", "benchmarks/Wave3Dogfood/Xxh64Slice.lean",
        "benchmarks/Wave3Dogfood/SdfLayout.lean",
    ) if (root / p).exists()]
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
    assert doc["consolidation_ledger"]["word_peephole_op_dispatch_arms"] == 13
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
    print("optimization_observatory self-test: PASS (14 checks, including epistemic & firewall mutants)")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--measure-live", nargs="*")
    ap.add_argument("--runs", type=int, default=11)
    ap.add_argument("--lean-native-bin", default=None)
    args = ap.parse_args()
    if args.self_test:
        run_self_test()
        return 0
    if args.measure_live is not None:
        print(json.dumps(measure_live(args.measure_live, args.runs, args.lean_native_bin), indent=2))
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
