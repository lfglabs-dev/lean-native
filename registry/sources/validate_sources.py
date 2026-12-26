#!/usr/bin/env python3
"""Validator for reproducible optimization knowledge provenance manifests (registry/sources/)."""
from __future__ import annotations

import argparse, hashlib, json, re, sys
from pathlib import Path

SRC_DIR = Path(__file__).resolve().parent
REPO_ROOT = SRC_DIR.parents[1]
MANIFEST = SRC_DIR / "manifest.json"
HEX40 = re.compile(r"^[0-9a-f]{40}$")
LIT_PIN = re.compile(r"^literature-\d{4}-\d{2}-\d{2}$")
REQUIRED_FIELDS = {
    "id", "name", "kind", "url", "pinned_revision", "spdx_license",
    "redistribution_policy", "studied_subsystems", "lean_native_targets",
}

CLEAN_ROOM = "independent_mathematical_formalization_only"
REUSE = "permissive_reuse_with_attribution"
REUSE_FIELDS = {"copyright", "notice_file", "notice_sha256", "excluded_paths", "derived_files"}


def validate_reuse(s: dict, root: Path) -> list[str]:
    """Code may be adapted only under MIT, with the licence text kept here and every adapted file marked."""
    sid = s["id"]
    if s["spdx_license"] != "MIT":
        return [f"{sid}: {REUSE} is allowed only for SPDX MIT, not {s['spdx_license']!r}"]
    if missing := REUSE_FIELDS - set(s):
        return [f"{sid}: {REUSE} needs {sorted(missing)}"]
    errs = []
    notice = root / s["notice_file"]
    if not notice.is_file():
        errs.append(f"{sid}: notice file {s['notice_file']!r} does not exist")
    elif hashlib.sha256(notice.read_bytes()).hexdigest() != s["notice_sha256"]:
        errs.append(f"{sid}: notice file differs from notice_sha256")
    elif not s["copyright"].startswith("Copyright") or s["copyright"] not in notice.read_text():
        errs.append(f"{sid}: copyright line is not in the notice file")
    for f in s["derived_files"]:
        if not (root / f).is_file():
            errs.append(f"{sid}: derived file {f!r} does not exist")
        elif s["copyright"] not in (root / f).read_text():
            errs.append(f"{sid}: derived file {f!r} lacks the copyright line")
    return errs


def validate_manifest_doc(doc: dict, root: Path = REPO_ROOT) -> list[str]:
    errs: list[str] = []
    if doc.get("schema") != "lean-native.source_manifest.v1":
        errs.append("invalid schema")
    srcs = doc.get("sources")
    if not isinstance(srcs, list) or len(srcs) < 15:
        return errs + ["sources must be a list of >= 15 entries"]
    seen: set[str] = set()
    for i, s in enumerate(srcs):
        p = f"sources[{i}]"
        missing = REQUIRED_FIELDS - set(s)
        if missing:
            errs.append(f"{p}: missing {sorted(missing)}")
            continue
        sid = s["id"]
        if not re.match(r"^SRC-[A-Z0-9-]+$", sid) or sid in seen:
            errs.append(f"{p}: invalid or duplicate id {sid!r}")
        seen.add(sid)
        if s["redistribution_policy"] == REUSE:
            errs += validate_reuse(s, root)
        elif s["redistribution_policy"] != CLEAN_ROOM:
            errs.append(f"{sid}: redistribution_policy must enforce clean-room independent formalization")
        if s["kind"] == "git":
            if not HEX40.match(s["pinned_revision"]):
                errs.append(f"{sid}: git source must pin an exact 40-char lowercase hex commit SHA")
        elif s["kind"] == "literature":
            if not LIT_PIN.match(s["pinned_revision"]):
                errs.append(f"{sid}: literature source must pin literature-YYYY-MM-DD")
        else:
            errs.append(f"{sid}: unknown kind {s['kind']!r}")
        if not s["studied_subsystems"]:
            errs.append(f"{sid}: studied_subsystems must be non-empty")
        for tgt in s["lean_native_targets"]:
            if not (root / tgt).exists():
                errs.append(f"{sid}: target {tgt!r} does not exist in repo")
    return errs


def run_self_test() -> None:
    doc = json.loads(MANIFEST.read_text())
    assert not validate_manifest_doc(doc), validate_manifest_doc(doc)
    bad_ref = json.loads(json.dumps(doc))
    bad_ref["sources"][0]["pinned_revision"] = "HEAD"
    assert any("40-char" in e for e in validate_manifest_doc(bad_ref))
    bad_pol = json.loads(json.dumps(doc))
    bad_pol["sources"][1]["redistribution_policy"] = "copy_verbatim"
    assert any("clean-room" in e for e in validate_manifest_doc(bad_pol))
    bad_tgt = json.loads(json.dumps(doc))
    bad_tgt["sources"][0]["lean_native_targets"] = ["LeanNative/NonExistent.lean"]
    assert any("does not exist" in e for e in validate_manifest_doc(bad_tgt))
    k = next(i for i, s in enumerate(doc["sources"]) if s["id"] == "SRC-FTLC")
    for change, reason in (
        ({"spdx_license": "GPL-3.0-or-later"}, "only for SPDX MIT"),
        ({"notice_sha256": "0" * 64}, "differs from notice_sha256"),
        ({"notice_file": "registry/sources/notices/none.txt"}, "does not exist"),
        ({"copyright": "Copyright (c) 2026 Somebody"}, "not in the notice file"),
        ({"derived_files": ["registry/sources/README.md"]}, "lacks the copyright line"),
        ({"derived_files": ["LeanNative/NonExistent.lean"]}, "does not exist"),
    ):
        bad = json.loads(json.dumps(doc))
        bad["sources"][k].update(change)
        errs = validate_manifest_doc(bad)
        assert len(errs) == 1 and reason in errs[0], (change, errs)
    for field in sorted(REUSE_FIELDS):
        bad = json.loads(json.dumps(doc))
        del bad["sources"][k][field]
        assert any(field in e for e in validate_manifest_doc(bad)), field
    print(f"validate_sources self-test: PASS ({len(doc['sources'])} pinned sources + {9 + len(REUSE_FIELDS)} negative mutants)")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        run_self_test()
        return 0
    doc = json.loads(MANIFEST.read_text())
    errs = validate_manifest_doc(doc)
    if errs:
        for e in errs:
            sys.stderr.write(f"ERROR: {e}\n")
        return 1
    print(f"validate_sources: OK ({len(doc['sources'])} pinned sources verified)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
