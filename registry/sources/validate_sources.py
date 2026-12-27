#!/usr/bin/env python3
"""Validator for reproducible optimization knowledge provenance manifests (registry/sources/)."""
from __future__ import annotations

import argparse, hashlib, json, re, sys, tempfile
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

# The sources whose licence was reviewed for reuse. The manifest must agree with this table, so another
# source, revision, licence text or set of exclusions needs a reviewed change here, not only in the manifest.
REVIEWED_REUSE = {
    "SRC-FTLC": {
        "url": "https://github.com/rysana-os/ftlc",
        "pinned_revision": "2233c5577e30965c7735b2ea15bb3e5c34c0a0a5",
        "spdx_license": "MIT",
        "copyright": "Copyright (c) 2026 Rysana, Inc.",
        "notice_file": "registry/sources/notices/SRC-FTLC.txt",
        "notice_sha256": "c5bb7ace7bcf5b8c29c12907ddb747d1b1ca687f2c904df1a271a2310236ac9d",
        "excluded_paths": ["src/rt/runtime/math*", "docs/apache-2.0.txt"],
    },
}


def validate_reuse(s: dict, root: Path) -> list[str]:
    """Code may be adapted only from a source reviewed above, with every adapted file listed and marked."""
    sid = s["id"]
    if (reviewed := REVIEWED_REUSE.get(sid)) is None:
        return [f"{sid}: not reviewed for {REUSE}"]
    errs = [f"{sid}: {k} differs from the reviewed value" for k, v in reviewed.items() if s.get(k) != v]
    notice = root / reviewed["notice_file"]
    if not notice.is_file():
        errs.append(f"{sid}: notice file does not exist")
    elif hashlib.sha256(notice.read_bytes()).hexdigest() != reviewed["notice_sha256"]:
        errs.append(f"{sid}: notice file differs from the reviewed licence text")
    derived = s.get("derived_files")
    if not isinstance(derived, list) or not all(isinstance(f, str) for f in derived):
        return errs + [f"{sid}: derived_files must be a list of paths"]
    for f in derived:
        if Path(f).is_absolute() or not (root / f).resolve().is_relative_to(root.resolve()):
            errs.append(f"{sid}: derived file {f!r} is outside the repository")
        elif not (root / f).is_file():
            errs.append(f"{sid}: derived file {f!r} does not exist")
        elif reviewed["copyright"] not in (root / f).read_text():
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
        elif extra := REUSE_FIELDS & set(s):
            errs.append(f"{sid}: clean-room source must not have {sorted(extra)}")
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
    def errors(sid: str, change: dict) -> list[str]:
        bad = json.loads(json.dumps(doc))
        next(s for s in bad["sources"] if s["id"] == sid).update(change)
        return validate_manifest_doc(bad)

    ftlc = next(s for s in doc["sources"] if s["id"] == "SRC-FTLC")
    mutants = [("SRC-FTLC", {k: v}, f"{k} differs from the reviewed value") for k, v in (
        ("url", "https://example.org/other"),
        ("pinned_revision", "0" * 40),
        ("spdx_license", "GPL-3.0-or-later"),
        ("copyright", "Copyright"),
        ("notice_file", "LeanNative/IR/ToolchainOrigin.lean"),
        ("notice_sha256", "0" * 64),
        ("excluded_paths", []),
        ("excluded_paths", None),
    )]
    mutants += [
        ("SRC-FTLC", {"derived_files": {}}, "must be a list of paths"),
        ("SRC-FTLC", {"derived_files": None}, "must be a list of paths"),
        ("SRC-FTLC", {"derived_files": ["registry/sources/README.md"]}, "lacks the copyright line"),
        ("SRC-FTLC", {"derived_files": ["LeanNative/NonExistent.lean"]}, "'LeanNative/NonExistent.lean' does not exist"),
        ("SRC-FTLC", {"derived_files": [str(REPO_ROOT / ftlc["notice_file"])]}, "is outside the repository"),
        ("SRC-FTLC", {"derived_files": ["../other.c"]}, "is outside the repository"),
        ("SRC-GCC-MATCHPD", {"derived_files": ["README.md"]}, "clean-room source must not have ['derived_files']"),
        # Another source with FTLC's licence data.
        ("SRC-GCC-MATCHPD", {"redistribution_policy": REUSE, "spdx_license": "MIT",
                             **{k: ftlc[k] for k in REUSE_FIELDS}}, "not reviewed for"),
    ]
    for sid, change, reason in mutants:
        errs = errors(sid, change)
        assert any(e.startswith(f"{sid}: ") and reason in e for e in errs), (sid, change, errs)
    # A file that carries the copyright line is accepted.
    assert not errors("SRC-FTLC", {"derived_files": ["registry/sources/notices/SRC-FTLC.txt"]})
    # The licence text itself is compared, not only the digest in the manifest; links do not leave the repository.
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp) / "repo"
        notice = root / ftlc["notice_file"]
        notice.parent.mkdir(parents=True)
        text = (REPO_ROOT / ftlc["notice_file"]).read_bytes()
        notice.write_bytes(text)
        (Path(tmp) / "outside.c").write_bytes(text)
        (root / "inside.c").write_bytes(text)
        (root / "link.c").symlink_to(Path(tmp) / "outside.c")
        assert validate_reuse({**ftlc, "derived_files": ["inside.c"]}, root) == []
        assert validate_reuse({**ftlc, "derived_files": ["link.c"]}, root) == [
            "SRC-FTLC: derived file 'link.c' is outside the repository"]
        notice.write_bytes(text + b"x")
        assert validate_reuse({**ftlc, "derived_files": []}, root) == [
            "SRC-FTLC: notice file differs from the reviewed licence text"]
    print(f"validate_sources self-test: PASS ({len(doc['sources'])} pinned sources + {len(mutants) + 5} negative mutants)")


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
