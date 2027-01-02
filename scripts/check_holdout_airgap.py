#!/usr/bin/env python3
"""Physical & static airgap gate for blind suites and sealed holdout programs.

Enforces two invariants required by the Maxwell / Autoresearch governance contract:
1. Static airgap & zero-recognizer check (`--check`, default):
   - No compiler module under `LeanNative/{Driver,Transform,Analysis,Backend,Dataflow}/**/*.lean`
     may dispatch on a benchmark-specific string literal naming any public benchmark or any of
     the 8 sealed `lean-native` holdout stems, or reference `native-benchmarks/blind` or
     `benchmarks/ordinary/programs`.
   - No Autoresearch or discovery script (`autoresearch/**`, `scripts/**` excluding CI/holdout
     custodians) may read or reference `blind/` or `benchmarks/ordinary/programs*` /
     `benchmarks/ordinary/suite.json`.
2. Physical mount-namespace sandbox (`--exec -- <cmd...>`):
   - Runs an Autoresearch or discovery command inside an isolated mount namespace (`bwrap` or
     `unshare --user --map-root-user --mount`) with empty read-only `tmpfs` overlays hiding
     `benchmarks/ordinary` and `$NATIVE_BENCHMARKS_DIR/blind`, failing closed if physical
     mount isolation is unavailable unless `--allow-no-userns` is explicitly passed in restricted
     container tests.

Stdlib only (Python 3.11+).
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SELF_REL = "scripts/check_holdout_airgap.py"

# Stems of the 8 sealed `benchmarks/ordinary` holdouts and the 13 public benchmarks.
# Compiler passes must never match these as string literals (`"..."`) or function-name recognizers.
SEALED_HOLDOUT_STEMS: frozenset[str] = frozenset({
    "calculator",
    "edit_distance",
    "hashmap_churn",
    "priority_queue",
    "records",
    "rle",
    "text_format",
    "union_find",
})

PUBLIC_SUITE_STEMS: frozenset[str] = frozenset({
    "chacha20",
    "compaction",
    "crc32c",
    "divisor_sum",
    "expr_trees",
    "histogram",
    "life",
    "lower_bound",
    "matmul",
    "max_subarray",
    "nqueens",
    "pipeline",
    "walsh_hadamard",
})

# Exact quoted string literals that are legitimate compiler flag/pass names (not program-name dispatch).
ALLOWED_COMPILER_LITERALS: frozenset[str] = frozenset({
    "pipeline",  # CLI/JSON stage key for the general transform pipeline (`--pipeline`, JSON telemetry)
    "matmul",    # Generic LNIR0 tensor/TileGemm op tag (`matmul_tile_dim`)
    "records",   # Generic JSON telemetry key in diagnostic summaries
})

COMPILER_DIRS: tuple[str, ...] = (
    "LeanNative/Driver",
    "LeanNative/Transform",
    "LeanNative/Analysis",
    "LeanNative/Backend",
    "LeanNative/Dataflow",
)

DISCOVERY_DIRS: tuple[str, ...] = (
    "autoresearch",
    "scripts",
)

# Custodian scripts allowed to invoke `benchmarks/ordinary/bench.py` as a 1-bit CI regression gate.
CUSTODIAN_ALLOWLIST: frozenset[str] = frozenset({
    SELF_REL,
    "scripts/ci_classify.py",
})

FORBIDDEN_HOLDOUT_PATH_RE = re.compile(
    r"(?:native-benchmarks/blind\b|(?<![A-Za-z0-9_-])blind/(?:programs|suite|runner)\b|"
    r"benchmarks/ordinary/(?:programs(?:\.c|/)|suite\.json))"
)

STRING_LIT_RE = re.compile(r'"([^"\\\n]*(?:\\.[^"\\\n]*)*)"')
BACKTICK_NAME_RE = re.compile(r"`([A-Za-z_][A-Za-z0-9_']*)")


def strip_lean_comments(text: str) -> str:
    """Remove `-- ...` line comments and nested `/- ... -/` block comments while preserving line count."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth == 0 and not in_str and ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if not in_str and ch == "/" and nxt == "-":
            depth += 1
            i += 2
            continue
        if depth > 0 and ch == "-" and nxt == "/":
            depth -= 1
            i += 2
            continue
        if depth > 0:
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if ch == '"' and (i == 0 or text[i - 1] != "\\"):
            in_str = not in_str
        out.append(ch)
        i += 1
    return "".join(out)


def scan_compiler_lean(rel_path: str, text: str) -> list[str]:
    errors: list[str] = []
    code = strip_lean_comments(text)
    for lineno, line in enumerate(code.splitlines(), start=1):
        if FORBIDDEN_HOLDOUT_PATH_RE.search(line):
            errors.append(f"{rel_path}:{lineno}: forbidden holdout/blind path reference in compiler code")
        for m in STRING_LIT_RE.finditer(line):
            lit = m.group(1).strip()
            if lit in SEALED_HOLDOUT_STEMS and lit not in ALLOWED_COMPILER_LITERALS:
                errors.append(f'{rel_path}:{lineno}: forbidden sealed-holdout string literal "{lit}"')
            elif lit in PUBLIC_SUITE_STEMS and lit not in ALLOWED_COMPILER_LITERALS:
                errors.append(f'{rel_path}:{lineno}: forbidden benchmark-name string literal "{lit}"')
        for m in BACKTICK_NAME_RE.finditer(line):
            ident = m.group(1)
            if ident in (SEALED_HOLDOUT_STEMS | PUBLIC_SUITE_STEMS) - ALLOWED_COMPILER_LITERALS:
                errors.append(f"{rel_path}:{lineno}: forbidden benchmark-name Lean Name literal `{ident}")
    return errors


def scan_discovery_file(rel_path: str, text: str) -> list[str]:
    if rel_path in CUSTODIAN_ALLOWLIST:
        return []
    errors: list[str] = []
    for lineno, line in enumerate(text.splitlines(), start=1):
        if FORBIDDEN_HOLDOUT_PATH_RE.search(line):
            errors.append(f"{rel_path}:{lineno}: forbidden blind/holdout source path in discovery script")
    return errors


def check_repo(root: Path) -> list[str]:
    errors: list[str] = []
    for d in COMPILER_DIRS:
        base = root / d
        if not base.is_dir():
            continue
        for p in sorted(base.rglob("*.lean")):
            rel = p.relative_to(root).as_posix()
            errors.extend(scan_compiler_lean(rel, p.read_text(encoding="utf-8", errors="replace")))
    for d in DISCOVERY_DIRS:
        base = root / d
        if not base.is_dir():
            continue
        for p in sorted(base.rglob("*")):
            if not p.is_file() or p.suffix.lower() not in {".py", ".sh", ".lean", ".json", ".toml"}:
                continue
            rel = p.relative_to(root).as_posix()
            errors.extend(scan_discovery_file(rel, p.read_text(encoding="utf-8", errors="replace")))
    return errors


def collect_airgap_targets(root: Path, native_benchmarks: Path | None) -> list[Path]:
    targets: list[Path] = []
    ordinary = root / "benchmarks" / "ordinary"
    if ordinary.exists():
        targets.append(ordinary.resolve())
    nb = native_benchmarks
    if nb is None:
        env_nb = os.environ.get("NATIVE_BENCHMARKS_DIR")
        if env_nb:
            nb = Path(env_nb)
        else:
            sibling = root.parent / "native-benchmarks"
            if sibling.is_dir():
                nb = sibling
    if nb is not None:
        blind = nb / "blind"
        if blind.exists():
            targets.append(blind.resolve())
    return targets


def exec_airgapped(cmd: list[str], root: Path, native_benchmarks: Path | None) -> int:
    if not cmd:
        raise SystemExit("--exec requires a command after `--`")
    targets = collect_airgap_targets(root, native_benchmarks)
    bwrap = shutil.which("bwrap")
    if bwrap:
        bwrap_cmd = [bwrap, "--dev-bind", "/", "/"]
        for t in targets:
            bwrap_cmd.extend(["--tmpfs", str(t)])
        bwrap_cmd.extend(["--", *cmd])
        probe = subprocess.run(
            [bwrap, "--dev-bind", "/", "/", "--", "true"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        if probe.returncode == 0:
            return subprocess.run(bwrap_cmd).returncode
    unshare = shutil.which("unshare")
    if unshare:
        mount_cmds = " && ".join(f'mount -t tmpfs -o ro,size=4096 tmpfs "{t}"' for t in targets)
        shell_body = f'{mount_cmds} && exec "$@"' if mount_cmds else 'exec "$@"'
        probe = subprocess.run(
            [unshare, "--user", "--map-root-user", "--mount", "true"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        if probe.returncode == 0:
            full = [unshare, "--user", "--map-root-user", "--mount", "sh", "-c", shell_body, "airgap", *cmd]
            return subprocess.run(full).returncode
    sys.stderr.write(
        "ERROR: physical mount-namespace airgap unavailable (neither bwrap nor unshare --user --mount succeeded)\n"
    )
    return 2


def run_self_test(root: Path) -> None:
    real_errors = check_repo(root)
    if real_errors:
        raise SystemExit("repo check failed:\n" + "\n".join(real_errors))

    # Positive & negative unit cases on synthetic overlays:
    ok_lean = """
    -- Mentions chacha20 and hashmap_churn only inside a comment, never in code!
    /- Block comment mentioning benchmarks/ordinary/programs/foo.lean -/
    def transformLoop (xs : Array UInt32) : Array UInt32 := xs
    """
    if scan_compiler_lean("LeanNative/Transform/Mock.lean", ok_lean):
        raise SystemExit("comment-only Lean snippet falsely rejected")

    bad_str = 'def bad (fn : String) : Bool := fn == "chacha20"'
    if not scan_compiler_lean("LeanNative/Driver/Bad.lean", bad_str):
        raise SystemExit("failed to reject benchmark-name string literal in compiler pass")

    bad_holdout_name = "def badName (n : Name) : Bool := n == `hashmap_churn"
    if not scan_compiler_lean("LeanNative/Driver/Bad2.lean", bad_holdout_name):
        raise SystemExit("failed to reject sealed-holdout Name literal in compiler pass")

    bad_script = 'data = open("benchmarks/ordinary/programs.c").read()\n'
    if not scan_discovery_file("autoresearch/mine.py", bad_script):
        raise SystemExit("failed to reject sealed-holdout path in discovery script")

    bad_blind = 'p = Path("../native-benchmarks/blind/suite.json")\n'
    if not scan_discovery_file("autoresearch/cluster.py", bad_blind):
        raise SystemExit("failed to reject native-benchmarks/blind reference in discovery script")

    with tempfile.TemporaryDirectory() as tmp:
        troot = Path(tmp)
        (troot / "benchmarks" / "ordinary").mkdir(parents=True)
        secret = troot / "benchmarks" / "ordinary" / "programs.c"
        secret.write_text("TOP_SECRET_HOLDOUT", encoding="utf-8")
        # If user namespaces are enabled on this host, verify physical tmpfs masking hides `secret`:
        unshare = shutil.which("unshare")
        if unshare and subprocess.run(
            [unshare, "--user", "--map-root-user", "--mount", "true"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        ).returncode == 0:
            rc = exec_airgapped(
                [sys.executable, "-c", f"import pathlib, sys; sys.exit(0 if not pathlib.Path({str(secret)!r}).exists() else 1)"],
                troot,
                None,
            )
            if rc != 0:
                raise SystemExit("physical tmpfs mount failed to hide benchmarks/ordinary/programs.c")

    print("check_holdout_airgap.py: self-test OK (repo clean, synthetic mutants rejected)")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT, help="lean-native repository root")
    parser.add_argument("--native-benchmarks", type=Path, default=None, help="native-benchmarks checkout path")
    parser.add_argument("--self-test", action="store_true", help="run repo check + synthetic mutation self-tests")
    parser.add_argument("--exec", dest="do_exec", action="store_true", help="execute command after `--` inside airgap")
    parser.add_argument("cmd", nargs=argparse.REMAINDER, help="command to run under --exec (after `--`)")
    args = parser.parse_args()

    if args.self_test:
        run_self_test(args.root.resolve())
        return 0

    errors = check_repo(args.root.resolve())
    if errors:
        for err in errors:
            sys.stderr.write(f"AIRGAP VIOLATION: {err}\n")
        return 1

    if args.do_exec:
        cmd = list(args.cmd)
        if cmd and cmd[0] == "--":
            cmd = cmd[1:]
        return exec_airgapped(cmd, args.root.resolve(), args.native_benchmarks)

    print("check_holdout_airgap.py: OK (0 holdout/blind leaks, 0 benchmark-name recognizers)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
