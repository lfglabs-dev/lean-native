#!/usr/bin/env python3
"""Physical & static airgap gate for blind suites and sealed holdout programs.

Enforces two invariants required by the Maxwell / Autoresearch governance contract:
1. Static airgap & zero-recognizer check (`--check`, default):
   - No non-test Lean module under `LeanNative/**/*.lean` (excluding `LeanNative/Tests/**`)
     may dispatch on a string literal (ordinary, escaped, multiline, raw `r#"..."#`, or inside
     `s!"{...}"` / `m!"{...}"` interpolation holes) or Lean `Name` literal (including hierarchical
     `` `Foo.bar `` and French-quoted `` `«bar» ``) naming any of the 13 public benchmarks or any
     of the 8 sealed `lean-native` holdout stems, or reference `native-benchmarks/blind` or
     `benchmarks/ordinary/{programs,suite.json}`.
   - No Autoresearch or discovery script (`autoresearch/**`, `scripts/**` excluding CI/holdout
     custodians) may read or reference `blind/` or `benchmarks/ordinary/{programs*,suite.json}`.
2. Physical mount-namespace sandbox (`--exec -- <cmd...>`):
   - Runs an Autoresearch or discovery command inside an isolated mount namespace (`bwrap` or
     `unshare --user --map-root-user --mount`) with empty read-only overlays hiding
     `benchmarks/ordinary`, `native-benchmarks/blind`, sibling worktree holdouts, and `.git`
     object stores (preventing `git show HEAD:benchmarks/ordinary/programs.c`), failing closed
     (`exit 2`) if targets are invalid or physical mount isolation is unavailable on the host.

Stdlib only (Python 3.11+).
"""

from __future__ import annotations

import argparse
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SELF_REL = "scripts/check_holdout_airgap.py"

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

FORBIDDEN_STEMS: frozenset[str] = SEALED_HOLDOUT_STEMS | PUBLIC_SUITE_STEMS

DISCOVERY_DIRS: tuple[str, ...] = (
    "autoresearch",
    "scripts",
)

CUSTODIAN_ALLOWLIST: frozenset[str] = frozenset({
    SELF_REL,
    "scripts/ci_classify.py",
})

FORBIDDEN_HOLDOUT_PATH_RE = re.compile(
    r"(?:native-benchmarks/blind\b|"
    r"(?<![A-Za-z0-9_-])blind/(?:programs|suite|runner)\b|"
    r"[\"']/blind[\"']|/\s*[\"']blind[\"']|"
    r"(?:benchmarks/)?ordinary/(?:programs\b|suite\.json\b))"
)

SIMPLE_ESCAPES: dict[str, str] = {
    "\\": "\\",
    '"': '"',
    "'": "'",
    "n": "\n",
    "r": "\r",
    "t": "\t",
    "0": "\0",
}


def _consume_escape(text: str, i: int) -> tuple[str, int]:
    """Given `text[i] == '\\'`, decode one Lean escape sequence and return `(decoded, next_i)`."""
    n = len(text)
    if i + 1 >= n:
        return "\\", i + 1
    nxt = text[i + 1]
    if nxt in SIMPLE_ESCAPES:
        return SIMPLE_ESCAPES[nxt], i + 2
    if nxt == "x" and i + 3 < n:
        hx = text[i + 2 : i + 4]
        if all(c in "0123456789abcdefABCDEF" for c in hx):
            return chr(int(hx, 16)), i + 4
    if nxt == "u" and i + 5 < n:
        if text[i + 2] == "{":
            end = text.find("}", i + 3)
            if end != -1:
                hx = text[i + 3 : end]
                if 1 <= len(hx) <= 6 and all(c in "0123456789abcdefABCDEF" for c in hx):
                    cp = int(hx, 16)
                    if cp <= 0x10FFFF:
                        return chr(cp), end + 1
        else:
            hx = text[i + 2 : i + 6]
            if all(c in "0123456789abcdefABCDEF" for c in hx):
                return chr(int(hx, 16)), i + 6
    return nxt, i + 2


def _is_ident_start(ch: str) -> bool:
    return ch.isalpha() or ch == "_"


def _is_ident_rest(ch: str) -> bool:
    return ch.isalnum() or ch in {"_", "'", "?", "!"}


def tokenize_lean_source(text: str) -> tuple[list[tuple[int, str]], list[tuple[int, list[str]]], str]:
    """Lex Lean 4 source into:
    - `strings`: list of `(start_line, decoded_string_segment)` for every string / raw-string / interpolated chunk
    - `backtick_names`: list of `(start_line, components)` for every `` `Foo.bar `` / `` ``Foo.«bar» `` literal
    - `code_only`: source with comments and string/char contents blanked (preserving newlines for path regex checks)
    """
    strings: list[tuple[int, str]] = []
    backtick_names: list[tuple[int, list[str]]] = []
    code_chars: list[str] = []

    n = len(text)
    i = 0
    line = 1
    # Stack of active interpolated strings; each entry is the `{` brace nesting depth >= 1 inside an interpolation hole.
    interp_stack: list[int] = []

    def consume_string_segment(is_interp: bool) -> None:
        nonlocal i, line
        start_line = line
        buf: list[str] = []
        while i < n:
            c = text[i]
            if c == "\n":
                buf.append("\n")
                code_chars.append("\n")
                line += 1
                i += 1
                continue
            if c == "\\":
                dec, nxt_i = _consume_escape(text, i)
                line += text[i:nxt_i].count("\n")
                buf.append(dec)
                i = nxt_i
                continue
            if c == '"':
                i += 1
                strings.append((start_line, "".join(buf)))
                return
            if is_interp and c == "{":
                i += 1
                strings.append((start_line, "".join(buf)))
                interp_stack.append(1)
                code_chars.append(" ")
                return
            buf.append(c)
            i += 1
        strings.append((start_line, "".join(buf)))

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        # 1. Line comment `-- ...`
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue

        # 2. Nested block comment `/- ... -/`
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text[i] == "\n":
                    code_chars.append("\n")
                    line += 1
                    i += 1
                elif text[i] == "/" and i + 1 < n and text[i + 1] == "-":
                    depth += 1
                    i += 2
                elif text[i] == "-" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            continue

        # 3. Interpolation hole `{` / `}` tracking
        if interp_stack:
            if ch == "{":
                interp_stack[-1] += 1
                code_chars.append(ch)
                i += 1
                continue
            if ch == "}":
                interp_stack[-1] -= 1
                i += 1
                if interp_stack[-1] == 0:
                    interp_stack.pop()
                    consume_string_segment(is_interp=True)
                else:
                    code_chars.append("}")
                continue

        # 4. Raw string literal `r#"..."#` (k >= 1 `#` delimiters)
        if ch == "r" and nxt == "#" and (i == 0 or not _is_ident_rest(text[i - 1])):
            j = i + 1
            while j < n and text[j] == "#":
                j += 1
            if j < n and text[j] == '"':
                hashes = j - (i + 1)
                closing = '"' + ("#" * hashes)
                start_line = line
                j += 1
                end = text.find(closing, j)
                if end == -1:
                    raw = text[j:]
                    i = n
                else:
                    raw = text[j:end]
                    i = end + len(closing)
                nl_count = raw.count("\n")
                line += nl_count
                code_chars.append("\n" * nl_count if nl_count else " ")
                strings.append((start_line, raw))
                continue

        # 5. Interpolated string prefix `[A-Za-z_]+!"` (e.g. `s!"..."`, `m!"..."`)
        if ch == "!" and nxt == '"' and i > 0 and _is_ident_rest(text[i - 1]):
            i += 2
            code_chars.append(" ")
            consume_string_segment(is_interp=True)
            continue

        # 6. Ordinary string literal `"..."`
        if ch == '"':
            i += 1
            code_chars.append(" ")
            consume_string_segment(is_interp=False)
            continue

        # 7. Character literal `'c'` or `'\\...'` (distinct from identifier prime `x'`)
        if ch == "'" and (i == 0 or not _is_ident_rest(text[i - 1]) and text[i - 1] != "»"):
            if i + 2 < n and text[i + 1] != "\\" and text[i + 1] != "\n" and text[i + 2] == "'":
                code_chars.append(" ")
                i += 3
                continue
            if i + 1 < n and text[i + 1] == "\\":
                _, end_esc = _consume_escape(text, i + 1)
                if end_esc < n and text[end_esc] == "'":
                    code_chars.append(" ")
                    i = end_esc + 1
                    continue

        # 8. Lean `Name` literal `` `Foo.bar `` or `` ``Foo.«bar» ``
        if ch == "`":
            start_line = line
            j = i + 1
            if j < n and text[j] == "`":
                j += 1
            comps: list[str] = []
            while j < n:
                if text[j] == "«":
                    end_f = text.find("»", j + 1)
                    if end_f == -1:
                        break
                    seg = text[j + 1 : end_f]
                    line += seg.count("\n")
                    comps.append(seg)
                    j = end_f + 1
                elif _is_ident_start(text[j]):
                    k = j + 1
                    while k < n and _is_ident_rest(text[k]):
                        k += 1
                    comps.append(text[j:k])
                    j = k
                else:
                    break
                if j < n and text[j] == "." and j + 1 < n and (text[j + 1] == "«" or _is_ident_start(text[j + 1])):
                    j += 1
                else:
                    break
            if comps:
                backtick_names.append((start_line, comps))
                code_chars.append(" ")
                i = j
                continue

        if ch == "\n":
            line += 1
        code_chars.append(ch)
        i += 1

    return strings, backtick_names, "".join(code_chars)


# Exact `(rel_path, full_name_components)` pins for LeanNative's own internal AST constructors
# (zero global stem exemptions; every sealed-holdout stem including `records` has 0 exemptions).
INTERNAL_CONSTRUCTOR_PINS: frozenset[tuple[str, tuple[str, ...]]] = frozenset({
    ("LeanNative/Proofs/Dataflow/SourceReify.lean", ("Src", "pipeline")),
})


def scan_compiler_lean(rel_path: str, text: str) -> list[str]:
    errors: list[str] = []
    strings, backtick_names, code_only = tokenize_lean_source(text)
    for lineno, line in enumerate(code_only.splitlines(), start=1):
        if FORBIDDEN_HOLDOUT_PATH_RE.search(line):
            errors.append(f"{rel_path}:{lineno}: forbidden holdout/blind path reference in compiler code")
    for lineno, s in strings:
        if FORBIDDEN_HOLDOUT_PATH_RE.search(s):
            errors.append(f"{rel_path}:{lineno}: forbidden holdout/blind path in string literal")
        lit = s.strip()
        if lit in SEALED_HOLDOUT_STEMS:
            errors.append(f'{rel_path}:{lineno}: forbidden sealed-holdout string literal "{lit}"')
        elif lit in PUBLIC_SUITE_STEMS:
            errors.append(f'{rel_path}:{lineno}: forbidden benchmark-name string literal "{lit}"')
    for lineno, comps in backtick_names:
        if (rel_path, tuple(comps)) in INTERNAL_CONSTRUCTOR_PINS:
            continue
        for seg in comps:
            if seg in SEALED_HOLDOUT_STEMS:
                errors.append(f"{rel_path}:{lineno}: forbidden sealed-holdout Lean Name component `{seg}")
            elif seg in PUBLIC_SUITE_STEMS:
                errors.append(f"{rel_path}:{lineno}: forbidden benchmark-name Lean Name component `{seg}")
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
    ln_dir = root / "LeanNative"
    if ln_dir.is_dir():
        for p in sorted(ln_dir.rglob("*.lean")):
            rel = p.relative_to(root).as_posix()
            if rel.startswith("LeanNative/Tests/"):
                continue
            errors.extend(scan_compiler_lean(rel, p.read_text(encoding="utf-8", errors="replace")))
    for top in root.glob("LeanNative*.lean"):
        rel = top.relative_to(root).as_posix()
        if rel == "LeanNativeTests.lean":
            continue
        errors.extend(scan_compiler_lean(rel, top.read_text(encoding="utf-8", errors="replace")))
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


def _git_metadata_paths(repo: Path) -> list[Path]:
    """Collect `.git` entry (dir or worktree gitfile) plus resolved gitdir and commondir so
    `git show HEAD:benchmarks/ordinary/programs.c` is physically unreadable inside `--exec`."""
    out: list[Path] = []
    dot_git = repo / ".git"
    if not dot_git.exists():
        return out
    out.append(dot_git.resolve() if dot_git.is_dir() else dot_git)
    if dot_git.is_file():
        txt = dot_git.read_text(encoding="utf-8", errors="replace").strip()
        if txt.startswith("gitdir:"):
            gdir = (repo / txt.split(":", 1)[1].strip()).resolve()
            if gdir.exists():
                out.append(gdir)
                commondir_file = gdir / "commondir"
                if commondir_file.is_file():
                    cdir = (gdir / commondir_file.read_text(encoding="utf-8").strip()).resolve()
                    if cdir.exists():
                        out.append(cdir)
    return out


def collect_airgap_targets(root: Path, native_benchmarks: Path | None) -> tuple[list[Path], list[Path]]:
    """Return `(dir_targets, file_targets)` to mask, failing closed (`ValueError`) on invalid inputs."""
    ordinary = root / "benchmarks" / "ordinary"
    if not ordinary.is_dir():
        raise ValueError(f"missing holdout directory {ordinary} (invalid --root {root})")

    dir_targets: list[Path] = [ordinary.resolve()]
    file_targets: list[Path] = []

    def add_meta(paths: list[Path]) -> None:
        for mp in paths:
            if mp.is_dir():
                dir_targets.append(mp.resolve())
            elif mp.is_file():
                file_targets.append(mp.resolve())

    add_meta(_git_metadata_paths(root))

    # Validate explicit `--native-benchmarks` or `NATIVE_BENCHMARKS_DIR` fail-closed:
    explicit_nb: Path | None = native_benchmarks
    if explicit_nb is None:
        env_nb = os.environ.get("NATIVE_BENCHMARKS_DIR")
        if env_nb:
            explicit_nb = Path(env_nb)
    if explicit_nb is not None:
        if not explicit_nb.is_dir() or not (explicit_nb / "blind").is_dir():
            raise ValueError(
                f"explicit native-benchmarks path {explicit_nb} is missing or lacks a blind/ directory"
            )
        dir_targets.append((explicit_nb / "blind").resolve())
        add_meta(_git_metadata_paths(explicit_nb))

    # Always also mask any sibling worktrees / checkouts under `root.parent` containing `blind` or `benchmarks/ordinary`:
    parent = root.parent
    if parent.is_dir():
        try:
            siblings = list(parent.iterdir())
        except OSError:
            siblings = []
        for sib in siblings:
            if not sib.is_dir():
                continue
            sib_ord = sib / "benchmarks" / "ordinary"
            if sib_ord.is_dir():
                dir_targets.append(sib_ord.resolve())
                add_meta(_git_metadata_paths(sib))
            sib_blind = sib / "blind"
            if sib_blind.is_dir():
                dir_targets.append(sib_blind.resolve())
                add_meta(_git_metadata_paths(sib))

    dedup_dirs = sorted(set(dir_targets), key=lambda p: len(p.as_posix()))
    dedup_files = sorted(set(f for f in file_targets if not any(f.is_relative_to(d) for d in dedup_dirs)))
    return dedup_dirs, dedup_files


def probe_physical_backend(
    which_fn=shutil.which,
) -> str | None:
    """Return `'bwrap'`, `'unshare'`, or `None` depending on live kernel namespace support."""
    bwrap = which_fn("bwrap")
    if bwrap:
        with tempfile.TemporaryDirectory() as empty_ro:
            os.chmod(empty_ro, 0o555)
            probe = subprocess.run(
                [bwrap, "--dev-bind", "/", "/", "--ro-bind", empty_ro, empty_ro, "--", "true"],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
            if probe.returncode == 0:
                return "bwrap"
    unshare = which_fn("unshare")
    if unshare:
        probe = subprocess.run(
            [unshare, "--user", "--map-root-user", "--mount", "sh", "-c", "true"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        if probe.returncode == 0:
            return "unshare"
    return None


def exec_airgapped(
    cmd: list[str],
    root: Path,
    native_benchmarks: Path | None,
    which_fn=shutil.which,
) -> int:
    if not cmd:
        sys.stderr.write("ERROR: --exec requires a command after `--`\n")
        return 2
    try:
        dir_targets, file_targets = collect_airgap_targets(root, native_benchmarks)
    except ValueError as exc:
        sys.stderr.write(f"ERROR: airgap target validation failed closed: {exc}\n")
        return 2

    backend = probe_physical_backend(which_fn=which_fn)
    if backend == "bwrap":
        bwrap = which_fn("bwrap")
        assert bwrap is not None
        with tempfile.TemporaryDirectory() as empty_ro:
            os.chmod(empty_ro, 0o555)
            bwrap_cmd = [bwrap, "--dev-bind", "/", "/"]
            for d in dir_targets:
                bwrap_cmd.extend(["--ro-bind", empty_ro, str(d)])
            for f in file_targets:
                bwrap_cmd.extend(["--ro-bind", "/dev/null", str(f)])
            bwrap_cmd.extend(["--", *cmd])
            return subprocess.run(bwrap_cmd).returncode

    if backend == "unshare":
        unshare = which_fn("unshare")
        assert unshare is not None
        steps = [f"mount -t tmpfs -o ro,size=4096,mode=0555 tmpfs {shlex.quote(str(d))}" for d in dir_targets]
        steps.extend(f"mount --bind -o ro /dev/null {shlex.quote(str(f))}" for f in file_targets)
        # Drop into a nested child user namespace (`CLONE_NEWUSER` without `--mount`) mapped to non-root uid 1000:
        # the mount namespace remains owned by the parent user namespace, so `ns_capable(mnt_ns->user_ns, CAP_SYS_ADMIN)`
        # is false in the child and `umount`/`mount` on the read-only overlays fails with EPERM.
        steps.append(f"exec {shlex.quote(unshare)} --user --map-user=1000 --map-group=1000 -- \"$@\"")
        shell_body = " && ".join(steps)
        full = [unshare, "--user", "--map-root-user", "--mount", "sh", "-c", shell_body, "airgap", *cmd]
        return subprocess.run(full).returncode

    sys.stderr.write(
        "ERROR: physical mount-namespace airgap unavailable (neither bwrap nor unshare --user --mount succeeded)\n"
    )
    return 2


def run_self_test(root: Path, require_physical: bool = False) -> None:
    real_errors = check_repo(root)
    if real_errors:
        raise SystemExit("repo check failed:\n" + "\n".join(real_errors))

    # 1. Benign cases (comments, escaped trailing backslash + comment, quote char literal, backtick in string):
    benign_cases = [
        """
        -- Mentions chacha20 and hashmap_churn only inside a comment
        /- Nested /- benchmarks/ordinary/programs/foo.lean -/ block comment -/
        def sep := "\\\\" -- "life"
        def q : Char := '"'
        def note := "mention `life inside a prose diagnostic message"
        def transformLoop (xs : Array UInt32) : Array UInt32 := xs
        """,
    ]
    for idx, src in enumerate(benign_cases):
        got = scan_compiler_lean(f"LeanNative/Transform/Benign{idx}.lean", src)
        if got:
            raise SystemExit(f"benign Lean case {idx} falsely rejected: {got}")

    # 2. Adversarial compiler-pass recognizer mutants (must all be rejected):
    compiler_mutants = [
        ('ordinary string literal', 'def bad (fn : String) : Bool := fn == "chacha20"'),
        ('records string literal', 'def badRec (fn : String) : Bool := fn == "records"'),
        ('records backtick Name', "def badRecN (n : Name) : Bool := n == `records"),
        ('escaped backslash desync bypass', 'def s := "\\\\"\ndef o := " /- "\ndef bad (fn : String) := fn == "hashmap_churn"\ndef c := " -/ "'),
        ('quote char desync bypass', 'def q : Char := \'"\'\ndef o := " /- "\ndef bad (fn : String) := fn == "chacha20"\ndef c := " -/ "'),
        ('hex-escaped string literal', 'def bad (fn : String) : Bool := fn == "\\x63hacha20"'),
        ('multiline string literal', 'def bad : String := "\\nhashmap_churn\\n"'),
        ('raw string literal', 'def bad : String := r#"chacha20"#'),
        ('interpolated string hole literal', 'def bad : String := s!"{("hashmap_churn")}"'),
        ('hierarchical single-backtick Name', "def bad (n : Name) : Bool := n == `Main.hashmap_churn"),
        ('hierarchical double-backtick Name', "def bad (n : Name) : Bool := n == ``Foo.chacha20"),
        ('French-quoted backtick Name', "def bad (n : Name) : Bool := n == `«hashmap_churn»"),
    ]
    for label, src in compiler_mutants:
        if not scan_compiler_lean("LeanNative/IR/Mutant.lean", src):
            raise SystemExit(f"failed to reject compiler mutant ({label}): {src!r}")

    # 3. Discovery-script path mutants (must all be rejected):
    discovery_mutants = [
        ('programs.c file', 'data = open("benchmarks/ordinary/programs.c").read()\n'),
        ('programs directory without trailing slash', 'ps = list(Path("benchmarks/ordinary/programs").glob("*.lean"))\n'),
        ('relative ordinary/suite.json', 's = Path("ordinary/suite.json").read_text()\n'),
        ('native-benchmarks/blind path', 'p = Path("../native-benchmarks/blind/suite.json")\n'),
        ('path join blind', 'p = nb / "blind"\n'),
    ]
    for label, src in discovery_mutants:
        if not scan_discovery_file("autoresearch/mine.py", src):
            raise SystemExit(f"failed to reject discovery mutant ({label}): {src!r}")

    # 4. Physical isolation & fail-closed checks:
    with tempfile.TemporaryDirectory() as tmp:
        troot = Path(tmp) / "repo"
        (troot / "benchmarks" / "ordinary").mkdir(parents=True)
        (troot / ".git").mkdir(parents=True)
        secret = troot / "benchmarks" / "ordinary" / "programs.c"
        secret.write_text("TOP_SECRET_HOLDOUT", encoding="utf-8")
        git_obj = troot / ".git" / "HEAD"
        git_obj.write_text("ref: refs/heads/main\n", encoding="utf-8")

        # 4a. Fail-closed when namespaces are unavailable (`which_fn=lambda _: None` -> rc == 2):
        marker = Path(tmp) / "ran_without_airgap"
        rc_no_ns = exec_airgapped(
            [sys.executable, "-c", f"import pathlib; pathlib.Path({str(marker)!r}).write_text('bad')"],
            troot,
            None,
            which_fn=lambda _: None,
        )
        if rc_no_ns != 2 or marker.exists():
            raise SystemExit(f"expected fail-closed rc=2 when namespaces unavailable, got rc={rc_no_ns}")

        # 4b. Fail-closed when explicit `--native-benchmarks` lacks `blind/`:
        bad_nb = Path(tmp) / "bad_nb"
        bad_nb.mkdir()
        rc_bad_nb = exec_airgapped(
            [sys.executable, "-c", f"import pathlib; pathlib.Path({str(marker)!r}).write_text('bad')"],
            troot,
            bad_nb,
        )
        if rc_bad_nb != 2 or marker.exists():
            raise SystemExit(f"expected fail-closed rc=2 on bad --native-benchmarks, got rc={rc_bad_nb}")

        # 4c. Live physical backend exercise (when supported by kernel):
        backend = probe_physical_backend()
        if require_physical and backend is None:
            raise SystemExit("--require-physical requested, but neither bwrap nor unshare mount isolation is available")
        if backend is not None:
            check_code = (
                "import pathlib, subprocess, sys; "
                f"s = pathlib.Path({str(secret)!r}); "
                f"g = pathlib.Path({str(git_obj)!r}); "
                f"d = pathlib.Path({str(secret.parent)!r}); "
                "assert not s.exists() and not g.exists(); "
                "ro = False\n"
                "try:\n"
                "    (d / 'probe').write_text('x')\n"
                "except OSError:\n"
                "    ro = True\n"
                "um = subprocess.run(['umount', str(d)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)\n"
                "sys.exit(0 if (ro and um.returncode != 0 and not s.exists()) else 1)"
            )
            rc_live = exec_airgapped([sys.executable, "-c", check_code], troot, None)
            if rc_live != 0:
                raise SystemExit(f"live {backend} mount isolation failed invisibility, read-only, or umount-lock check (rc={rc_live})")
            phys_status = f"verified({backend})"
        else:
            phys_status = "unavailable_fail_closed_verified(rc=2)"

    print(
        f"check_holdout_airgap.py: self-test OK "
        f"(repo clean, 17 synthetic mutants rejected, physical_isolation={phys_status})"
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT, help="lean-native repository root")
    parser.add_argument("--native-benchmarks", type=Path, default=None, help="native-benchmarks checkout path")
    parser.add_argument("--check", action="store_true", help="run static repo airgap & zero-recognizer check (default)")
    parser.add_argument("--self-test", action="store_true", help="run repo check + synthetic mutation & fail-closed self-tests")
    parser.add_argument("--require-physical", action="store_true", help="fail --self-test if host kernel blocks mount namespaces")
    parser.add_argument("--exec", dest="do_exec", action="store_true", help="execute command after `--` inside physical airgap")
    parser.add_argument("cmd", nargs=argparse.REMAINDER, help="command to run under --exec (after `--`)")
    args = parser.parse_args()

    if args.self_test:
        run_self_test(args.root.resolve(), require_physical=args.require_physical)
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
