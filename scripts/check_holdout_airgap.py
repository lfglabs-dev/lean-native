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
    r"(?:[/,]\s*|\bjoin(?:path)?\s*\([^)\n]*?)[\"']/?blind/?[\"']|"
    r"[\"']/blind[\"']|"
    r"[\"']benchmarks[\"']\s*\)?\s*[/,]\s*(?:Path\s*\(\s*)?[\"']ordinary[\"']|"
    r"(?:benchmarks/)?ordinary(?:/(?:programs\b|suite\.json\b)|[\"']\s*\)\.(?:r?glob|iterdir|walk)))"
)

INTERP_DIRECT_KEYWORDS: frozenset[str] = frozenset({
    "throwError",
    "logInfo",
    "logWarning",
    "logError",
    "dbg_trace",
})

INTERP_MULTIARG_KEYWORDS: frozenset[str] = frozenset({
    "throwErrorAt",
    "throwNamedError",
    "throwNamedErrorAt",
    "logInfoAt",
    "logWarningAt",
    "logErrorAt",
    "trace",
})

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
    """Given `text[i] == '\\'`, decode one Lean escape sequence (including string gaps) and return `(decoded, next_i)`."""
    n = len(text)
    if i + 1 >= n:
        return "\\", i + 1
    nxt = text[i + 1]
    # Lean 4 string gap: `\` followed by `\n` (or `\r\n`) and horizontal `[ \t]*` whitespace decodes to `""`:
    if nxt == "\n":
        k = i + 2
        while k < n and text[k] in {" ", "\t"}:
            k += 1
        return "", k
    if nxt == "\r" and i + 2 < n and text[i + 2] == "\n":
        k = i + 3
        while k < n and text[k] in {" ", "\t"}:
            k += 1
        return "", k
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


def _is_ident_body(ch: str) -> bool:
    return ch.isalnum() or ch in {"_", "'", "?"}


def _is_ident_rest(ch: str) -> bool:
    return _is_ident_body(ch) or ch == "!"


def tokenize_lean_source(text: str) -> tuple[list[tuple[int, str]], list[tuple[int, list[str]]], str]:
    """Lex Lean 4 source into:
    - `strings`: list of `(start_line, decoded_string_segment)` for every string / raw-string / interpolated chunk
    - `backtick_names`: list of `(start_line, components)` for every `` `Foo.bar `` / `` ``Foo.«bar» `` literal and
      top-level French-quoted `«...»` identifier
    - `code_only`: source with comments and string/char/French-quoted contents blanked (preserving newlines)
    """
    strings: list[tuple[int, str]] = []
    backtick_names: list[tuple[int, list[str]]] = []
    code_chars: list[str] = []

    n = len(text)
    i = 0
    line = 1
    # Stack of active interpolated strings; each entry is the `{` brace nesting depth >= 1 inside an interpolation hole.
    interp_stack: list[int] = []
    # `"direct"` after `<ident>!` / `throwError` / `logInfo` / `dbg_trace` (allows only whitespace/comments before `"`);
    # `"multi"` after `throwErrorAt` / `trace` / `logInfoAt` (stays armed across target/class arg until `"` or statement boundary).
    interp_pending: str | None = None

    def consume_string_segment(is_interp: bool) -> None:
        nonlocal i, line, interp_pending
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
                nl = text[i:nxt_i].count("\n")
                if nl:
                    line += nl
                    code_chars.append("\n" * nl)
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
                interp_pending = None
                code_chars.append(" ")
                return
            buf.append(c)
            i += 1
        strings.append((start_line, "".join(buf)))

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        # 0. Whitespace (preserves `interp_pending` across spaces/newlines between `s!` / `throwError` and `"..."`)
        if ch in {" ", "\t", "\r"}:
            code_chars.append(ch)
            i += 1
            continue
        if ch == "\n":
            line += 1
            code_chars.append("\n")
            i += 1
            continue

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
                interp_pending = None
                code_chars.append(ch)
                i += 1
                continue
            if ch == "}":
                interp_stack[-1] -= 1
                interp_pending = None
                i += 1
                if interp_stack[-1] == 0:
                    interp_stack.pop()
                    consume_string_segment(is_interp=True)
                else:
                    code_chars.append("}")
                continue

        # 4. Character literal `'c'` or `'\\...'` (distinct from identifier prime `x'` or `«foo»'`)
        if ch == "'" and (i == 0 or (not _is_ident_rest(text[i - 1]) and text[i - 1] != "»")):
            if i + 2 < n and text[i + 1] != "\\" and text[i + 1] != "\n" and text[i + 2] == "'":
                interp_pending = None
                code_chars.append(" ")
                i += 3
                continue
            if i + 1 < n and text[i + 1] == "\\":
                _, end_esc = _consume_escape(text, i + 1)
                if end_esc < n and text[end_esc] == "'" and "\n" not in text[i : end_esc + 1]:
                    interp_pending = None
                    code_chars.append(" ")
                    i = end_esc + 1
                    continue

        # 5. Raw string literal `r"..."` or `r#"..."#` (`k >= 0` `#` delimiters)
        if ch == "r" and nxt in {"#", '"'} and (i == 0 or (not _is_ident_rest(text[i - 1]) and text[i - 1] != "»")):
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
                interp_pending = None
                continue

        # 6. Ordinary or interpolated string literal `"..."`
        if ch == '"':
            is_interp = interp_pending is not None
            interp_pending = None
            i += 1
            code_chars.append(" ")
            consume_string_segment(is_interp=is_interp)
            continue

        # 7. Lean `Name` literal `` `Foo.bar `` or `` ``Foo.«bar» ``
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
                    nl = seg.count("\n")
                    line += nl
                    if nl:
                        code_chars.append("\n" * nl)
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
                if interp_pending == "direct":
                    interp_pending = None
                i = j
                continue

        # 8. Top-level French-quoted raw identifier `«...»` (prevents `def «/-»` or `def «"»` lexer desync!)
        if ch == "«":
            start_line = line
            end_f = text.find("»", i + 1)
            if end_f == -1:
                seg = text[i + 1 :]
                i = n
            else:
                seg = text[i + 1 : end_f]
                i = end_f + 1
            nl = seg.count("\n")
            line += nl
            code_chars.append("\n" * nl if nl else " ")
            backtick_names.append((start_line, [seg]))
            if i < n and text[i] == "!" and not (i + 1 < n and text[i + 1] == "="):
                i += 1
                interp_pending = "direct"
            elif seg in INTERP_DIRECT_KEYWORDS:
                interp_pending = "direct"
            elif seg in INTERP_MULTIARG_KEYWORDS:
                interp_pending = "multi"
            elif interp_pending == "direct":
                interp_pending = None
            continue

        # 9. Ordinary / dotted identifier or keyword (detects `s!`, `m!`, `throwError`, `Lean.throwError`, `trace[...]`)
        if _is_ident_start(ch):
            k = i + 1
            while k < n:
                if _is_ident_body(text[k]):
                    k += 1
                elif text[k] == "!" and not (k + 1 < n and text[k + 1] == "="):
                    k += 1
                    break
                else:
                    break
            tok = text[i:k]
            code_chars.append(tok)
            i = k
            if tok.endswith("!"):
                interp_pending = "direct"
            elif tok in INTERP_DIRECT_KEYWORDS:
                interp_pending = "direct"
            elif tok in INTERP_MULTIARG_KEYWORDS:
                interp_pending = "multi"
            elif tok in {"do", "let", "def", "theorem", "abbrev", "where", "by", "return", "else", "then"}:
                interp_pending = None
            elif interp_pending == "direct":
                interp_pending = None
            continue

        if ch in {";", "|"} or (ch == ":" and nxt == "=") or (ch == "=" and nxt == ">"):
            interp_pending = None
        elif interp_pending == "direct" and ch != ".":
            interp_pending = None

        code_chars.append(ch)
        i += 1

    return strings, backtick_names, "".join(code_chars)


# Exact `(rel_path, full_name_components)` pins for LeanNative's own internal AST constructors
# (zero global stem exemptions; every sealed-holdout stem including `records` has 0 exemptions).
INTERNAL_CONSTRUCTOR_PINS: frozenset[tuple[str, tuple[str, ...]]] = frozenset({
    ("LeanNative/Proofs/Dataflow/SourceReify.lean", ("Src", "pipeline")),
})


CUSTOM_INTERP_SYNTAX_RE = re.compile(r"\binterpolatedStr\b")


def scan_compiler_lean(rel_path: str, text: str) -> list[str]:
    errors: list[str] = []
    strings, backtick_names, code_only = tokenize_lean_source(text)
    for lineno, line in enumerate(code_only.splitlines(), start=1):
        if FORBIDDEN_HOLDOUT_PATH_RE.search(line):
            errors.append(f"{rel_path}:{lineno}: forbidden holdout/blind path reference in compiler code")
        if CUSTOM_INTERP_SYNTAX_RE.search(line):
            errors.append(f"{rel_path}:{lineno}: custom interpolatedStr syntax is forbidden in non-test compiler code")
    norm_lits: list[tuple[int, str]] = []
    for lineno, s in strings:
        if FORBIDDEN_HOLDOUT_PATH_RE.search(s):
            errors.append(f"{rel_path}:{lineno}: forbidden holdout/blind path in string literal")
        lit = s.strip()
        clean_seg = lit.strip("/\\")
        norm_lits.append((lineno, clean_seg))
        if clean_seg == "blind":
            errors.append(f'{rel_path}:{lineno}: forbidden blind directory segment literal "{lit}"')
        if lit in SEALED_HOLDOUT_STEMS:
            errors.append(f'{rel_path}:{lineno}: forbidden sealed-holdout string literal "{lit}"')
        elif lit in PUBLIC_SUITE_STEMS:
            errors.append(f'{rel_path}:{lineno}: forbidden benchmark-name string literal "{lit}"')
        elif lit and not any(c.isspace() for c in lit):
            for raw_part in re.split(r"[./:\\]+", lit):
                part = raw_part.removesuffix(".lean").removesuffix(".c")
                if part in SEALED_HOLDOUT_STEMS:
                    errors.append(f'{rel_path}:{lineno}: forbidden qualified sealed-holdout string literal "{lit}"')
                    break
                if part in PUBLIC_SUITE_STEMS:
                    errors.append(f'{rel_path}:{lineno}: forbidden qualified benchmark-name string literal "{lit}"')
                    break
    # Catch multi-string path joins (`"benchmarks" / "ordinary" / "programs.c"` or `"suite.json"`):
    for idx in range(len(norm_lits) - 1):
        ln, seg0 = norm_lits[idx]
        _, seg1 = norm_lits[idx + 1]
        if seg0 == "benchmarks" and seg1 == "ordinary":
            errors.append(f"{rel_path}:{ln}: forbidden split holdout path join ('benchmarks' / 'ordinary')")
        if seg0 in {"ordinary", "benchmarks/ordinary"} and (
            seg1.startswith("programs") or seg1 == "suite.json"
        ):
            errors.append(f"{rel_path}:{ln}: forbidden split holdout path join ('{seg0}' / '{seg1}')")
    for lineno, comps in backtick_names:
        if (rel_path, tuple(comps)) in INTERNAL_CONSTRUCTOR_PINS:
            continue
        for seg in comps:
            if seg in SEALED_HOLDOUT_STEMS:
                errors.append(f"{rel_path}:{lineno}: forbidden sealed-holdout Lean Name component `{seg}")
            elif seg in PUBLIC_SUITE_STEMS:
                errors.append(f"{rel_path}:{lineno}: forbidden benchmark-name Lean Name component `{seg}")
    return errors


DISCOVERY_EXTRA_RE = re.compile(r"(?:benchmarks/ordinary\b|[\"']benchmarks[\"']\s*[/,]\s*[\"']ordinary[\"'])")


def scan_discovery_file(rel_path: str, text: str) -> list[str]:
    if rel_path in CUSTODIAN_ALLOWLIST:
        return []
    errors: list[str] = []
    for lineno, line in enumerate(text.splitlines(), start=1):
        if FORBIDDEN_HOLDOUT_PATH_RE.search(line) or DISCOVERY_EXTRA_RE.search(line):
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


def _git_metadata_paths(repo: Path) -> tuple[list[Path], list[Path]]:
    """Collect `(git_paths, linked_checkout_roots)` including `.git` entry (dir or worktree gitfile),
    resolved `gitdir`, `commondir`, and any linked main checkout (`commondir.parent`) so both
    `git show HEAD:benchmarks/ordinary/programs.c` and non-sibling main-checkout holdouts are masked."""
    out: list[Path] = []
    linked_roots: list[Path] = []
    dot_git = repo / ".git"
    if not dot_git.exists():
        return out, linked_roots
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
                        if cdir.name == ".git" and cdir.parent.is_dir():
                            linked_roots.append(cdir.parent.resolve())
    return out, linked_roots


def collect_airgap_targets(root: Path, native_benchmarks: Path | None) -> tuple[list[Path], list[Path]]:
    """Return `(dir_targets, file_targets)` to mask, failing closed (`ValueError`) on invalid inputs."""
    ordinary = root / "benchmarks" / "ordinary"
    if not ordinary.is_dir():
        raise ValueError(f"missing holdout directory {ordinary} (invalid --root {root})")

    dir_targets: list[Path] = [ordinary.resolve()]
    file_targets: list[Path] = []

    def add_repo_meta(repo: Path) -> None:
        meta_paths, linked_roots = _git_metadata_paths(repo)
        for mp in meta_paths:
            if mp.is_dir():
                dir_targets.append(mp.resolve())
            elif mp.is_file():
                file_targets.append(mp.resolve())
        for lr in linked_roots:
            lr_ord = lr / "benchmarks" / "ordinary"
            if lr_ord.is_dir():
                dir_targets.append(lr_ord.resolve())
            lr_blind = lr / "blind"
            if lr_blind.is_dir():
                dir_targets.append(lr_blind.resolve())

    add_repo_meta(root)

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
        add_repo_meta(explicit_nb)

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
                add_repo_meta(sib)
            sib_blind = sib / "blind"
            if sib_blind.is_dir():
                dir_targets.append(sib_blind.resolve())
                add_repo_meta(sib)

    # Prune any nested child directory already inside a masked parent directory (e.g. `<main>/.git/worktrees/<wt>`
    # inside `<main>/.git`) so parent read-only mounts never hide child mountpoints:
    raw_dirs = set(dir_targets)
    dedup_dirs = sorted(
        (d for d in raw_dirs if not any(other != d and d.is_relative_to(other) for other in raw_dirs)),
        key=lambda p: len(p.as_posix()),
    )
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

    # 1. Benign cases (comments, escaped trailing backslash + comment, quote/guillemet char literals, JSON braces):
    benign_cases = [
        """
        -- Mentions chacha20 and hashmap_churn only inside a comment
        /- Nested /- benchmarks/ordinary/programs/foo.lean -/ block comment -/
        def sep := "\\\\" -- "life"
        def q : Char := '"'
        def g : Bool := 'x' == '«' || 'x' == '»'
        def irHdr : String := "define void @f() {\\n"
        def note := "mention `life inside a prose diagnostic message"
        def «let» (xs : Array UInt32) : Array UInt32 := xs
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
        ('zero-hash raw string r"\\" desync bypass', 'def s := r"\\"\ndef o := " /- "\ndef bad (fn : String) := fn == "hashmap_churn"\ndef c := " -/ "'),
        ('top-level French-quoted «/-» desync bypass', 'def «/-» : Unit := ()\ndef bad (fn : String) := fn == "hashmap_churn"\ndef «-/» : Unit := ()'),
        ('top-level French-quoted holdout identifier', 'def «hashmap_churn» : Nat := 1'),
        ('string-gap escape continuation bypass', 'def bad (fn : String) : Bool := fn == "hash\\\n  map_churn"'),
        ('hex-escaped string literal', 'def bad (fn : String) : Bool := fn == "\\x63hacha20"'),
        ('multiline string literal', 'def bad : String := "\\nhashmap_churn\\n"'),
        ('raw string literal', 'def bad : String := r#"chacha20"#'),
        ('zero-hash raw string literal', 'def bad : String := r"chacha20"'),
        ('interpolated string hole literal', 'def bad : String := s!"{("hashmap_churn")}"'),
        ('whitespace s! "{" interpolated hole', 'def bad (fn : String) : String := s! "{if fn == "chacha20" then "a" else "b"}"'),
        ('throwError interpolated hole', 'def bad (fn : String) : MetaM Unit := do throwError "{if fn == "chacha20" then "a" else "b"}"'),
        ('qualified string literal Main.chacha20', 'def bad (n : Name) : Bool := n.toString == "Main.chacha20"'),
        ('split Lean blind path join', 'def bad (nb : System.FilePath) := nb / "blind" / "suite.json"'),
        ('split Lean ordinary path join', 'def bad (r : System.FilePath) := r / "benchmarks" / "ordinary" / "programs.c"'),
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
        ('split benchmarks / ordinary path', 'p = Path("benchmarks") / "ordinary" / "programs.c"\n'),
        ('ordinary rglob', 'ps = list(Path("benchmarks/ordinary").rglob("*"))\n'),
        ('native-benchmarks/blind path', 'p = Path("../native-benchmarks/blind/suite.json")\n'),
        ('path join blind', 'p = nb / "blind"\n'),
        ('os.path.join blind', 'p = os.path.join(nb, "blind")\n'),
    ]
    for label, src in discovery_mutants:
        if not scan_discovery_file("autoresearch/mine.py", src):
            raise SystemExit(f"failed to reject discovery mutant ({label}): {src!r}")

    # 4. Physical isolation, linked-worktree deduplication & fail-closed checks:
    with tempfile.TemporaryDirectory() as tmp:
        # Construct a non-sibling linked git worktree (`worktrees_root/wt` -> `main_holder/main_repo/.git/worktrees/wt`)
        # to exercise nested `commondir` vs `gitdir` deduplication, `.git` gitfile masking, AND non-sibling main-checkout masking:
        main_repo = Path(tmp) / "main_holder" / "main_repo"
        wt_gitdir = main_repo / ".git" / "worktrees" / "wt"
        (main_repo / "benchmarks" / "ordinary").mkdir(parents=True)
        wt_gitdir.mkdir(parents=True)
        main_secret = main_repo / "benchmarks" / "ordinary" / "programs.c"
        main_secret.write_text("MAIN_CHECKOUT_HOLDOUT", encoding="utf-8")
        git_obj = main_repo / ".git" / "HEAD"
        git_obj.write_text("ref: refs/heads/main\n", encoding="utf-8")
        (wt_gitdir / "commondir").write_text("../..\n", encoding="utf-8")

        troot = Path(tmp) / "worktrees_root" / "wt"
        (troot / "benchmarks" / "ordinary").mkdir(parents=True)
        secret = troot / "benchmarks" / "ordinary" / "programs.c"
        secret.write_text("TOP_SECRET_HOLDOUT", encoding="utf-8")
        wt_gitfile = troot / ".git"
        wt_gitfile.write_text(f"gitdir: {wt_gitdir}\n", encoding="utf-8")

        # Verify target collection deduplicates `main_repo/.git/worktrees/wt` under `main_repo/.git` and masks `main_repo/benchmarks/ordinary`:
        dirs_got, files_got = collect_airgap_targets(troot, None)
        for i_d, d1 in enumerate(dirs_got):
            for j_d, d2 in enumerate(dirs_got):
                if i_d != j_d and d1.is_relative_to(d2):
                    raise SystemExit(f"nested directory target not deduplicated: {d1} inside {d2}")
        expected_dirs = {
            (troot / "benchmarks" / "ordinary").resolve(),
            (main_repo / "benchmarks" / "ordinary").resolve(),
            (main_repo / ".git").resolve(),
        }
        if not expected_dirs.issubset(set(dirs_got)):
            raise SystemExit(f"missing expected linked-worktree dir targets: {expected_dirs - set(dirs_got)}")
        if wt_gitfile.resolve() not in set(files_got):
            raise SystemExit(f"expected worktree .git file {wt_gitfile} in file_targets, got {files_got}")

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

        # 4c. Live physical backend exercise on linked-worktree layout (when supported by kernel):
        backend = probe_physical_backend()
        if require_physical and backend is None:
            raise SystemExit("--require-physical requested, but neither bwrap nor unshare mount isolation is available")
        if backend is not None:
            check_code = (
                "import pathlib, subprocess, sys; "
                f"s = pathlib.Path({str(secret)!r}); "
                f"ms = pathlib.Path({str(main_secret)!r}); "
                f"g = pathlib.Path({str(git_obj)!r}); "
                f"gf = pathlib.Path({str(wt_gitfile)!r}); "
                f"d = pathlib.Path({str(secret.parent)!r}); "
                "assert not s.exists() and not ms.exists() and not g.exists() and gf.read_bytes() == b''; "
                "ro = False\n"
                "try:\n"
                "    (d / 'probe').write_text('x')\n"
                "except OSError:\n"
                "    ro = True\n"
                "um = subprocess.run(['umount', str(d)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)\n"
                "sys.exit(0 if (ro and um.returncode != 0 and not s.exists() and not ms.exists()) else 1)"
            )
            rc_live = exec_airgapped([sys.executable, "-c", check_code], troot, None)
            if rc_live != 0:
                raise SystemExit(f"live {backend} mount isolation failed invisibility, read-only, or umount-lock check (rc={rc_live})")
            phys_status = f"verified({backend})"
        else:
            phys_status = "unavailable_fail_closed_verified(rc=2)"

    total_mutants = len(compiler_mutants) + len(discovery_mutants)
    print(
        f"check_holdout_airgap.py: self-test OK "
        f"(repo clean, {total_mutants} synthetic mutants rejected, linked_worktree_dedup=OK, physical_isolation={phys_status})"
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
