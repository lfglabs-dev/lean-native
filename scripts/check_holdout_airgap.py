#!/usr/bin/env python3
"""Physical & static airgap gate for blind suites and sealed holdout programs.

Enforces two invariants required by the Maxwell / Autoresearch governance contract:
1. Static airgap & zero-recognizer check (`--check`, default):
   - No non-test Lean module under `LeanNative/**/*.lean` (excluding `LeanNative/Tests/**`)
     may dispatch on a string literal (ordinary, escaped, string-gapped, multiline, raw `r"..."`/`r#"..."#`,
     or inside `s!"{...}"` / `m!"{...}"` / `throwError*` / `logNamed*` / `trace[...]` interpolation holes,
     evaluated under both interpolated and plain-string readings), a Lean `Name` literal (including
     hierarchical `` `Foo.bar `` and French-quoted `` `«bar» ``), or a bare identifier (outside exact
     internal AST/local pins in `INTERNAL_BARE_IDENT_PINS`) naming any of the 13 public benchmarks or any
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
import ctypes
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

# Exhaustive closed sets of `interpolatedStr` syntax/macro heads in Lean 4.37.1 (`src/lean` + `Init` + `Lake`):
INTERP_0ARG: frozenset[str] = frozenset({
    "s!",
    "m!",
    "f!",
    "v!",
    "println!",
    "reportIssue!",
    "reportDbgIssue!",
    "reportEMatchIssue!",
    "throwError",
    "dbg_trace",
})

INTERP_BRACKET: frozenset[str] = frozenset({
    "trace",
    "trace_goal",
})

INTERP_1ARG: frozenset[str] = frozenset({
    "throwErrorAt",
    "throwNamedError",
    "logNamedError",
    "logNamedWarning",
})

INTERP_2ARG: frozenset[str] = frozenset({
    "throwNamedErrorAt",
    "logNamedErrorAt",
    "logNamedWarningAt",
})

BINDER_INTRO_KEYWORDS: frozenset[str] = frozenset({
    "let",
    "def",
    "abbrev",
    "theorem",
    "opaque",
    "axiom",
    "fun",
})

QUOTABLE_ESCAPES: dict[str, str] = {
    "\\": "\\",
    '"': '"',
    "'": "'",
    "n": "\n",
    "r": "\r",
    "t": "\t",
}

LEAN_WHITESPACE: frozenset[str] = frozenset({" ", "\t", "\r", "\n"})
HEX_DIGITS: frozenset[str] = frozenset("0123456789abcdefABCDEF")


def _consume_escape(text: str, i: int, *, in_string: bool = True, is_interp: bool = False) -> tuple[str, int]:
    """Decode one Lean 4.37.1 escape sequence at `text[i] == '\\'` matching `Init/Meta/Defs.lean`
    (`decodeQuotedChar` + `decodeStringGap`) and `Lean/Parser/StrInterpolation.lean` (`\\{`)."""
    n = len(text)
    if i + 1 >= n:
        return "\\", i + 1
    nxt = text[i + 1]
    if nxt in QUOTABLE_ESCAPES:
        return QUOTABLE_ESCAPES[nxt], i + 2
    if is_interp and nxt == "{":
        return "{", i + 2
    if nxt == "x" and i + 3 < n:
        hx = text[i + 2 : i + 4]
        if all(c in HEX_DIGITS for c in hx):
            return chr(int(hx, 16)), i + 4
    if nxt == "u" and i + 5 < n:
        hx = text[i + 2 : i + 6]
        if all(c in HEX_DIGITS for c in hx):
            return chr(int(hx, 16)), i + 6
    # Lean 4.37.1 `decodeStringGap`: `\` followed by 1+ whitespace chars (`' '`, `'\t'`, `'\r'`, `'\n'`) -> `""`:
    if in_string and nxt in LEAN_WHITESPACE:
        k = i + 2
        while k < n and text[k] in LEAN_WHITESPACE:
            k += 1
        return "", k
    return nxt, i + 2


def _is_ident_start(ch: str) -> bool:
    return ch.isalpha() or ch == "_"


def _is_ident_body(ch: str) -> bool:
    return ch.isalnum() or ch in {"_", "'", "?"}


def _is_ident_rest(ch: str) -> bool:
    return _is_ident_body(ch) or ch == "!"


def _tokenize_once(
    text: str,
    disabled_quotes: frozenset[int],
    *,
    enable_interp: bool = True,
) -> tuple[list[tuple[int, str]], list[tuple[int, list[str]]], str, int | None]:
    """Single lexing pass; returns `(strings, backtick_names, code_only, invalid_interp_quote_pos)`."""
    strings: list[tuple[int, str]] = []
    backtick_names: list[tuple[int, list[str]]] = []
    code_chars: list[str] = []

    n = len(text)
    i = 0
    line = 1
    delim_depth = 0
    prev_kw: str | None = None
    prev_was_dot = False
    ident_before_dot: str | None = None
    shadowed_kws: set[str] = set()
    # Active interpolation holes: `[open_quote_pos, brace_depth, outer_delim_depth, saved_arg_frames]`
    interp_stack: list[list] = []
    # Delimiter-depth-scoped pending `interpolatedStr` frames at the current hole level:
    # `[base_delim_depth, kind ("args" | "need_bracket" | "in_bracket"), remaining_args, atom_active]`
    arg_frames: list[list] = []

    def finish_atom_on_ws_or_sep() -> None:
        if arg_frames:
            top = arg_frames[-1]
            if top[0] == delim_depth and top[1] == "args" and top[3] == "atom":
                top[2] -= 1
                top[3] = None

    def before_non_quote_token(ch_tok: str, no_ws_before: bool) -> None:
        while arg_frames:
            top = arg_frames[-1]
            if top[0] != delim_depth:
                break
            if top[1] == "need_bracket":
                # Lean 4's tokens are atomic `"trace["` and `"trace_goal["` (no whitespace allowed before `[`):
                if ch_tok == "[" and no_ws_before:
                    top[1] = "in_bracket"
                    return
                arg_frames.pop()
                continue
            if top[1] == "args":
                if top[3] == "atom":
                    # Continue the same `term:max` / `identWithPartialTrailingDot` argument across `.field` and `noWs` `[idx]`:
                    if no_ws_before and (ch_tok == "." or prev_was_dot or ch_tok == "["):
                        return
                    top[2] -= 1
                    top[3] = None
                if top[2] == 0 and top[3] is None:
                    arg_frames.pop()
                    continue
            break

    def mark_atom_started() -> None:
        if arg_frames:
            top = arg_frames[-1]
            if top[0] == delim_depth and top[1] == "args" and top[2] > 0 and top[3] is None:
                top[3] = "atom"

    def arm_for_keyword(seg: str) -> None:
        if not enable_interp:
            return
        if prev_kw in BINDER_INTRO_KEYWORDS:
            shadowed_kws.add(seg)
            return
        if seg in shadowed_kws:
            return
        # Qualified names (`Lean.throwError`, `Macro.throwError`, `Macro.throwErrorAt`) are functions taking
        # `MessageData`, NOT `interpolatedStr` syntax keywords; only `Macro.trace[...]` is an interpolated macro:
        if prev_was_dot:
            if seg == "trace" and ident_before_dot == "Macro":
                arg_frames.append([delim_depth, "need_bracket", 0, None])
            return
        if seg in INTERP_0ARG:
            arg_frames.append([delim_depth, "args", 0, None])
        elif seg in INTERP_BRACKET:
            arg_frames.append([delim_depth, "need_bracket", 0, None])
        elif seg in INTERP_1ARG:
            arg_frames.append([delim_depth, "args", 1, None])
        elif seg in INTERP_2ARG:
            arg_frames.append([delim_depth, "args", 2, None])

    def consume_string_segment(is_interp: bool, quote_pos: int) -> int | None:
        nonlocal i, line, delim_depth, arg_frames, prev_kw, prev_was_dot, ident_before_dot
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
                dec, nxt_i = _consume_escape(text, i, in_string=True, is_interp=is_interp)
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
                return None
            if is_interp and c == "{":
                i += 1
                strings.append((start_line, "".join(buf)))
                interp_stack.append([quote_pos, 1, delim_depth, arg_frames])
                delim_depth = 0
                arg_frames = []
                prev_kw = None
                prev_was_dot = False
                ident_before_dot = None
                code_chars.append(" ")
                return None
            buf.append(c)
            i += 1
        if is_interp:
            return quote_pos
        strings.append((start_line, "".join(buf)))
        return None

    saw_ws = True
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        # 0. Whitespace
        if ch in {" ", "\t", "\r"}:
            finish_atom_on_ws_or_sep()
            saw_ws = True
            prev_was_dot = False
            ident_before_dot = None
            code_chars.append(ch)
            i += 1
            continue
        if ch == "\n":
            finish_atom_on_ws_or_sep()
            saw_ws = True
            prev_was_dot = False
            ident_before_dot = None
            line += 1
            code_chars.append("\n")
            i += 1
            continue

        # 1. Line comment `-- ...`
        if ch == "-" and nxt == "-":
            finish_atom_on_ws_or_sep()
            saw_ws = True
            prev_was_dot = False
            ident_before_dot = None
            while i < n and text[i] != "\n":
                i += 1
            continue

        # 2. Nested block comment `/- ... -/`
        if ch == "/" and nxt == "-":
            finish_atom_on_ws_or_sep()
            saw_ws = True
            prev_was_dot = False
            ident_before_dot = None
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

        no_ws_before = not saw_ws
        saw_ws = False

        # 3. Character literal `'c'` or `'\\...'` (before brace/guillemet checks so `'{'`, `'}'`, `'«'` never desync!)
        if ch == "'" and (i == 0 or (not _is_ident_rest(text[i - 1]) and text[i - 1] != "»")):
            if i + 2 < n and text[i + 1] != "\\" and text[i + 1] != "\n" and text[i + 2] == "'":
                before_non_quote_token("'", no_ws_before)
                mark_atom_started()
                prev_kw = None
                prev_was_dot = False
                ident_before_dot = None
                code_chars.append(" ")
                i += 3
                continue
            if i + 1 < n and text[i + 1] == "\\":
                _, end_esc = _consume_escape(text, i + 1, in_string=False, is_interp=False)
                if end_esc < n and text[end_esc] == "'" and "\n" not in text[i : end_esc + 1]:
                    before_non_quote_token("'", no_ws_before)
                    mark_atom_started()
                    prev_kw = None
                    prev_was_dot = False
                    ident_before_dot = None
                    code_chars.append(" ")
                    i = end_esc + 1
                    continue

        # 4. Raw string literal `r"..."` or `r#"..."#` (`k >= 0` `#` delimiters)
        if ch == "r" and nxt in {"#", '"'} and (i == 0 or (not _is_ident_rest(text[i - 1]) and text[i - 1] != "»")):
            j = i + 1
            while j < n and text[j] == "#":
                j += 1
            if j < n and text[j] == '"':
                before_non_quote_token("r", no_ws_before)
                mark_atom_started()
                prev_kw = None
                prev_was_dot = False
                ident_before_dot = None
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

        # 5. Ordinary or interpolated string literal `"..."`
        if ch == '"':
            if arg_frames and arg_frames[-1][0] == delim_depth and arg_frames[-1][1] == "args" and arg_frames[-1][3] == "atom":
                arg_frames[-1][2] -= 1
                arg_frames[-1][3] = None
            is_interp = False
            if (
                enable_interp
                and i not in disabled_quotes
                and arg_frames
                and arg_frames[-1][0] == delim_depth
                and arg_frames[-1][1] == "args"
                and arg_frames[-1][2] == 0
                and arg_frames[-1][3] is None
            ):
                arg_frames.pop()
                is_interp = True
            else:
                before_non_quote_token('"', no_ws_before)
                mark_atom_started()
            quote_pos = i
            prev_kw = None
            prev_was_dot = False
            ident_before_dot = None
            i += 1
            code_chars.append(" ")
            bad_q = consume_string_segment(is_interp=is_interp, quote_pos=quote_pos)
            if bad_q is not None:
                return strings, backtick_names, "".join(code_chars), bad_q
            continue

        # 6. Lean `Name` literal `` `Foo.bar `` or `` ``Foo.«bar» ``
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
                before_non_quote_token("`", no_ws_before)
                mark_atom_started()
                prev_kw = None
                prev_was_dot = False
                ident_before_dot = None
                backtick_names.append((start_line, comps))
                code_chars.append(" ")
                i = j
                continue

        # 7. Top-level French-quoted raw identifier `«...»` (never a syntax keyword in Lean 4: never calls `arm_for_keyword`!)
        if ch == "«":
            before_non_quote_token("«", no_ws_before)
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
            mark_atom_started()
            prev_kw = seg
            prev_was_dot = False
            ident_before_dot = None
            continue

        # 8. Interpolation hole `{` / `}` tracking
        if interp_stack:
            if ch == "{":
                before_non_quote_token("{", no_ws_before)
                mark_atom_started()
                interp_stack[-1][1] += 1
                delim_depth += 1
                prev_kw = None
                prev_was_dot = False
                ident_before_dot = None
                code_chars.append(ch)
                i += 1
                continue
            if ch == "}":
                while arg_frames and arg_frames[-1][0] >= delim_depth:
                    arg_frames.pop()
                interp_stack[-1][1] -= 1
                prev_kw = None
                prev_was_dot = False
                ident_before_dot = None
                i += 1
                if interp_stack[-1][1] == 0:
                    q_pos, _, saved_depth, saved_frames = interp_stack.pop()
                    delim_depth = saved_depth
                    arg_frames = saved_frames
                    bad_q = consume_string_segment(is_interp=True, quote_pos=q_pos)
                    if bad_q is not None:
                        return strings, backtick_names, "".join(code_chars), bad_q
                    mark_atom_started()
                else:
                    if delim_depth > 0:
                        delim_depth -= 1
                    code_chars.append("}")
                continue

        # 9. Ordinary identifier or keyword
        if _is_ident_start(ch):
            before_non_quote_token(ch, no_ws_before)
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
            if tok in {"do", "let", "def", "theorem", "abbrev", "where", "by", "return", "else", "then"}:
                while arg_frames and arg_frames[-1][0] == delim_depth:
                    arg_frames.pop()
            else:
                mark_atom_started()
                arm_for_keyword(tok)
            prev_kw = tok
            prev_was_dot = False
            ident_before_dot = None
            continue

        # 10. Parentheses / brackets / anonymous-constructor `⟨...⟩` & statement separators
        if ch in {"(", "[", "{", "⟨"}:
            before_non_quote_token(ch, no_ws_before)
            if arg_frames and arg_frames[-1][0] == delim_depth:
                top = arg_frames[-1]
                if top[1] == "args" and top[2] > 0 and top[3] is None:
                    top[3] = "group"
            delim_depth += 1
            prev_kw = None
            prev_was_dot = False
            ident_before_dot = None
            code_chars.append(ch)
            i += 1
            continue

        if ch in {")", "]", "}", "⟩"}:
            if delim_depth == 0 and interp_stack:
                # Unmatched outer closing delimiter inside a speculative interpolation hole -> rollback that quote!
                return strings, backtick_names, "".join(code_chars), interp_stack[-1][0]
            while arg_frames and arg_frames[-1][0] >= delim_depth:
                arg_frames.pop()
            if delim_depth > 0:
                delim_depth -= 1
            if arg_frames and arg_frames[-1][0] == delim_depth:
                top = arg_frames[-1]
                if top[1] == "in_bracket" and ch == "]":
                    top[1] = "args"
                    top[2] = 0
                    top[3] = None
                elif top[1] == "args" and top[3] == "group":
                    top[3] = "atom"
            prev_kw = None
            prev_was_dot = False
            ident_before_dot = None
            code_chars.append(ch)
            i += 1
            continue

        if ch in {";", "|"} or (ch == ":" and nxt == "="):
            while arg_frames and arg_frames[-1][0] == delim_depth:
                arg_frames.pop()
            prev_kw = None
            prev_was_dot = False
            ident_before_dot = None
            code_chars.append(ch)
            i += 1
            continue

        if ch.isdigit():
            before_non_quote_token(ch, no_ws_before)
            k = i + 1
            while k < n and (text[k].isalnum() or text[k] == "_"):
                k += 1
            mark_atom_started()
            prev_kw = None
            prev_was_dot = False
            ident_before_dot = None
            code_chars.append(text[i:k])
            i = k
            continue

        before_non_quote_token(ch, no_ws_before)
        if ch == "." and no_ws_before:
            ident_before_dot = prev_kw
            prev_was_dot = True
            prev_kw = None
        else:
            prev_was_dot = False
            ident_before_dot = None
            prev_kw = None
        code_chars.append(ch)
        i += 1

    if interp_stack:
        return strings, backtick_names, "".join(code_chars), interp_stack[0][0]

    return strings, backtick_names, "".join(code_chars), None


def tokenize_lean_source(
    text: str,
    *,
    enable_interp: bool = True,
) -> tuple[list[tuple[int, str]], list[tuple[int, list[str]]], str]:
    """Lex Lean 4.37.1 source with automatic rollback on shadowed/unclosed speculative interpolation holes."""
    disabled: set[int] = set()
    for _ in range(16):
        strings, backtick_names, code_only, bad_q = _tokenize_once(
            text,
            frozenset(disabled),
            enable_interp=enable_interp,
        )
        if bad_q is None or bad_q in disabled:
            return strings, backtick_names, code_only
        disabled.add(bad_q)
    return strings, backtick_names, code_only


# Exact `(rel_path, full_name_components)` pins for LeanNative's own internal AST constructors
# (zero global stem exemptions; every sealed-holdout stem including `records` has 0 global exemptions).
INTERNAL_CONSTRUCTOR_PINS: frozenset[tuple[str, tuple[str, ...]]] = frozenset({
    ("LeanNative/Proofs/Dataflow/SourceReify.lean", ("Src", "pipeline")),
})

# Exact `(rel_path, bare_identifier)` pins for LeanNative's existing internal AST/local identifiers in `code_only`:
INTERNAL_BARE_IDENT_PINS: frozenset[tuple[str, str]] = frozenset({
    ("LeanNative/Driver/ClangRemarks.lean", "records"),
    ("LeanNative/Dataflow/Extract.lean", "pipeline"),
    ("LeanNative/Dataflow/Source.lean", "pipeline"),
    ("LeanNative/Proofs/Dataflow/ExtractProofs.lean", "pipeline"),
    ("LeanNative/Proofs/Dataflow/SourceBridge.lean", "pipeline"),
    ("LeanNative/Proofs/Dataflow/SourceDenote.lean", "pipeline"),
    ("LeanNative/Proofs/Dataflow/SourceEval.lean", "pipeline"),
    ("LeanNative/Proofs/Dataflow/SourceReify.lean", "pipeline"),
    ("LeanNative/Proofs/Dataflow/StreamFuseProofs.lean", "pipeline"),
})

CUSTOM_INTERP_SYNTAX_RE = re.compile(r"\binterpolatedStr(?:NoAntiquot|Fn|Kind|LitKind)?\b")
BARE_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'?!]*")


def _scan_one_reading(rel_path: str, text: str, *, enable_interp: bool) -> list[str]:
    errors: list[str] = []
    strings, backtick_names, code_only = tokenize_lean_source(text, enable_interp=enable_interp)
    for lineno, line in enumerate(code_only.splitlines(), start=1):
        if FORBIDDEN_HOLDOUT_PATH_RE.search(line):
            errors.append(f"{rel_path}:{lineno}: forbidden holdout/blind path reference in compiler code")
        if CUSTOM_INTERP_SYNTAX_RE.search(line):
            errors.append(f"{rel_path}:{lineno}: custom interpolatedStr syntax is forbidden in non-test compiler code")
        if enable_interp:
            for tok in BARE_IDENT_RE.findall(line):
                if (rel_path, tok) in INTERNAL_BARE_IDENT_PINS:
                    continue
                if tok in SEALED_HOLDOUT_STEMS:
                    errors.append(f"{rel_path}:{lineno}: forbidden sealed-holdout identifier `{tok}` in compiler code")
                elif tok in PUBLIC_SUITE_STEMS:
                    errors.append(f"{rel_path}:{lineno}: forbidden benchmark-name identifier `{tok}` in compiler code")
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
            if CUSTOM_INTERP_SYNTAX_RE.search(seg):
                errors.append(f"{rel_path}:{lineno}: custom interpolatedStr identifier is forbidden in compiler code")
            for raw_part in re.split(r"[./:\\]+", seg):
                part = raw_part.removesuffix(".lean").removesuffix(".c")
                if part in SEALED_HOLDOUT_STEMS:
                    errors.append(f"{rel_path}:{lineno}: forbidden sealed-holdout Lean Name component `{part}")
                elif part in PUBLIC_SUITE_STEMS:
                    errors.append(f"{rel_path}:{lineno}: forbidden benchmark-name Lean Name component `{part}")
    return errors


def scan_compiler_lean(rel_path: str, text: str) -> list[str]:
    """Scan both interpolated (`enable_interp=True`) and plain-string (`enable_interp=False`) readings,
    rejecting if either reading detects a forbidden stem or path (eliminating parity-flip ambiguity in
    files that omit `import Lean` or shadow macro heads)."""
    errs = _scan_one_reading(rel_path, text, enable_interp=True)
    for e in _scan_one_reading(rel_path, text, enable_interp=False):
        if e not in errs:
            errs.append(e)
    return errs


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


def _unshare_setup_and_exec(
    dir_targets_json: str,
    file_targets_json: str,
    empty_file_str: str,
    unshare_bin: str,
    cmd: list[str],
) -> None:
    """Internal helper invoked inside `unshare --user --map-root-user --mount`:
    applies direct `libc.mount(2)` overlays (bypassing `/bin/mount` `/proc/self/mounts` `uid=`/`gid=` option
    merging and preserving all kernel `MNT_LOCK_*` flags via `os.statvfs`) before dropping into a nested child
    user namespace (`--map-user=1000`, without `--mount`)."""
    import json as _json

    libc = ctypes.CDLL(None, use_errno=True)
    libc.mount.argtypes = [
        ctypes.c_char_p,
        ctypes.c_char_p,
        ctypes.c_char_p,
        ctypes.c_ulong,
        ctypes.c_char_p,
    ]
    libc.mount.restype = ctypes.c_int

    MS_RDONLY = 1
    MS_NOSUID = 2
    MS_NODEV = 4
    MS_REMOUNT = 32
    MS_BIND = 4096

    for d_str in _json.loads(dir_targets_json):
        rc = libc.mount(
            b"tmpfs",
            os.fsencode(d_str),
            b"tmpfs",
            MS_RDONLY | MS_NOSUID | MS_NODEV,
            b"size=4096,mode=0555",
        )
        if rc != 0:
            err = ctypes.get_errno()
            sys.stderr.write(f"ERROR: mount(tmpfs -> {d_str}) failed: {os.strerror(err)} (errno={err})\n")
            raise SystemExit(2)

    empty_b = os.fsencode(empty_file_str)
    for f_str in _json.loads(file_targets_json):
        f_b = os.fsencode(f_str)
        rc1 = libc.mount(empty_b, f_b, None, MS_BIND, None)
        if rc1 != 0:
            err = ctypes.get_errno()
            sys.stderr.write(f"ERROR: mount(MS_BIND -> {f_str}) failed: {os.strerror(err)} (errno={err})\n")
            raise SystemExit(2)
        # Preserve every active mountpoint flag (`ST_NOSUID`, `ST_NODEV`, `ST_NOEXEC`, `ST_RELATIME`, ...)
        # required by Linux `can_change_locked_flags` (`do_reconfigure_mnt`, `data=NULL` -> zero fs-option parsing):
        cur_flags = os.statvfs(f_str).f_flag
        rc2 = libc.mount(None, f_b, None, MS_BIND | MS_REMOUNT | MS_RDONLY | cur_flags, None)
        if rc2 != 0:
            err = ctypes.get_errno()
            sys.stderr.write(
                f"ERROR: mount(MS_BIND|MS_REMOUNT|MS_RDONLY -> {f_str}) failed: {os.strerror(err)} (errno={err})\n"
            )
            raise SystemExit(2)

    os.execv(unshare_bin, [unshare_bin, "--user", "--map-user=1000", "--map-group=1000", "--", *cmd])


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
        with tempfile.TemporaryDirectory() as stage:
            empty_ro = Path(stage) / "empty_dir"
            empty_ro.mkdir()
            os.chmod(empty_ro, 0o555)
            empty_file = Path(stage) / "empty_file"
            empty_file.write_bytes(b"")
            os.chmod(empty_file, 0o444)
            bwrap_cmd = [bwrap, "--dev-bind", "/", "/"]
            for d in dir_targets:
                bwrap_cmd.extend(["--ro-bind", str(empty_ro), str(d)])
            for f in file_targets:
                bwrap_cmd.extend(["--ro-bind", str(empty_file), str(f)])
            bwrap_cmd.extend(["--", *cmd])
            return subprocess.run(bwrap_cmd).returncode

    if backend == "unshare":
        import json as _json

        unshare = which_fn("unshare")
        assert unshare is not None
        with tempfile.TemporaryDirectory() as stage:
            os.chmod(stage, 0o755)
            empty_file = Path(stage) / "empty_file"
            empty_file.write_bytes(b"")
            os.chmod(empty_file, 0o444)
            full = [
                unshare,
                "--user",
                "--map-root-user",
                "--mount",
                "--",
                sys.executable,
                str(Path(__file__).resolve()),
                "--_internal-unshare-mount",
                _json.dumps([str(d) for d in dir_targets]),
                _json.dumps([str(f) for f in file_targets]),
                str(empty_file),
                unshare,
                "--",
                *cmd,
            ]
            return subprocess.run(full).returncode

    sys.stderr.write(
        "ERROR: physical mount-namespace airgap unavailable (neither bwrap nor unshare --user --mount succeeded)\n"
    )
    return 2


def run_self_test(root: Path, require_physical: bool = False) -> None:
    real_errors = check_repo(root)
    if real_errors:
        raise SystemExit("repo check failed:\n" + "\n".join(real_errors))

    # 1. Benign cases (comments, escaped trailing backslash + comment, quote/guillemet/brace char literals, JSON braces, bare `trace` var):
    benign_cases = [
        """
        -- Mentions chacha20 and hashmap_churn only inside a comment
        /- Nested /- benchmarks/ordinary/programs/foo.lean -/ block comment -/
        def sep := "\\\\" -- "life"
        def q : Char := '"'
        def g : Bool := 'x' == '«' || 'x' == '»' || 'x' == '{' || 'x' == '}'
        def irHdr : String := "define void @f() {\\n"
        def traceVar (trace : Bool) : Bool := trace && ("{".length == 1)
        def pMsg : String := panic! "{"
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
        ('bare holdout identifier', 'def hashmap_churn : Nat := 1'),
        ('escaped backslash desync bypass', 'def s := "\\\\"\ndef o := " /- "\ndef bad (fn : String) := fn == "hashmap_churn"\ndef c := " -/ "'),
        ('quote char desync bypass', 'def q : Char := \'"\'\ndef o := " /- "\ndef bad (fn : String) := fn == "chacha20"\ndef c := " -/ "'),
        ('zero-hash raw string r"\\" desync bypass', 'def s := r"\\"\ndef o := " /- "\ndef bad (fn : String) := fn == "hashmap_churn"\ndef c := " -/ "'),
        ('top-level French-quoted «/-» desync bypass', 'def «/-» : Unit := ()\ndef bad (fn : String) := fn == "hashmap_churn"\ndef «-/» : Unit := ()'),
        ('top-level French-quoted holdout identifier', 'def «hashmap_churn» : Nat := 1'),
        ('dotted French-quoted holdout identifier', 'def «Main.hashmap_churn» : Nat := 1'),
        ('string-gap escape continuation bypass', 'def bad (fn : String) : Bool := fn == "hash\\\n  map_churn"'),
        ('string-gap space-before-newline bypass', 'def bad (fn : String) : Bool := fn == "hash\\ \nmap_churn"'),
        ('hex-escaped string literal', 'def bad (fn : String) : Bool := fn == "\\x63hacha20"'),
        ('multiline string literal', 'def bad : String := "\\nhashmap_churn\\n"'),
        ('raw string literal', 'def bad : String := r#"chacha20"#'),
        ('zero-hash raw string literal', 'def bad : String := r"chacha20"'),
        ('interpolated string hole literal', 'def bad : String := s!"{("hashmap_churn")}"'),
        ('brace char & guillemet inside hole', 'def bad : String := s!"{let «}» := \'}\'; "hashmap_churn"}"'),
        ('whitespace s! "{" interpolated hole', 'def bad (fn : String) : String := s! "{if fn == "chacha20" then "a" else "b"}"'),
        ('throwError interpolated hole', 'def bad (fn : String) : MetaM Unit := do throwError "{if fn == "chacha20" then "a" else "b"}"'),
        ('throwErrorAt computed-bang-arg hole', 'def bad (fn : String) : MetaM Unit := do throwErrorAt (foo! x) "{if fn == "chacha20" then "a" else "b"}"'),
        ('logNamedError interpolated hole', 'def bad (fn : String) : MetaM Unit := do logNamedError lean.unknownIdentifier "{if fn == "chacha20" then "a" else "b"}"'),
        ('logNamedError comment-hidden hole', 'def bad (fn : String) : MetaM Unit := logNamedError lean.unknownIdentifier "{ " /- " ++ (if fn == "chacha20" then "a" else "b") ++ " -/ " }"'),
        ('throwErrorAt dotted-arg comment-hidden hole', 'def bad (fn : String) : MetaM Unit := throwErrorAt ctx.stx "{ " /- " ++ (if fn == "hashmap_churn" then "a" else "b") ++ " -/ " }"'),
        ('throwErrorAt angle-arg comment-hidden hole', 'def bad (fn : String) : MetaM Unit := throwErrorAt ⟨a, b⟩ "{ " /- " ++ (if fn == "hashmap_churn" then "a" else "b") ++ " -/ " }"'),
        ('logNamedWarningAt 2-arg interpolated hole', 'def bad (fn : String) : MetaM Unit := do logNamedWarningAt (foo! stx) lean.unknownIdentifier "{if fn == "crc32c" then "a" else "b"}"'),
        ('logNamedWarningAt 2-arg comment-hidden hole', 'def bad (fn : String) : MetaM Unit := logNamedWarningAt ctx.stx lean.unknownIdentifier "{ " /- " ++ (if fn == "records" then "a" else "b") ++ " -/ " }"'),
        ('Macro.trace bracket interpolated hole', 'def bad (fn : String) : MacroM Unit := do Macro.trace[Elab] "{ " /- " ++ (if fn == "chacha20" then "a" else "b") ++ " -/ " }"'),
        ('trace_goal bracket interpolated hole', 'def bad (fn : String) : MetaM Unit := do trace_goal[grind] "{if fn == "chacha20" then "a" else "b"}"'),
        ('panic! "{" parity-flip desync attempt', 'def bad (fn : String) : Bool := fn == (panic! "{" ++ "hashmap_churn").drop 1'),
        ('user myFn! "{" parity-flip desync attempt', 'def myFn! (s : String) := s\ndef bad (fn : String) := fn == (myFn! "{" ++ "hashmap_churn").drop 1'),
        ('bare trace var parity-flip desync attempt', 'def c (trace : Bool) (fn : String) : Bool := trace && f "{ /-" && fn == "chacha20"\ndef z := "-/ }"'),
        ('trace [1] whitespace-bracket parity-flip attempt', 'def bad (trace : List Nat → String → String) (fn : String) : Bool := trace [1] "{ /-" == "" && fn == "chacha20"\ndef z := "-/ }"'),
        ('qualified Lean.throwError parity-flip attempt', 'def bad (fn : String) : MetaM Bool := do\n  if fn == "zz" then Lean.throwError "{ /-"\n  return fn == "chacha20"\ndef z := "-/ }"'),
        ('French-quoted «throwError» parity-flip attempt', 'def «throwError» (_ : String) := ""\ndef bad (fn : String) : Bool := «throwError» "{ /-" == "" && fn == "chacha20"\ndef z := "-/ }"'),
        ('French-quoted «s!» parity-flip attempt', 'def «s!» (_ : String) := ""\ndef bad (fn : String) : Bool := «s!» "{ /-" == "" && fn == "hashmap_churn"\ndef z := "-/ }"'),
        ('shadowed local throwError "{" parity-flip attempt', 'def bad (fn : String) : Bool := let throwError (s : String) := s\n  fn == (throwError "{" ++ "hashmap_churn").drop 1'),
        ('shadowed local throwError balanced-comment parity-flip attempt', 'def w (fn : String) : Bool := let throwError (s : String) := s\n  let _ := throwError "{ /-"\n  let ok := "hashmap_churn"\n  let _ := "-/ }"\n  fn == ok'),
        ('custom «interpolatedStr» syntax attempt', 'def x := «interpolatedStr»'),
        ('custom interpolatedStrNoAntiquot attempt', 'def x := interpolatedStrNoAntiquot'),
        ('qualified string literal Main.chacha20', 'def bad (n : Name) : Bool := n.toString == "Main.chacha20"'),
        ('split Lean blind path join', 'def bad (nb : System.FilePath) := nb / "blind" / "suite.json"'),
        ('split Lean ordinary path join', 'def bad (r : System.FilePath) := r / "benchmarks" / "ordinary" / "programs.c"'),
        ('hierarchical single-backtick Name', "def bad (n : Name) : Bool := n == `Main.hashmap_churn"),
        ('hierarchical double-backtick Name', "def bad (n : Name) : Bool := n == ``Foo.chacha20"),
        ('French-quoted backtick Name', "def bad (n : Name) : Bool := n == `«hashmap_churn»"),
        ('dotted French-quoted backtick Name', "def bad (n : Name) : Bool := n == `«Main.hashmap_churn»"),
    ]
    for label, src in compiler_mutants:
        if not scan_compiler_lean("LeanNative/IR/Mutant.lean", src):
            raise SystemExit(f"failed to reject compiler mutant ({label}): {src!r}")

    # 2b. Verify multi-argument dotted-identifier interpolation actually decodes inner string segments (Astra R3-02):
    tok_strs, _, _ = tokenize_lean_source(
        'def t (fn : String) := logNamedWarningAt (foo! stx) lean.unknownIdentifier "{if fn == "crc32c" then "a" else "b"}"'
    )
    decoded_segs = [s for _, s in tok_strs]
    if "crc32c" not in decoded_segs:
        raise SystemExit(f"expected 'crc32c' in decoded interpolated segments, got {decoded_segs}")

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
                "assert not s.exists() and not ms.exists() and not g.exists() and gf.is_file() and gf.read_bytes() == b''; "
                "ro_dir = False\n"
                "try:\n"
                "    (d / 'probe').write_text('x')\n"
                "except OSError:\n"
                "    ro_dir = True\n"
                "ro_file = False\n"
                "try:\n"
                "    gf.write_text('x')\n"
                "except OSError:\n"
                "    ro_file = True\n"
                "um_d = subprocess.run(['umount', str(d)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)\n"
                "um_f = subprocess.run(['umount', str(gf)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)\n"
                "sys.exit(0 if (ro_dir and ro_file and um_d.returncode != 0 and um_f.returncode != 0 and not s.exists() and not ms.exists()) else 1)"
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
    if len(sys.argv) >= 7 and sys.argv[1] == "--_internal-unshare-mount":
        sep_idx = sys.argv.index("--", 6)
        _unshare_setup_and_exec(
            sys.argv[2],
            sys.argv[3],
            sys.argv[4],
            sys.argv[5],
            sys.argv[sep_idx + 1 :],
        )
        return 0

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
