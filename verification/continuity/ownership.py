#!/usr/bin/env python3
"""The table of ownership for the runtime functions (`ownership.json`), and its checks.

  python3 -I ownership.py --check          no compiler: the table against RuntimeAbi.lean and lean_native_rt.c, and its page
  python3 -I ownership.py --check-source   the whole table again from the toolchain (needs `lake build lean-native`)
  python3 -I ownership.py --test           calls each shim that has a row, and looks at the reference counts
  python3 -I ownership.py --write          makes the table from its sources, runs the test, and writes the page

A row is an ASSUMPTION about C code (`RowLaw` in LeanNative/Proofs/Passes/OwnTable.lean). The checks show where it comes from,
the test shows single runs. Neither proves it.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
TABLE = HERE / "ownership.json"
PAGE = "docs/runtime-ownership.md"
PREFIX = "lean_native_rt_"

ABI = re.compile(r'\{\s*symbol\s*:=\s*"([^"]+)"\s*,\s*paramTys\s*:=\s*\[([^\]]*)\]\s*,\s*retTy\s*:=\s*([^}]+?)\s*\}')
SHIM = re.compile(r"^LEAN_EXPORT\s[^\n;{]*?(lean_native_rt_\w+)\(([^)]*)\)\s*\{\s*(?:return\s+)?(\w+)\(([^()]*)\);\s*\}", re.M)
HEADER = re.compile(r"^(?:static|LEAN_\w+|extern)[^\n;{}()=]*?\b(\w+)[ *]+(lean_\w+)\(([^)]*)\)", re.M)


def abi(root):
    """symbol -> (is each parameter a pointer, is the result one)"""
    text = (root / "LeanNative/Backend/RuntimeAbi.lean").read_text()
    return {s: ([p.strip().startswith(".ptr") for p in ps.split(",") if p.strip()], r.startswith(".ptr"))
            for s, ps, r in ABI.findall(text)}


def forwards(root):
    """symbol -> the one C function that it calls with exactly its own arguments, in order"""
    out = {}
    for symbol, params, callee, args in SHIM.findall((root / "runtime/lean_native_rt.c").read_text()):
        names = [] if params.strip() == "void" else [p.split()[-1].lstrip("*") for p in params.split(",")]
        if names == [a.strip() for a in args.split(",") if a.strip()]:
            out[symbol] = callee
    return out


def header_marks(text):
    """function of lean.h -> (mark of each parameter, mark of the result): `borrowed`, `owned` or None"""
    word = {"b_lean_obj_arg": "borrowed", "b_lean_obj_res": "borrowed", "lean_obj_arg": "owned", "lean_obj_res": "owned"}

    def mark(text):
        return next((word[w] for w in text.split() if w in word), None)
    return {name: ([mark(p) for p in params.split(",") if p.strip() not in ("", "void")], word.get(result))
            for result, name, params in HEADER.findall(text)}


def signature(decl):
    """The parameters that reach C, as `calleeInfo?` keeps them."""
    kept = [p for p in decl["params"] if not (p["void"] or p["erased"])]
    return ([{"object": p["object"], "borrowed": bool(p["object"] and p["borrow"])} for p in kept], decl["result_object"])


def judge(symbol, decls, callee, header):
    """(row, None) or (None, why there is no row)"""
    if not decls:
        return None, "no-declaration"
    if any(p["void"] for d in decls for p in d["params"]):
        return None, "acts-on-the-world"
    if callee is None or callee.removeprefix("lean_") != symbol.removeprefix(PREFIX):
        return None, "not-a-plain-forwarder"
    sigs = [signature(d) for d in decls]
    if any(s != sigs[0] for s in sigs):
        return None, "declarations-disagree"
    params, result = sigs[0]
    marks, result_mark = header.get(callee, ([None] * len(params), None))
    if result and (result_mark == "borrowed" or symbol.endswith("_borrowed")):
        return None, "borrowed-result"
    if len(marks) != len(params) or any(
            p["object"] and m and (m == "borrowed") != p["borrowed"] for p, m in zip(params, marks)):
        return None, "header-disagrees"
    silent = [i for i, (p, m) in enumerate(zip(params, marks)) if p["object"] and m is None]
    first = [p["lean"] for p in decls[0]["params"] if not (p["void"] or p["erased"])]
    return {"symbol": symbol, "calls": callee, "declarations": [d["name"] for d in decls], "lean_types": first,
            "params": params, "result_object": result, "header_silent": silent}, None


REASONS = {
    "no-declaration": "No `@[extern]` declaration of the toolchain names this function, so there is no mark to read.",
    "acts-on-the-world": "The declaration takes the world (`IO`, `ST`). The law of a row says that no cell changes that the caller can "
                         "still reach. A mark does not say that, and `ST.Ref` functions that write break it.",
    "not-a-plain-forwarder": "The shim has code of its own, or is defined another way, so the declaration does not describe it.",
    "declarations-disagree": "Two declarations for the same C function have different marks.",
    "borrowed-result": "The result is borrowed: `lean.h` says so, or the name ends in `_borrowed`. For `lean_array_fget_borrowed` and "
                       "`lean_array_get_borrowed` the type in `lean.h` says owned; the code takes no reference. Each row says that the result is owned, so the row with the real mark would be false (`giveBorrowed_not_rowLaw`).",
    "header-disagrees": "The mark in Lean and the type in `lean.h` say different things.",
}


def build(root):
    run = subprocess.run(["lake", "env", "lean", str(HERE / "ReadMarks.lean")], cwd=root, capture_output=True, text=True)
    if run.returncode:
        raise SystemExit(run.stdout + run.stderr)
    prefix = subprocess.run(["lean", "--print-prefix"], cwd=root, capture_output=True, text=True, check=True).stdout.strip()
    header = header_marks((Path(prefix) / "include/lean/lean.h").read_text())
    calls, rows, without = forwards(root), [], []
    for entry in json.loads(run.stdout):
        row, why = judge(entry["symbol"], entry["declarations"], calls.get(entry["symbol"]), header)
        rows += [row] if row else []
        without += [] if row else [{"symbol": entry["symbol"], "why": why}]
    return {"schema": "continuity.ownership.v1", "status": "assumption",
            "toolchain": (root / "lean-toolchain").read_text().strip(), "reasons": REASONS, "rows": rows, "without_row": without}


def dump(table):
    return json.dumps(table, indent=1, ensure_ascii=False) + "\n"


def check(table, root):
    errors, types, calls = [], abi(root), forwards(root)
    listed = [r["symbol"] for r in table["rows"]] + [r["symbol"] for r in table["without_row"]]
    if sorted(listed) != sorted(types):
        errors.append(f"not each function once: {sorted(set(listed) ^ set(types))}")
    if table["toolchain"] != (root / "lean-toolchain").read_text().strip():
        errors.append("the table is for another toolchain")
    errors += [f"{r['symbol']}: unknown reason {r['why']}" for r in table["without_row"] if r["why"] not in REASONS]
    for row in table["rows"]:
        name = row["symbol"]
        if ([p["object"] for p in row["params"]], row["result_object"]) != types.get(name):
            errors.append(f"{name}: objects differ from RuntimeAbi.lean")
        if calls.get(name) != row["calls"]:
            errors.append(f"{name}: the C text no longer only calls {row['calls']}")
        if any(p["borrowed"] and not p["object"] for p in row["params"]):
            errors.append(f"{name}: a word is marked as borrowed")
        if any(i >= len(row["params"]) or not row["params"][i]["object"] for i in row["seen_in_runs"]):
            errors.append(f"{name}: a run can only look at an object")
    return errors


def bare(table):
    """The table without the part that comes from runs."""
    return {**table, "rows": [{k: v for k, v in r.items() if k != "seen_in_runs"} for r in table["rows"]]}


def page(table):
    rows, without = table["rows"], table["without_row"]
    objects = [(r, i) for r in rows for i, p in enumerate(r["params"]) if p["object"]]
    seen = sum(len(r["seen_in_runs"]) for r in rows)

    def params(r):
        return ", ".join(("borrowed" if p["borrowed"] else "owned") + ("" if i in r["seen_in_runs"] else " (not seen)")
                         if p["object"] else "word" for i, p in enumerate(r["params"])) or "none"

    def header(r):
        return "silent on argument " + ", ".join(str(i + 1) for i in r["header_silent"]) if r["header_silent"] else \
            "agrees" if any(p["object"] for p in r["params"]) else "no object argument"
    out = f"""# Ownership in the runtime functions

<!-- Made by verification/continuity/ownership.py --write from verification/continuity/ownership.json. -->

**Each row is an assumption about C code. No row is proved.** The theorems on the edges `opt`, `lower` and `heap` of the
[map](proof-continuity-map.md) need a table that says which references an outside function takes. This is that table for
{len(rows)} of the {len(rows) + len(without)} functions in `RuntimeAbi.lean`. Lean toolchain: `{table["toolchain"]}`.

## What a row claims

`RowLaw` in `LeanNative/Proofs/Passes/OwnTable.lean`. For each call with this number of arguments, where the caller has
the references that the row asks for, holds every borrowed argument through something it keeps, and gives no pointer as a word:

- The call takes one reference of each `owned` argument, and none of a `borrowed` one.
- The result is a new reference for the caller (`object`), or no pointer (`word`).
- No cell that the caller can still reach has another tag, other fields or other scalars after the call.
- The fields of all cells are still pointers or small numbers.

A leak does not break the claim: it asks for enough references, not for the exact number.
`extOwnSig_tableSig` proves that all rows together give the premise `ExtOwnSig` of the theorems. For a function without a row
the table claims nothing, and the ownership check refuses a program part that calls it.

## Where a row comes from

- The marks are the `@&` marks of the `@[extern]` declarations in the toolchain, read by the compiler's own
  `getImpureSignature?` (`ReadMarks.lean`). If two declarations name one C function, they must agree.
- The body in `runtime/lean_native_rt.c` must be one call of the `lean_*` function of the same name, with the same arguments in the same order.
- `lean.h` has types such as `b_lean_obj_arg` for borrowed arguments. Where it has one, it must agree.
- Pointers and words must be as in `RuntimeAbi.lean`.
- The types in `runtime/lean_native_rt.c` are not a source. They say `lean_obj_arg` (owned) for many borrowed arguments,
  for example in `lean_native_rt_nat_sub`. To the C compiler the two are the same type.

## What the test sees

`ownership.py --test` calls the functions and looks at reference counts and contents: with arguments that others also hold,
and with owned arguments that only the call holds. It saw {seen} of the {len(objects)} object arguments on the heap. The other
{len(objects) - seen} are marked "not seen": there the test gives only a small number, which has no count. The runs show single inputs, not all.
That a result is `owned` is seen only where the result is an element of an argument. Two controls with a wrong row must fail.

## The rows

"""
    out += "| function | arguments | result | declaration | `lean.h` |\n|---|---|---|---|---|\n"
    for r in rows:
        out += f"| `{r['symbol'].removeprefix(PREFIX)}` | {params(r)} | {'object' if r['result_object'] else 'word'} | " \
               f"{', '.join(f'`{d}`' for d in r['declarations'])} | {header(r)} |\n"
    out += "\n## Functions without a row\n\nNothing is claimed for these.\n"
    for why, text in table["reasons"].items():
        names = [w["symbol"].removeprefix(PREFIX) for w in without if w["why"] == why]
        if names:
            out += f"\n**{len(names)}: {text}**\n\n" + ", ".join(f"`{n}`" for n in names) + "\n"
    return out


# --- the test ---

# Values that the general rule cannot use: these functions allocate or loop by the size of the number.
SMALL = {"mk_empty_array_with_capacity": [0], "mk_empty_byte_array": [0], "mk_array": [0], "nat_pow": [1], "nat_shiftl": [1],
         "byte_array_copy_slice": [1, 3, 4], "string_memcmp": [2, 3, 4]}
# Functions whose declaration asks for a proof that an index is in bounds.
IN_BOUNDS = {"array_fget": [1], "array_fget_borrowed": [1], "array_fset": [1], "array_fswap": [1, 2], "byte_array_fget": [1], "byte_array_fset": [1],
             "string_utf8_get_fast": [1], "string_utf8_next_fast": [1]}
# Out of bounds `get!` returns the default after a message; in bounds is the usual path. Both are run.
MAKERS = [("Array UInt8", "bytes_as_array()"), ("Array", "strings()"), ("ByteArray", "bytes()"), ("FloatArray", "floats()"),
          ("List Char", "chars()"), ("List", "string_list()"), ("String.Pos", "big()"), ("String", "text()"), ("Nat", "big()"),
          ("Int", "big_int()"), ("Inhabited", "text()"), ("α", "text()")]

PRELUDE = r"""
#include <lean/lean.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
extern void lean_initialize_runtime_module(void);
/* Each watched object has one reference more than needed, so that a wrong row gives a wrong count and no crash. */
static lean_object *kept[8]; static int n_kept;
static lean_object *text(void) { return lean_mk_string("a text that is long enough"); }
static lean_object *inner(void) { lean_object *s = text(); lean_inc_n(s, 2); kept[n_kept++] = s; return s; }
static lean_object *big(void) { return lean_cstr_to_nat("123456789012345678901234567890"); }
static lean_object *big_int(void) { return lean_cstr_to_int("-123456789012345678901234567890"); }
static lean_object *strings(void) { lean_object *a = lean_mk_empty_array(); a = lean_array_push(a, inner()); return lean_array_push(a, inner()); }
static lean_object *bytes(void) { lean_object *a = lean_alloc_sarray(1, 3, 8); memcpy(lean_sarray_cptr(a), "xyz", 3); return a; }
static lean_object *floats(void) { lean_object *a = lean_alloc_sarray(8, 2, 2); memset(lean_sarray_cptr(a), 0, 16); return a; }
static lean_object *bytes_as_array(void) { lean_object *a = lean_mk_empty_array(); return lean_array_push(a, lean_box(7)); }
static lean_object *cons(lean_object *x, lean_object *l) { lean_object *c = lean_alloc_ctor(1, 2, 0); lean_ctor_set(c, 0, x); lean_ctor_set(c, 1, l); return c; }
static lean_object *chars(void) { return cons(lean_box_uint32(65), cons(lean_box_uint32(66), lean_box(0))); }
static lean_object *string_list(void) { return cons(inner(), cons(inner(), lean_box(0))); }
static int count(lean_object *o) { return lean_is_scalar(o) ? -1 : o->m_rc; }
typedef struct { size_t n; unsigned char *b; } copy;
/* The bytes after the reference count. Byte arrays and arrays: the used part. */
static size_t used(lean_object *o) {
  if (lean_is_array(o)) return sizeof(lean_array_object) + lean_array_size(o) * sizeof(void *);
  if (lean_is_sarray(o)) return sizeof(lean_sarray_object) + lean_sarray_size(o) * lean_sarray_elem_size(o);
  if (lean_is_string(o)) return sizeof(lean_string_object) + lean_string_size(o);
  if (lean_is_ctor(o)) return sizeof(lean_ctor_object) + lean_ctor_num_objs(o) * sizeof(void *);
  return 8;
}
static copy take(lean_object *o) { copy c = {0, 0}; if (!lean_is_scalar(o)) { c.n = used(o) - 4; c.b = malloc(c.n); memcpy(c.b, (char *)o + 4, c.n); } return c; }
static int same(lean_object *o, copy c) { if (!c.n) return 1; int r = used(o) - 4 == c.n && !memcmp((char *)o + 4, c.b, c.n); free(c.b); return r; }
"""


def maker(row, i, small):
    kind, name = row["lean_types"][i], row["symbol"].removeprefix(PREFIX)
    if i in small:
        return "lean_box(1)"
    if name in ("byte_array_mk",):
        return "bytes_as_array()"
    return next(m for k, m in MAKERS if kind.startswith(k) or (k == "Nat" and kind.endswith("Pos")))


def programs(row, types):
    """C code for the runs of one row: with shared arguments, and with owned arguments that only the call holds."""
    name = row["symbol"].removeprefix(PREFIX)
    small = SMALL.get(name, []) + IN_BOUNDS.get(name, [])
    numbers = [i for i, k in enumerate(row["lean_types"]) if k == "Nat" or k.endswith("Pos") or "Pos." in k]
    variants = [small]
    if not small and name.startswith(("array_", "byte_array_", "string_utf8")) and numbers:
        variants.append(numbers)
    ps, out = row["params"], []
    for small in variants:
        for shared in (1, 0):
            body = ["n_kept = 0;"]
            for i, p in enumerate(ps):
                if p["object"]:
                    body.append(f"lean_object *a{i} = {maker(row, i, small)};")
                    if shared or p["borrowed"]:
                        body.append(f"lean_inc_n(a{i}, {1 if p['borrowed'] else 2});")
                    body.append(f"int before{i} = count(a{i}); copy c{i} = take(a{i});")
            args = ", ".join(f"a{i}" if p["object"] else "1" for i, p in enumerate(ps))
            call = f"{row['symbol']}({args})"
            body.append(f"lean_object *r = {call}; lean_dec(r);" if row["result_object"] else f"(void){call};")
            tag = f"{name}/{'shared' if shared else 'unique'}/{len(out)}"
            for i, p in enumerate(ps):
                if not p["object"] or not (p["borrowed"] or shared):
                    continue
                body.append(f'if (before{i} > 0) {{ seen("{tag}", {i}, before{i} - count(a{i}), same(a{i}, c{i})); lean_dec(a{i}); lean_dec(a{i}); }}')
            body.append(f'for (int k = 0; k < n_kept; k++) {{ if (count(kept[k]) != 2) seen("{tag}", 100 + k, count(kept[k]) - 2, 1); }}')
            out.append("{ " + "\n  ".join(body) + " }")
    return out


def expected(row, i):
    return 0 if row["params"][i]["borrowed"] else 1


def observe(rows, root):
    """Runs the calls. Returns (symbol, run, argument, references taken, argument unchanged) for each argument on the heap."""
    types = abi(root)
    source = PRELUDE + 'static void seen(const char *t, int i, int d, int s) { printf("%s %d %d %d\\n", t, i, d, s); fflush(stdout); }\n'
    source += "int main(void) {\n  lean_initialize_runtime_module();\n" + "\n".join(
        p for row in rows for p in programs(row, types)) + '\n  puts("end");\n  return 0; }\n'
    prefix = Path(subprocess.run(["lean", "--print-prefix"], cwd=root, capture_output=True, text=True, check=True).stdout.strip())
    with tempfile.TemporaryDirectory() as tmp:
        main = Path(tmp) / "main.c"
        shims = (root / "runtime/lean_native_rt.c").read_text()
        main.write_text(shims + source)
        exe = Path(tmp) / "main"
        # The toolchain has a `clang` of its own that finds no `stddef.h`; it can stand first in PATH.
        path = os.pathsep.join(p for p in os.get_exec_path() if Path(p).resolve() != (prefix / "bin").resolve())
        clang = shutil.which("clang", path=path)
        if clang is None:
            raise SystemExit("no clang in PATH beside the one of the toolchain")
        subprocess.run([clang, "-O1", "-I", prefix / "include", "-o", exe, main, "-L", prefix / "lib/lean", "-lleanshared",
                        "-lInit_shared", "-lpthread"], check=True)
        run = subprocess.run([exe], capture_output=True, text=True, env={"LD_LIBRARY_PATH": str(prefix / "lib/lean")}, timeout=60)
    lines = run.stdout.splitlines()
    if run.returncode or not lines or lines[-1] != "end":
        raise SystemExit(f"the test program stopped after {lines[-1:]}: {run.returncode}\n{run.stderr[-1500:]}")
    return [(*t.split("/")[:2], int(i), int(d), s == "1") for t, i, d, s in (x.split() for x in lines[:-1])]


def compare(rows, seen):
    by, errors, tested = {r["symbol"].removeprefix(PREFIX): r for r in rows}, [], set()
    for name, run, i, taken, unchanged in seen:
        if i >= 100:
            errors.append(f"{name} ({run}): an element of an argument has {taken:+} references")
            continue
        tested.add((name, i))
        if taken != expected(by[name], i):
            errors.append(f"{name} ({run}): argument {i} lost {taken} references, the row says {expected(by[name], i)}")
        if not unchanged:
            errors.append(f"{name} ({run}): argument {i} was changed, but the caller still holds it")
    return errors, tested


def test(table, root):
    rows = [r for r in table["rows"] if any(p["object"] for p in r["params"]) and "FloatArray" != r["lean_types"][0]]
    errors, tested = compare(rows, observe(rows, root))
    # Controls: a row that is wrong on purpose must be seen.
    fget = next(r for r in rows if r["symbol"].endswith("rt_array_fget"))
    borrowed = {**fget, "symbol": PREFIX + "array_fget_borrowed"}
    if not compare([borrowed], observe([borrowed], root))[0]:
        errors.append("control: a borrowed result was not seen")
    push = next(r for r in rows if r["symbol"].endswith("rt_array_push"))
    wrong = {**push, "params": [push["params"][0], {"object": True, "borrowed": True}]}
    if not compare([wrong], observe([wrong], root))[0]:
        errors.append("control: a wrong mark was not seen")
    objects = [(r["symbol"].removeprefix(PREFIX), i) for r in table["rows"] for i, p in enumerate(r["params"]) if p["object"]]
    return errors, tested, [x for x in objects if x not in tested]


def main():
    ap = argparse.ArgumentParser()
    mode = ap.add_mutually_exclusive_group(required=True)
    for name in ("check", "check-source", "test", "write"):
        mode.add_argument("--" + name, action="store_true")
    args = ap.parse_args()
    if args.write:
        table = build(ROOT)
        _, tested, _ = test(table, ROOT)
        for r in table["rows"]:
            r["seen_in_runs"] = [i for i in range(len(r["params"])) if (r["symbol"].removeprefix(PREFIX), i) in tested]
        TABLE.write_text(dump(table))
        (ROOT / PAGE).write_text(page(table))
    text = TABLE.read_text()
    table = json.loads(text)
    errors = check(table, ROOT)
    if (ROOT / PAGE).read_text() != page(table):
        errors.append(f"{PAGE} is not what ownership.json gives; run --write")
    if args.check_source and build(ROOT) != bare(table):
        errors.append("the sources give another table; run --write and read the difference")
    if args.test:
        more, tested, rest = test(table, ROOT)
        errors += more
        if tested != {(r["symbol"].removeprefix(PREFIX), i) for r in table["rows"] for i in r["seen_in_runs"]}:
            errors.append("the runs looked at other arguments than the table says")
        print(f"arguments on the heap that a run looked at: {len(tested)}; only small numbers or no run: {len(rest)}")
        print("  " + ", ".join(f"{n}:{i}" for n, i in rest))
    print("\n".join(errors) if errors else f"PASS: {len(table['rows'])} rows, {len(table['without_row'])} functions without a row")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
