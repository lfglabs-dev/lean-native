#!/usr/bin/env python3
"""Check the inline case of `lean_native_rt_reuse_or_alloc_ctor` against the plain definition.

`TEST` calls both on every small shape of cell (shared or not, objects in some fields, other sizes and
tags, no cell at all) and compares the cell chosen, its header and all reference counts. Then the same test
must fail for each weakened inline case below, so it does look at every condition.

Usage: python3 scripts/check_reuse_shim.py
"""
from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RUNTIME = ROOT / "runtime" / "lean_native_rt.c"
TEST = r'''/* lean_native_rt_reuse_or_alloc_ctor against its plain definition: the same choice of cell, the same shape, the same
   reference counts. RT is the runtime source. */
#include RT
#include <stdio.h>
#include <string.h>

/* The definition before the common case was moved inline. */
static lean_obj_res plain(lean_obj_arg slot, unsigned tag, unsigned num_objs, unsigned scalar_sz) {
    if (!lean_is_scalar(slot) && lean_is_exclusive(slot) && lean_ptr_tag(slot) <= LeanMaxCtorTag &&
        lean_ctor_num_objs(slot) == num_objs && tag <= LeanMaxCtorTag) {
        size_t needed = sizeof(lean_ctor_object) + sizeof(void *) * num_objs + scalar_sz, cap = needed;
#ifdef LEAN_MIMALLOC
        cap = lean_align(needed, LEAN_OBJECT_SIZE_DELTA);
#endif
        if (lean_object_byte_size(slot) == cap) {
            for (unsigned i = 0; i < num_objs; i++) lean_ctor_release(slot, i);
            for (size_t off = needed; off < cap; off++) ((unsigned char *)slot)[off] = 0;
            lean_ctor_set_tag(slot, (uint8_t)tag);
            return slot;
        }
    }
    lean_dec(slot);
    return lean_alloc_ctor(tag, num_objs, scalar_sz);
}

enum { FIELDS = 4, SCALARS = 17 };
typedef struct { int same, rc, tag, other, blank, kids[FIELDS], old; size_t size; } outcome;

/* kind 0: a constructor cell; 1: a scalar; 2: a string; 3: a persistent cell */
static outcome run(int v, int kind, unsigned have, unsigned mask, unsigned have_sc, int shared, unsigned want, unsigned want_sc, unsigned tag) {
    lean_object *kid[FIELDS] = {0}, *t;
    outcome o; memset(&o, 0, sizeof o);
    if (kind == 1) t = lean_box(7);
    else if (kind == 2) t = lean_mk_string("text");
    else {
        t = lean_alloc_ctor(3, have, have_sc);
        for (unsigned i = 0; i < have; i++) {
            if (mask >> i & 1) { kid[i] = lean_mk_string("kid"); lean_inc(kid[i]); }
            lean_ctor_set(t, i, kid[i] ? kid[i] : lean_box(0));
        }
        if (have_sc) memset(lean_ctor_scalar_cptr(t), 0x5a, have_sc);
        if (kind == 3) t->m_rc = 0;
    }
    if (shared) lean_inc(t);
    lean_object *r = v ? lean_native_rt_reuse_or_alloc_ctor(t, tag, want, want_sc) : plain(t, tag, want, want_sc);
    /* The address of a fresh cell may be that of the freed one, so `same` counts only while `t` is held elsewhere. */
    o.same = (shared || kind) && r == t;
    o.rc = r->m_rc; o.tag = r->m_tag; o.other = r->m_other; o.size = lean_object_byte_size(r);
    for (unsigned i = 0; i < FIELDS; i++) o.kids[i] = kid[i] ? kid[i]->m_rc : 0;
    o.old = shared && kind != 1 ? t->m_rc : 0;
    for (unsigned i = 0; i < want; i++) lean_ctor_set(r, i, lean_box(0));
    lean_dec(r);
    if (shared) lean_dec(t);
    for (unsigned i = 0; i < FIELDS; i++) if (kid[i]) lean_dec(kid[i]);
    return o;
}

int main(void) {
    int n = 0, wrong = 0;
    for (int kind = 0; kind <= 3; kind++) for (int shared = 0; shared <= 1; shared++)
    for (unsigned have = 0; have <= FIELDS; have++) for (unsigned mask = 0; mask < 1u << have; mask++)
    for (unsigned have_sc = have ? 0 : 1; have_sc <= SCALARS; have_sc++)
    for (unsigned want = 0; want <= FIELDS; want++) for (unsigned want_sc = want ? 0 : 1; want_sc <= SCALARS; want_sc++)
    for (unsigned tag = 0; tag <= LeanMaxCtorTag; tag += LeanMaxCtorTag) {
        if (kind && (have != 1 || mask || have_sc)) continue;
        outcome a = run(0, kind, have, mask, have_sc, shared, want, want_sc, tag), b = run(1, kind, have, mask, have_sc, shared, want, want_sc, tag);
        n++; wrong += memcmp(&a, &b, sizeof a) != 0;
    }
    printf("%d cases, %d wrong\n", n, wrong);
    return wrong != 0;
}
'''

WEAKENED = (
    ("a shared cell is reused", "slot->m_rc == 1 && ", ""),
    ("a cell of another size is reused", "slot->m_cs_sz == size &&", "1 &&"),
    ("a cell with another number of fields is reused", "lean_ptr_other(slot) == num_objs;", "1;"),
    ("a field that holds an object is forgotten", "&& lean_is_scalar(lean_ctor_obj_cptr(slot)[i])", ""),
    ("the tag is not set", "return reuse_or_alloc_ctor_any(slot, tag, num_objs, scalar_sz);\n    lean_ctor_set_tag(slot, (uint8_t)tag);",
     "return reuse_or_alloc_ctor_any(slot, tag, num_objs, scalar_sz);"),
)


def run(prefix: Path, runtime: Path, out: Path, test: str = TEST, *flags: str) -> tuple[int, str]:
    """Exit code and output of the test with this runtime source; a failed compilation raises."""
    include = prefix / "include"
    system = [Path("/usr/include"), *Path("/usr/include").glob("*-linux-gnu")]
    subprocess.run([str(prefix / "bin" / "clang"), "-c", "-O2", "-fPIC", f"-I{include}", "-isystem", str(include / "clang"),
                    *(a for d in system for a in ("-isystem", str(d))), f'-DRT="{runtime}"', "-o", f"{out}.o",
                    *flags, "-x", "c", "-"], input=test, text=True, check=True)
    subprocess.run([str(prefix / "bin" / "leanc"), "-o", str(out), f"{out}.o"], check=True)
    r = subprocess.run([str(out)], capture_output=True, text=True, timeout=120)
    return r.returncode, r.stdout.strip()


def main() -> int:
    source = RUNTIME.read_text(encoding="utf-8")
    prefix = Path(subprocess.run(["lean", "--print-prefix"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip())
    with tempfile.TemporaryDirectory(prefix="ln-reuse-shim-") as tmp:
        code, text = run(prefix, RUNTIME, Path(tmp) / "test")
        print(f"runtime: {text}")
        ok = code == 0
        for i, (what, old, new) in enumerate(WEAKENED):
            if source.count(old) != 1:
                print(f"stale pattern: {what}")
                ok = False
                continue
            weak = Path(tmp) / f"weak{i}.c"
            weak.write_text(source.replace(old, new), encoding="utf-8")
            code, text = run(prefix, weak, Path(tmp) / f"weak{i}")
            print(f"{'caught' if code else 'MISSED'}: {what} ({text or f'exit {code}'})")
            ok = ok and code != 0
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
