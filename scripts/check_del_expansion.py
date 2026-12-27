#!/usr/bin/env python3
"""Run the code that replaces `del` (`IR/ExpandDel.lean`) on real cells, through the functions of the runtime.

Usage: python3 scripts/check_del_expansion.py
"""
from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

from check_reuse_shim import ROOT, RUNTIME, run

TEST = r'''/* The code that replaces `del t`, run on real cells through the shims of the runtime (RT).
   The cell must be freed exactly when flag = 0, the cell is exclusive and its field count is n; otherwise it and its
   fields must be as before. Fields that moved out must survive in both cases. */
#include RT
#include <stdio.h>
#ifdef NO_COUNT_TEST
#define MAX_D 0 /* one store more would leave the cell */
#else
#define MAX_D 1
#endif
static int expanded(lean_object * t, uint8_t flag, unsigned n) {
    if (flag != 0) return 0;
#ifndef NO_SHARED_TEST
    if (!lean_native_rt_is_exclusive_obj(t)) return 0;
#endif
#ifndef NO_COUNT_TEST
    if (lean_native_rt_ctor_num_objs(t) != n) return 0;
#endif
    for (unsigned i = 0; i < n; i++) lean_native_rt_ctor_set(t, i, lean_box(0));
    lean_native_rt_dec(t);
    return 1;
}
int main(void) {
    unsigned long cases = 0, freed = 0, wrong = 0;
    lean_object * leaf[256];
    for (unsigned objs = 1; objs < 256; objs++) for (unsigned sc = 0; sc <= 16; sc += 8)
      for (int rc = -1; rc <= 2; rc++) for (int flag = 0; flag < 2; flag++) for (int d = -1; d <= MAX_D; d++) {
        unsigned n = objs + d;
        lean_object * t = lean_alloc_ctor(0, objs, sc);
        for (unsigned i = 0; i < objs; i++) { leaf[i] = lean_alloc_ctor(1, 1, 0); lean_ctor_set(leaf[i], 0, lean_box(7));
            lean_inc(leaf[i]); lean_ctor_set(t, i, leaf[i]); }
        t->m_rc = rc; /* -1: shared between threads, 0: persistent, 1: exclusive, 2: shared */
        unsigned count = lean_native_rt_ctor_num_objs(t);
        int want = flag == 0 && rc == 1 && n == objs;
        int got = expanded(t, flag, n);
        int bad = got != want || count != objs;
        if (!got) { /* kept: nothing changed */
            bad |= t->m_rc != rc;
            for (unsigned i = 0; i < objs; i++) bad |= lean_ctor_get(t, i) != leaf[i];
        }
        for (unsigned i = 0; i < objs; i++) bad |= leaf[i]->m_rc != 2;
        cases++; freed += got; wrong += bad;
      }
    printf("%lu cases, %lu freed, %lu wrong\n", cases, freed, wrong);
    return wrong != 0;
}
'''

WEAKENED = (("the reference count is not tested", "-DNO_SHARED_TEST"), ("the number of fields is not tested", "-DNO_COUNT_TEST"))


def main() -> int:
    prefix = Path(subprocess.run(["lean", "--print-prefix"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip())
    with tempfile.TemporaryDirectory(prefix="ln-del-") as tmp:
        code, text = run(prefix, RUNTIME, Path(tmp) / "test", TEST)
        print(f"runtime: {text}")
        ok = code == 0
        for i, (what, flag) in enumerate(WEAKENED):
            code, text = run(prefix, RUNTIME, Path(tmp) / f"weak{i}", TEST, flag)
            print(f"{'caught' if code else 'MISSED'}: {what} ({text or f'exit {code}'})")
            ok = ok and code != 0
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
