"""estimate.py WORK: stock Lean run time of every ordinary program, to size the timing."""
import json, shutil, sys, time
from concurrent.futures import ThreadPoolExecutor
import perf
w = perf.W(sys.argv[1])
def one(p):
    slot = w.root / "estimate" / p["key"]
    perf.build_one(w, p, "stock", slot, pristine=True)
    t = time.time()
    code, _ = perf.execute(slot / "a.out", p["cells"]["std"], perf.run_env(p))
    return p["key"], code, round(time.time() - t, 2)
with ThreadPoolExecutor(6) as pool:
    for r in pool.map(one, list(perf.ordinary_programs(w))):
        print(*r, flush=True)
shutil.rmtree(w.root / "estimate")
