#!/usr/bin/env bash
# countall.sh <census binary> <repo> <out dir>: counts for the 24 ordinary programs, the 13 suite programs and the real modules
here=$(cd "$(dirname "$0")" && pwd); W=${F5_W:?set F5_W: the folder that holds src/ordinary, src/native-benchmarks and real}; census=$1; repo=$2; out=$3; mkdir -p "$out" "$out/src"
ulimit -v 24000000
job() { timeout 600 python3 "$here/count.py" "$census" "$repo" "$out" "$@"; [ -n "$STOCK" ] && timeout 600 python3 "$here/stock.py" "$repo" "$out" "$@"; }
export -f job; export here census repo out
{
python3 - "$W" "$out" <<'P'
import json, sys
from pathlib import Path
W, out = map(Path, sys.argv[1:])
o = W/"src/ordinary/benchmarks/ordinary"
for p in json.loads((o/"suite.json").read_text())["programs"]:
    print(p["name"], o/"programs"/f"{p['name']}.lean", "--", p["n"], p["r"])
b = W/"src/native-benchmarks"
small = dict(divisor_sum=1000000, walsh_hadamard=1024, max_subarray=2000, pipeline=100000, chacha20=16384, matmul=96, life=64, histogram=16384, compaction=100000, lower_bound=4096, crc32c=16384, nqueens=7, expr_trees=10)
for name, n in small.items():
    src = out/"src"/f"{name}.lean"
    src.write_text((b/"common/harness.lean.head").read_text() + (b/f"programs/{name}/naive.lean").read_text() + (b/"common/harness.lean.tail").read_text())
    print(name, src, "--", n, 11)
P
[ -f "$here/real.txt" ] && sed "s#@#$W/#" "$here/real.txt"
} | xargs -P 4 -L 1 bash -c 'job "$@"' _ > "$out/log.txt" 2>&1
echo DONE >> "$out/log.txt"
