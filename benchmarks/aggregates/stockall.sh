#!/usr/bin/env bash
# stockall.sh <repo> <out>: only the stock Lean counts, for the programs already counted in <out>
here=$(cd "$(dirname "$0")" && pwd); W=${F5_W:?as for countall.sh}; export W here repo=$1 out=$2; ulimit -v 24000000
one() { f=$1; read -r name src args < <(python3 - "$f" "$W" "$out" <<'P'
import json,sys,os
r=json.load(open(sys.argv[1]));n=r["program"];W,o=sys.argv[2:]
for p in (f"{W}/src/ordinary/benchmarks/ordinary/programs/{n}.lean",f"{o}/src/{n}.lean",f"{W}/real/{n}.lean"):
    if os.path.exists(p): print(n,p,*r["args"]);break
P
); timeout 900 python3 "$here/stock.py" "$repo" "$out" "$name" "$src" -- $args; }
export -f one; ls "$out"/*.counts.json | xargs -P 4 -I{} bash -c 'one {}' > "$out/stock.txt" 2>&1; echo DONE >> "$out/stock.txt"
