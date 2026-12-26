import json,sys,glob
from pathlib import Path
d=Path(sys.argv[1]); k=int(sys.argv[2])
for f in sorted(d.glob("*.counts.json")):
    if len(sys.argv)>3 and f.name.split(".")[0] not in sys.argv[3:]: continue
    r=json.loads(f.read_text()); rows=[]
    for s in r["sites"]:
        if s["n"]: rows.append((s["n"],"N",s["decl"].replace("lp_",""),f"v{s['var']} {s['kind']} tag{s['tag']} o{s['objs']} {','.join(s['scalars'])}"," ".join(s["uses"])[:150]))
    for s in r["stock"]: rows.append((s["n"],"C",s["fn"],s["kind"],f"line {s['line']}"))
    rows.sort(reverse=True); print("##",r["program"],r["args"])
    for x in rows[:k]: 
        if x[0]>=0.02*rows[0][0]: print("  ",*x)
