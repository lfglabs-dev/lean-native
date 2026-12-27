import re,sys
t=open(sys.argv[1]).read(); want=sys.argv[2].split(','); pat=sys.argv[3].split('|')
for f in re.split(r'\n(?=func )',t):
    m=re.match(r'func (\S+?)\(',f)
    if m and m.group(1) in want:
        print(f"{m.group(1):14} insts={len(f.splitlines()):4} blocks={len(re.findall(r'^b[0-9]+:',f,re.M)):3} "+" ".join(f"{p}={len(re.findall(p,f))}" for p in pat))
