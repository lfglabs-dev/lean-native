# usage: asmsum.py FILE.s names : conditional jumps, calls, divisions per function
import re,sys
want=sys.argv[2].split(','); cur=None; r={}
for l in open(sys.argv[1]):
    m=re.match(r'([A-Za-z_]\w*):',l)
    if m: cur=m.group(1); r[cur]=[0,0,0]; continue
    if cur is None: continue
    m=re.match(r'\s+([a-z]\w*)\b\s*(.*)',l)
    if not m: continue
    o=m.group(1)
    if re.match(r'j(?!mp)',o): r[cur][0]+=1
    if o.startswith('call') or (o=='jmp' and not re.match(r'\.|\*',m.group(2))): r[cur][1]+=1
    if re.match(r'i?div[lq]?$',o): r[cur][2]+=1
print('   '+' '.join(f"{n}={r[n][0]}/{r[n][1]}/{r[n][2]}" for n in want if n in r))
