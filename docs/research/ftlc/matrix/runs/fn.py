import sys,re
s=open(sys.argv[1]).read()
for m in re.finditer(r'^define [^\n]*?@"?([^("]+)"?\(.*?^}',s,re.M|re.S):
    if any(re.fullmatch(p,m[1]) for p in sys.argv[2:]): print(m[0],'\n')
