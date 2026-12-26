# Counting constructors at run time

`mkcensus.sh REPO REPO/.lake/build/bin/f5census` builds the census compiler: the normal pipeline that also writes every
allocation site with the uses of the value. It must lie next to `lean-native`, or flat loops stay off.
`F5_W=FOLDER countall.sh CENSUS REPO OUT` counts the 24 ordinary programs, 13 suite programs and two real modules
(`mkreal.py`); each counted binary must give the answer of the plain one. `stockall.sh` does the same for stock Lean.
`reasons.py OUT` gives each site one reason why its cell exists and prints the table.
`dup.py OUT REPO DIR build`, then `time ROUNDS CPU`: allocates one more cell at each site of one reason, to estimate
what removing them would gain. `hand_kmeans.py` checks that estimate against one version written by hand.
Allocations inside `libleanshared` are not counted.
