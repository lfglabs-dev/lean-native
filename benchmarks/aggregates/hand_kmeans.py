#!/usr/bin/env python3
"""hand_kmeans.py DUP_OUT REPO: kmeans with the hottest result (boxed Float + pair) returned in two registers by hand.
It checks the estimate of dup.py. An experiment, never a change to deliver."""
import subprocess, sys
from pathlib import Path

d, repo = Path(sys.argv[1]).resolve() / "kmeans", sys.argv[2]
s = (d / "base.c").read_text()
name = "l_LeanNative_Flat_range2P___at___00kmeans___flat_0__spec__1"
start = s.index(f"LEAN_EXPORT lean_object* {name}(double v___y_112_")
stop = s.index("\nLEAN_EXPORT", start) + 1
old = s[start:stop]
new = old.replace(f"LEAN_EXPORT lean_object* {name}(", "struct f5_two { lean_object *a; double b; };\nstatic __attribute__((noinline)) struct f5_two f5_two_fn(", 1)
ret = '''v___x_136_ = lean_box_float(v_a1_118_);
v___x_137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_137_, 0, v_a0_117_);
lean_ctor_set(v___x_137_, 1, v___x_136_);
return v___x_137_;'''
assert new.count(ret) == 1
new = new.replace(ret, "return (struct f5_two){v_a0_117_, v_a1_118_};")
s = s[:start] + old + new + s[stop:]
call = f"v___x_212_ = {name}("
use = '''v_fst_213_ = lean_ctor_get(v___x_212_, 0);
lean_inc(v_fst_213_);
lean_dec_ref(v___x_212_);
'''
assert s.count(call) == 1 and s.count(use) == 1
s = s.replace(call, "v_fst_213_ = f5_two_fn(").replace(use, "")
i = s.index("v_fst_213_ = f5_two_fn(")
j = s.index(";", i)
s = s[:j] + ".a" + s[j:]
(d / "hand.c").write_text(s)
prefix = subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=repo, capture_output=True, text=True, check=True).stdout.strip()
clang = f"{prefix}/bin/clang"
inc = ["-I", f"{prefix}/include"] + (["-isystem", f"{prefix}/include/clang"] if Path(f"{prefix}/include/clang").exists() else [])
subprocess.run([clang, "-c", "-O2", "-DNDEBUG", *inc, d / "hand.c", "-o", d / "hand.s.o"], check=True)
main = d.parent.parent / "base/kmeans/main.o"
subprocess.run([clang, "-O2", d / "base.n.o", d / "hand.s.o", d / "extra.o", *([main] if main.exists() else []), f"-L{prefix}/lib/lean",
                f"-Wl,-rpath,{prefix}/lib/lean", "-lleanshared", "-lm", "-lpthread", "-ldl", "-o", d / "hand.exe"], check=True)
