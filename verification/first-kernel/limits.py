#!/usr/bin/env python3
"""The process that decides about a kernel, when it does not do what it should: `build-exe` with a stand-in for
`kernel-install` and with small limits, and the real one with a theorem that makes Lean's kernel run without end.
Usage: limits.py [path of lean-native] [the directory with the .olean files of this repository]. Linux. Needs lean (elan).
`build-exe` takes neither a stand-in nor limits from outside. So it runs here in Lean's interpreter, which calls `runMain`
with them, from a copy of `lean` beside which the library of this repository lies, as beside `lean-native`."""
import hashlib, json, os, re, shutil, signal, subprocess, sys, tempfile, time
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
CC = Path(sys.argv[1] if len(sys.argv) > 1 else ROOT / ".lake/build/bin/lean-native").resolve()
LIB = Path(sys.argv[2] if len(sys.argv) > 2 else CC.parent.parent / "lib/lean").resolve()
WORK = Path(tempfile.mkdtemp(prefix="kernel-limits-")).resolve()
shutil.copy(ROOT / "lean-toolchain", WORK)
SYSROOT = Path(subprocess.run(["lean", "--print-prefix"], cwd=WORK, capture_output=True, text=True, check=True).stdout.strip())
TMP = WORK / "tmp"; TMP.mkdir()
ENV = dict(os.environ, LEAN_NATIVE_TELEMETRY="off", LEAN_NATIVE_CACHE_DIR=str(WORK / "cache"), LEAN_NATIVE_RUNTIME_DIR=str(ROOT / "runtime"),
           TMPDIR=str(TMP), LEAN_SYSROOT=str(SYSROOT), LEAN_PATH=":".join(str(p) for p in [LIB, *ROOT.glob(".lake/packages/*/.lake/build/lib/lean")]))
failures = []
def bad(s): failures.append(s); print("FAIL", s, flush=True)
def sha(b): return hashlib.sha256(b).hexdigest()

HOST = WORK / "host"; (HOST / "bin").mkdir(parents=True); (HOST / "lib/lean").mkdir(parents=True)
shutil.copy(SYSROOT / "bin/lean", HOST / "bin/lean")
for p in [*(SYSROOT / "lib/lean").iterdir(), *LIB.iterdir()]:
    if not (HOST / "lib/lean" / p.name).is_symlink(): (HOST / "lib/lean" / p.name).symlink_to(p)
for p in (SYSROOT / "lib").iterdir():
    if p.name != "lean": (HOST / "lib" / p.name).symlink_to(p)

(WORK / "sum.lean").write_text((HERE / "divisor_sum.naive.lean").read_text() + (HERE / "main.lean.tail").read_text())
OUT, REC = WORK / "sum", WORK / "sum.json"
GATE, LINK = (60, 8192), (60, 16384)
def start(child, *flags, gate=GATE, link=LINK, old=None, env={}):
    """`build-exe` with `child` in place of `kernel-install`."""
    for p in [OUT, REC, Path(f"{OUT}.lnir.ll")]: p.unlink(missing_ok=True)
    if old is not None: OUT.write_bytes(old); OUT.chmod(0o755)
    args = ["build-exe", "sum.lean", "--backend=hybrid", f"--backend-receipt={REC}", "-o", str(OUT), *flags]
    limit = lambda l: "{ seconds := %d, mib := %d }" % l
    (WORK / "run.lean").write_text(f"""import LeanNative.Driver.Main
open LeanNative.Driver in
run_cmd do
  let code ← runMain [{", ".join(json.dumps(a) for a in args)}]
    {{ cmd := some {json.dumps(str(child))}, limits := {{ gate := {limit(gate)}, link := {limit(link)} }} }}
  IO.Process.exit (α := Unit) code.toUInt8
""")
    return subprocess.Popen([HOST / "bin/lean", "-DstderrAsMessages=false", "run.lean"], cwd=WORK, env=dict(ENV, **env), stdin=subprocess.DEVNULL,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
def build(child, *flags, wait=100, **kw):
    """Exit code (`None`: no end), what it says, the kernel in the receipt, the executable, and the seconds."""
    t, p = time.time(), start(child, *flags, **kw)
    try: said = "".join(reversed(p.communicate(timeout=wait)))
    except subprocess.TimeoutExpired: said = ""
    code = p.poll()
    if code is None: os.killpg(p.pid, signal.SIGKILL); p.wait()
    return (code, said, json.loads(REC.read_text()).get("kernel", {}) if REC.exists() else None,
            OUT.read_bytes() if OUT.exists() else None, time.time() - t)
def right(): return subprocess.run([OUT, "6", "28", "360"], capture_output=True, text=True).stdout == "12\n56\n1170\n"
def left():
    """What a build must not leave: the stage beside the output, and the directory with the table."""
    return list(WORK.glob("sum.stage-*")) + list(TMP.glob("*/table.json"))
def script(name, body):
    p = WORK / f"{name}.sh"
    p.write_text(f'#!/bin/sh\ndir=$2; stage=$3; out={OUT}\n{body}\n'); p.chmod(0o755)
    return p
def alive(pid):
    try: return Path(f"/proc/{pid}/stat").read_bytes().rsplit(b")", 1)[1].split()[0] not in (b"Z", b"X")
    except OSError: return False
def ordinary(name, got, why):
    code, said, kernel, exe, took = got
    if code != 0 or exe is None or not right() or (kernel or {}).get("path") != "ordinary" or not re.fullmatch(why, kernel.get("reason", "")):
        bad(f"{name}: not the ordinary build for {why!r}: exit {code}, {kernel}, {said[-300:]}")
    if left(): bad(f"{name}: left behind: {left()}")
    print(f"{name}: {kernel}, {took:.1f} s", flush=True)
def error(name, got, why, exe):
    """The build ends with an error that says why; nothing else is built over what is there."""
    code, said, kernel, found, _ = got
    if not code or not re.search(why, said) or found != exe or kernel is not None: bad(f"{name}: not the error {why!r}: exit {code}, {kernel}, {said[-300:]}")
    if left(): bad(f"{name}: left behind: {left()}")
    print(f"{name}: exit {code}, {said.strip()[:200]}", flush=True)

# 1. the mark and the file it names
NEW = b"#!/bin/sh\necho new\n"
put, mark = f"printf '#!/bin/sh\\necho new\\n' > $out", f"printf %s {sha(NEW)} > $dir/permit && mv $dir/permit $dir/installed"
error("mark without a program", build(script("nofile", mark)), "sum is missing", None)
error("mark over an old program", build(script("old", mark), old=b"old"), "sum is not the program", b"old")
error("damaged mark", build(script("damaged", f"{put}; mv $dir/permit $dir/installed")), "mark of kernel-install is damaged", NEW)
code, said, _, exe, _ = build(script("good", f"{put}; {mark}"))
if code != 0 or exe != NEW: bad(f"mark and its program: exit {code}, {said}")
error("error after the mark", build(script("late", f"{put}; {mark}; echo planted >&2; exit 1")), "planted", NEW)

# 2. without end: a limit ends it before the mark, and none does after the mark
SPIN = "while :; do :; done"
ordinary("no end", build(script("spin", SPIN), gate=(2, 8192)), "limit: the gate took more than 2 s")
ordinary("no end in the link", build(script("spinlink", f": > $dir/accepted; {SPIN}"), gate=(20, 8192), link=(2, 8192)),
         "limit: the link took more than 2 s")
code, said, _, exe, took = build(script("slow", f"{put}; {mark}; head -c 900000000 /dev/zero | tail -c 800000000 > /dev/null; sleep 5"),
                                   gate=(2, 400), link=(2, 400))
if code != 0 or exe != NEW or took < 5: bad(f"slow after the mark: exit {code} after {took:.1f} s, {said}")
print(f"slow after the mark: exit {code}, {took:.1f} s", flush=True)

# 3. a signal before and after the mark
ordinary("signal before the mark", build(script("killed", "kill -9 $$")), "kernel-install failed: exit code 137")
error("signal after the mark", build(script("killedlate", f"{put}; {mark}; kill -9 $$")), "ended with exit code 137 after its mark", NEW)

# 4. a process that outlives the first one: before the mark, after it, and when a limit ends the group. It also holds the
# output open, and would write a mark
PID, LATE = WORK / "pid", WORK / "late"
CHILD = f"( trap '' HUP TERM; sleep 8; : > {LATE}; {mark} ) & echo $! > {PID}; "
def outlived(name):
    pid = int(PID.read_text())
    if alive(pid) or LATE.exists(): bad(f"{name}: a process is left")
    if alive(pid): os.kill(pid, signal.SIGKILL)
    for p in [PID, LATE]: p.unlink(missing_ok=True)
ordinary("process left before the mark", build(script("grandchild", CHILD + "exit 1")), "kernel-install failed: exit code 1")
outlived("process left before the mark")
got = build(script("grandchild2", CHILD + f"{put}; {mark}"))
if got[0] != 0 or got[3] != NEW: bad(f"process left after the mark: {got}")
outlived("process left after the mark")
ordinary("process left at the limit", build(script("grandchild3", CHILD + SPIN), gate=(2, 8192)), "limit: the gate took more than 2 s")
outlived("process left at the limit")

# 5. the real `kernel-install`, and a false theorem that Lean's kernel has to run a loop for, unseen by it so far
(WORK / "forge.lean").write_text("""import Lean
open Lean
def main (args : List String) : IO Unit := do
  let (d, _) ← readModuleData args[0]!
  let u := mkConst ``UInt64
  let step := .lam `i (mkConst ``Nat) (.lam `h (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (.bvar 0)
    (mkRawNatLit 1000000000000)) (.lam `a u (mkApp2 (mkConst ``UInt64.add) (.bvar 0) (mkApp (mkConst ``Nat.toUInt64) (.bvar 2))) .default) .default) .default
  let word (n : Nat) := mkApp (mkConst ``UInt64.ofNat) (mkRawNatLit n)
  let loop := mkApp4 (mkConst ``Nat.fold [0]) u (mkRawNatLit 1000000000000) step (word 0)
  let eq (b : Expr) := mkApp3 (mkConst ``Eq [1]) u loop b
  let constants := d.constants.map fun
    | .thmInfo c => .thmInfo { c with type := eq (word 1), value := mkApp2 (mkConst ``Eq.refl [1]) u loop }
    | c => c
  saveModuleData args[1]! `KernelProof { d with constants, constTrie? := some (.ofArrays d.constNames constants) }
""")
# the real one after `before`, and `after` it
def real(name, before="", after=""): return script(name, f'{before}\n"{CC}" "$@"; code=$?\n{after}\nexit $code')
FORGE = f"""lean --run {WORK}/forge.lean $dir/KernelProof.olean $dir/Forged.olean && cp $dir/Forged.olean $dir/KernelProof.olean || exit 99
new=$(sha256sum < $dir/KernelProof.olean | cut -c1-64)
sed -i 's/"proof":"[0-9a-f]*"/"proof":"'$new'"/' $dir/table.json; : > {WORK}/forged"""
ordinary("theorem without end, time", build(real("loop", FORGE), gate=(6, 20000)), "limit: the gate took more than 6 s")
if not (WORK / "forged").exists(): bad("theorem without end: not forged")
ordinary("theorem without end, memory", build(real("loop", FORGE), gate=(90, 2048)), "limit: the gate took more than 2048 MiB")
# `build-exe` killed in the middle: the group does not go on without it
(WORK / "forged").unlink(missing_ok=True)
p = start(real("loop", FORGE + "\necho $$ > " + str(PID)), gate=(90, 20000))
for _ in range(600):
    if PID.exists() and PID.read_text().strip(): break
    time.sleep(.1)
time.sleep(1); leader = int(PID.read_text()); PID.unlink()
def group():
    found = []
    for s in Path("/proc").glob("[0-9]*/stat"):
        try: f = s.read_bytes().rsplit(b")", 1)[1].split()
        except OSError: continue
        if int(f[2]) == leader and f[0] not in (b"Z", b"X"): found.append(int(s.parent.name))
    return found
before = group(); p.kill(); p.communicate(); time.sleep(3)
if not before or group(): bad(f"build-exe killed: {before} before, {group()} after")
for pid in group(): os.kill(pid, signal.SIGKILL)
for d in left(): shutil.rmtree(d if d.is_dir() else d.parent)
print(f"build-exe killed: {len(before)} processes before, {len(group())} after", flush=True)

# 6. the honest build: the kernel stays, with and without the remarks, also if clang is slow after the mark
FAKE = WORK / "sysroot"; (FAKE / "bin").mkdir(parents=True)
for p in SYSROOT.iterdir():
    if p.name != "bin": (FAKE / p.name).symlink_to(p)
for p in (SYSROOT / "bin").iterdir():
    if p.name != "clang": (FAKE / "bin" / p.name).symlink_to(p)
(FAKE / "bin/clang").write_text(f"""#!/bin/sh
case "$*" in *-fsave-optimization-record*) sleep 7;; esac
exec '{SYSROOT}/bin/clang' "$@"
"""); (FAKE / "bin/clang").chmod(0o755)
SAW = WORK / "saw"
see = real("honest", after=f'cat $dir/installed > {SAW}; [ -e $dir/permit ] && echo permit >> {SAW}')
programs = []
for name, flags, env in [("honest", [], {}), ("honest, remarks", [f"--clang-remarks={WORK / 'remarks.json'}"], {}),
                         ("honest, slow remarks", ["--lto=off", f"--clang-remarks={WORK / 'slow.json'}"], dict(LEAN_SYSROOT=str(FAKE)))]:
    code, said, kernel, exe, took = build(see, *flags, gate=(20, 8192), link=(6, 16384), env=env)
    if code != 0 or (kernel or {}).get("path") != "kernel" or not right() or left(): bad(f"{name}: exit {code}, {kernel}, {said[-300:]}, {left()}"); continue
    if SAW.read_text() != sha(exe) or kernel["executable_sha256"] != sha(exe): bad(f"{name}: the mark is not the digest of the program")
    if flags and not Path(flags[-1].split("=")[1]).exists(): bad(f"{name}: no remarks")
    programs.append(exe)
    print(f"{name}: kernel, {took:.1f} s", flush=True)
if len(set(programs)) != 1: bad("honest: other programs with the remarks")

print("kernel-limits:", "PASS" if not failures else f"FAIL {len(failures)}")
if failures: print("work directory:", WORK)
else: shutil.rmtree(WORK)
sys.exit(bool(failures))
