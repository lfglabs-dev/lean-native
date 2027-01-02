#!/usr/bin/env python3
"""One user function replaced by one proved kernel: the unchanged `divisor_sum` of native-benchmarks, variants that must
be replaced, near misses that must not, and `--no-kernel`, against stock Lean and a Python oracle.
Usage: check.py [path of lean-native] [workdir] [lean-native without the feature]. Needs lean (elan), nm, objdump.
The work directory must not exist yet and is kept. Without one, or with an empty argument, the check makes a temporary one
and removes it if it passes.
With `EXTRA=--no-kernel` in the environment every build is made without the route, and the check must fail."""
import hashlib, json, os, random, re, shutil, subprocess, sys, tempfile
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
CC = Path(sys.argv[1] if len(sys.argv) > 1 else ROOT / ".lake/build/bin/lean-native").resolve()
GIVEN = sys.argv[2] if len(sys.argv) > 2 else ""
WORK = Path(GIVEN or tempfile.mkdtemp(prefix="first-kernel-"))
BEFORE = Path(sys.argv[3]).resolve() if len(sys.argv) > 3 else None
EXTRA = os.environ.get("EXTRA", "").split()
if GIVEN: WORK.mkdir(parents=True)  # an error if it exists, also as a link that leads nowhere: so before `resolve`
WORK = WORK.resolve()
shutil.copy(ROOT / "lean-toolchain", WORK)
ENV = dict(os.environ, LEAN_NATIVE_TELEMETRY="off", LEAN_NATIVE_CACHE_DIR=str(WORK / "cache"), LEAN_NATIVE_RUNTIME_DIR=str(ROOT / "runtime"))
# `LEAN_NATIVE_KEEP_WORK_DIR` is a rename, so the temporary files must be on the file system of WORK
ENV["TMPDIR"] = str(WORK / "tmp"); (WORK / "tmp").mkdir()
rnd = random.Random(20261225)
M = 2 ** 64
failures = []
def bad(s): failures.append(s); print("FAIL", s, flush=True)
def run(cmd): return subprocess.run([str(c) for c in cmd], cwd=WORK, env=ENV, capture_output=True, text=True, timeout=120)

def build(name, *flags, cc=CC, src=None, rewrites=False):
    if src is not None: (WORK / f"{name}.lean").write_text(src)
    # one output path for all builds of a program: the text of the binary then depends on the program only
    exe, rec = WORK / "out" / name, WORK / f"{name}.json"
    exe.parent.mkdir(exist_ok=True)
    rw = [] if rewrites or cc != CC else ["--no-rewrites"]
    r = run([cc, "build-exe", f"{name}.lean", "--backend=hybrid", *rw, f"--backend-receipt={rec}", "-o", exe, *flags, *EXTRA])
    if r.returncode: sys.exit(f"build of {name} failed:\n{r.stdout}{r.stderr}")
    return exe, json.loads(rec.read_text()), Path(f"{exe}.lnir.ll").read_text()
def stock(name):
    c = WORK / f"{name}.c"
    r = run(["lean", "-c", c, f"{name}.lean"]); assert r.returncode == 0, r.stdout + r.stderr
    r = run(["leanc", "-O3", "-DNDEBUG", c, "-o", WORK / f"{name}.stock"]); assert r.returncode == 0, r.stderr
    return WORK / f"{name}.stock"
def out(exe, args):
    r = run([exe, *args])
    return r.stdout, r.stderr, r.returncode
def path(rec): return rec.get("kernel", {}).get("path")
def refused(rec, why):
    """The build says that it is the ordinary one, and for this reason only. A receipt without the field does not."""
    return rec.get("kernel") == {"path": "ordinary", "reason": why}
def body(text, f): return text[text.index(f"@{f}(", text.index(f"define ccc i64 @{f}(")):].split("\n}", 1)[0]
def around(text, rec):
    """The functions of the LLVM text that are neither the kernel, its boxed form, nor another caller of it."""
    f = rec["kernel"]["decl"]
    skip = [f, f + "___boxed", *rec["kernel"]["calls"]]
    return {f: b for f, b in re.findall(r"^define [^@]*@([^(]+)(\(.*?^})", text, flags=re.M | re.S) if f not in skip}
def code(exe):
    """The functions of the binary: name to disassembly."""
    parts = re.split(r"^[0-9a-f]+ <([^>]+)>:$", run(["objdump", "-d", "--no-show-raw-insn", exe]).stdout, flags=re.M)
    return dict(zip(parts[1::2], parts[2::2]))

# 1. the unchanged benchmark
def sigma(n): return sum(d if n // d == d else d + n // d for d in range(1, int(n ** 0.5) + 1) if n % d == 0) % M
ns = [0, 1, 2, 3, 4, 6, 12, 24, 28, 97, 360, 4095, 4096, 4097, 65535, 65536, 720720, 10 ** 7, 30030 * 997]
ns += [rnd.randrange(1, 10 ** 6) for _ in range(60)] + [rnd.randrange(10 ** 6, 10 ** 8) for _ in range(4)]
TAIL = (HERE / "main.lean.tail").read_text()
SOURCE = (HERE / "divisor_sum.naive.lean").read_text() + TAIL
exe, rec, ll = build("divisor_sum", src=SOURCE)
replaced = exe.read_bytes()
if path(rec) != "kernel" or rec["kernel"]["decl"] != "l_divisorSum": bad(f"divisor_sum: {rec.get('kernel')}")
ref = stock("divisor_sum")
if out(ref, ns)[0].split() != [str(sigma(n)) for n in ns]: bad("divisor_sum: stock Lean differs from the oracle")
for args in [ns, [], *([n] for n in ns[:12])]:
    if out(exe, args) != out(ref, args): bad(f"divisor_sum {args[:3]}: {out(exe, args)}, stock {out(ref, args)}")
if "call" in body(ll, "l_divisorSum"): bad("divisor_sum: the body is not the kernel's")
# a function other than the boxed form calls the symbol; in the binary neither has a call of Lean's own loop (clang may
# have copied the kernel into its callers)
if rec.get("kernel", {}).get("program_authenticated") is not False or "does not authenticate" not in rec["kernel"].get("not_checked", ""):
    bad("divisor_sum: the receipt does not say that the program handed over is not authenticated")
callers = rec.get("kernel", {}).get("calls", [])
if "l_run" not in callers or "call i64 @l_divisorSum(" not in body(ll, "l_run"): bad("divisor_sum: no call of the kernel is left")
asm = code(exe)
for f in ["l_divisorSum", "l_run"]:
    if "divisorSum_spec" in asm[f] or not re.search(r"\bdiv", asm[f]): bad(f"divisor_sum: other machine code in {f}")
print(f"divisor_sum: {path(rec)}, {len(ns)} inputs", flush=True)

# 1b. with default SourceRewrite enabled: general `divisor-fold` installs a kernel-checked `O(sqrt n)` rewrite
# during elaboration before `KernelOffer.find`, so default builds take `ordinary` (`reason: "calls"`) without needing
# the specialized K1 kernel replacement (and Section 1 passes `--no-rewrites` specifically to test the K1 route).
exe_def, rec_def, _ = build("divisor_sum_default", src=SOURCE, rewrites=True)
if not refused(rec_def, "calls"):
    bad(f"divisor_sum default interaction: expected ordinary/calls after divisor-fold rewrite, got {rec_def.get('kernel')}")
if not any(r.get("installed") and any(x.get("rule") == "divisor-fold" for x in r.get("rules", [])) for r in rec_def.get("rewrites", [])):
    bad(f"divisor_sum default interaction rewrites: {rec_def.get('rewrites')}")
if out(exe_def, ns) != out(ref, ns): bad("divisor_sum default interaction: differs from stock Lean")
exe_rw, rec_rw, _ = build("divisor_sum_rw", "--no-kernel", src=SOURCE, rewrites=True)
if not any(r.get("installed") and any(x.get("rule") == "divisor-fold" for x in r.get("rules", [])) for r in rec_rw.get("rewrites", [])):
    bad(f"divisor_sum default rewrites: {rec_rw.get('rewrites')}")
if out(exe_rw, ns) != out(ref, ns): bad("divisor_sum default rewrites: differs from stock Lean")
print(f"divisor_sum default rewrites: divisor-fold installed (default + --no-kernel), {len(ns)} inputs", flush=True)

# 2. without the route: the same text and binary as a compiler that does not have it
exe, rec, off = build("divisor_sum", "--no-kernel")
keep = exe.read_bytes()
if "kernel" in rec or off == ll: bad("--no-kernel: the kernel is still there")
if BEFORE:
    exe, rec0, before = build("divisor_sum", cc=BEFORE)
    if before != off or exe.read_bytes() != keep: bad("--no-kernel: text or binary differ from the compiler without the feature")
    if {k: v for k, v in rec.items() if k != "kernel"} != rec0: bad("--no-kernel: another receipt")
print("--no-kernel:", "equal to the compiler without the feature" if BEFORE else "no kernel", flush=True)

# 2b. the stage-4 receipts of the two builds, signed: other keys, and the signature holds for these fields of the kernel only
ENV["TURBO_LEAN_PACK_SIGNING_KEY"] = "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"  # RFC 8032, 7.1
SIGNER = "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
stage4, fields = {}, {}
for name, flags in [("replaced", []), ("again", []), ("unreplaced", ["--no-kernel"])]:
    _, rec, _ = build("divisor_sum", f"--receipt-out={WORK / name}.stage4.json", *flags)
    stage4[name], fields[name] = json.loads((WORK / f"{name}.stage4.json").read_text()), rec.get("kernel")
del ENV["TURBO_LEAN_PACK_SIGNING_KEY"]
if stage4["replaced"] != stage4["again"]: bad("stage 4: two receipts of one build")
for k in ["receipt_key", "policy_blake3"]:
    if stage4["replaced"][k] == stage4["unreplaced"][k]: bad(f"stage 4: one {k} with and without the kernel")
if stage4["replaced"]["target_blake3"] != stage4["unreplaced"]["target_blake3"]: bad("stage 4: two targets")
if not fields["replaced"] or stage4["replaced"]["summary"].get("kernel") != fields["replaced"]: bad("stage 4: not the fields of the kernel")
if "kernel" in stage4["unreplaced"]["summary"]: bad("stage 4: a kernel in the receipt of a build without one")
# the key of a build without a kernel is made of the LTO mode that such a build uses
(WORK / "stage4.lean").write_text("""import LeanNative.Driver.ArtifactCache
import LeanNative.Driver.BuildExe
open Lean LeanNative LeanNative.Driver LeanNative.Driver.ArtifactCache
def main (args : List String) : IO Unit := do
  let host := IR.TargetArch.hostDefault
  let lto ← if args[1]! == "default" then LeanNative.Driver.BuildExe.defaultLtoMode .hybrid host false else pure args[1]!
  let recorded ← LeanNative.Driver.BuildExe.policyLtoMode .hybrid lto host
  IO.println recorded
  let policy := computePolicyBlake3 .hybrid host recorded "-O3"
  for a in args.drop 2 do
    let some r := parseStage4Receipt? (← IO.FS.readFile a) | throw (.userError a)
    let ok := verifyStage4Receipt r.receiptKey r.targetBlake3 r.policyBlake3 args[0]! r
    IO.println s!"{ok} {r.policyBlake3 == policy}"
""")
files = [WORK / "replaced.stage4.json", WORK / "unreplaced.stage4.json"]
for field in stage4["replaced"]["summary"].get("kernel", {}):
    for new in ["other", None]:
        r = json.loads(files[0].read_text())
        if new: r["summary"]["kernel"][field] = new
        else: del r["summary"]["kernel"][field]
        files.append(WORK / f"changed.{len(files)}.json"); files[-1].write_text(json.dumps(r))
LIBS = ":".join(str(p) for p in [CC.parent.parent / "lib/lean", *ROOT.glob(".lake/packages/*/.lake/build/lib/lean")])
LTO = next((a.split("=", 1)[1] for a in EXTRA if a.startswith("--lto=")), "default")
r = subprocess.run(["lean", "--run", "stage4.lean", SIGNER, LTO, *map(str, files)], cwd=WORK, capture_output=True, text=True,
                   env=dict(ENV, LEAN_PATH=LIBS))
# this check runs with the toolchain of `lean-toolchain` on Linux, whose `clang` can link both objects with ThinLTO
want = ["off" if LTO == "off" else "thin+stock", "true false", "true true"] + ["false false"] * (len(files) - 2)
if r.stdout.splitlines() != want or len(files) < 10: bad(f"stage 4: signatures {r.stdout.split()}{r.stderr}")
print(f"stage 4: {len(files) - 2} changed receipts refused", flush=True)

# 2b'. `--cpu`: the kernel is LLVM text like the rest, so it stays, with the same text; both receipts name the level too
ordinary = stage4["replaced"]["policy_blake3"]
exe, rec, native = build("divisor_sum", "--cpu=native", f"--receipt-out={WORK / 'cpu.stage4.json'}")
level = json.loads((WORK / "cpu.stage4.json").read_text())
if path(rec) != "kernel" or native != ll: bad(f"--cpu: {rec.get('kernel')}, or another text")
if out(exe, ns) != out(ref, ns): bad("--cpu: another result")
if rec.get("cpu", {}).get("level") != "native" or level["summary"].get("cpu") != rec["cpu"] or level["policy_blake3"] == ordinary: bad("--cpu: receipts")
if "cpu" in stage4["replaced"]["summary"]: bad("--cpu: a level in the receipt of a default build")
print("--cpu=native with the kernel:", rec.get("cpu", {}).get("resolved"), flush=True)

# 2c. the `sha256sum` of PATH is not asked for a replacement: the digests are those of `/usr/bin/sha256sum`, as in the gate.
# Without one in PATH, and with one that lies, the kernel is installed and the receipt names the right files
TOOLS = WORK / "tools"; TOOLS.mkdir()
for d in ENV["PATH"].split(":"):
    for tool in (sorted(Path(d).iterdir()) if Path(d).is_dir() else []):
        if tool.name != "sha256sum" and not (TOOLS / tool.name).is_symlink(): (TOOLS / tool.name).symlink_to(tool)
def other_digests(name, lies):
    # one line for each file, as the real one prints it, and every digest is wrong
    if lies: (TOOLS / "sha256sum").write_text('#!/bin/sh\nfor f; do [ "$f" = -- ] || echo "%064d  $f"; done\n' % 0); (TOOLS / "sha256sum").chmod(0o755)
    PATH, ENV["PATH"] = ENV["PATH"], str(TOOLS)
    if not lies and shutil.which("sha256sum", path=ENV["PATH"]): sys.exit("sha256sum is still on PATH")
    exe, rec, ll_ = build("divisor_sum")
    ENV["PATH"] = PATH
    k = rec.get("kernel", {})
    if path(rec) != "kernel" or ll_ != ll or exe.read_bytes() != replaced or k.get("source_sha256") != hashlib.sha256((WORK / "divisor_sum.lean").read_bytes()).hexdigest() or k.get("executable_sha256") != hashlib.sha256(exe.read_bytes()).hexdigest():
        bad(f"{name}: {k}")
    (TOOLS / "sha256sum").unlink(missing_ok=True)
    print(f"{name}: {k.get('path')}", flush=True)
other_digests("no sha256sum on PATH", False)
other_digests("a lying sha256sum on PATH", True)
PATH, ENV["PATH"] = ENV["PATH"], str(TOOLS)
exe, rec, there = build("hello", src='def main : IO Unit := IO.println "hello"')
ENV["PATH"], keep = PATH, exe.read_bytes()
if not refused(rec, "recognition"): bad(f"no sha256sum, hello: {rec.get('kernel')}")
exe, _, off = build("hello", "--no-kernel")
if off != there or exe.read_bytes() != keep: bad("no sha256sum, hello: not the build of --no-kernel")

# 2d. nothing is published before the kernel stays: the last step that can refuse it, the digest of the linked program, fails.
# The linker of a sysroot of the test puts a pipe in place of the program it has just linked. Opening it for writing waits until
# a process reads it. That has to be `sha256sum`; what is published at that moment is written down, and then it is killed
OUT, KEPT, SEEN = WORK / "out", WORK / "kept", WORK / "seen"
SYSROOT = Path(run(["lean", "--print-prefix"]).stdout.strip())
LINKER, SPOIL, WATCH = WORK / "link-sysroot", WORK / "spoil", WORK / "watch.py"
(LINKER / "bin").mkdir(parents=True)
for p in SYSROOT.iterdir():
    if p.name != "bin": (LINKER / p.name).symlink_to(p)
for p in (SYSROOT / "bin").iterdir():
    if p.name not in ("clang", "leanc"): (LINKER / "bin" / p.name).symlink_to(p)
for tool in ["clang", "leanc"]:
    (LINKER / "bin" / tool).write_text(f'''#!/bin/sh
"{SYSROOT}/bin/{tool}" "$@" || exit
[ -e "{SPOIL}" ] || exit 0
last=
for a; do
  case "$last $a" in "-o "*.stage-*/exe) /bin/rm "$a"; "{sys.executable}" -I "{WATCH}" "$a" </dev/null >/dev/null 2>&1;; esac
  last=$a
done
''')
    (LINKER / "bin" / tool).chmod(0o755)
WATCH.write_text(f'''import os, signal, sys
from pathlib import Path
pipe = sys.argv[1]
os.mkfifo(pipe)
if os.fork(): os._exit(0)
held = os.open(pipe, os.O_WRONLY)
there = [p.name for d in [{str(OUT)!r}, {str(WORK)!r}] for p in Path(d).iterdir()]
for p in Path("/proc").iterdir():
    try: cmd = (p / "cmdline").read_bytes().split(b"\\0")[:-1] if p.name.isdigit() else []
    except OSError: continue
    if cmd[:1] == [b"/usr/bin/sha256sum"] and cmd[-1] == os.fsencode(pipe):
        Path({str(SEEN)!r}).write_text("\\n".join(there))
        os.kill(int(p.name), signal.SIGKILL)
''')
STAGE4 = WORK / "late.stage4.json"
def late(*flags):
    for p in [OUT / "divisor_sum", OUT / "divisor_sum.lnir.ll", WORK / "divisor_sum.json", STAGE4, SEEN]: p.unlink(missing_ok=True)
    shutil.rmtree(KEPT, ignore_errors=True)
    ENV["LEAN_NATIVE_KEEP_WORK_DIR"] = str(KEPT)
    exe, rec, text = build("divisor_sum", f"--receipt-out={STAGE4}", *flags)
    del ENV["LEAN_NATIVE_KEEP_WORK_DIR"]
    if list(OUT.glob("*.stage-*")): bad("late: the stage is still there")
    return exe.read_bytes(), text, (KEPT / "lnir.o").read_bytes(), json.loads(STAGE4.read_text())["receipt_key"], rec.get("kernel", {})
with_kernel, plain = late(), late("--no-kernel")
if with_kernel[4].get("path") != "kernel" or any(a == b for a, b in zip(with_kernel[:4], plain[:4])): bad("late: not the build with the kernel")
before = ENV.get("LEAN_SYSROOT")
ENV["LEAN_SYSROOT"] = str(LINKER)
ordinary_there = late("--no-kernel")
SPOIL.write_text("")
failed = late()
SPOIL.unlink()
if before is None: del ENV["LEAN_SYSROOT"]
else: ENV["LEAN_SYSROOT"] = before
if failed[:4] != ordinary_there[:4]: bad("late: not the build of --no-kernel")
if not re.fullmatch(r"internal: .*sha256sum: .*", failed[4].get("reason", ""), flags=re.S): bad(f"late: {failed[4]}")
seen = SEEN.read_text().split() if SEEN.exists() else None
if seen is None or {"divisor_sum", "divisor_sum.lnir.ll", "divisor_sum.json", STAGE4.name, KEPT.name} & set(seen): bad(f"late: published before the refusal: {seen}")
print(f"late refusal: {failed[4]}", flush=True)

# 2e. outputs with and without the kernel: one file for both receipts ends as the backend receipt; an error in writing the
# stage-4 receipt is the error of the build, after the program and before the backend receipt
def outputs(*flags):
    exe, rec = OUT / "divisor_sum", WORK / "order.json"
    for p in [exe, rec]: p.unlink(missing_ok=True)
    r = run([CC, "build-exe", "divisor_sum.lean", "--backend=hybrid", "--no-rewrites", f"--backend-receipt={rec}", "-o", exe, *flags, *EXTRA])
    return r, exe.read_bytes() if exe.exists() else None, json.loads(rec.read_text()) if rec.exists() else None
(WORK / "file").write_text("")
for name, flags, want in [("kernel", [], with_kernel), ("--no-kernel", ["--no-kernel"], plain)]:
    r, exe, rec = outputs(f"--receipt-out={WORK / 'order.json'}", *flags)
    if r.returncode or exe != want[0] or rec is None or "receipt_key" in rec or rec != json.loads(r.stdout): bad(f"order, {name}: {r.returncode} {rec}")
    r, exe, rec = outputs(f"--receipt-out={WORK / 'file' / 'x.json'}", *flags)
    if r.returncode != 1 or exe != want[0] or rec is not None or str(WORK / "file") not in r.stderr: bad(f"stage-4 receipt not written, {name}: {r}")
    print(f"order, {name}: {r.stderr.strip()}", flush=True)
# the kernel stays when `build-exe` cannot pass on the output of `kernel-install` (more than one buffer of it): the build
# ends with that error, and no ordinary build runs over what is published
exe, rec = OUT / "divisor_sum", WORK / "full.json"
for p in [exe, Path(f"{exe}.lnir.ll")]: p.unlink(missing_ok=True)
with open("/dev/full", "w") as full:
    r = subprocess.run([str(c) for c in [CC, "build-exe", "divisor_sum.lean", "--backend=hybrid", "--no-rewrites", f"--backend-receipt={rec}", "-o", exe, *EXTRA]],
                       cwd=WORK, env=ENV, stdout=full, stderr=subprocess.PIPE, text=True, timeout=120)
if (r.returncode != 1 or "offer" in r.stderr or not r.stderr.strip() or not exe.exists() or exe.read_bytes() != with_kernel[0]
        or Path(f"{exe}.lnir.ll").read_text() != with_kernel[1] or not rec.exists() or path(json.loads(rec.read_text())) != "kernel"):
    bad(f"full: {r}")
print(f"output not passed on: {r.stderr.strip()}", flush=True)
# 2f. an error of the remarks run ends the build and does not select another program: clang fails on the first run that asks
# for remarks, and would succeed on a second build. Then it writes a remark without a function, also in the default LTO mode
SYSROOT = Path(run(["lean", "--print-prefix"]).stdout.strip())
FAKE = WORK / "sysroot"; (FAKE / "bin").mkdir(parents=True)
for p in SYSROOT.iterdir():
    if p.name != "bin": (FAKE / p.name).symlink_to(p)
for p in (SYSROOT / "bin").iterdir():
    if p.name != "clang": (FAKE / "bin" / p.name).symlink_to(p)
FAILED, BROKEN, NOFAT = WORK / "remarks.failed", WORK / "remarks.broken", WORK / "remarks.nofat"
(FAKE / "bin/clang").write_text(f"""#!/bin/sh
case "$*" in *-fsave-optimization-record*) [ -e '{FAILED}' ] || {{ touch '{FAILED}'; echo planted >&2; exit 3; }};; esac
[ -e '{NOFAT}' ] && case "$*" in *fat-lto-objects*) exit 1;; esac
[ -e '{BROKEN}' ] && for a; do case "$a" in -foptimization-record-file=*)
  '{SYSROOT}/bin/clang' "$@" && printf -- '--- !Missed\\nPass: loop-vectorize\\nName: x\\n...\\n' > "${{a#*=}}"; exit;; esac; done
exec '{SYSROOT}/bin/clang' "$@"
""")
(FAKE / "bin/clang").chmod(0o755)
def remarks(*flags, lto=["--lto=off"], mode="hybrid"):
    exe, rec, said = OUT / "divisor_sum", WORK / "remarks.receipt.json", WORK / "remarks.json"
    for p in [exe, rec, said]: p.unlink(missing_ok=True)
    r = run([CC, "build-exe", "divisor_sum.lean", f"--backend={mode}", "--no-rewrites", *lto, f"--backend-receipt={rec}", "-o", exe, *flags, *EXTRA])
    return r, exe.read_bytes() if exe.exists() else None, rec, said
ENV["LEAN_SYSROOT"] = str(FAKE)
r0, exe0, rec0, _ = remarks()
if r0.returncode or path(json.loads(rec0.read_text())) != "kernel" or FAILED.exists(): bad(f"remarks: the build without the option: {r0}")
r1, exe1, rec1, said1 = remarks(f"--clang-remarks={WORK / 'remarks.json'}")
if r1.returncode != 1 or "planted" not in r1.stderr or not FAILED.exists() or said1.exists() or rec1.exists(): bad(f"remarks: the error is not that of the build: {r1}")
if exe1 not in (None, exe0) or list(OUT.glob("*.stage-*")): bad("remarks: another program was built, or the stage is still there")
r2, exe2, rec2, said2 = remarks(f"--clang-remarks={WORK / 'remarks.json'}")
if r2.returncode or exe2 != exe0 or path(json.loads(rec2.read_text())) != "kernel" or not said2.exists(): bad(f"remarks: not the program of the build without the option: {r2}")
BROKEN.touch()
for lto in [["--lto=off"], []]:
    r3, exe3, rec3, said3 = remarks(f"--clang-remarks={WORK / 'remarks.json'}", lto=lto)
    if r3.returncode != 1 or "has no Function" not in r3.stderr or said3.exists() or rec3.exists() or exe3 not in (None, exe0): bad(f"remarks: a broken file, {lto}: {r3}")
# where stock's code cannot be linked as bitcode, `--lto=thin` reports the loops of `--lto=off`: those of native functions come
# from the link, and `lake-llvm` has none and does not ask the link
BROKEN.unlink(); NOFAT.touch()
for mode, native in [("hybrid", 1), ("lake-llvm", 0)]:
    loops = []
    for lto in ["thin", "off"]:
        r4, _, _, said4 = remarks(f"--clang-remarks={WORK / 'remarks.json'}", "--no-kernel", lto=[f"--lto={lto}"], mode=mode)
        if r4.returncode: bad(f"remarks: no fat LTO, {mode} {lto}: {r4}"); continue
        loops.append([(d["decl"], d.get("reason")) for d in json.loads(said4.read_text())["stages"][0]["decisions"]])
    if len(loops) != 2 or loops[0] != loops[1] or len(loops[0]) != 2 + native: bad(f"remarks: no fat LTO, {mode}: {loops}")
del ENV["LEAN_SYSROOT"]
# without a report no other process runs than before: `readlink` and `test`, which find outputs that are one file, fail here,
# and only the build with a report runs them. The LLVM text goes over two links, and two outputs have two names each
PLANTED = WORK / "planted"; PLANTED.mkdir()
for tool in ["readlink", "test"]:
    (PLANTED / tool).write_text(f"#!/bin/sh\necho {tool} >> '{PLANTED}/ran'\nexit 1\n"); (PLANTED / tool).chmod(0o755)
(WORK / "plain.lean").write_text('def main : IO Unit := IO.println "plain"\n')
def plain(name, *flags):
    exe, rec = PLANTED / name, PLANTED / f"{name}.json"
    for p in [exe, rec]: p.write_text("earlier"); Path(f"{p}.2").hardlink_to(p)
    (PLANTED / f"{name}.chain").symlink_to(f"./{name}.text"); Path(f"{exe}.lnir.ll").symlink_to(f"{name}.chain")
    old, ENV["PATH"] = ENV["PATH"], f"{PLANTED}{os.pathsep}{ENV['PATH']}"
    r = run([CC, "build-exe", "plain.lean", "--backend=hybrid", "--no-kernel", "--lto=off", f"--backend-receipt={rec}", "-o", exe, *flags])
    ENV["PATH"] = old
    return r, exe
r5, exe5 = plain("without")
if r5.returncode or (PLANTED / "ran").exists() or out(exe5, [])[0] != "plain\n": bad(f"remarks: a plain build runs other programs: {r5}")
for flag in ["--clang-remarks", "--opt-facts"]:
    r6, _ = plain(flag[2:], f"{flag}={PLANTED / flag}.json")
    if r6.returncode != 1 or not (PLANTED / "ran").exists(): bad(f"remarks: {flag} does not look at the outputs: {r6}")
    (PLANTED / "ran").unlink(missing_ok=True)
print(f"error of the remarks run: {r1.stderr.strip()[-200:]}", flush=True)

# 3. renamed, refactored and independent programs
def main_of(call, two=False):
    pair = "\n    let b := a / 1000\n    let a := a % 1000" if two else ""
    return f"""
def main (args : List String) : IO Unit := do
  for s in args do
    let a := (s.toNat?.getD 0).toUInt64{pair}
    IO.println s!"{{{call}}}"
"""
def fold(count, seed, step, fin=lambda n, a: a):
    def f(n):
        a = seed(n)
        for i in range(count(n)): a = step(n, i, a) % M
        return fin(n, a) % M
    return f
small = [0, 1, 2, 3, 7, 10, 64, 100, 999, 1000, 1001, 7012, 65536, 123456] + [rnd.randrange(200000) for _ in range(20)]
AB = lambda n: (n % 1000, n // 1000)
VARIANTS = {
 "renamed": ("""def divides (d m : UInt64) : Bool := m % d == 0
@[noinline] def Perfect.total (m : UInt64) : UInt64 :=
  Nat.fold m.toNat (fun j _ s => if divides (UInt64.ofNat j + 1) m then s + (UInt64.ofNat j + 1) else s) 0""",
   main_of("Perfect.total a"), sigma),
 "propif": ("""@[noinline] def sigma (x : UInt64) : UInt64 :=
  x.toNat.fold (init := 0) fun i _ acc => if x % (i.toUInt64 + 1) = 0 then acc + (i.toUInt64 + 1) else acc""",
   main_of("sigma a"), sigma),
 "mix": ("""@[noinline] def mix (n : UInt64) : UInt64 :=
  let r := n.toNat.fold (fun i _ h => (h ^^^ i.toUInt64) * 1099511628211) 14695981039346656037
  r ^^^ (r / 4294967296)""", main_of("mix a"),
   fold(lambda n: n, lambda n: 14695981039346656037, lambda n, i, a: (a ^ i) * 1099511628211, lambda n, a: a ^ (a // 2 ** 32))),
 # a function used as a value: the closure holds the boxed form, which calls the kernel
 "value": ("""@[noinline] def g (n : UInt64) : UInt64 := n.toNat.fold (fun i _ acc => acc * 3 + i.toUInt64) 1
@[noinline, nospecialize] def app (h : UInt64 → UInt64) (n : UInt64) : UInt64 := h n""", main_of("app g a"),
   fold(lambda n: n, lambda n: 1, lambda n, i, a: a * 3 + i)),
 # two parameters of one type arrive in order; a division by zero in the arm that is not taken
 "order": ("""@[noinline] def order (lo hi : UInt64) : UInt64 :=
  lo.toNat.fold (fun i _ s => if i.toUInt64 < hi then s + hi * i.toUInt64 - lo else s) hi""", main_of("order a b", True),
   fold(lambda n: AB(n)[0], lambda n: AB(n)[1], lambda n, i, s: s + AB(n)[1] * i - AB(n)[0] if i < AB(n)[1] else s)),
 # the rest of the program is the ordinary build's: `spin 5` never ends and must stay behind its test, and the closed
 # `noisy 5` prints once
 "apart": ("""@[noinline] def h (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => a * 3 + i.toUInt64) 1
@[noinline] def callh (n : UInt64) : UInt64 := h n
@[noinline] partial def spin (n : Nat) : Nat := if n % 2 == 5 then n else spin (n + 2)
@[noinline] def noisy (n : Nat) : Nat := dbgTrace "noisy" fun _ => n + 1""", """
def main (args : List String) : IO Unit := do
  if args.length > 100 then IO.println s!"{spin 5}"
  for s in args do IO.println s!"{callh (s.toNat?.getD 0).toUInt64 + (noisy 5).toUInt64}"
""", fold(lambda n: n, lambda n: 1, lambda n, i, a: a * 3 + i, lambda n, a: a + 6)),
 # an operation of the program's own; read as the prelude's, the equation would be false and the kernel run the loop
 "own": ("""instance (priority := high) : HAdd UInt64 UInt64 UInt64 := ⟨fun a b => a * b - 1⟩
@[noinline] def own (n : UInt64) : UInt64 := Nat.fold 100000 (fun i _ a => a + (i.toUInt64 ||| 1)) n""", main_of("own a"),
   fold(lambda n: 100000, lambda n: n, lambda n, i, a: a * (i | 1) - 1)),
 "zero": ("""@[noinline] def zero (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ s => if i.toUInt64 == 0 then s + 5 else s + n / i.toUInt64 + n % i.toUInt64) 0""", main_of("zero a"),
   fold(lambda n: n, lambda n: 0, lambda n, i, s: s + 5 if i == 0 else s + n // i + n % i)),
 # names that C also uses: the installed symbols are `l_memcpy` and `l_Inner_main`
 "memcpy": ("""@[noinline] def memcpy (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => a * 5 + i.toUInt64) 2""", main_of("memcpy a"),
   fold(lambda n: n, lambda n: 2, lambda n, i, a: a * 5 + i)),
 "main": ("""@[noinline] def Inner.main (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => a * 7 + i.toUInt64) 3""", main_of("Inner.main a"),
   fold(lambda n: n, lambda n: 3, lambda n, i, a: a * 7 + i)),
}
# the name of a function of the runtime; the symbol is `l_lean__native__rt__dec`
VARIANTS["runtime"] = ("""@[noinline] def lean_native_rt_dec (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => a * 9 + i.toUInt64) 4""",
   main_of("lean_native_rt_dec a"), fold(lambda n: n, lambda n: 4, lambda n, i, a: a * 9 + i))
for name, (src, main, oracle) in VARIANTS.items():
    exe, rec, ll = build(name, src=src + "\n" + main)
    if path(rec) != "kernel": bad(f"variant {name}: {rec.get('kernel')}")
    elif "call" in body(ll, rec["kernel"]["decl"]): bad(f"variant {name}: the body is not the kernel's")
    elif not rec["kernel"]["decl"].startswith("l_"): bad(f"variant {name}: symbol {rec['kernel']['decl']}")
    want = out(stock(name), small)
    if path(rec) == "kernel":
        off = build(name, "--no-kernel")[2]
        new, before = around(ll, rec), around(off, rec)
        changed = [f for f in new if new[f] != before.get(f)]
        # only the loop that stock specialised for the function may be gone
        gone = [f for f in before if f not in new and f"00{rec['kernel']['source']}_spec" not in f]
        if changed or gone or not new: bad(f"variant {name}: changed {changed}, gone {gone}")
        exe = build(name)[0]
    if want[0].split() != [str(oracle(n)) for n in small]: bad(f"variant {name}: stock and the oracle differ")
    if out(exe, small) != want: bad(f"variant {name}: value")
    print(f"variant {name}: {path(rec)}", flush=True)

# 3b. everything that reaches the function from outside the native module reaches the kernel: a constant that the
# initializer computes, a closure of the boxed form, and an exported function that calls it
REACH = """@[noinline] def f (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => a * 3 + i.toUInt64) 1
@[noinline] def five : UInt64 := f 5
@[export reach_alias] def alias (n : UInt64) : UInt64 := f n + 1
@[extern "reach_alias"] opaque viaC (n : UInt64) : UInt64
@[noinline, nospecialize] def app (h : UInt64 → UInt64) (n : UInt64) : UInt64 := h n
""" + main_of("five + app f a + viaC a")
KEPT = WORK / "kept-reach"
ENV["LEAN_NATIVE_KEEP_WORK_DIR"] = str(KEPT)
exe, rec, ll = build("reach", src=REACH)
del ENV["LEAN_NATIVE_KEEP_WORK_DIR"]
if path(rec) != "kernel" or rec["kernel"]["decl"] != "l_f": bad(f"reach: {rec.get('kernel')}")
c = (KEPT / "stock.c").read_text()
if re.search(r"^LEAN_EXPORT [^;\n]*\bl_f\([^;\n]*\{", c, flags=re.M): bad("reach: stock C still defines the function")
def symbol(obj): return [l.split()[-2] for l in run(["nm", obj]).stdout.splitlines() if l.split()[-1] == "l_f"]
if symbol(KEPT / "stock.o") != ["U"]: bad(f"reach: stock.o {symbol(KEPT / 'stock.o')}")
if symbol(KEPT / "lnir.o") != ["T"]: bad(f"reach: lnir.o {symbol(KEPT / 'lnir.o')}")
if len(symbol(exe)) != 1: bad(f"reach: program {symbol(exe)}")
if not re.search(r"= *l_f\(", c): bad("reach: nothing in stock C calls the function")
g = fold(lambda n: n, lambda n: 1, lambda n, i, a: a * 3 + i)
if out(exe, small) != out(stock("reach"), small) or out(exe, small)[0].split() != [str((g(5) + 2 * g(n) + 1) % M) for n in small]:
    bad("reach: value")
print(f"reach: {path(rec)}, stock.o {symbol(KEPT / 'stock.o')}, lnir.o {symbol(KEPT / 'lnir.o')}", flush=True)

# 4. near misses: the ordinary build, the same text and binary as without the route, and stock's output with its effects
def f1(step="acc + d", cond="n % d == 0", attr="@[noinline] ", seed="0", count="n.toNat"):
    return f"""{attr}def f (n : UInt64) : UInt64 :=
  {count}.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if {cond} then {step} else acc) {seed}"""
F = main_of("f a")
# the program the near misses are made from; so what is changed in each of them is what it is refused for
exe, rec, _ = build("miss_none", src=f1() + "\n" + F)
if path(rec) != "kernel": bad(f"near miss without a change: {rec.get('kernel')}")
MISSES = {
 "trace": (f1(step='dbgTrace "seen" fun _ => acc + d'), F),
 "traceseed": (f1(seed='(dbgTrace "seen" fun _ => 0)'), F),
 "tracehelper": ('def noisy (x : UInt64) : UInt64 := dbgTrace "seen" fun _ => x\n' + f1(step="acc + noisy d"), F),
 "implemented": ("def g (n : UInt64) : UInt64 := n + 1\n" + f1(attr="@[noinline, implemented_by g] "), F),
 "implementedhelper": ("def g (n : UInt64) : UInt64 := n + 1\n@[implemented_by g] def h (n : UInt64) : UInt64 := n\n" + f1(step="acc + h d"), F),
 "extern": ('@[extern "lean_nat_log2"] def h (n : @& Nat) : Nat := n\n' + f1(step="acc + (h i).toUInt64"), F),
 "csimp": ("""def h (n : UInt64) : UInt64 := n
def h' (n : UInt64) : UInt64 := n + 0
@[csimp] theorem h_eq : @h = @h' := by funext n; simp [h, h']
""" + f1(step="acc + h d"), F),
 "uncalled": (f1(attr="@[inline] "), F),
 "alias": ('@[extern "l_f"] opaque h : UInt64 → UInt64\n' + f1(), main_of("f a + h a")),
 "exported": (f1(attr="@[noinline, export my_f] "), F),
 "startup": (f1() + "\ninitialize seen : IO.Ref Nat ← IO.mkRef 0", F),
 "natacc": ("@[noinline] def f (n : UInt64) : Nat := n.toNat.fold (fun i _ acc => acc + i) 0", F),
 "down": ("@[noinline] def f (n : UInt64) : UInt64 := n.toNat.foldRev (fun i _ acc => acc * 3 + i.toUInt64) 0", F),
 "index": ("@[noinline] def f (n : UInt64) : UInt64 := n.toNat.fold (fun i _ acc => acc + (i % 7).toUInt64) 0", F),
 "nocount": (f1(count="(n.toNat + 1)"), F),
 "recursive": ("@[noinline] partial def f (n : UInt64) : UInt64 := if n == 0 then 0 else f (n - 1) + 1", F),
}
RECOGNITION = ["implemented", "extern", "natacc", "down", "index", "nocount", "recursive"]
WHY = {
 "trace": "reaches dbgTrace", "traceseed": "reaches dbgTrace", "tracehelper": "reaches dbgTrace",
 "implementedhelper": "compiled code", "csimp": "ATTR h, reached from f, has csimp in Main", "uncalled": "calls",
 "alias": "name: an export or extern has the symbol of a declaration", "exported": "name", "startup": "startup",
 **{name: "recognition" for name in RECOGNITION}}
if WHY.keys() != MISSES.keys(): sys.exit("a near miss without its reason")
for name, (src, main) in MISSES.items():
    exe, rec, ll = build("miss_" + name, src=src + "\n" + main)
    if not refused(rec, WHY[name]): bad(f"near miss {name}: {rec.get('kernel')}, not {WHY[name]!r}")
    keep = exe.read_bytes()
    want, got = out(stock("miss_" + name), small[:12]), out(exe, small[:12])
    if got != want: bad(f"near miss {name}: {got}, stock {want}")
    if name.startswith("trace") and "seen" not in want[1]: bad(f"near miss {name}: stock prints nothing")
    exe, _, off = build("miss_" + name, "--no-kernel", cc=CC)
    if off != ll or exe.read_bytes() != keep: bad(f"near miss {name}: text or binary differ from --no-kernel")
    print(f"near miss {name}: {rec.get('kernel')}", flush=True)

# 5. `kernel-install`, given files made here: what was hashed is what is loaded, and the theorem is about that program
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def olean(name, src):
    (WORK / f"{name}.lean").write_text(src)
    r = subprocess.run(["lean", "-o", WORK / f"{name}.olean", f"{name}.lean"], cwd=WORK, capture_output=True, text=True,
                       env=dict(ENV, LEAN_PATH=f"{WORK}:{CC.parent.parent / 'lib/lean'}"))
    if r.returncode: sys.exit(f"{name}.lean: {r.stdout}{r.stderr}")
    return WORK / f"{name}.olean"
def kernel(step): return f"""LeanNative.Replace.K.denote ⟨[.u64], .param (nat_lit 0), .lit (nat_lit 0),
  .bin .add .acc (.bin .{step} .idx (.lit (nat_lit 3))), .acc⟩"""
def two(f, g): return f"""@[noinline] def c : UInt64 := Nat.fold 4 (fun i _ a => a + i.toUInt64) 1
@[noinline] def f (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => a + (i.toUInt64 {f} 3)) 0
@[noinline] def g (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => a + (i.toUInt64 {g} 3)) 0
""" + main_of("f a + g a + c")
PROOF = f"""import Main
import LeanNative.Transform.Replace.Kernel
theorem forF : f = {kernel("mul")} := rfl
theorem forG : g = {kernel("xor")} := rfl
def word : UInt64 → UInt64 := {kernel("mul")}
theorem turned : {kernel("mul")} = f := rfl
theorem folded : f = word := rfl
theorem constant : c = LeanNative.Replace.K.denote ⟨[], .lit (nat_lit 4), .lit (nat_lit 1), .bin .add .acc .idx, .acc⟩ := rfl
axiom because : f = {kernel("mul")}
theorem fromAxiom : f = {kernel("mul")} := because
theorem fromSorry : f = {kernel("mul")} := sorry
theorem shown : f = {kernel("mul")} ∧ True := ⟨rfl, trivial⟩
"""
old = olean("Main", two("*", "^^^")).read_bytes()
proofs = olean("KernelProof", PROOF).read_bytes()
new = olean("Main", two("+", "^^^")).read_bytes()
# the name index, from which `import` takes the constants, holds another `f` than the array of constants
(WORK / "forge.lean").write_text("""import Lean
open Lean
def main (args : List String) : IO Unit := do
  let (d, _) ← readModuleData args[0]!
  let some g := d.constants.find? (·.name == `g) | throw (.userError "no g")
  let other := d.constants.map fun
    | .defnInfo c => if c.name == `f then .defnInfo { c with value := g.value! } else .defnInfo c
    | c => c
  saveModuleData args[1]! `Main { d with constTrie? := some (.ofArrays d.constNames other) }
""")
(WORK / "Main.olean").write_bytes(old)
# what `build-exe` puts in the table: the program as it was ingested
(WORK / "program.lean").write_text("""import LeanNative.Driver.KernelRoute
open Lean LeanNative LeanNative.Driver
def main (args : List String) : IO Unit := do
  let p ← BuildExe.withElaboratedFile args[0]! `Main do
    let stockC ← Compiler.LCNF.emitC `Main
    let (module, fallbacks) ← BuildExe.ingestValidatedForMode args[0]! .hybrid true
    return ({ module, fallbacks, stockC } : KernelRoute.Program)
  IO.FS.writeFile args[1]! (toJson p).compress
""")
(WORK / "Main.lean").write_text(two("*", "^^^"))
r = subprocess.run(["lean", "--run", "program.lean", "Main.lean", "program.json"], cwd=WORK, capture_output=True, text=True,
                   env=dict(ENV, LEAN_PATH=LIBS))
if r.returncode: sys.exit(f"program.lean: {r.stdout}{r.stderr}")
PROGRAM = json.loads((WORK / "program.json").read_text())
r = run(["lean", "--run", "forge.lean", "Main.olean", "Forged.olean"])
if r.returncode: sys.exit(f"forge.lean: {r.stdout}{r.stderr}")
forged = (WORK / "Forged.olean").read_bytes()
# a theorem with a proof that Lean's kernel never saw, as `debug.skipKernelTC` stores it
(WORK / "unseen.lean").write_text("""import Lean
open Lean
def main (args : List String) : IO Unit := do
  let (d, _) ← readModuleData args[0]!
  let constants := d.constants.map fun
    | .thmInfo c => if c.name == `forF then .thmInfo { c with value := mkConst ``True.intro } else .thmInfo c
    | c => c
  saveModuleData args[1]! `KernelProof { d with constants, constTrie? := some (.ofArrays d.constNames constants) }
""")
(WORK / "KernelProof.olean").write_bytes(proofs)
r = run(["lean", "--run", "unseen.lean", "KernelProof.olean", "Unseen.olean"])
if r.returncode: sys.exit(f"unseen.lean: {r.stdout}{r.stderr}")
unseen = (WORK / "Unseen.olean").read_bytes()
def install(name, fn="f", thm="forF", main=old, proof=proofs, program=PROGRAM, spoil=lambda d: None):
    d = WORK / "table" / name
    d.mkdir(parents=True)
    (d / "Main.olean").write_bytes(main); (d / "KernelProof.olean").write_bytes(proof)
    table = dict(fn=fn, thm=thm, main=digest(d / "Main.olean"), proof=digest(d / "KernelProof.olean"), program=program)
    (d / "table.json").write_text(json.dumps(table))
    (d / "permit").write_text("")  # what becomes the mark; `build-exe` makes it
    spoil(d)
    exe = d / "exe"
    (d / "stage").mkdir()
    r = subprocess.run([CC, "kernel-install", d, d / "stage", "Main.lean", "--backend=hybrid", "-o", exe, *EXTRA], cwd=WORK, capture_output=True,
                       text=True, env=dict(ENV, LEAN_ABORT_ON_PANIC="1"))
    done = r.returncode == 0 and (d / "installed").exists()
    if done != exe.exists(): bad(f"table {name}: a program without its mark, or the mark without a program")
    if done and ((d / "installed").read_text() != digest(exe) or (d / "permit").exists()): bad(f"table {name}: the mark is not the digest")
    return exe if done else None, (d / "refusal").read_text() if (d / "refusal").exists() else f"exit {r.returncode}"
want = out(stock("Main"), small)
for name, fn, thm in [("f", "f", "forF"), ("g", "g", "forG")]:
    exe, why = install(name, fn, thm)
    if exe is None: bad(f"table {name}: {why}")
    elif out(exe, small) != want: bad(f"table {name}: value")
    print(f"table {name}: {'installed' if exe else why}", flush=True)
# The program with other code around each call of `l_f`. LLVM has one type for `i64` and `usize`, so it takes all of these.
# Each way is tried with a word, which has to be installed, and with a `usize` that arrives where `i64` is declared.
I64, USIZE = {"scalar": {"s": "i64"}}, {"scalar": {"s": "usize"}}
def call(dst, ty, callee, args, k): return {"call": dict(dst=dst, ty=ty, callee=callee, args=args, k=k)}
def cast(ty, x, k):
    return {"letOp": dict(dst=9999, ty=ty, op={"zext": {"fromTy": "i64", "toTy": ty["scalar"]["s"]}}, args=[x], k=k)}
def param(id, ty): return dict(id=id, name="", borrow=False, ty=ty)
# `recursive` keeps the optimizer from copying the body into the caller
def decl(name, ty, body): return dict(name=name, params=[param(0, ty)], retTy=I64, recursive=True, body=body)
def around(make, more=()):
    def go(x):
        if isinstance(x, list): return [go(y) for y in x]
        if not isinstance(x, dict): return x
        if x.get("call", {}).get("callee") == "l_f": return make(x["call"], x["call"]["args"][0])
        return {k: go(y) for k, y in x.items()}
    module = go(PROGRAM["module"])
    if module == PROGRAM["module"]: sys.exit("no call of l_f")
    return dict(PROGRAM, module=dict(module, decls=module["decls"] + list(more)))
WAYS = {
 "directly": lambda ty: around(lambda c, x: cast(ty, x, {"call": dict(c, args=[9999])})),
 "through a join point": lambda ty: around(lambda c, x: {"jp": dict(id=9998, params=[param(9997, I64)],
    body={"call": dict(c, args=[9997])}, k=cast(ty, x, {"jmp": dict(id=9998, args=[9999])}))}),
 "through a helper": lambda ty: around(lambda c, x: cast(ty, x, {"call": dict(c, callee="l_zg", args=[9999])}),
    [decl("l_zg", I64, call(1, I64, "l_f", [0], {"ret": dict(src=1)}))]),
 "from a call": lambda ty: around(lambda c, x: cast(ty, x,
    call(9998, "obj", "lean_native_rt_box_" + BOX[ty["scalar"]["s"]], [9999],
         call(9997, I64, "lean_native_rt_unbox_" + BOX[ty["scalar"]["s"]], [9998], {"call": dict(c, args=[9997])})))),
 "from a return": lambda ty: around(lambda c, x: cast(ty, x, call(9998, I64, "l_zr", [9999], {"call": dict(c, args=[9998])})),
    [decl("l_zr", ty, {"ret": dict(src=0)})]),
}
BOX = dict(i64="uint64", usize="usize")
for way, make in WAYS.items():
    exe, why = install("word " + way, program=make(I64))
    if exe is None: bad(f"table word {way}: {why}")
    elif out(exe, small) != want: bad(f"table word {way}: value")
    print(f"table word {way}: {'installed' if exe else why}", flush=True)
def flip(name, at=-9):
    def go(d): b = bytearray((d / name).read_bytes()); b[at] ^= 1; (d / name).write_bytes(b)
    return go
MISMATCH = r"KERNEL while replaying declaration '(%s)': \(kernel\) declaration type mismatch, "
SHAPE = "SHAPE %s is not of the form %s = K.denote k"
CHANGED = "DIGEST %s: table says [0-9a-f]{64}, file has [0-9a-f]{64}"
# each row with the whole reason it has to give, as a regular expression; `exit 1`, the mark of a crash, is none of them
for name, (why, args) in {
 # digests are right, the theorems are about the program before
 "stale proof": (MISMATCH % "forF|turned|folded|shown" + "'[a-zA-Z]+' has type .*", dict(main=new)),
 "index": ("IMPORT Main: the name index does not agree with the constants", dict(main=forged)),
 "crossed": (SHAPE % ("forG", "f"), dict(thm="forG")), "crossed back": (SHAPE % ("forF", "g"), dict(fn="g")),   # one signature
 "program changed": (CHANGED % "Main", dict(spoil=flip("Main.olean"))),
 "proof changed": (CHANGED % "KernelProof", dict(spoil=flip("KernelProof.olean"))),
 "program exchanged": (CHANGED % "Main", dict(spoil=lambda d: (d / "Main.olean").write_bytes(new))),
 "no program": (r"DIGEST Main: no such file or directory .*Main\.olean", dict(spoil=lambda d: (d / "Main.olean").unlink())),
 "turned": (SHAPE % ("turned", "f"), dict(thm="turned")), "folded": (SHAPE % ("folded", "f"), dict(thm="folded")),
 "conjunction": (SHAPE % ("shown", "f"), dict(thm="shown")),
 "axiom": ("AXIOM because depends on the axiom because", dict(thm="because")),
 "from an axiom": ("AXIOM fromAxiom depends on the axiom because", dict(thm="fromAxiom")),
 "sorry": ("AXIOM fromSorry depends on the axiom sorryAx", dict(thm="fromSorry")),
 "unseen by the kernel": (MISMATCH % "forF" + "'forF' has type True but .*", dict(proof=unseen)),
 "no theorem": ("MISSING nothing not found", dict(thm="nothing")), "no function": ("MISSING nothing not found", dict(fn="nothing")),
 "no such code": ("install: not one definition in C", dict(program=dict(PROGRAM, stockC=PROGRAM["stockC"].replace("l_f(", "l_e(")))),
 "no parameter": ("install: no parameter", dict(fn="c", thm="constant")),
 **{"usize " + way: ("install: a value without its declared type", dict(program=make(USIZE))) for way, make in WAYS.items()},
 "no permit": (r"internal: no such file or directory .*permit", dict(spoil=lambda d: (d / "permit").unlink())),
 "no table": (r"internal: no such file or directory .*table\.json", dict(spoil=lambda d: (d / "table.json").unlink())),
}.items():
    exe, got = install(name, **args)
    if exe or not re.fullmatch(why, got, flags=re.S): bad(f"table {name}: {got}")
    print(f"table {name}: {got[:150]!r}", flush=True)

# 6. a program that reads the environment while it is elaborated: one elaboration gives program, theorem and kernel
SEED = """unsafe def readSeed (_ : Unit) : String := match unsafeIO (IO.getEnv "SEED") with | .ok (some s) => s | _ => "0"
@[implemented_by readSeed] opaque theSeed (_ : Unit) : String
macro "seed" : term => return Lean.Syntax.mkNumLit (theSeed ())
@[noinline] def f (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => a + i.toUInt64) seed
"""
for seed in ["5", "71"]:
    ENV["SEED"] = seed
    exe, rec, _ = build("seed", src=SEED + main_of("f a"))
    if path(rec) != "kernel" or f".lit {seed}" not in rec["kernel"]["k"]: bad(f"seed {seed}: {rec.get('kernel')}")
    if out(exe, small) != out(stock("seed"), small): bad(f"seed {seed}: value")
    if out(exe, ["0"])[0] != seed + "\n": bad(f"seed {seed}: the program does not hold it")
    print(f"seed {seed}: {path(rec)}", flush=True)

# 7. this script and compare.py refuse a work directory that exists in any form, and leave it as it is
there = WORK / "there"; there.mkdir(); (there / "kept").write_text("kept")
(WORK / "link").symlink_to(there); (WORK / "nowhere").symlink_to(WORK / "missing")
for w in [there, there / "kept", WORK / "link", WORK / "nowhere"]:
    for script in [["check.py", "/bin/false", w], ["compare.py", WORK / "result.json", w, "1"]]:
        r = run([sys.executable, "-B", HERE / script[0], *script[1:]])
        if r.returncode == 0 or "FileExistsError" not in r.stderr: bad(f"{script[0]} takes {w.name}: {r.stderr[-300:]}")
if (WORK / "missing").exists() or [f.name for f in there.iterdir()] != ["kept"] or (there / "kept").read_text() != "kept":
    bad("a refused work directory was changed")
print("existing work directories: tried", flush=True)

print("first-kernel:", "PASS" if not failures else f"FAIL {len(failures)}")
if GIVEN or failures: print("work directory:", WORK)
else: shutil.rmtree(WORK)  # only the one made above
sys.exit(bool(failures))
