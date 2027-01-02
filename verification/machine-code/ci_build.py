"""Builds every Lake package below this directory and audits its axioms: `python3 -I ci_build.py`.

Run `x86-64/fetch.sh` first. Packages, their order and their targets (every `lean_lib` and `lean_exe`) come from the
lakefiles, so a new package or library is built without a change here.

At the end every Lean file below this directory must have been built, but for the scripts that `SCRIPTS` and `SCRIPT_DIRS` name.

`ci_build.py --bridge` does the same for `../lean-mlir-bridge`, which has its own toolchain: every module of it, since
its default target leaves some out.
"""

import os
import re
import subprocess
import sys
import time
import tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent
BRIDGE = HERE.parent / "lean-mlir-bridge"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NOT_OURS = {".lake", "port", "upstream"}
# Lean files that no target builds. Scripts below `test` and `difftest` are run by hand, but for the modules of a library there.
SCRIPTS = {"Audit.lean", "Depends.lean", "x86-64/audit-test.lean", "x86-64/coverage/dec.lean"}
SCRIPT_DIRS = {"test", "difftest"}
# Tests of the audit of a fetched model: (package that builds the model, directory of the model, module that the test
# imports, test).
MODEL_TESTS = [("x86-64/kernels", "x86-64/port/x86-model/x86/lean", "X86.Proofs.Proved", "x86-64/audit-test.lean")]


def fail(why: str) -> None:
    raise SystemExit(f"ci_build: {why}")


def packages() -> dict[str, dict]:
    found = {}
    for path in sorted(HERE.rglob("lakefile.*")):
        rel = path.parent.relative_to(HERE)
        if NOT_OURS.intersection(rel.parts):
            continue
        if path.name != "lakefile.toml":
            fail(f"{rel}/{path.name}: only lakefile.toml is read")
        found[rel.as_posix()] = tomllib.loads(path.read_text(encoding="utf-8"))
    if not found:
        fail("no package")
    return found


def in_order(found: dict[str, dict]) -> list[str]:
    order: list[str] = []

    def visit(name: str, above: tuple[str, ...]) -> None:
        if name in above:
            fail(f"cycle of requirements at {name}")
        if name in order:
            return
        for req in found[name].get("require", []):
            if "path" in req:
                dep = os.path.relpath((HERE / name / req["path"]).resolve(), HERE)
                if dep in found:
                    visit(dep, above + (name,))
        order.append(name)

    for name in found:
        visit(name, ())
    return order


def run(argv: list[str], cwd: Path, env: dict | None = None) -> str:
    print(f"$ (cd {os.path.relpath(cwd, HERE)} && {' '.join(argv)})", flush=True)
    proc = subprocess.run(argv, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, end="", flush=True)
    if proc.returncode:
        fail(f"{os.path.relpath(cwd, HERE)}: {' '.join(argv)}: exit {proc.returncode}")
    return proc.stdout


def check_printed(package: Path) -> None:
    """`test/Axioms.lean` only prints, and Lean exits with 0 whatever it prints: read what it printed."""
    source = package / "test" / "Axioms.lean"
    if not source.is_file():
        return
    asked = len(re.findall(r"^#print axioms ", source.read_text(encoding="utf-8"), re.MULTILINE))
    out = run(["lake", "env", "lean", "test/Axioms.lean"], package)
    reports = re.findall(r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
    if asked == 0 or len(reports) != asked:
        fail(f"{source}: {asked} questions, {len(reports)} answers")
    extra = {a.strip() for r in reports for a in r.split(",") if a.strip()} - ALLOWED
    if extra:
        fail(f"{source}: other axioms: {sorted(extra)}")


def not_built(found: dict[str, dict], sources: list[Path], built: set[Path]) -> list[str]:
    """Sources without an `.olean`, and `.olean`s without a source. So a module that no target names is an error, and so are the
    sources of a package whose lakefile is gone. All paths are relative to this directory."""
    wanted, wrong = set(), []
    for source in sources:
        if NOT_OURS.intersection(source.parts) or source.as_posix() in SCRIPTS:
            continue
        owners = [p for p in source.parents if p.as_posix() in found]
        oleans = []
        if owners:
            package = owners[0]
            config = found[package.as_posix()]
            for target in config.get("lean_lib", []) + config.get("lean_exe", []):
                top = package / target.get("srcDir", ".")
                if source.is_relative_to(top):
                    module = source.relative_to(top).with_suffix(".olean")
                    oleans.append(package / ".lake/build/lib/lean" / module)
        hit = built.intersection(oleans)
        wanted |= hit
        if not hit and not SCRIPT_DIRS.intersection(source.parts):
            wrong.append(f"{source}: no target builds it")
    return wrong + [f"{olean}: no source" for olean in sorted(built - wanted)]


def self_test() -> None:
    found = {"a": {"lean_lib": [{"name": "A", "srcDir": "proofs"}]},
             "a/b": {"lean_lib": [{"name": "B"}, {"name": "Wrong", "srcDir": "test"}], "lean_exe": [{"name": "m", "root": "Main"}]}}
    sources = ["a/proofs/A/X.lean", "a/b/B.lean", "a/b/Main.lean", "a/b/test/Wrong/W.lean", "a/b/test/Run.lean", "Audit.lean",
               "x86-64/port/P.lean"]
    lib = ".lake/build/lib/lean"
    built = [f"a/{lib}/A/X.olean", f"a/b/{lib}/B.olean", f"a/b/{lib}/Main.olean", f"a/b/{lib}/Wrong/W.olean"]
    no_b = {"a": found["a"]}
    for label, config, files, oleans, want in (
        ("all built", found, sources, built, []),
        ("a module that no target names", found, sources + ["a/proofs/A/New.lean"], built, ["a/proofs/A/New.lean"]),
        ("a file beside every package", found, sources + ["New.lean"], built, ["New.lean"]),
        ("no lakefile", no_b, sources, built[:1], ["a/b/B.lean", "a/b/Main.lean"]),
        ("an old olean", found, sources[1:], built, [built[0]]),
    ):
        got = not_built(config, [Path(f) for f in files], {Path(o) for o in oleans})
        if [g.split(":")[0] for g in got] != want:
            fail(f"self-test, {label}: {got}")


def check_kernel(root: Path) -> None:
    """The audit reads what is in the `.olean`s, so no source may put a theorem there that the kernel has not seen."""
    for source in sorted(root.rglob("*.lean")):
        if not NOT_OURS.intersection(source.relative_to(root).parts):
            text = source.read_text(encoding="utf-8")
            for word in ("skipKernelTC", "WithoutChecking"):
                if word in text:
                    fail(f"{source}: {word}")


def check_all_built(found: dict[str, dict]) -> None:
    built = {p.relative_to(HERE) for name in found for p in (HERE / name / ".lake/build/lib/lean").rglob("*.olean")}
    wrong = not_built(found, [p.relative_to(HERE) for p in sorted(HERE.rglob("*.lean"))], built)
    if wrong:
        fail("\n".join(["", *wrong]))


def audit(package: Path, config: dict) -> None:
    built = package / ".lake" / "build" / "lib" / "lean"
    modules = sorted(".".join(p.relative_to(built).with_suffix("").parts) for p in built.rglob("*.olean"))
    # Each program has its own `main`: one environment for each, and one for the rest.
    programs = {e.get("root", e["name"]) for e in config.get("lean_exe", [])}
    groups = [[m for m in modules if m not in programs]] + [[m] for m in modules if m in programs]
    if not groups[0]:
        fail(f"{package}: no module was built")
    for group in groups:
        if group:
            out = run(["lake", "env", "lean", str(HERE / "Audit.lean")], package,
                      {**os.environ, "MODULES": " ".join(group)})
            if "audit: " not in out:
                fail(f"{package}: the audit did not answer")


def bridge() -> None:
    modules = sorted(".".join(p.relative_to(BRIDGE).with_suffix("").parts) for p in BRIDGE.rglob("*.lean")
                     if ".lake" not in p.relative_to(BRIDGE).parts)
    check_kernel(BRIDGE)
    run(["lake", "build", *modules], BRIDGE)
    audit(BRIDGE, {})
    print(f"ci_build: ok, lean-mlir-bridge, {len(modules)} modules", flush=True)


def main() -> None:
    self_test()
    if sys.argv[1:] == ["--self-test"]:
        return None
    if sys.argv[1:] == ["--bridge"]:
        return bridge()
    if sys.argv[1:]:
        fail(f"arguments: {sys.argv[1:]}")
    check_kernel(HERE)
    found = packages()
    for name in in_order(found):
        start = time.monotonic()
        config, package = found[name], HERE / name
        targets = [t["name"] for kind in ("lean_lib", "lean_exe") for t in config.get(kind, [])]
        if not targets:
            fail(f"{name}: no target")
        print(f"::group::{name}", flush=True)
        run(["lake", "build", *targets], package)
        check_printed(package)
        audit(package, config)
        for after, where, module, test in MODEL_TESTS:
            if after == name:
                run(["lake", "build", module], HERE / where)
                run(["lake", "env", "lean", str(HERE / test)], HERE / where)
        print("::endgroup::", flush=True)
        print(f"{name}: ok in {time.monotonic() - start:.0f} s", flush=True)
    check_all_built(found)
    print(f"ci_build: ok, {len(found)} packages", flush=True)


if __name__ == "__main__":
    sys.exit(main())
