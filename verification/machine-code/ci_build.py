"""Builds every Lake package below this directory and audits its axioms: `python3 -I ci_build.py`.

Run `x86-64/fetch.sh` first. Packages, their order and their targets (every `lean_lib` and `lean_exe`) come from the
lakefiles, so a new package or library is built without a change here.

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
    run(["lake", "build", *modules], BRIDGE)
    audit(BRIDGE, {})
    print(f"ci_build: ok, lean-mlir-bridge, {len(modules)} modules", flush=True)


def main() -> None:
    if sys.argv[1:] == ["--bridge"]:
        return bridge()
    if sys.argv[1:]:
        fail(f"arguments: {sys.argv[1:]}")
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
    print(f"ci_build: ok, {len(found)} packages", flush=True)


if __name__ == "__main__":
    sys.exit(main())
