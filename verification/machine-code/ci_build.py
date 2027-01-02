"""Builds every Lake package below this directory and audits its axioms: `python3 -I ci_build.py`.

Run `x86-64/fetch.sh` first. Packages, their order and their targets (every `lean_lib` and `lean_exe`) come from the
lakefiles, so a new package or library is built without a change here.

At the end every Lean file of the repository below this directory must have been built by a target, but for those that `SCRIPTS`
names. That an `.olean` is of today's source is true in a clean clone, as in CI; an old one that lies about is not told apart.

`ci_build.py --bridge` does the same for `../lean-mlir-bridge`, which has its own toolchain: every module of it, since
its default target leaves some out. Each must have its own `.olean` at the end: two paths can spell one module name.
"""

import os
import re
import subprocess
import sys
import tempfile
import time
import tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent
BRIDGE = HERE.parent / "lean-mlir-bridge"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
# Lean files that no target builds: this script runs the first one, the one of `MODEL_TESTS` and each `test/Axioms.lean`; the
# others are run by hand. A name here that is no file, or that a target builds, is an error.
SCRIPTS = {
    "Audit.lean",
    "Depends.lean",
    "arm64/difftest/Run.lean",
    "arm64/entry/test/Bytes.lean",
    "arm64/entry/test/Cases.lean",
    "arm64/entry/test/Receipt.lean",
    "arm64/entry/test/Tamper.lean",
    "arm64/lower/test/Bytes.lean",
    "arm64/lower/test/Cases.lean",
    "arm64/lower/test/Llvm.lean",
    "arm64/lower/test/Snippets.lean",
    "arm64/lower/test/Tamper.lean",
    "arm64/plans/test/Axioms.lean",
    "image/test/Axioms.lean",
    "image/test/lean_main.lean",
    "rules/test/Axioms.lean",
    "rules/test/Plant.lean",
    "rules/test/Public.lean",
    "x86-64/audit-test.lean",
    "x86-64/coverage/dec.lean",
    "x86-64/entry/test/Axioms.lean",
    "x86-64/entry/test/Bytes.lean",
    "x86-64/entry/test/Cases.lean",
    "x86-64/entry/test/Receipt.lean",
    "x86-64/entry/test/Tamper.lean",
    "x86-64/installed/test/Axioms.lean",
    "x86-64/installed/test/Bytes.lean",
    "x86-64/lower/test/Axioms.lean",
    "x86-64/lower/test/Cases.lean",
    "x86-64/lower/test/Gen.lean",
    "x86-64/lower/test/GenFast.lean",
    "x86-64/lower/test/Hardware.lean",
    "x86-64/lower/test/Tamper.lean",
    "x86-64/lower/test/Text.lean",
    "x86-64/plans/test/Axioms.lean",
    "x86-64/plans/test/ByteCodes.lean",
    "x86-64/plans/test/ByteExpected.lean",
    "x86-64/plans/test/Codes.lean",
    "x86-64/plans/test/time/Time.lean",
}
# Tests of the audit of a fetched model: (package that builds the model, directory of the model, module that the test
# imports, test).
MODEL_TESTS = [("x86-64/kernels", "x86-64/port/x86-model/x86/lean", "X86.Proofs.Proved", "x86-64/audit-test.lean")]
# A theorem that the kernel has not seen, and one that it has.
PLANTED = """import Lean
open Lean Elab Command
{}run_cmd liftCoreM <| addDecl (.thmDecl {{ name := `planted, levelParams := [], type := mkConst ``{}, value := mkConst ``{} }})
"""


def fail(why: str) -> None:
    raise SystemExit(f"ci_build: {why}")


def files(root: Path, pattern: str) -> list[Path]:
    """The files of the repository below `root`, and new ones that git does not ignore. So the fetched trees are not among them."""
    out = subprocess.run(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", pattern],
                         cwd=root, check=True, text=True, stdout=subprocess.PIPE).stdout
    return sorted({Path(f) for f in out.split("\0") if f and (root / f).is_file()})


def packages() -> dict[str, dict]:
    found = {}
    for path in files(HERE, "*lakefile.*"):
        if path.name != "lakefile.toml":
            fail(f"{path}: only lakefile.toml is read")
        found[path.parent.as_posix()] = tomllib.loads((HERE / path).read_text(encoding="utf-8"))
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
    asked = len(re.findall(r"^\s*#print axioms ", source.read_text(encoding="utf-8"), re.MULTILINE))
    out = run(["lake", "env", "lean", "-DwarningAsError=true", "test/Axioms.lean"], package)
    reports = re.findall(r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
    if asked == 0 or len(reports) != asked:
        fail(f"{source}: {asked} questions, {len(reports)} answers")
    extra = {a.strip() for r in reports for a in r.split(",") if a.strip()} - ALLOWED
    if extra:
        fail(f"{source}: other axioms: {sorted(extra)}")


def not_built(found: dict[str, dict], sources: list[Path], built: set[Path], scripts: set[str]) -> list[str]:
    """What is wrong: a source that no target builds and that is no script, two sources for one `.olean`, an `.olean` without a source,
    and a script that is no file or is built. So the sources of a package whose lakefile is gone are errors too. All paths are
    relative to this directory."""
    of: dict[Path, list[Path]] = {}
    wrong = [f"{s}: a script that is not there" for s in sorted(scripts - {s.as_posix() for s in sources})]
    for source in sources:
        owners = [p for p in source.parents if p.as_posix() in found]
        oleans = set()
        if owners:
            package = owners[0]
            config = found[package.as_posix()]
            for target in config.get("lean_lib", []) + config.get("lean_exe", []):
                top = package / config.get("srcDir", ".") / target.get("srcDir", ".")
                if source.is_relative_to(top):
                    oleans.add(package / ".lake/build/lib/lean" / source.relative_to(top).with_suffix(".olean"))
        hit = built.intersection(oleans)
        for olean in hit:
            of.setdefault(olean, []).append(source)
        if not hit and source.as_posix() not in scripts:
            wrong.append(f"{source}: no target builds it")
        if hit and source.as_posix() in scripts:
            wrong.append(f"{source}: a script that a target builds")
    wrong += [f"{', '.join(map(str, two))}: one of them is not built, for both would be {olean}" for olean, two in sorted(of.items()) if len(two) > 1]
    return wrong + [f"{olean}: no source" for olean in sorted(built - of.keys())]


def self_test() -> None:
    found = {"a": {"srcDir": "src", "lean_lib": [{"name": "A", "srcDir": "proofs"}]},
             "a/b": {"lean_lib": [{"name": "B"}, {"name": "Wrong", "srcDir": "test"}], "lean_exe": [{"name": "m", "root": "Main"}]}}
    sources = ["a/src/proofs/A/X.lean", "a/b/B.lean", "a/b/Main.lean", "a/b/test/Wrong/W.lean", "a/b/test/Run.lean", "Audit.lean"]
    scripts = {"a/b/test/Run.lean", "Audit.lean"}
    lib = ".lake/build/lib/lean"
    built = [f"a/{lib}/A/X.olean", f"a/b/{lib}/B.olean", f"a/b/{lib}/Main.olean", f"a/b/{lib}/Wrong/W.olean"]
    no_b = {"a": found["a"]}
    for label, config, sources_, oleans, want in (
        ("all built", found, sources, built, []),
        ("a module that no target names", found, sources + ["a/src/proofs/A/New.lean"], built, ["a/src/proofs/A/New.lean"]),
        ("a file beside every package", found, sources + ["New.lean"], built, ["New.lean"]),
        ("a new file beside the scripts", found, sources + ["a/b/test/New.lean"], built, ["a/b/test/New.lean"]),
        ("a file in a fetched tree that was committed", found, sources + ["a/port/P.lean"], built, ["a/port/P.lean"]),
        ("two files for one module", found, sources + ["a/b/Wrong/W.lean"], built, ["a/b/test/Wrong/W.lean, a/b/Wrong/W.lean"]),
        ("a script that is gone", found, sources[:-1], built, ["Audit.lean"]),
        ("a script that is built", found, sources, built + [f"a/b/{lib}/Run.olean"], ["a/b/test/Run.lean"]),
        ("no lakefile", no_b, sources, built[:1], ["a/b/B.lean", "a/b/Main.lean", "a/b/test/Wrong/W.lean"]),
        ("a dot in a file name", found, sources + ["a/b/Wrong.W.lean"], built, ["a/b/Wrong.W.lean"]),
        ("a dot in a file name, package at the top", {".": {"lean_lib": [{"name": "B"}]}}, ["B/C.lean", "B.C.lean"], [f"{lib}/B/C.olean"],
         [*sorted(scripts), "B.C.lean"]),
        ("an old olean", found, sources[1:], built, [built[0]]),
    ):
        got = not_built(config, [Path(f) for f in sources_], {Path(o) for o in oleans}, scripts)
        if [g.split(":")[0] for g in got] != want:
            fail(f"self-test, {label}: {got}")


def check_all_built(root: Path, found: dict[str, dict], scripts: set[str]) -> None:
    built = {p.relative_to(root) for name in found for p in (root / name / ".lake/build/lib/lean").rglob("*.olean")}
    wrong = not_built(found, files(root, "*.lean"), built, scripts)
    if wrong:
        fail("\n".join(["", *wrong]))


def audit(package: Path, config: dict) -> None:
    built = package / ".lake" / "build" / "lib" / "lean"
    modules = sorted(".".join(p.relative_to(built).with_suffix("").parts) for p in built.rglob("*.olean"))
    # Each program has its own `main`: one environment for each, and one for the rest.
    programs = {e.get("root", e["name"]) for e in config.get("lean_exe", [])}
    groups = [[m for m in modules if m not in programs]] + [[m] for m in modules if m in programs]
    if not modules:
        fail(f"{package}: no module was built")
    for group in groups:
        if group:
            out = run(["lake", "env", "lean", str(HERE / "Audit.lean")], package,
                      {**os.environ, "MODULES": " ".join(group)})
            if "audit: " not in out:
                fail(f"{package}: the audit did not answer")


def audit_test(package: Path) -> None:
    """The audit refuses a proof that the kernel was told not to check, and takes one that is right. The same when another module
    declares the theorem too and proves it; and a proof by `sorry` is refused, whichever of the two the environment shows."""
    def planted(claim: str, proof: str) -> str:
        return PLANTED.format("" if (claim, proof) == ("True", "True.intro") else "set_option debug.skipKernelTC true in\n", claim, proof)
    right, mismatch = "theorem planted : True := trivial\n", "declaration type mismatch"
    both = "import Other\nimport Planted\n"
    for sources, modules, answer in (
            ({"Planted": planted("False", "True.intro")}, "Planted", mismatch),
            ({"Planted": planted("True", "True.intro")}, "Planted", "audit: "),
            ({"Other": right, "Planted": planted("True", "False"), "Both": both}, "Planted Both", mismatch),
            ({"Other": right, "Planted": planted("True", "True.intro"), "Both": both}, "Planted Both", "audit: "),
            ({"Other": right, "Planted": "theorem planted : True := sorry\n", "Both": both}, "Planted Other Both", "sorryAx"),
            ({"Planted": right, "Other": "import Planted\ntheorem other : True := planted\n", "Both": "import Other\n"}, "Planted Both", "audit: ")):
        with tempfile.TemporaryDirectory() as tmp:
            for name, text in sources.items():
                (Path(tmp) / f"{name}.lean").write_text(text, encoding="utf-8")
                run(["lake", "env", "sh", "-c", 'LEAN_PATH="$1:$LEAN_PATH" exec lean -R "$1" -o "$1/$2.olean" "$1/$2.lean"', "sh", tmp, name], package)
            proc = subprocess.run(["lake", "env", "lean", str(HERE / "Audit.lean")], cwd=package, text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, env={**os.environ, "LEAN_PATH": tmp, "MODULES": modules})
        if (proc.returncode == 0) != (answer == "audit: ") or answer not in proc.stdout:
            fail(f"the audit of {sources}, {modules}: exit {proc.returncode}: {proc.stdout}")


def bridge() -> None:
    modules = [".".join(p.with_suffix("").parts) for p in files(BRIDGE, "*.lean")]
    run(["lake", "build", *modules], BRIDGE)
    config = tomllib.loads((BRIDGE / "lakefile.toml").read_text(encoding="utf-8"))
    check_all_built(BRIDGE, {".": config}, set())
    audit_test(BRIDGE)
    audit(BRIDGE, config)
    print(f"ci_build: ok, lean-mlir-bridge, {len(modules)} modules", flush=True)


def main() -> None:
    self_test()
    if sys.argv[1:] == ["--self-test"]:
        return None
    if sys.argv[1:] == ["--bridge"]:
        return bridge()
    if sys.argv[1:]:
        fail(f"arguments: {sys.argv[1:]}")
    found = packages()
    audit_test(HERE / "rules")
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
    check_all_built(HERE, found, SCRIPTS)
    print(f"ci_build: ok, {len(found)} packages", flush=True)


if __name__ == "__main__":
    sys.exit(main())
