#!/usr/bin/env python3
"""Classify CI path sets: docs-only allowlist and transitive opt-in cones.
``--tests PART`` prints the test modules that one of the two parts of the blocking gate builds.

Stdlib only. Changed paths come from
``git diff -z --no-renames --name-only <base> HEAD`` so a rename reports both
the old and the new path (NUL-separated, so names are never workflow commands).
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from collections import deque
from pathlib import Path

IMPORT_RE = re.compile(r"^[ \t]*(?:(?:public|private|meta)\s+)*import(?:\s+all)?\s+([A-Za-z0-9_'.]+)", re.MULTILINE)

OPTIN_ROOTS = {
    "amdgpu": "LeanNativeAMDGPU",
    "cuda": "LeanNativeCUDA",
    "metal": "LeanNativeMetal",
    "tpu": "LeanNativeTPU",
    "embedded": "LeanNativeEmbedded",
    "spirv": "LeanNativeSPIRV",
    "gpu": "LeanNativeGPU",
}

OPTIN_PREFIXES = {
    "amdgpu": "LeanNative/AMDGPU/",
    "cuda": "LeanNative/CUDA/",
    "metal": "LeanNative/Metal/",
    "tpu": "LeanNative/TPU/",
    "embedded": "LeanNative/Embedded/",
    "spirv": "LeanNative/SPIRV/",
    "gpu": "LeanNative/GPU/",
}

GLOBAL_OPTIN = {
    "lakefile.lean",
    "lean-toolchain",
    "lake-manifest.json",
    ".github/workflows/ci.yml",
    "scripts/ci_classify.py",
}

BRIDGE_EXACT = {
    "LeanNative/Semantics/ExprDenote.lean",
    "scripts/check_amdgpu_isa_sync.py",
    "LeanNative/Backend/TargetIR.lean",
    "LeanNative/Backend/LLVMAst.lean",
    "LeanNative/IR/Types.lean",
    "LeanNative/Backend/Semantics.lean",
    "LeanNative/Spec.lean",
}

DOCS_EXT = {".md", ".svg", ".png"}
CODE_EXT = {".lean", ".c", ".h", ".py", ".yml", ".yaml", ".toml", ".json", ".sh"}


def log_path(path: str) -> None:
    """Log a filename without raw ``::`` (workflow-command injection)."""
    safe = path.replace("::", ": :")
    print(f"classify-path: {safe}")


def module_to_rel(module: str) -> str:
    return module.replace(".", "/") + ".lean"


def load_import_graph(root: Path) -> dict[str, list[str]]:
    """Map each ``*.lean`` path to the repo-relative paths it imports."""
    graph: dict[str, list[str]] = {}
    for path in root.rglob("*.lean"):
        rel = path.relative_to(root).as_posix()
        try:
            text = path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            graph[rel] = []
            continue
        deps = []
        for match in IMPORT_RE.finditer(text):
            dep = module_to_rel(match.group(1))
            deps.append(dep)
        graph[rel] = deps
    return graph


def transitive_closure(graph: dict[str, list[str]], starts: list[str]) -> set[str]:
    seen: set[str] = set(starts)
    queue: deque[str] = deque(starts)
    while queue:
        current = queue.popleft()
        for dep in graph.get(current, []):
            if dep not in seen:
                seen.add(dep)
                queue.append(dep)
    return seen


def split_tests(graph: dict[str, list[str]]) -> dict[str, list[str]]:
    """Assign every module below ``LeanNative/Tests`` to exactly one part of the blocking gate.

    ``proofs`` gets the tests that import a proof, and ``RV32*``, whose compiled modules the relink
    steps of that part load. ``programs`` gets the others, so it needs nothing below
    ``LeanNative/Proofs``.
    """
    parts: dict[str, list[str]] = {"proofs": [], "programs": []}
    for rel in sorted(rel for rel in graph if rel.startswith("LeanNative/Tests/")):
        cone = transitive_closure(graph, [rel])
        proofs = rel.startswith("LeanNative/Tests/RV32") or any(
            dep == "LeanNativeProofs.lean" or dep.startswith("LeanNative/Proofs/") for dep in cone
        )
        parts["proofs" if proofs else "programs"].append(rel)
    return parts


def is_docs_only_path(path: str) -> bool:
    name = Path(path).name
    if name == "TRUSTED.md" or path == "TRUSTED.md":
        return False
    suffix = Path(path).suffix.lower()
    if suffix in CODE_EXT:
        return False
    if path == "logo.svg":
        return True
    if "/" not in path and suffix == ".md":
        return True
    top = path.split("/", 1)[0]
    if top in {"docs", "SPEC_CARDS"} and suffix in DOCS_EXT:
        return True
    return False


def is_bridge_path(path: str) -> bool:
    name = Path(path).name
    if path.startswith("scripts/") and name.startswith("check_") and name.endswith("_bridge_sync.py"):
        return True
    if path == "verification" or path.startswith("verification/"):
        return True
    if path in BRIDGE_EXACT:
        return True
    if path.startswith(("LeanNative/Backend/LLVMAst/", "LeanNative/AMDGPU/")):
        return True
    return False


MACHINE_CODE = "verification/machine-code/"
NOT_OURS = {".lake", "port", "upstream"}


def machine_code_cone(graph: dict[str, list[str]]) -> set[str]:
    """What the packages below ``verification/machine-code`` import, directly or not, deleted modules too."""
    return transitive_closure(graph, [
        rel for rel in graph
        if rel.startswith(MACHINE_CODE) and not NOT_OURS.intersection(rel.split("/"))
    ])


def is_machine_code_path(path: str, cone: set[str]) -> bool:
    """A file that the build of those packages reads. Their Markdown is read by ``manifest.py`` only."""
    if path.startswith(MACHINE_CODE):
        return not path.endswith(".md")
    return path in cone


def is_mlir_bridge_path(path: str) -> bool:
    """The bridge has copies of what it takes from the root, so it reads its own files and the script of its job."""
    if path in (MACHINE_CODE + "Audit.lean", MACHINE_CODE + "ci_build.py"):
        return True
    return path.startswith("verification/lean-mlir-bridge/") and not path.endswith(".md")


def is_benchmark_path(path: str) -> bool:
    if path == "LeanNative/Driver/Optimize.lean":
        return True
    return path == "benchmarks" or path.startswith("benchmarks/")


def classify(files: list[str], event_name: str, graph: dict[str, list[str]]) -> dict[str, bool]:
    nonempty = [f for f in files if f]
    docs_only = (
        event_name == "pull_request"
        and len(nonempty) > 0
        and all(is_docs_only_path(f) for f in nonempty)
    )
    cones = {
        key: transitive_closure(
            graph,
            [f"{mod}.lean"] + [rel for rel in graph if rel.startswith(OPTIN_PREFIXES[key])],
        )
        for key, mod in OPTIN_ROOTS.items()
    }
    optin = {key: False for key in OPTIN_ROOTS}
    proofs_cone = machine_code_cone(graph)
    machine_code = event_name != "pull_request"
    mlir_bridge = event_name != "pull_request"
    bridges = False
    benchmark = False
    force_all = False
    for path in nonempty:
        if path in GLOBAL_OPTIN:
            force_all = True
        for key, cone in cones.items():
            if path in cone or path.startswith(OPTIN_PREFIXES[key]):
                optin[key] = True
        if is_bridge_path(path):
            bridges = True
        if is_benchmark_path(path):
            benchmark = True
        if is_machine_code_path(path, proofs_cone):
            machine_code = True
        if is_mlir_bridge_path(path):
            mlir_bridge = True
    if force_all:
        optin = {key: True for key in OPTIN_ROOTS}
        bridges = True
        machine_code = True
        mlir_bridge = True
    optin_any = any(optin.values())
    tier1 = event_name in {"push", "schedule", "workflow_dispatch"} or optin_any or bridges or benchmark
    if event_name != "pull_request":
        docs_only = False
    return {
        "docs_only": docs_only,
        "optin_cuda": optin["cuda"],
        "optin_amdgpu": optin["amdgpu"],
        "optin_metal": optin["metal"],
        "optin_tpu": optin["tpu"],
        "optin_embedded": optin["embedded"],
        "optin_spirv": optin["spirv"],
        "optin_gpu": optin["gpu"],
        "optin_any": optin_any,
        "bridges": bridges,
        "benchmark": benchmark,
        "tier1": tier1,
        "machine_code": machine_code,
        "mlir_bridge": mlir_bridge,
    }


def git_nul_paths(argv: list[str]) -> list[str]:
    proc = subprocess.run(argv, check=True, capture_output=True)
    return [part.decode("utf-8", errors="surrogateescape") for part in proc.stdout.split(b"\0") if part]


def git_changed_paths(base: str) -> list[str]:
    return git_nul_paths(["git", "diff", "-z", "--no-renames", "--name-only", base, "HEAD"])


def emit_github_output(result: dict[str, bool]) -> None:
    out_path = os.environ.get("GITHUB_OUTPUT")
    lines = [f"{key}={'true' if value else 'false'}" for key, value in result.items()]
    text = "\n".join(lines) + "\n"
    if out_path:
        with open(out_path, "a", encoding="utf-8") as handle:
            handle.write(text)
    else:
        sys.stdout.write(text)


def self_test(root: Path) -> None:
    graph = load_import_graph(root)
    embedded = transitive_closure(graph, ["LeanNativeEmbedded.lean"])
    for required in (
        "LeanNative/Embedded/Freestanding.lean",
        "LeanNative/Backend/LLVMAst.lean",
        "LeanNative/Backend/TargetIR.lean",
    ):
        if required not in embedded:
            raise SystemExit(f"embedded cone missing {required}")

    cases = [
        (["TRUSTED.md", "docs/TRUSTED_MOVED.md"], {"docs_only": False}),
        (["SPEC_CARDS/Evil.lean"], {"docs_only": False}),
        (["docs/evil.c"], {"docs_only": False}),
        ([".github/workflows/roadmap-conformance.yml", "docs/rc.md"], {"docs_only": False}),
        (
            [
                "README.md",
                "SPEC_CARDS/WAVE1B_LNIR0_OMNIEVAL.md",
                "docs/TRUSTED_BASE.md",
                "logo.svg",
            ],
            {"docs_only": True},
        ),
        (
            ["LeanNative/Backend/LLVMAst.lean"],
            {"optin_embedded": True, "bridges": True},
        ),
        (["LeanNative/Spec.lean"], {"bridges": True}),
        (["LeanNative/Semantics/ExprDenote.lean"], {"bridges": True, "tier1": True}),
        (["LeanNative/AMDGPU/AMDGCNMachine.lean"], {"optin_amdgpu": True, "bridges": True}),
        (["scripts/check_amdgpu_isa_sync.py"], {"bridges": True}),
        (
            [".github/workflows/ci.yml"],
            {
                "bridges": True,
                "optin_any": True,
                "optin_cuda": True,
                "optin_amdgpu": True,
                "optin_metal": True,
                "optin_tpu": True,
                "optin_embedded": True,
                "optin_spirv": True,
                "optin_gpu": True,
                "tier1": True,
                "docs_only": False,
            },
        ),
        (["lakefile.lean"], {"bridges": True, "optin_any": True, "docs_only": False}),
        (["lean-toolchain"], {"bridges": True, "optin_any": True}),
        (["lake-manifest.json"], {"bridges": True, "optin_any": True}),
        (["scripts/ci_classify.py"], {"bridges": True, "optin_any": True}),
    ]
    for files, expect in cases:
        got = classify(files, "pull_request", graph)
        for key, value in expect.items():
            if got[key] is not value:
                raise SystemExit(f"{files}: {key}={got[key]!r} expected {value!r} full={got}")
    # The job of the machine-code proofs: what the packages below `verification/machine-code` read.
    cone = machine_code_cone(graph)
    for required in (
        "LeanNative/Backend/LLVMAst/PP.lean",  # imported by the lowering
        "LeanNative/Driver/KernelRoute.lean",  # imported by x86-64/entry
    ):
        if required not in cone:
            raise SystemExit(f"machine-code cone missing {required}")
    for files, expect in (
        (["verification/machine-code/image/Image/Check.lean"], True),
        (["verification/machine-code/arm64/lower/test/forms-spark.tsv"], True),
        (["verification/machine-code/x86-64/port.patch"], True),
        (["verification/machine-code/x86-64/fetch.sh"], True),
        (["verification/machine-code/ci_build.py"], True),
        (["verification/machine-code/x86-64/README.md"], False),
        (["verification/gate-equation/lakefile.lean"], False),
        (["LeanNative/Backend/LLVMAst/PP.lean"], True),
        (["LeanNative/CUDA/NewUnimported.lean"], False),
        (["README.md", "LeanNative/Driver/KernelRoute.lean"], True),
        (["lakefile.lean"], True),
        (["lean-toolchain"], True),
        (["lake-manifest.json"], True),
        ([".github/workflows/ci.yml"], True),
        (["scripts/ci_classify.py"], True),
        (["README.md"], False),
    ):
        if classify(files, "pull_request", graph)["machine_code"] is not expect:
            raise SystemExit(f"{files}: machine_code expected {expect}")
    for event in ("push", "schedule", "workflow_dispatch"):
        got = classify(["README.md"], event, graph)
        if not (got["machine_code"] and got["mlir_bridge"]):
            raise SystemExit(f"{event}: the machine-code and bridge jobs must run")
    for files, expect in (
        (["verification/lean-mlir-bridge/LeanNative/Backend/LLVMAst/PP.lean"], True),
        (["verification/lean-mlir-bridge/lean-toolchain"], True),
        (["verification/machine-code/Audit.lean"], True),
        ([".github/workflows/ci.yml"], True),
        (["verification/lean-mlir-bridge/README.md"], False),
        (["verification/machine-code/image/Image/Check.lean"], False),
        (["LeanNative/Backend/LLVMAst/PP.lean"], False),  # its copy must change too: check_lean_mlir_bridge_sync.py
    ):
        if classify(files, "pull_request", graph)["mlir_bridge"] is not expect:
            raise SystemExit(f"{files}: mlir_bridge expected {expect}")
    chain = {
        "verification/machine-code/p/P.lean": ["LeanNative/A.lean"],
        "LeanNative/A.lean": ["LeanNative/Deleted.lean"],
        "verification/machine-code/x86-64/port/M.lean": ["LeanNative/Model.lean"],
    }
    for path, expect in (("LeanNative/Deleted.lean", True), ("LeanNative/Model.lean", False)):
        if classify([path], "pull_request", chain)["machine_code"] is not expect:
            raise SystemExit(f"{path}: machine_code expected {expect}")
    # The cone follows `import` lines only: a root module of it that reads a file needs a rule of its own.
    for rel in sorted(rel for rel in cone if rel.startswith("LeanNative") and (root / rel).is_file()):
        if re.search(r"\binclude_(str|bytes)\b", (root / rel).read_text(encoding="utf-8")):
            raise SystemExit(f"{rel}: reads a file when it is built; add that file to is_machine_code_path")
    # Non-PR events are never docs-only, even for an allowlisted path set.
    push = classify(["README.md"], "push", graph)
    if push["docs_only"]:
        raise SystemExit("push event must not be docs_only")
    empty = classify([], "pull_request", graph)
    if empty["docs_only"]:
        raise SystemExit("empty file set must not be docs_only")
    unimported = classify(["LeanNative/CUDA/NewUnimported.lean"], "pull_request", graph)
    if not (unimported["optin_cuda"] and unimported["tier1"]):
        raise SystemExit(f"unimported cuda file: {unimported}")
    deleted_root = classify(["LeanNativeCUDA.lean"], "pull_request", {})
    if not deleted_root["optin_cuda"]:
        raise SystemExit(f"deleted cuda root: {deleted_root}")
    spirv_unimported = classify(["LeanNative/SPIRV/NewUnimported.lean"], "pull_request", graph)
    if not (spirv_unimported["optin_spirv"] and spirv_unimported["tier1"]
            and not spirv_unimported["optin_cuda"]):
        raise SystemExit(f"unimported spirv file: {spirv_unimported}")
    gpu_unimported = classify(["LeanNative/GPU/NewUnimported.lean"], "pull_request", graph)
    if not (gpu_unimported["optin_gpu"] and gpu_unimported["tier1"]
            and not gpu_unimported["optin_spirv"]):
        raise SystemExit(f"unimported gpu file: {gpu_unimported}")
    spirv_root = classify(["LeanNativeSPIRV.lean"], "pull_request", {})
    if not spirv_root["optin_spirv"]:
        raise SystemExit(f"spirv root: {spirv_root}")
    gpu_root = classify(["LeanNativeGPU.lean"], "pull_request", {})
    if not gpu_root["optin_gpu"]:
        raise SystemExit(f"gpu root: {gpu_root}")
    spirv_dep = classify(
        ["LeanNative/GPU/Tile/NewDep.lean"],
        "pull_request",
        {"LeanNativeGPU.lean": ["LeanNative/GPU/Tile/NewDep.lean"]},
    )
    if not spirv_dep["optin_gpu"]:
        raise SystemExit(f"deleted gpu imported dep: {spirv_dep}")
    deleted_dep = classify(
        ["LeanNative/Backend/DeletedDep.lean"],
        "pull_request",
        {"LeanNativeEmbedded.lean": ["LeanNative/Backend/DeletedDep.lean"]},
    )
    if not deleted_dep["optin_embedded"]:
        raise SystemExit(f"deleted imported dep: {deleted_dep}")
    sample = "public import Foo.Bar\nprivate meta import all Foo.Baz\n  import Foo.Indented\n"
    extracted = [module_to_rel(m.group(1)) for m in IMPORT_RE.finditer(sample)]
    if extracted != ["Foo/Bar.lean", "Foo/Baz.lean", "Foo/Indented.lean"]:
        raise SystemExit(f"IMPORT_RE extracted {extracted}")
    split = split_tests({
        "LeanNative/Tests/A.lean": ["LeanNative/Tests/B.lean"],
        "LeanNative/Tests/B.lean": ["LeanNative/Proofs/P.lean"],
        "LeanNative/Tests/Sub/C.lean": ["LeanNative/Driver/D.lean"],
        "LeanNative/Tests/RV32E.lean": [],
        "LeanNative/Driver/D.lean": [],
    })
    if split != {
        "proofs": ["LeanNative/Tests/A.lean", "LeanNative/Tests/B.lean", "LeanNative/Tests/RV32E.lean"],
        "programs": ["LeanNative/Tests/Sub/C.lean"],
    }:
        raise SystemExit(f"split_tests: {split}")
    split = split_tests(graph)
    on_disk = sorted(p.relative_to(root).as_posix() for p in (root / "LeanNative/Tests").rglob("*.lean"))
    if not all(split.values()) or sorted(split["proofs"] + split["programs"]) != on_disk:
        raise SystemExit("split_tests: a part is empty, or a test is in no part or in both")
    # `--tests` prints one module name per line: so no line break, dot or quote may be in a path.
    for rel in on_disk + ["LeanNative/Tests/A.lean\nLeanNative.Tests.B.lean", "LeanNative/Tests/A.B.lean"]:
        plain = re.fullmatch(r"LeanNative/Tests(?:/[A-Za-z0-9_]+)+\.lean", rel) is not None
        if plain != (rel in on_disk):
            raise SystemExit(f"split_tests: not a plain path of a test: {rel!r}")
    # `tier0-together` compiles this file without the options of the package and without the build tool's
    # checks for `sorry` and axioms: so only plain imports of tests here.
    listing = (root / "LeanNativeTests.lean").read_text(encoding="utf-8").splitlines()
    for line in filter(None, listing):
        if not re.fullmatch(r"import LeanNative\.Tests\.[A-Za-z0-9_.]+", line):
            raise SystemExit(f"LeanNativeTests.lean: not a plain import of a test: {line}")
        if module_to_rel(line.removeprefix("import ")) not in on_disk:
            raise SystemExit(f"LeanNativeTests.lean: no such test: {line}")
    if not any(listing):
        raise SystemExit("LeanNativeTests.lean: imports nothing")
    print("ci_classify self-test OK")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--tests", choices=("proofs", "programs"), help="print the test modules of this part")
    parser.add_argument("--root", default=".", help="repository root")
    parser.add_argument("--event", default=os.environ.get("EVENT_NAME", "pull_request"))
    parser.add_argument("--base", default=os.environ.get("BASE_SHA", ""))
    parser.add_argument("--files", nargs="*", help="explicit paths (tests); skips git")
    args = parser.parse_args(argv)
    root = Path(args.root).resolve()
    if args.self_test:
        self_test(root)
        return 0
    graph = load_import_graph(root)
    if args.tests:
        for rel in split_tests(graph)[args.tests]:
            print(rel.removesuffix(".lean").replace("/", "."))
        return 0
    if args.files is not None and len(args.files) > 0:
        files = args.files
    elif args.event == "pull_request":
        if not args.base:
            print("BASE_SHA is required for pull_request", file=sys.stderr)
            return 2
        files = git_changed_paths(args.base)
    else:
        before = os.environ.get("BEFORE_SHA", "")
        if before and set(before) != {"0"}:
            try:
                files = git_changed_paths(before)
            except subprocess.CalledProcessError:
                files = git_nul_paths(["git", "ls-files", "-z"])
        else:
            files = git_nul_paths(["git", "ls-files", "-z"])
    for path in files:
        log_path(path)
    result = classify(files, args.event, graph)
    emit_github_output(result)
    print(
        "docs_only={docs_only} optin={optin_any} bridges={bridges} "
        "benchmark={benchmark} tier1={tier1}".format(
            **{k: str(v).lower() for k, v in result.items()}
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
