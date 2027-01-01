#!/usr/bin/env python3
"""The preprocessed texts that `lean-native build-exe --runtime-bitcode` compiles, made from Lean's sources.

  runtime_bitcode.py --toolchain DIR --inputs DIR --out DIR [--download]

Takes two git checkouts and four archives from `--inputs`, each with the commit or SHA-256 below (`--download` fetches what is missing),
and the Lean toolchain. Preprocesses `src/runtime/mimalloc.cpp` and `src/runtime/object.cpp` with Lean's own flags into
`OUT/bitcode/<target>/<name>.ii`, compiles each text with the flags of `LeanNative/Driver/RuntimeBitcode.lean`, compares the symbols of each
object with those of the member of `libleanrt.a`, compares the machine code (without `-fno-strict-aliasing`, which Lean does not use), and
prints the pins. Exits with 1 if the symbols differ or if the pins of the driver are others.

The compiler's driver is that of the toolchain, so this runs on the target itself. Needs git, tar, zstd, dpkg-deb. Writes only below OUT and,
with --download, INPUTS.
"""
from __future__ import annotations

import argparse
import hashlib
import re
import subprocess
import sys
import tempfile
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DRIVER = ROOT / "LeanNative/Driver/RuntimeBitcode.lean"
TARGET = "aarch64-unknown-linux-gnu"
CHECKOUTS = {  # folder: (repository, tag, commit)
    "lean4": ("https://github.com/leanprover/lean4", "v4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36"),
    "mimalloc": ("https://github.com/microsoft/mimalloc", "v3.4.5", "acf2fdd329f9dc2a7ffe3f12a133fe7175e39378"),
}
POOL = "http://ports.ubuntu.com/ubuntu-ports/pool/main"
ARCHIVES = {  # folder: (address, SHA-256). libc++ and the headers of the C library, of Linux and of GMP
    "llvm": ("https://github.com/leanprover/lean-llvm/releases/download/23.1.3-1/lean-llvm-aarch64-linux-gnu.tar.zst",
             "5a90881429fd500045263d3b5ced311865d8abfaa81898d9404a72a1fb62e6cf"),
    "libc": (f"{POOL}/g/glibc/libc6-dev_2.27-3ubuntu1_arm64.deb", "9979d9f666da92acb5a1373a88db87245edc06c5b64e911be7f905cc20dcf422"),
    "linux": (f"{POOL}/l/linux/linux-libc-dev_4.15.0-20.21_arm64.deb", "0267929b7870d30fb18ddd280aa2825bbc8ebdb76dec680dc33206861c51ff39"),
    "gmp": (f"{POOL}/g/gmp/libgmp-dev_6.3.0+dfsg-2ubuntu6_arm64.deb", "9d30f7d717ee695be04f2c920ad4108da44281e3ebf75dfeb3f789f61c41ff95"),
}
# `CMakeLists.txt` and `runtime/CMakeLists.txt` of Lean 4.37.1
LEAN = ["-std=c++20", "-O3", "-DNDEBUG", "-DLEAN_USE_GMP", "-DLEAN_MULTI_THREAD", "-ffp-contract=off", '-DLEAN_BUILD_TYPE="Release"',
        "-DLEAN_EXPORTING", "-D__CLANG__", "-fPIC", "-ftls-model=initial-exec", "-ftls-model=local-exec", "-fPIE"]
MIMALLOC = ["-DMI_SHARED_LIB", "-DMI_SHARED_LIB_EXPORT", "-DMI_WIN_NOREDIRECT", "-DMI_MAX_ALIGN_SIZE=8", "-DMI_SECURE=0", "-w"]
# `compileFlags` and `fatLtoFlags` of the driver
COMPILE = ["--driver-mode=g++", f"--target={TARGET}", "-O3", "-std=c++20", "-fPIE", "-ftls-model=local-exec", "-ffp-contract=off",
           "-fno-strict-aliasing", "-w"]
FAT_LTO = ["-flto=thin", "-ffat-lto-objects"]


def sha(path: Path) -> str:
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def run(cmd, cwd=None, **env) -> str:
    # as the driver does: no variable of the caller changes what the compiler does
    r = subprocess.run([str(c) for c in cmd], cwd=cwd, env={"PATH": "/usr/bin:/bin", "TMPDIR": tempfile.gettempdir(), **env},
                       capture_output=True, text=True)
    if r.returncode:
        sys.exit(f"{' '.join(map(str, cmd))}: exit {r.returncode}\n{r.stderr[-3000:]}")
    return r.stdout


def checked_inputs(inputs: Path, work: Path, download: bool) -> None:
    for name, (url, tag, commit) in CHECKOUTS.items():
        d = inputs / name
        if download and not d.exists():
            run(["git", "-c", "advice.detachedHead=false", "clone", "-q", "--depth", "1", "-b", tag, url, d])
        if run(["git", "-C", d, "rev-parse", "HEAD"]).strip() != commit or run(["git", "-C", d, "status", "--porcelain"]).strip():
            sys.exit(f"{d} is not an unchanged checkout of {commit}")
    for name, (url, want) in ARCHIVES.items():
        f = inputs / url.rsplit("/", 1)[1]
        if download and not f.exists():
            part = f.with_name(f.name + ".part")
            urllib.request.urlretrieve(url, part)
            part.rename(f)
        if sha(f) != want:
            sys.exit(f"{f}: SHA-256 {sha(f)}, expected {want}")
        d = work / name
        d.mkdir()
        if f.suffix == ".deb":
            run(["dpkg-deb", "-x", f, d])
        else:
            run(["tar", "--zstd", "-xf", f, "--strip-components", "1", "-C", d])


def tool(work: Path, name: str, *args) -> str:
    """A program of the lean-llvm archive. It finds its libraries only when told where they are: `main` links `lib` to those of the toolchain."""
    return run([work / "llvm/bin" / name, *args], LD_LIBRARY_PATH=str(work / "lib"))


def preprocess(name: str, clang: Path, toolchain: Path, inputs: Path, work: Path) -> bytes:
    llvm, arch = work / "llvm", "aarch64-linux-gnu"
    system = [llvm / "include" / TARGET / "c++/v1", llvm / "include/c++/v1", llvm / "lib/clang/23/include"]
    after = [work / "libc/usr/include", work / "libc/usr/include" / arch, work / "linux/usr/include", work / "linux/usr/include" / arch,
             work / "gmp/usr/include" / arch]
    flags = [*LEAN, "-nostdinc", *(x for d in system for x in ("-isystem", d)), *(x for d in after for x in ("-idirafter", d))]
    own = MIMALLOC + [f"-I{inputs}/mimalloc/include", f"-I{inputs}/mimalloc/src"] if name == "mimalloc" else []
    out = work / f"{name}.ii"
    run([clang, "--no-default-config", "--driver-mode=g++", *flags, *own, f"-I{toolchain}/include", f"-I{inputs}/lean4/src",
         "-E", "-P", inputs / "lean4/src/runtime" / f"{name}.cpp", "-o", out])
    text = out.read_bytes()
    for secret in (str(inputs), str(work), str(toolchain)):
        if secret.encode() in text:
            sys.exit(f"{name}: the text has the path {secret}")
    return text


def symbols(work: Path, obj: Path) -> set[tuple[str, str]]:
    """What the linker sees of the machine code: defined for other objects, and needed."""
    rows = [x.split() for x in tool(work, "llvm-nm", "--no-llvm-bc", "-P", obj).splitlines()]
    return {(r[0], r[1]) for r in rows if r[1].isupper() or r[1] in "uwv"}


def functions(work: Path, obj: Path) -> dict[str, list[str]]:
    """Instructions and relocations of each function without the addresses."""
    out: dict[str, list[str]] = {}
    current: list[str] = []
    for line in tool(work, "llvm-objdump", "-dr", "--no-show-raw-insn", obj).splitlines():
        if m := re.match(r"^[0-9a-f]+ <(.*)>:", line):
            current = out.setdefault(m[1], [])
        elif line.strip() and not line.startswith("Disass"):
            line = re.sub(r"^\s*[0-9a-f]+:\s*", "", line)
            line = re.sub(r"<([^>+]*)(\+0x[0-9a-f]+)?>", r"<\1>", line)
            line = re.sub(r"\b0x[0-9a-f]+ <", " <", line)
            current.append(re.sub(r"(\.rodata\S*|\.text\S*)\+0x[0-9a-f]+", r"\1+", line).strip())
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--toolchain", type=Path, required=True)
    ap.add_argument("--inputs", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--download", action="store_true")
    a = ap.parse_args()
    toolchain, inputs, out = a.toolchain.resolve(), a.inputs.resolve(), a.out.resolve()
    clang, library = toolchain / "bin/clang", toolchain / "lib/lean/libleanrt.a"
    driver = DRIVER.read_text()
    pins, bad = [sha(library)], False
    with tempfile.TemporaryDirectory(prefix="runtime-bitcode-") as tmp:
        work = Path(tmp).resolve()
        checked_inputs(inputs, work, a.download)
        (work / "lib").symlink_to(toolchain / "lib")
        (out / "bitcode" / TARGET).mkdir(parents=True, exist_ok=True)
        print(f"target {TARGET}\nlibleanrt.a {pins[0]}")
        for name in ("mimalloc", "object"):
            text = preprocess(name, clang, toolchain, inputs, work)
            final = out / "bitcode" / TARGET / f"{name}.ii"
            final.write_bytes(text)
            release = [x for x in COMPILE if x != "-fno-strict-aliasing"]
            for flags, obj in ((COMPILE + FAT_LTO, f"{name}.o"), (release, f"{name}.release.o")):
                run([clang, "--no-default-config", *flags, "-x", "c++-cpp-output", "-c", f"{name}.ii", "-o", obj], cwd=work)
            run([toolchain / "bin/llvm-ar", "x", library, f"{name}.cpp.o"], cwd=work)
            pins += [sha(final), sha(work / f"{name}.o")]
            print(f"{name}.ii {pins[-2]} ({len(text)} bytes)\n{name}.o {pins[-1]}")
            ours, member = symbols(work, work / f"{name}.o"), symbols(work, work / f"{name}.cpp.o")
            print(f"  symbols: {len(ours)} here, {len(member)} in {name}.cpp.o; different: {sorted(ours ^ member) or 'none'}")
            bad |= ours != member
            f, g = functions(work, work / f"{name}.release.o"), functions(work, work / f"{name}.cpp.o")
            same = sum(f.get(k) == g[k] for k in g)
            print(f"  machine code with Lean's aliasing rules: {same} of {len(g)} functions of {name}.cpp.o are the same; {len(f)} here")
    missing = [p for p in pins if p not in driver]
    print(f"pins that are not in {DRIVER.relative_to(ROOT)}: {missing or 'none'}")
    return int(bad or bool(missing))


if __name__ == "__main__":
    sys.exit(main())
