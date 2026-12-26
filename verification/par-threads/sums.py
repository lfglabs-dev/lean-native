#!/usr/bin/env python3
"""End-to-end check of reductions over the numbers below a word (`--dataflow-workers`), sums other than the sum of squares
and `|||`, `^^^` and `max`: run on a built repository.

Each program is built with 4 workers and without the option. The values are compared with a Python oracle, and a library
loaded before libc counts the calls of `pthread_create`, successful or not. The Lean runtime starts threads of its own, so
the count of the build without the option is subtracted: none more below the threshold, 3 or 4 more from there on."""
import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

W, MIN_N, M = 4, 131072, 2**64
SIZES = (0, 1, 2, 1000, MIN_N - 1, MIN_N, MIN_N + 1, 200003)
COUNTER = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <pthread.h>
#include <stdio.h>
static int started;
int pthread_create(pthread_t *t, const pthread_attr_t *a, void *(*f)(void *), void *x) {
  int (*next)(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *) = dlsym(RTLD_NEXT, "pthread_create");
  __atomic_add_fetch(&started, 1, __ATOMIC_SEQ_CST);
  return next(t, a, f, x);
}
__attribute__((destructor)) static void report(void) { fprintf(stderr, "started %d\n", started); }
"""
MAIN = """
def main (args : List String) : IO Unit := do
  for a in args do IO.println s!"{f (a.toNat?.getD 0).toUInt64}"
"""
# the function, one turn of the oracle, and whether it is split or the reason it is refused
PROGRAMS = {
    "minus": ("def f (n : UInt64) : UInt64 := n.toNat.fold (fun i _ acc => acc - i.toUInt64) 0",
              lambda n, i, a: a - i, None),
    "divisors": ("""def f (n : UInt64) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for i in [0:n.toNat] do
    if n % (i.toUInt64 + 1) == 0 then acc := acc + 1
  return acc""", lambda n, i, a: a + (n % (i + 1) == 0), None),
    "mixed": ("""def term (i n : UInt64) : UInt64 := (i * 11400714819323198485 ^^^ n) >>> 7
def f (n : UInt64) : UInt64 := (List.range n.toNat).foldl
  (fun acc i => if i.toUInt64 % 3 < 2 then acc + term i.toUInt64 n else acc - 5) 0""",
              lambda n, i, a: a + ((i * 11400714819323198485 % M ^ n) >> 7) if i % 3 < 2 else a - 5, None),
    # beside a loop with a fixed bound, which the kernel would compare for hours without a limit
    "beside": ("""def fixed (n : UInt64) : UInt64 := (65536 : Nat).fold (fun i _ acc => acc + (i.toUInt64 ^^^ n)) 0
def f (n : UInt64) : UInt64 := n.toNat.fold (fun i _ acc => acc + (i.toUInt64 ^^^ n)) 0""",
               lambda n, i, a: a + (i ^ n), None),
    # the shift is no literal, so the reader stops; the turn uses the accumulator twice
    "shift": ("def f (n : UInt64) : UInt64 := n.toNat.fold (fun i _ acc => acc + (i.toUInt64 <<< n)) 0",
              lambda n, i, a: a + (i << n % 64), "recognition"),
    "horner": ("def f (n : UInt64) : UInt64 := n.toNat.fold (fun i _ acc => acc * 3 + i.toUInt64) 0",
               lambda n, i, a: a * 3 + i, "join"),
    # one bit in each of the four chunks, at every size from 8 on
    "or": ("""def f (n : UInt64) : UInt64 := n.toNat.fold (fun i _ acc => acc |||
  (if i.toUInt64 == n >>> 3 then 1 else if i.toUInt64 == (n >>> 3) * 3 then 2
   else if i.toUInt64 == (n >>> 3) * 5 then 4 else if i.toUInt64 == n - 1 then 8 else 0)) 0""",
           lambda n, i, a: a | (1 if i == n >> 3 else 2 if i == (n >> 3) * 3 else 4 if i == (n >> 3) * 5
                                else 8 if i == n - 1 else 0), None),
    "or-masked": ("def f (n : UInt64) : UInt64 := n.toNat.fold (fun i _ acc => (acc ||| i.toUInt64) &&& 1023) 0",
                  lambda n, i, a: (a | i) & 1023, "join"),
    "xor": ("""def f (n : UInt64) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for i in [0:n.toNat] do
    acc := acc ^^^ (i.toUInt64 * 11400714819323198485 ^^^ n)
  return acc""", lambda n, i, a: a ^ (i * 11400714819323198485 % M ^ n), None),
    "xor-and-add": ("""def f (n : UInt64) : UInt64 := n.toNat.fold
  (fun i _ acc => if i.toUInt64 % 2 == 0 then acc ^^^ i.toUInt64 else acc + 1) 0""",
                    lambda n, i, a: a ^ i if i % 2 == 0 else a + 1, "join"),
    # the largest term is in the last chunk, in the first, and in the third
    "max-last": ("def f (n : UInt64) : UInt64 := n.toNat.fold (fun i _ acc => max acc (i.toUInt64 * 3 + 1)) 0",
                 lambda n, i, a: max(a, i * 3 + 1), None),
    "max-first": ("""def f (n : UInt64) : UInt64 := (List.range n.toNat).foldl
  (fun acc i => if n - i.toUInt64 > acc then n - i.toUInt64 else acc) 0""",
                  lambda n, i, a: max(a, n - i), None),
    "max-middle": ("""def peak (n : UInt64) : UInt64 := (n >>> 3 : UInt64) * 5
def f (n : UInt64) : UInt64 := n.toNat.fold (fun i _ acc =>
  let e : UInt64 := if i.toUInt64 < peak n then i.toUInt64 else peak n - (i.toUInt64 - peak n)
  if e ≥ acc then e else acc) 0""",
                   lambda n, i, a: max(a, i if i < (n >> 3) * 5 else ((n >> 3) * 5 - (i - (n >> 3) * 5)) % M), None),
    "max-plus": ("def f (n : UInt64) : UInt64 := n.toNat.fold (fun i _ acc => max acc i.toUInt64 + 1) 0",
                 lambda n, i, a: max(a, i) + 1, "join"),
}


def require(cond, what):
    if not cond:
        sys.exit(f"sums e2e: FAIL {what}")


def run(cmd, **kw):
    return subprocess.run([str(c) for c in cmd], capture_output=True, text=True, timeout=600, **kw)


def oracle(turn, n):
    a = 0
    for i in range(n):
        a = turn(n, i, a) % M
    return a


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2], help="built repository")
    repo = ap.parse_args().repo.resolve()
    with tempfile.TemporaryDirectory(prefix="sums-check-") as tmp:
        work = Path(tmp)
        (work / "counter.c").write_text(COUNTER)
        p = run([os.environ.get("CC", "cc"), "-shared", "-fPIC", "-o", work / "counter.so", work / "counter.c", "-ldl"])
        require(p.returncode == 0, f"counter: {p.stderr}")
        env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_NATIVE_", "TURBO_LEAN_", "XDG_CACHE"))}
        env.update(LEAN_NATIVE_CACHE_DIR=str(work / "cas"), LEAN_NATIVE_TELEMETRY="off")
        for name, (source, turn, refused) in PROGRAMS.items():
            (work / f"{name}.lean").write_text(source + "\n" + MAIN)
            want, own = [oracle(turn, n) for n in SIZES], {}
            for workers in (None, W):
                exe, rec = work / f"{name}-{workers}", work / f"{name}-{workers}.json"
                flags = [f"--dataflow-workers={workers}"] if workers else []
                p = run([repo / ".lake/build/bin/lean-native", "build-exe", work / f"{name}.lean", "-o", exe, "--backend=hybrid",
                         "--enable-dataflow", "--lto=off", f"--backend-receipt={rec}", *flags], cwd=repo, env=env)
                require(p.returncode == 0, f"{name}: build: {p.stderr[-2000:]}")
                receipt = json.loads(rec.read_text())
                parallel = bool(receipt.get("dataflow_parallel"))
                require(parallel == (refused is None and workers is not None), f"{name}, workers {workers}: receipt {receipt}")
                if workers and refused:
                    require(receipt.get("dataflow_parallel_refused") == refused, f"{name}: not refused as {refused}: {receipt}")
                for n, value in zip(SIZES, want):
                    p = run([exe, n], env=dict(env, LD_PRELOAD=str(work / "counter.so")))
                    require(p.returncode == 0 and p.stdout == f"{value}\n", f"{name}, workers {workers}, n={n}: {p.stdout!r}, not {value}")
                    last = p.stderr.splitlines()[-1:]
                    require(last and last[0].startswith("started "), f"{name}, workers {workers}, n={n}: no count: {p.stderr!r}")
                    started = int(last[0].split()[1])
                    if workers is None:
                        own[n] = started
                    allowed = (W - 1, W) if parallel and n >= MIN_N else (0,)
                    require(started - own[n] in allowed, f"{name}, workers {workers}, n={n}: {started - own[n]} more threads, not {allowed}")
            print(f"PASS {name}: {'sequential: ' + refused if refused else 'split'}, {len(SIZES)} sizes", flush=True)
    print("sums e2e: PASS")


if __name__ == "__main__":
    main()
