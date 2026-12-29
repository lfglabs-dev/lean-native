import LeanNative.Tests.StockCodegenTests -- one after the other, for memory: see `forEach`

/-! Builds of the programs in `StockCodegenPrograms` with `--dataflow-workers`. The flag needs x86-64 Linux;
on arm64 the build must refuse it by name and write no executable. -/
namespace LeanNative.Tests.StockCodegen

private def workers := "--dataflow-workers=4"

/-- Writes to stderr the number of calls of `pthread_create`, successful or not. -/
private def counter := "#define _GNU_SOURCE
#include <dlfcn.h>
#include <pthread.h>
#include <stdio.h>
static int started;
int pthread_create(pthread_t *t, const pthread_attr_t *a, void *(*f)(void *), void *x) {
  int (*next)(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *) = dlsym(RTLD_NEXT, \"pthread_create\");
  __atomic_add_fetch(&started, 1, __ATOMIC_SEQ_CST);
  return next(t, a, f, x);
}
__attribute__((destructor)) static void report(void) { fprintf(stderr, \"started %d\\n\", started); }
"

/-- The threads that `Plain` starts with the argument `n`, after its value has been compared with stock's. -/
private def startedBy (h : Harness) (out : String) (n : Nat) : IO Nat := do
  let run ← IO.Process.output
    { cmd := h.path out, args := #[toString n], env := #[("LD_PRELOAD", some (h.path "counter.so"))] }
  let value := s!"{(n - 1) * n * (2 * n - 1) / 6}\n"
  unless run.exitCode == 0 && run.stdout == value do
    h.fail s!"{out} {n}: exit {run.exitCode}, printed {repr run.stdout}, stock prints {repr value}"
  let count := (run.stderr.trimAscii.toString.splitOn "started ").getLast?.bind String.toNat?
  if count.isNone then h.fail s!"{out} {n}: no count of threads: {repr run.stderr}"
  return count.getD 0

/-- `Plain` at the first size that goes to the threads. Lean's runtime starts threads of its own, so the count of the
build without the option is subtracted. -/
private def plainOnThreads (h : Harness) (src : String) : IO Unit := do
  IO.FS.writeFile (h.path "counter.c") counter
  let cc ← IO.Process.output { cmd := (← IO.getEnv "CC").getD "cc"
                               args := #["-shared", "-fPIC", "-o", h.path "counter.so", h.path "counter.c", "-ldl"] }
  unless cc.exitCode == 0 do h.fail s!"counter: {cc.stderr.take 600}"; return
  IO.FS.writeFile (h.path "PlainSeq.lean") src
  let seq ← h.build [h.path "PlainSeq.lean"] "PlainSeq"
  unless seq.exitCode == 0 do h.fail s!"Plain without workers: {seq.stderr.take 600}"; return
  let n := LeanNative.Driver.Par.minItems 4
  let more := (← startedBy h "Plain" n) - (← startedBy h "PlainSeq" n)
  unless more == 3 || more == 4 do h.fail s!"Plain {n}: {more} more threads than without workers, want 3 or 4"

run_cmd withHarness fun h => do
  if System.Platform.target.startsWith "aarch64" then
    let (name, src, _) := programs.head!
    IO.FS.writeFile (h.path s!"{name}.lean") src
    let w ← h.build [h.path s!"{name}.lean", workers] name
    unless w.exitCode != 0 && w.stderr.contains "--dataflow-workers needs an x86-64 Linux host with glibc" do
      h.fail s!"{name} with workers on arm64: want a refusal, got {w.exitCode}: {w.stderr.take 600}"
    if ← System.FilePath.pathExists (h.path name) then
      h.fail s!"{name} with workers on arm64: the refused build wrote an executable"
    return
  forEach programs fun (name, src, rewritten, expected, receipt) => do
    IO.FS.writeFile (h.path s!"{name}.lean") src
    let w ← h.build [h.path s!"{name}.lean", workers] name
    unless w.stdout.contains receipt do
      h.fail s!"{name} with workers: receipt lacks {receipt}: {w.stdout.take 600}"
    -- A refused build applies the sequential rewrite, as a build without the flag does.
    if receipt.contains "refused" then h.counted s!"{name} with workers" w rewritten
    if w.exitCode != 0 then h.fail s!"{name} with workers: build failed: {w.stderr.take 600}"
    else
      h.printsAs s!"{name} with workers" name expected
      if name == "Plain" then plainOnThreads h src
      if name.startsWith "Startup" then
        -- After a refusal the LLVM text and the receipt are those of a build without the flag; the receipt
        -- only gains fields at its end.
        let plain ← h.build [h.path s!"{name}.lean"] s!"{name}Plain"
        if plain.exitCode != 0 then h.fail s!"{name} without workers: {plain.stderr.take 600}"
        else
          let ll ← IO.FS.readFile (h.path s!"{name}.lnir.ll")
          unless ll.contains "define" && ll == (← IO.FS.readFile (h.path s!"{name}Plain.lnir.ll")) do
            h.fail s!"{name} with workers: LLVM text differs from the build without the flag"
          let receipt := (plain.stdout.trimAscii.toString.dropEnd 1).trimAscii.toString
          unless receipt.length > 2 && w.stdout.startsWith receipt do
            h.fail s!"{name} with workers: receipt differs: {w.stdout.take 600} / {plain.stdout.take 600}"
  for (name, dep, rest, _) in imported do
    if name == "OverPass" then
      h.compile s!"{name}Dep" dep
      h.compile name (s!"import {name}Dep\n" ++ rest)
      let w ← h.build [h.path s!"{name}.lean", workers] name
      unless w.stderr.contains "built sequentially (recognition)" do
        h.fail s!"{name} with workers: {w.stderr.take 600}"
      h.counted s!"{name} with workers" w 0

end LeanNative.Tests.StockCodegen
