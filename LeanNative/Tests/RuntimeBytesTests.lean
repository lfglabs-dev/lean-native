import LeanNative.Driver.BuildExe

/-!
# The runtime reads and writes the scalar bytes of a cell as bytes

C lets a compiler assume that a store of a `uint64_t` does not change what a load of a `uint32_t` reads. In the memory
model of the LLVM text (`ByteMem`) a load sees every store to its bytes. `runtimeBitcodeArgs` therefore switches the
assumption off. Here a cell has two fields of 32 bits. The first one, at offset 0, is read before and after a store of 64 bits
at offset 0 through another pointer to the same cell.
With the arguments of the driver the second load sees the store. Without the option clang reuses the first load.
-/

namespace LeanNative.Tests.RuntimeBytes
open LeanNative.Driver LeanNative.Driver.BuildExe

/-- `overlap a b x`: the low half of the scalar bytes of `a` before and after `x` is stored in those of `b`, subtracted. -/
def module : String :=
"declare i32 @lean_native_rt_ctor_get_uint32(ptr, i32)
declare void @lean_native_rt_ctor_set_uint64(ptr, i32, i64)
define i32 @overlap(ptr %a, ptr %b, i64 %x) {
  %first = call i32 @lean_native_rt_ctor_get_uint32(ptr %a, i32 0)
  call void @lean_native_rt_ctor_set_uint64(ptr %b, i32 0, i64 %x)
  %second = call i32 @lean_native_rt_ctor_get_uint32(ptr %a, i32 0)
  %d = sub i32 %second, %first
  ret i32 %d
}
"

def caller : String :=
"#include <lean/lean.h>
#include <stdio.h>
unsigned overlap(lean_object *a, lean_object *b, uint64_t x);
int main(void) {
  lean_object *o = lean_alloc_ctor(0, 0, 8);
  lean_ctor_set_uint32(o, 0, 1);
  lean_ctor_set_uint32(o, 4, 0);
  printf(\"%u\\n\", overlap(o, o, 7));
  return 0;
}
"

def option : String := "-fno-strict-aliasing"

#guard (runtimeBitcodeArgs "-O3").contains option

run_cmd Lean.Elab.Command.liftTermElabM do
  let sysroot ← resolveLeanSysroot
  let clang ← resolveClangBin sysroot
  let builtin := sysroot / "include" / "clang"
  let flags := #["-DNDEBUG", "-I", (sysroot / "include").toString] ++
    if clang == (sysroot / "bin" / "clang").toString && (← builtin.pathExists) then #["-isystem", builtin.toString] else #[]
  let runtime ← resolveRuntimeCPath
  IO.FS.withTempDir fun dir => do
    let path (f : String) := (dir / f).toString
    IO.FS.writeFile (path "overlap.ll") module
    IO.FS.writeFile (path "caller.c") caller
    discard <| runCheckedCmd clang (#["-c", "-O3"] ++ flags ++ #[path "caller.c", "-o", path "caller.o"])
    let run (name : String) : IO String := do
      discard <| linkWithLeanRuntime sysroot clang LeanNative.IR.TargetArch.hostDefault true
        #[path s!"{name}.o", path "caller.o", "-o", path name]
      runCheckedCmd (path name) #[]
    discard <| compileGenerated clang "-O3" runtime #[] flags #[] dir (path "overlap.ll") (path "bytes.o")
    let out ← run "bytes"
    unless out.trimAscii == "6" do throwError "the second load gives {out.trimAscii} more than the first, not 6"
    -- The same commands without the option: the test would notice its loss.
    discard <| runCheckedCmd clang ((runtimeBitcodeArgs "-O3").filter (· != option) ++ flags ++
      #[runtime.toString, "-o", path "typed.bc"])
    discard <| compileWithRuntime clang "-O3" #[] dir (path "overlap.ll") (path "typed.bc") (path "typed.o")
    let out ← run "typed"
    unless out.trimAscii == "0" do throwError "without {option} the difference is {out.trimAscii}, not 0"

end LeanNative.Tests.RuntimeBytes
