import LeanNative.Tests.StockCodegenPrograms
import LeanNative.Backend.PushFast

/-! The fast path of push: the module that is printed, when it is left out, and a program that must print what stock
Lean's prints. -/
namespace LeanNative.Tests.PushFast
open LeanNative.Backend.LLVMAst LeanNative.Backend.TargetIR LeanNative.Backend.PushFast LeanNative.Tests.StockCodegen

/-- A function that calls `g` with an array and a value of type `ty`. -/
private def caller (g : GlobalSym) (ty : LLVMType) (name : GlobalSym := "f") : LLVMFn where
  name := name
  retTy := .ptr 0
  params := [{ name := "a", ty := .ptr 0 }, { name := "x", ty }]
  blocks := [{ label := "entry", body := [.call (some "r") (.ptr 0) g [(.ptr 0, .reg "a"), (ty, .reg "x")]]
               term := .ret (some (.ptr 0, .reg "r")) }]

private def modOf (fns : List LLVMFn) (g : GlobalSym) (ty : LLVMType) : LLVMModule where
  externs := [{ name := g, retTy := .ptr 0, paramTys := [.ptr 0, ty] }]
  fns := fns

private def arrays : LLVMModule := modOf [caller arrayPush.shim (.ptr 0)] arrayPush.shim (.ptr 0)
private def byteArrays : LLVMModule := modOf [caller bytePush.shim (.int .i8)] bytePush.shim (.int .i8)

-- the call goes to the new function, which is there once, and the text is read back as the same module
example : (pushFast arrays).fns = [caller arrayPush.fast (.ptr 0), fastFn arrayPush] := by decide
example : (pushFast byteArrays).fns = [caller bytePush.fast (.int .i8), fastFn bytePush] := by decide
#guard LeanNative.Backend.LLVMLower.verifyModuleRoundtrip (pushFast arrays) == some (pushFast arrays)
#guard LeanNative.Backend.LLVMLower.verifyModuleRoundtrip (pushFast byteArrays) == some (pushFast byteArrays)
-- a second time there is nothing left to do but the call in the function itself, and that stays
#guard pushFast (pushFast arrays) == pushFast arrays

/-- Nothing changes. -/
private def kept (m : LLVMModule) : Bool := pushFast m == m

#guard kept {}
-- pushes to objects of another layout
#guard kept (modOf [caller "lean_native_rt_string_push" (.int .i32)] "lean_native_rt_string_push" (.int .i32))
#guard kept (modOf [caller "lean_native_rt_float_array_push" (.float .f64)] "lean_native_rt_float_array_push" (.float .f64))
-- an element of another type
#guard kept (modOf [caller bytePush.shim (.int .i32)] bytePush.shim (.int .i32))
-- the module knows one of the names already
#guard kept { arrays with fns := arrays.fns ++ [caller "g" (.ptr 0) arrayPush.fast] }
#guard kept { arrays with fns := arrays.fns ++ [caller "g" (.ptr 0) arrayPush.shim] }
#guard kept { arrays with fns := arrays.fns ++ [caller arrayPush.fast (.ptr 0) "g"] }
#guard kept { arrays with externs := arrays.externs ++ [{ name := arrayPush.fast, retTy := .ptr 0, paramTys := [] }] }
#guard kept { arrays with globals := [{ name := arrayPush.fast, ty := .ptr 0 }] }

/-- Pushes to arrays that are empty, shared, full or have room, with 0, 1, 4, 15, 16 and 17 elements. -/
def program := "@[noinline] def fill (n : Nat) (a : Array Nat) : Array Nat := Id.run do
  let mut a := a
  for i in [0:n] do a := a.push (i * i)
  return a

@[noinline] def bytes (n : Nat) (a : ByteArray) : ByteArray := Id.run do
  let mut a := a
  for i in [0:n] do a := a.push (i * 37 + 250).toUInt8
  return a

@[noinline] def big (n : Nat) (a : Array Nat) : Array Nat := Id.run do
  let mut a := a
  for i in [0:n] do a := a.push (2 ^ 70 + i)
  return a

/-- Both the old and the new array stay in use. -/
@[noinline] def both (a : Array Nat) (x : Nat) : Array Nat × Array Nat := (a, a.push x)
@[noinline] def bothB (a : ByteArray) (x : UInt8) : ByteArray × ByteArray := (a, a.push x)

/-- The array is pushed into another one, which is pushed into again. -/
@[noinline] def nest (n : Nat) : Array (Array Nat) := Id.run do
  let mut r := #[]
  let mut a := #[]
  for i in [0:n] do
    a := a.push i
    r := r.push a
  return r

@[noinline] def self (a : Array (Array Nat)) : Array (Array Nat) := match a[0]? with
  | some b => (a.push b).push (b.push 7)
  | none => a

@[noinline] def words (n : Nat) (a : Array UInt64) : Array UInt64 := Id.run do
  let mut a := a
  for i in [0:n] do a := a.push (i.toUInt64 * 0x9E3779B97F4A7C15)
  return a

@[noinline] def text (n : Nat) (s : String) : String := Id.run do
  let mut s := s
  for i in [0:n] do s := s.push (Char.ofNat (0x3b1 + i))
  return s

@[noinline] def floats (n : Nat) (s : FloatArray) : FloatArray := Id.run do
  let mut s := s
  for i in [0:n] do s := s.push (i.toFloat / 3)
  return s

def main : IO Unit := do
  for n in [0, 1, 4, 15, 16, 17] do
    IO.println s!\"{n} {fill n #[]} {(bytes n .empty).toList}\"
    for c in [0, 1, n, n + 1] do
      IO.println s!\"{c} {(fill n (Array.mkEmpty c)).size} {(bytes n (ByteArray.emptyWithCapacity c)).hash}\"
    let a := fill n (Array.mkEmpty (n + 3))
    let (x, y) := both a 5
    let (z, w) := both x 6
    IO.println s!\"{x} {y} {z} {w} {fill 2 a} {fill 3 a} {a}\"
    let b := bytes n (ByteArray.emptyWithCapacity (n + 3))
    let (x, y) := bothB b 5
    let (z, w) := bothB x 255
    IO.println s!\"{x.toList} {y.toList} {z.toList} {w.toList} {(bytes 2 b).toList} {b.toList}\"
    IO.println s!\"{big (min n 5) #[1]} {nest (min n 6)} {self (nest n) |>.size} {self (nest (min n 3))}\"
    IO.println s!\"{words n #[]} {text n \"é\"} {floats n .empty}\"
  let t := #[1, 2, 3]
  let r := (List.range 4).map fun i => Task.spawn fun _ => (fill i t).push 9
  for x in r do IO.println s!\"{x.get} {t}\"
"

/-- What `fastFn` takes from `lean.h`: where the fields are, their sizes, and what it means to be exclusive. -/
def layout := "#include <lean/lean.h>
#define AT(t, f, n, s) _Static_assert(offsetof(t, f) == n && sizeof(((t *)0)->f) == s, #t \" \" #f)
AT(lean_object, m_rc, 0, 4);
AT(lean_array_object, m_size, 8, 8); AT(lean_array_object, m_capacity, 16, 8);
AT(lean_sarray_object, m_size, 8, 8); AT(lean_sarray_object, m_capacity, 16, 8);
_Static_assert(offsetof(lean_array_object, m_data) == 24 && sizeof(lean_object *) == 8, \"array data\");
_Static_assert(offsetof(lean_sarray_object, m_data) == 24, \"sarray data\");
int exclusive(lean_object *o) { return lean_is_exclusive(o) == (o->m_rc == 1); }
"

run_cmd withHarness fun h => do
  IO.FS.writeFile (h.path "layout.c") layout
  let root := (← LeanNative.Driver.BuildExe.resolveLeanSysroot).toString
  let r ← IO.Process.output { cmd := s!"{root}/bin/clang", args := #["-O2", "-S", "-emit-llvm", "-I", s!"{root}/include",
    "-isystem", s!"{root}/include/clang", "-o", h.path "layout.ll", h.path "layout.c"] }
  if r.exitCode != 0 then throw <| IO.userError s!"the layout of lean.h: {r.stderr}"
  unless ((← IO.FS.readFile (h.path "layout.ll")).splitOn "ret i32 1").length == 2 do h.fail "lean_is_exclusive is another test"
  IO.FS.writeFile (h.path "Push.lean") program
  let stock ← IO.Process.run { cmd := h.lean, args := #["--run", h.path "Push.lean"] }
  let r ← h.build [h.path "Push.lean", "--no-kernel"] "Push" (dataflow := false)
  if r.exitCode.toNat != 0 then throw <| IO.userError s!"Push: {r.stderr}"
  h.printsAs "Push" "Push" stock
  let text ← IO.FS.readFile (h.path "Push.lnir.ll")
  for k in kinds do
    unless (text.splitOn s!"ptr @{k.fast}(ptr %a, ").length == 2 do h.fail s!"Push: no {k.fast}"

end LeanNative.Tests.PushFast
