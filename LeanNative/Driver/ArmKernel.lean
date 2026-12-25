import ArmLower.Own
import Image.Check
import Image.Object
import LeanNative.Backend.LLVMAst
import LeanNative.Roadmap.Loop.SSA

/-!
# Our own ARM64 bytes for a kernel (prototype)

`filter?` runs the proved compiler `compileOn` on the two programs of `CompactK4.lean`. A `Filter` cannot be made without
the proofs that its bytes come from this compiler and that the guard of the wrapper implies the bounds of the kernel.

The program gets the bytes as an object file. The kernel's own symbol is a small function that asks the system for SVE
and jumps to one of the two (`dispatcher`). `check` looks at the finished executable.

Not proved: the function `dispatcher` and the two machine-code calls in it, which clang translates, and that the wrapper,
which clang translates too, meets `ArmLower.Before` at the call.
-/

namespace LeanNative.ArmKernel

open LeanNative.Backend LeanNative.Backend.LLVMAst LeanNative.Loop
open LeanNative.Loop.Compact

/-- Bytes of the proved compiler. -/
structure Code (k : K) where
  bytes : List (BitVec 8)
  compiled : ArmLower.compileOn k = some bytes

def Code.of? (k : K) : Option (Code k) :=
  match h : ArmLower.compileOn k with
  | some bytes => some ⟨bytes, h⟩
  | none => none

def Code.array {k : K} (c : Code k) : ByteArray := ⟨(c.bytes.map UInt8.ofBitVec).toArray⟩

/-- The guard of the wrapper around the kernel `kn` implies the bounds of `k`, on every buffer that the wrapper makes. -/
def Guarded (kn : String) (k : K) : Prop :=
  ∀ (name old : String) (owned : Bool) (a : ByteArray), a.size < 2 ^ 64 →
    (compactDesc kn name old owned).hit [.bytes a] = true →
    ∀ b : ByteArray, b.size = 16 + ((compactDesc kn name old owned).size [.bytes a]).toNat →
      (k.runOn [.bytes a] b).ok = true

/-- Everything for a filter with the test `p`, called by the wrapper under the name `name`. -/
structure Filter where
  p : Pred
  name : String
  /-- For processors with SVE. -/
  sve : Code (compactArmK name p)
  /-- For all ARM64 processors: word instructions only. -/
  base : Code (compactWordK name p)
  sveGuard : Guarded name (compactArmK name p)
  baseGuard : Guarded name (compactWordK name p)
  /-- What the programs compute. With `ArmLower.filter_bytes`: what the bytes do. -/
  sveFilters : Filters p (compactArmK name p)
  baseFilters : Filters p (compactWordK name p)

/-- `none`: the compiler refuses one of the programs. -/
def filter? (name : String) (p : Pred) : Option Filter := do
  let sve ← Code.of? (compactArmK name p)
  let base ← Code.of? (compactWordK name p)
  if h : ((compactArmK name p).body.inputsOnly = true ∧ (compactArmK name p).body.allocs = false) ∧
      ((compactWordK name p).body.inputsOnly = true ∧ (compactWordK name p).body.allocs = false) then
    let f := arm_filters p name h.1.1 h.1.2
    let g := word_filters p name h.2.1 h.2.2
    some { p, name, sve, base, sveFilters := f, baseFilters := g
           sveGuard := fun n o w _ hs hh => (f.guarded name n o w hs hh).2
           baseGuard := fun n o w _ hs hh => (g.guarded name n o w hs hh).2 }
  else none

def Filter.sveName (f : Filter) : String := f.name ++ "_sve"
def Filter.baseName (f : Filter) : String := f.name ++ "_a64"

/-- The names that the module must not have. -/
def Filter.names (f : Filter) : List String := [f.name, f.sveName, f.baseName]

/-- The object with the bytes. -/
def object (fs : List Filter) : ByteArray :=
  Image.object .aarch64 (fs.flatMap fun f =>
    [{ name := f.sveName, bytes := f.sve.array }, { name := f.baseName, bytes := f.base.array }])

/-- `f` calls the bytes with SVE if bit 22 of `AT_HWCAP` is set, else the others. Same arguments. -/
def Filter.dispatch (f : Filter) : LLVMFn :=
  let k := lower (compactArmK f.name f.p)
  let args := k.params.map fun p => (p.ty, Operand.reg p.name)
  let go (label callee : String) : LLVMBlock :=
    { label, body := [.call (some (label ++ "_r")) k.retTy callee args], term := .ret (some (k.retTy, .reg (label ++ "_r"))) }
  { k with blocks := [
      { label := "ask"
        body := [.call (some "hwcap") (.int .i64) "getauxval" [(.int .i64, .constInt .i64 16)],
          .and_ "bit" .i64 (.reg "hwcap") (.constInt .i64 (1 <<< 22)),
          .icmp "sve" .ne (.int .i64) (.reg "bit") (.constInt .i64 0)]
        term := .condBr (.reg "sve") "with" "without" },
      go "with" f.sveName, go "without" f.baseName] }

/-- The module with these functions; `none` if a function is not in SSA form. -/
def dispatcher (arch : IR.TargetArch) (fs : List Filter) : Option String := do
  let fns := fs.map (·.dispatch)
  guard (fns.all ssaCheck)
  let externs := fs.flatMap fun f => [f.sveName, f.baseName].map fun n =>
    { name := n, retTy := f.dispatch.retTy, paramTys := f.dispatch.params.map (·.ty) : LLVMExtern }
  return PP.ppModule { triple := arch.triple, externs := ⟨"getauxval", .int .i64, [.int .i64], none, []⟩ :: externs, fns }

/-- The module with a declaration in the place of each kernel. -/
def declared (fs : List Filter) (M : LLVMModule) : LLVMModule :=
  let (out, fns) := M.fns.partition fun g => fs.any (·.name == g.name)
  { M with fns, externs := M.externs ++ out.map fun g => ⟨g.name, g.retTy, g.params.map (·.ty), g.retExtAttr, []⟩ }

/-- Flags for the linker that the checker needs: no other segment maps the file pages of the kernel. -/
def linkFlags : Array String := #["-Wl,-z,separate-loadable-segments"]

/-- Does the finished executable hold the bytes, unchangeable, and does the dispatcher call them? `Image/Proof.lean` says
what acceptance means. The answer is a line for each kernel. -/
def check (fs : List Filter) (program dispatcher : ByteArray) : Except String (List String) :=
  (fs.flatMap fun f => [(f.sveName, f.sve.array), (f.baseName, f.base.array)]).mapM fun (n, c) =>
    match Image.check program n.toUTF8 c [dispatcher] with
    | .ok r => .ok s!"{n}: {c.size} bytes at {r.addr}, calls at {r.sites}"
    | .error e => .error s!"{n}: {e}"

/-- The error after a refusal starts with this. The build ends; it does not try again without the kernel. -/
def refused : String := "[arm64] the finished executable was refused and deleted:"

/-- For tests: the program with one changed bit, in the middle of the first kernel. -/
def mutant (fs : List Filter) (program : ByteArray) : ByteArray := Id.run do
  let some f := fs.head? | return program
  let c := f.sve.array
  let some at_ := (List.range (program.size - c.size)).find? (Image.sameBytes program · c) | return program
  let i := at_ + c.size / 2
  return program.set! i (program.get! i ^^^ 1)

end LeanNative.ArmKernel
