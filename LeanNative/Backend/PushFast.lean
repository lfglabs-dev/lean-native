import LeanNative.Backend.LLVMAst

/-!
# The fast path of push

`Array.push` and `ByteArray.push` are calls into the prebuilt Lean runtime, which the linker cannot inline.
If the array is exclusive and has room, the runtime only stores the element and adds one to the size. `pushFast`
adds a function to the module that tests this and does it, and makes the calls go to that function; in all other
cases it calls the runtime as before.

The offsets are those of `lean_array_object` and `lean_sarray_object` in `lean.h`: `m_rc` at 0, `m_size` at 8,
`m_capacity` at 16, the elements from 24. Only pushes to these two objects are in `kinds`. A string has its
length at 24, and the elements of a `FloatArray` are not one byte: they keep the call.

`Proofs/PushFastProofs.lean`: the new module does what the old one does, and the function does `arrayCowPush`.
-/

namespace LeanNative.Backend.PushFast

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-- A push of the runtime: its symbol, that of the function with the fast path, the type of an element and its size. -/
structure Kind where
  shim : GlobalSym
  fast : GlobalSym
  elem : LLVMType
  size : Nat

def arrayPush : Kind := ⟨"lean_native_rt_array_push", "lean_native_rt_array_push_fast", .ptr 0, 8⟩
def bytePush : Kind := ⟨"lean_native_rt_byte_array_push", "lean_native_rt_byte_array_push_fast", .int .i8, 1⟩
def kinds : List Kind := [arrayPush, bytePush]

/-- `r` is the address `n` bytes after `p`. -/
def field (r p : RegName) (n : Nat) : LLVMInstr :=
  .getelementptr r false (.int .i8) (.reg p) [(.i64, .constInt .i64 (BitVec.ofNat 64 n))]

def entryBlock : LLVMBlock where
  label := "entry"
  body := [.load "rc" false (.int .i32) (.reg "a") 4,
    .icmp "own" .eq (.int .i32) (.reg "rc") (.constInt .i32 1#32)]
  term := .condBr (.reg "own") "room" "slow"

def roomBlock : LLVMBlock where
  label := "room"
  body := [field "sizep" "a" 8, .load "n" false (.int .i64) (.reg "sizep") 8,
    field "capp" "a" 16, .load "cap" false (.int .i64) (.reg "capp") 8,
    .icmp "fits" .ult (.int .i64) (.reg "n") (.reg "cap")]
  term := .condBr (.reg "fits") "fast" "slow"

def fastBlock (k : Kind) : LLVMBlock where
  label := "fast"
  body := [field "data" "a" 24, .getelementptr "slot" false k.elem (.reg "data") [(.i64, .reg "n")],
    .store false k.elem (.reg "v") (.reg "slot") k.size,
    .add "n1" .none .i64 (.reg "n") (.constInt .i64 1#64),
    .store false (.int .i64) (.reg "n1") (.reg "sizep") 8]
  term := .ret (some (.ptr 0, .reg "a"))

def slowBlock (k : Kind) : LLVMBlock where
  label := "slow"
  body := [.call (some "r") (.ptr 0) k.shim [(.ptr 0, .reg "a"), (k.elem, .reg "v")]]
  term := .ret (some (.ptr 0, .reg "r"))

/-- Push with the fast path. -/
def fastFn (k : Kind) : LLVMFn where
  name := k.fast
  retTy := .ptr 0
  params := [{ name := "a", ty := .ptr 0 }, { name := "v", ty := k.elem }]
  blocks := [entryBlock, roomBlock, fastBlock k, slowBlock k]

/-- A call of the runtime's push, with the types it has there. -/
def hits (k : Kind) : LLVMInstr → Bool
  | .call _ ty g args cc _ _ => g == k.shim && ty == .ptr 0 && args.map (·.1) == [.ptr 0, k.elem] && cc == .ccc
  | _ => false

def redirect (ks : List Kind) (i : LLVMInstr) : LLVMInstr :=
  match ks.find? (hits · i), i with
  | some k, .call dst ty _ args cc re ae => .call dst ty k.fast args cc re ae
  | _, _ => i

def redirectBlock (ks : List Kind) (b : LLVMBlock) : LLVMBlock := { b with body := b.body.map (redirect ks) }

def redirectFn (ks : List Kind) (f : LLVMFn) : LLVMFn := { f with blocks := f.blocks.map (redirectBlock ks) }

def anyInstr (m : LLVMModule) (p : LLVMInstr → Bool) : Bool := m.fns.any (·.blocks.any (·.body.any p))

def calls (g : GlobalSym) : LLVMInstr → Bool
  | .call _ _ h .. => h == g
  | _ => false

/-- The module does not define the runtime's push, and does not know the new name. -/
def free (m : LLVMModule) (k : Kind) : Bool :=
  m.fns.all (fun f => f.name != k.shim && f.name != k.fast) && m.externs.all (·.name != k.fast) &&
    m.globals.all (·.name != k.fast) && !anyInstr m (calls k.fast)

/-- The pushes that `m` calls and that can be replaced. -/
def used (m : LLVMModule) : List Kind := kinds.filter fun k => anyInstr m (hits k) && free m k

/-- The calls of push in `m` go through the fast path. Without such calls the module stays as it is. -/
def pushFast (m : LLVMModule) : LLVMModule :=
  match used m with
  | [] => m
  | ks => { m with fns := m.fns.map (redirectFn ks) ++ ks.map fastFn }

end LeanNative.Backend.PushFast
