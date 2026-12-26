import LeanNative.Backend.LLVMAst

/-!
# The function around an entry

LLVM syntax trees for the functions that take the place of the user's functions. Such a function allocates the result, calls the entry
with the two array objects, and returns the result, or calls the ordinary code if the entry did not run. It has no loop and does not
read or write a slot: the entry does that, and `multiplesOf3_correct` says what it writes. No theorem speaks about the functions here:
they are trusted, with clang and the runtime's allocator.

The result has room for as many slots as the input has. The entry writes its size and its capacity, and the slots, so its memory is not cleared.
-/

namespace Entry.Wrapper

open LeanNative.Backend.LLVMAst LeanNative.Backend.TargetIR

def features : GlobalSym := "lean_native_image_features"
def initName : GlobalSym := "lean_native_image_init"
def mkArray : GlobalSym := "lean_native_rt_mk_empty_array_with_capacity"
def dec : GlobalSym := "lean_native_rt_dec"
def box : GlobalSym := "lean_native_rt_box"

def ptr : LLVMType := .ptr 0
def i64 : LLVMType := .int .i64
def pair : LLVMType := .struct [ptr, i64]
def c (n : Nat) : Operand := .constInt .i64 (BitVec.ofNat 64 n)
def r (n : RegName) : Operand := .reg n

/-- `dst := p + n` bytes. -/
def at_ (dst : RegName) (p n : Operand) : LLVMInstr := .getelementptr dst true (.int .i8) p [(.i64, n)]
/-- A function of the program: its symbol, the symbol of its ordinary code, the entry, and whether it owns its argument. -/
structure Use where
  symbol : String
  ordinary : String
  entry : String
  owned : Bool

def wrapper (u : Use) : LLVMFn where
  name := u.symbol
  retTy := ptr
  params := [{ name := "xs", ty := ptr }]
  blocks := [
    { label := "entry"
      body := [
        .load "word" false i64 (.global features) 8,
        at_ "size_at" (r "xs") (c 8), .load "n" false i64 (r "size_at") 8,
        .call (some "cap") ptr box [(i64, r "n")], .call (some "out") ptr mkArray [(ptr, r "cap")],
        .shl "bytes" .none .i64 (r "n") (c 3), .add "room" .none .i64 (r "bytes") (c 16),
        .call (some "answer") pair u.entry
          [(ptr, r "xs"), (i64, r "bytes"), (ptr, r "out"), (i64, r "room"), (i64, r "word")],
        .extractvalue "status" pair (r "answer") [1], .icmp "ran" .eq i64 (r "status") (c 1)]
      term := .condBr (r "ran") "done" "refused" },
    { label := "done"
      body := if u.owned then [.call none .void dec [(ptr, r "xs")]] else []
      term := .ret (some (ptr, r "out")) },
    { label := "refused"
      body := [.call none .void dec [(ptr, r "out")], .call (some "ordinary") ptr u.ordinary [(ptr, r "xs")]]
      term := .ret (some (ptr, r "ordinary")) }]

/-- Called once at the start of `main`, before any other thread exists. Until then the word is 0, and no entry runs. -/
def init (cpuWord : String) : LLVMFn where
  name := initName
  retTy := .void
  params := []
  blocks := [{ label := "entry", body := [.call (some "word") i64 cpuWord [], .store false i64 (r "word") (.global features) 8]
               term := .ret none }]

def module (cpuWord : String) (us : List Use) : LLVMModule where
  dataLayout := "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
  triple := "x86_64-unknown-linux-gnu"
  globals := [{ name := features, ty := i64, linkage := .internal, align := 8 }]
  externs := [{ name := cpuWord, retTy := i64, paramTys := [] }, { name := mkArray, retTy := ptr, paramTys := [ptr] },
      { name := dec, retTy := .void, paramTys := [ptr] }, { name := box, retTy := ptr, paramTys := [i64] }] ++
    (us.map (·.entry)).eraseDups.map (fun e => { name := e, retTy := pair, paramTys := [ptr, i64, ptr, i64, i64] }) ++
    us.map fun u => { name := u.ordinary, retTy := ptr, paramTys := [ptr] }
  fns := init cpuWord :: us.map wrapper

def text (cpuWord : String) (us : List Use) : String := PP.ppModule (module cpuWord us) ++ "\n"

end Entry.Wrapper
