import LeanNative.Backend.LLVMAst

/-!
# From a Lean array to the registers of an entry

LLVM syntax trees for the functions that take the place of the user's functions. No theorem speaks about them: they are trusted, with
clang and the runtime's allocator. An `Array UInt32` has its size at byte 8 and its elements from byte 24, each a word of 8 bytes
that holds `2 * v + 1`.

The result is allocated with room for one element more than the input has. Its data first holds the input as 32-bit words, then the
buffer of the entry, 4 bytes for each element and 8 for the count; so nothing else is allocated. The words of the buffer are
then boxed in place, from the first to the last: element `i` ends at byte `8 * i + 8`, and word `i + 1` begins at `4 * n + 4 * i + 4`.
The input is only read.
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
/-- `dst := p + size * i` bytes. -/
def nth (dst : RegName) (w : IntWidth) (p i : Operand) : LLVMInstr := .getelementptr dst true (.int w) p [(.i64, i)]

/-- `for i in [0:n] do body`, then `next`; `n` is not 0. -/
def loop (label from_ next : BlockLabel) (i : RegName) (n : Operand) (body : List LLVMInstr) : LLVMBlock where
  label := label
  phis := [{ dst := i, ty := i64, incomings := [(c 0, from_), (r (i ++ "_next"), label)] }]
  body := body ++ [.add (i ++ "_next") .nuw .i64 (r i) (c 1), .icmp (i ++ "_end") .eq i64 (r (i ++ "_next")) n]
  term := .condBr (r (i ++ "_end")) next label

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
        .add "cap" .nuw .i64 (r "n") (c 1), .call (some "boxed_cap") ptr box [(i64, r "cap")],
        .call (some "out") ptr mkArray [(ptr, r "boxed_cap")],
        at_ "elems" (r "xs") (c 24), at_ "data" (r "out") (c 24),
        .icmp "empty" .eq i64 (r "n") (c 0)]
      term := .condBr (r "empty") "run" "unbox" },
    loop "unbox" "entry" "run" "i" (r "n") [
      nth "from" .i64 (r "elems") (r "i"), .load "boxed" false i64 (r "from") 8,
      .lshr "wide" false .i64 (r "boxed") (c 1), .trunc "value" .i64 (r "wide") .i32,
      nth "to" .i32 (r "data") (r "i"), .store false (.int .i32) (r "value") (r "to") 4],
    { label := "run"
      body := [
        .shl "bytes" .none .i64 (r "n") (c 2), at_ "buffer" (r "data") (r "bytes"), .add "room" .none .i64 (r "bytes") (c 8),
        .call (some "answer") pair u.entry
          [(ptr, r "data"), (i64, r "bytes"), (ptr, r "buffer"), (i64, r "room"), (i64, r "word")],
        .extractvalue "status" pair (r "answer") [1], .icmp "ran" .eq i64 (r "status") (c 1)]
      term := .condBr (r "ran") "done" "refused" },
    { label := "done"
      body := [
        at_ "count_at" (r "buffer") (r "bytes"), .load "count" false i64 (r "count_at") 8,
        at_ "out_size" (r "out") (c 8), .store false i64 (r "count") (r "out_size") 8, .icmp "none" .eq i64 (r "count") (c 0)]
      term := .condBr (r "none") "finish" "box" },
    loop "box" "done" "finish" "j" (r "count") [
      nth "word_at" .i32 (r "buffer") (r "j"), .load "kept" false (.int .i32) (r "word_at") 4,
      .zext "kept_wide" .i32 (r "kept") .i64, .shl "twice" .none .i64 (r "kept_wide") (c 1), .or_ "tagged" .i64 (r "twice") (c 1),
      nth "place" .i64 (r "data") (r "j"), .store false i64 (r "tagged") (r "place") 8],
    { label := "finish"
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
