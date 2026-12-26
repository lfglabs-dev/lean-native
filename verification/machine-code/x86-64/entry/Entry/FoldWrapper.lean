import Entry.Wrapper

/-!
# From a Lean array to the registers of an entry that gives a word

As in `Wrapper.lean`, and trusted as that. Here nothing is copied: the entry reads the boxed elements in the array itself, and the result
is a word. Its upper bits are cut off, for the theorem speaks of the lower ones only.
-/

namespace Entry.FoldWrapper

open LeanNative.Backend.LLVMAst LeanNative.Backend.TargetIR Entry.Wrapper

/-- `bits`: the size of the result. -/
structure Use extends Wrapper.Use where
  bits : IntWidth

/-- When an entry is called: for at least `size` elements, on a CPU with the features of `mask`. Without them the entry would refuse, but
only after the elements are unpacked for it. -/
structure Least where
  size : Nat
  mask : BitVec 64

/-- `f` with the ordinary code `ordinary` where the way to the entry is not worth it. This says only when the entry is not called. -/
def atLeast (least : Least) (ordinary : String) (f : LLVMFn) : LLVMFn :=
  { f with blocks := [
    { label := "start"
      body := [at_ "first_size_at" (r "xs") (c 8), .load "first_size" false i64 (r "first_size_at") 8,
        .icmp "few" .ult i64 (r "first_size") (c least.size)]
      term := .condBr (r "few") "small" "able" },
    { label := "able"
      body := [.load "first_word" false i64 (.global features) 8, .and_ "needed" .i64 (r "first_word") (.constInt .i64 least.mask),
        .icmp "all" .eq i64 (r "needed") (.constInt .i64 least.mask)]
      term := .condBr (r "all") "entry" "small" },
    { label := "small"
      body := [.call (some "small_result") f.retTy ordinary [(ptr, r "xs")]]
      term := .ret (some (f.retTy, r "small_result")) }] ++ f.blocks }

def words : LLVMType := .struct [i64, i64]

/-- The C compiler lets the caller of a function with a small result rely on the zeros above it. -/
def ext (w : IntWidth) : Option ParamAttr := if w matches .i8 | .i16 then some .zeroext else none

def wrapper (u : Use) : LLVMFn where
  name := u.symbol
  retTy := .int u.bits
  retExtAttr := ext u.bits
  params := [{ name := "xs", ty := ptr }]
  blocks := [
    { label := "entry"
      body := [
        .load "word" false i64 (.global features) 8,
        at_ "size_at" (r "xs") (c 8), .load "n" false i64 (r "size_at") 8,
        at_ "elems" (r "xs") (c 24), .shl "bytes" .none .i64 (r "n") (c 3),
        .call (some "answer") words u.entry [(ptr, r "elems"), (i64, r "bytes"), (i64, r "word")],
        .extractvalue "status" words (r "answer") [1], .icmp "ran" .eq i64 (r "status") (c 1)]
      term := .condBr (r "ran") "done" "refused" },
    { label := "done"
      body := [.extractvalue "wide" words (r "answer") [0]] ++
        (if u.bits matches .i64 then [] else [.trunc "sum" .i64 (r "wide") u.bits]) ++
        if u.owned then [.call none .void dec [(ptr, r "xs")]] else []
      term := .ret (some (.int u.bits, r (if u.bits matches .i64 then "wide" else "sum"))) },
    { label := "refused"
      body := [.call (some "ordinary") (.int u.bits) u.ordinary [(ptr, r "xs")]]
      term := .ret (some (.int u.bits, r "ordinary")) }]

/-- The functions that give an array, and those that give a word. `least`: when an entry is called. -/
def module (cpuWord : String) (least : String → Least) (us : List Wrapper.Use) (fs : List Use) : LLVMModule :=
  let m := Wrapper.module cpuWord us
  { m with
    externs := m.externs ++ (fs.map (·.entry)).eraseDups.map (fun e => { name := e, retTy := words, paramTys := [ptr, i64, i64] }) ++
      fs.map fun u => { name := u.ordinary, retTy := .int u.bits, paramTys := [ptr] }
    fns := init cpuWord :: us.map (fun u => atLeast (least u.entry) u.ordinary (Wrapper.wrapper u)) ++
      fs.map fun u => atLeast (least u.entry) u.ordinary (wrapper u) }

def text (cpuWord : String) (least : String → Least) (us : List Wrapper.Use) (fs : List Use) : String := PP.ppModule (module cpuWord least us fs) ++ "\n"

end Entry.FoldWrapper
