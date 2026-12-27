import LeanNative.Backend.LLVMAst.Parse

/-! # What the reader of the LLVM text takes as an atomic access -/

namespace LeanNative.Proofs.LLVMAst.AtomicReadTest

open LeanNative.Backend.LLVMAst

-- clang refuses an atomic access without an alignment, with one that is no power of two, or with one above 2^32, and so does the reader
private def read (align : String) : Bool :=
  (Parse.parseInstr ("%x = load atomic i64, ptr %p monotonic" ++ align ++ "\n").toList).isSome &&
    (Parse.parseInstr ("store atomic i64 0, ptr %p monotonic" ++ align ++ "\n").toList).isSome
private def refused (align : String) : Bool :=
  (Parse.parseInstr ("%x = load atomic i64, ptr %p monotonic" ++ align ++ "\n").toList).isNone &&
    (Parse.parseInstr ("store atomic i64 0, ptr %p monotonic" ++ align ++ "\n").toList).isNone
#guard read ", align 8" && read ", align 4294967296"
#guard refused "" && refused ", align 0" && refused ", align 3" && refused ", align 8589934592"
-- clang's address spaces end below 2^24
#guard (Parse.parseInstr "%x = load atomic i64, ptr addrspace(16777215) null monotonic, align 8\n".toList).isSome
#guard ["%x = load atomic i64, ptr addrspace(16777216) null", "store atomic i64 0, ptr addrspace(16777216) null"].all
  fun s => (Parse.parseInstr (s ++ " monotonic, align 8\n").toList).isNone
-- there is no atomic access of one bit; `null` and the address of a variable are no integers; `zeroinitializer` is never printed for one
#guard ["%x = load atomic i1, ptr %p", "store atomic i1 0, ptr %p", "store atomic i64 null, ptr %p", "store atomic i64 zeroinitializer, ptr %p",
    "store atomic i64 @g, ptr %p"].all
  fun s => (Parse.parseInstr (s ++ " monotonic, align 8\n").toList).isNone

end LeanNative.Proofs.LLVMAst.AtomicReadTest
