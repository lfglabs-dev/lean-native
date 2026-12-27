import LeanNative.Transform.Replace.CpuReader
import LeanNative.Backend.LLVMAst.Eval
import LeanNative.Backend.LLVMAst.Parse

/-! # Runs of `cpuReader` in the evaluator

A function that calls the reader once for each number of a list, in one run, so the variables keep their values. It gives the last
answer, or how often the CPU was asked. -/

namespace LeanNative.Replace.CpuReaderTest

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Replace

def r : CpuReader := { reader := "read", ask := "ask" }

private abbrev i64 : LLVMType := .int .i64
private def lit (n : Nat) : Operand := .constInt .i64 (BitVec.ofNat 64 n)

/-- Calls the reader with each number and gives its last answer. -/
def calls (ns : List Nat) : LLVMFn where
  name := "calls"
  retTy := i64
  params := []
  blocks := [{ label := "entry"
               body := ns.map fun n => .call (some "last") i64 r.reader [(i64, lit n)]
               term := .ret (some (i64, .reg "last")) }]

def program (ns : List Nat) : LLVMModule :=
  r.addTo { externs := [{ name := r.reader, retTy := i64, paramTys := [i64] }], fns := [calls ns] }

/-- The machine code answers `w`. -/
def answers (w : Nat) (name : GlobalSym) (args : List LLVMVal) (mem : ByteMem) : Option ExtResult :=
  if name == r.ask && args.isEmpty then some { dst := some (.bits .i64 (BitVec.ofNat 64 w)), mem } else none

def last (ns : List Nat) (w : Nat) : ExecOutcome := execFn (program ns) (calls ns) [] 100 (answers w)
def word (w : Nat) : ExecOutcome := .returned (some (.bits .i64 (BitVec.ofNat 64 w)))

-- below the limit nobody asks: with an oracle that knows no function the run would stop
#guard execFn (program [511]) (calls [511]) [] 100 == word 0
#guard execFn (program [512]) (calls [512]) [] 100 != word 0
#guard last [511] 27 == word 0
#guard last [512] 27 == word 27
#guard last [1003] 27 == word 27
-- the sizes add up over the calls
#guard last [500, 11] 27 == word 0
#guard last [500, 11, 1] 27 == word 27
#guard last (List.replicate 31 16) 27 == word 0
#guard last (List.replicate 32 16) 27 == word 27
-- a kept word is given to small arrays too; the answer 0 is not kept, and the next large array asks again
#guard last [512, 0] 27 == word 27
#guard last [512, 0] 0 == word 0
-- all four accesses are atomic, and the text says so
#guard r.fn.blocks.all fun b => b.body.all fun | .load .. | .store .. => false | _ => true
#guard ((PP.ppModule (program [1])).splitOn "load atomic i64, ptr @ask_").length == 3
#guard ((PP.ppModule (program [1])).splitOn "store atomic i64 ").length == 3
#guard ((PP.ppModule (program [1])).splitOn " monotonic, align 8\n").length == 5
-- the text that the driver prints reads back as the same module
#guard parseModule (PP.ppModule (program [1, 2])) == some (program [1, 2])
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

end LeanNative.Replace.CpuReaderTest
