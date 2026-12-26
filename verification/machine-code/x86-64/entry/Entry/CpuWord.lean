import Entry.Stub

/-!
# The instructions that make the feature word

A function without arguments that returns the feature word in RAX: the rule `wordOf` of `Feature.lean`, from CPUID and XGETBV. It uses
no stack; RBX, which CPUID writes, is kept in R9. Each instruction comes with the fact that its bytes decode to it.
`cpuWord_true` (`CpuWordProof.lean`): the word that these bytes return is true. That it is all of `wordOf`, with no feature left
out, is tested (`test/buildexe/word.py`), not proved.
-/

namespace Entry

open X86 X86.User X86.Insn X86Lower Kernels

def cpuid (leaf : U64) : Items := movI .rax leaf ++ (movI .rcx 0 ++ [plain (.system .cpuid)])

/-- R8 gets the bits of `m` from `g` shifted right by `k`. RAX is scratch. -/
def pickBits (g : Gpr) (k : Nat) (m : U64) : Items :=
  [plain (mov32 .rax g), plain (sh .shr .rax (.imm (BitVec.ofNat 8 k))), plain (alu .and .rax (.i m)), plain (alu .or .r8 (.r .rax))]

/-- `rest`, or nothing if `c` holds. -/
def unlessCond (c : Insn.Cond) (rest : Items) : Items := branch c (size rest) :: rest

/-- Leaf 7, EBX: bits 16, 17 and 31 are AVX512F, AVX512DQ and AVX512VL. -/
def leaf7 : Items := cpuid 7 ++ (pickBits .rbx 13 24 ++ pickBits .rbx 26 32)

/-- XCR0 has the five states of `Feature.lean`, then `leaf7`. -/
def saved : Items :=
  movI .rcx 0 ++ (enc [.xsave] (.state .xgetbv) :: plain (alu .and .rax (.i 0xe6)) :: plain (cmpR .rax (.i 0xe6)) ::
    unlessCond .notEqual leaf7)

/-- Leaf 1: EDX has SSE2 at 26 and CMOV at 15, ECX has POPCNT at 23 and OSXSAVE at 27. R10 is the last leaf. -/
def leaf1 : Items :=
  cpuid 1 ++ [plain (mov32 .r11 .rcx)] ++ pickBits .rdx 26 1 ++ pickBits .rdx 14 2 ++ pickBits .r11 21 4 ++
    (plain (cmpR .r10 (.i 7)) :: unlessCond .below
      (plain (alu .and .r11 (.i 0x8000000)) :: plain (cmpR .r11 (.i 0)) :: unlessCond .equal saved))

def cpuWord : Items :=
  plain (movRR .r9 .rbx) :: (movI .r8 0 ++ (cpuid 0 ++ (plain (mov32 .r10 .rax) :: plain (cmpR .r10 (.i 1)) ::
    (unlessCond .below leaf1 ++ [plain (movRR .rax .r8), plain (movRR .rbx .r9), retItem]))))

/-- The bytes, if every instruction has some. -/
def cpuWordBytes : Option (List Byte) :=
  if cpuWord.all (fun i => !i.bytes.isEmpty) then some (cpuWord.flatMap (·.bytes)) else none

end Entry
