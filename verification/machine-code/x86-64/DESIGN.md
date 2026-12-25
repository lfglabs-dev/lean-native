# x86-64 lowering: design

One theorem for every program that `compile` accepts, as for ARM64. `LeanNative/Roadmap/Loop/Mach` gives the part that knows
no CPU; its only change is that the width of a vector register is a parameter (ARM: 128). `lower/X86Lower` adds x86-64.

    K --comp--> Code VR --assign ρ--> Code Nat --emit--> List Item --flatten--> bytes
      comp_runs         assign_runs            emit_reaches        check

**Item.** An `Item` is an instruction of the model, the CPU features it needs, its bytes, and a proof that the bytes are what
the model's portable encoder gives (or are empty: no encoding, `check` refuses). The search chooses jump lengths and registers.
`check k f bytes` runs `comp`, the register checker and `emit` again and compares the bytes.

**Decoder.** `Instr` of the model has no decidable equality, so `decodeBytes bytes = some i` cannot be evaluated as a test.
Instead `check` compares with `encodePortably`, and the model's proved theorem `encodePortablyDecodes` gives
`decodeBytes ⟨cpu, long64, apx, false⟩ bytes = some i` for every CPU that has the features. The encoder is thus evaluated, but not
trusted: the theorem speaks about the decoder only. Non-canonical encodings of the same instructions are refused.

**Registers.** 12 words: RDI RSI R10 R11 R8 R9 RBX RBP R12 R13 R14 R15 (argument `p` is number `p`; the prologue moves RDX to R10 and
RCX to R11 if they are arguments). RAX, RCX, RDX are scratch inside one operation, so DIV and variable shifts need no constraint in the register
checker. RSP is not used. Callee-saved registers in use are kept in XMM0 to XMM5: no byte of the stack is written. 15 vectors:
ZMM16 to ZMM30; ZMM31 and K1 are scratch. All are EVEX-only, so the upper halves of ZMM0 to ZMM15 stay and no VZEROUPPER is needed.

**Vectors.** A program has one vector length, 128, 256 or 512 bits, which the search takes from its first vector statement
(`Found.len`); `none` means no vectors, and then every vector instruction is refused. Lanes have 32 or 64 bits. All instructions
are AVX-512: a comparison sets K1 and VPMOVM2D or VPMOVM2Q expands it to a mask in a register, as `Mach` wants it; `compress` tests that mask into
K1 again and is one VPCOMPRESS. Needed: AVX512F, AVX512DQ for masks, AVX512VL below 512 bits. `needs k` gives the exact list.

**Two operands, flags.** `d = a op b` is `mov g, a; op g, b; mov d, g` with `g = d` unless `d` is `b`; then `g = RAX`. Flags live
only between a comparison and the conditional move or jump behind it. Division by zero (0 and `a` in `K`) is a jump over DIV.

**Proof.** `Do C is s Q`: from every place where `is` lies, the machine gets from `s` to the end of `is` with `Q`. It is built from
one rule per instruction (`Ex`), which quantifies over the memories that a store interrupted by a page fault leaves. `Sim t s` relates the
registers and flat memory of `Mach` with the machine; flat memory is the content of each readable linear address. Straight
operations give `Do`; `ite` and `loop` follow from it as on ARM. The end is `Vec.Reaches`, hence `Vec.Halts.total`: every fair run of
the model, with store buffers, torn accesses, page faults, interrupts and migration.

## Hypotheses of `Call` that remain
| `AddConst.Call` | Here |
|---|---|
| `text`, `textLow` | the same: the bytes are mapped execute, below 2^47 |
| `count`, `data` | `Mach.Args`: arguments in the ABI registers, open upper bits, each input readable and holding its bytes |
| `room`, `dataLow`, `notText`, `notSlot` | for the output buffer only: writable and readable, below 2^47, apart from inputs, code and return address |
| `slot`, `slotLow`, `slotAligned`, `retLow` | the same: return address at RSP, RSP % 8 = 0, below 2^47 |
| `apart` | the same: no byte has two linear addresses (the model allows aliases; System V does not promise it) |
| `avx512f`, `avxCpu` | `∀ f ∈ needs k, the CPU has f`; SSE2 if RBX, RBP or R12 to R15 are used, CMOV for `sel`, POPCNT for `popcount`, AVX-512 for vectors |
| `avx` (the OS has enabled the state) | `os`: only if `avx512f ∈ needs k`, that is, if `k` uses vectors |

Added: inputs below 2^47 (user half).
