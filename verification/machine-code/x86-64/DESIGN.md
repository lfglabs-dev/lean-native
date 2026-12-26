# x86-64 lowering: design

One theorem for every program that `compile` accepts, as for ARM64. `LeanNative/Roadmap/Loop/Mach` gives the part that knows
no CPU; the width of a vector register is a parameter there (ARM: 128). `lower/X86Lower` adds x86-64.

    K --comp--> Code VR --index, fuse, tidy, optimize--> Code VR --assign ρ--> Code Nat --emit--> List Item --flatten--> bytes
      comp_runs   index_runs, fuse_runs, tidy_runs, optimize_runs  assign_runs           emit_reaches        check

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
are AVX-512: a comparison without `fuse` sets K1 and VPMOVM2D or VPMOVM2Q expands it to a mask in a register, as `Mach` wants it; `compress` tests that mask into
K1 again and is one VPCOMPRESS. Needed: AVX512F, AVX512DQ for masks, AVX512VL below 512 bits. `needs k` gives the exact list.

**Two operands, flags.** `d = a op b` is `mov g, a; op g, b; mov d, g` with `g = d` unless `d` is `b`; then `g = RAX`. Flags live
only between a comparison and the conditional move or jump behind it. Division by zero (0 and `a` in `K`) is a jump over DIV.

**Proof.** `Do C is s Q`: from every place where `is` lies, the machine gets from `s` to the end of `is` with `Q`. It is built from
one rule per instruction (`Ex`), which quantifies over the memories that a store interrupted by a page fault leaves. `Sim t s` relates the
registers and flat memory of `Mach` with the machine; flat memory is the content of each readable linear address. Straight
operations give `Do`; `ite` and `loop` follow from it as on ARM. The end is `Vec.Reaches`, hence `Vec.Halts.total`: every fair run of
the model, with store buffers, torn accesses, page faults, interrupts and migration.

## Faster code
Each step is a function on programs or code with a theorem that all runs, or the meaning, stay. None looks at the name or shape of one benchmark.
- **`widen log limit : K → K`** (`Widen*.lean`; `widen_denote`, `widen_inBounds`): an innermost loop over 64-bit words with step 1 and a
  straight body gets vectors of eight lanes, `2 ^ log` for each variable. Variables that are only added to are summed by lanes and added up at the
  end. In order: the loop with `2 ^ log` vectors; a loop with one; one step for up to seven rounds that are left; the last round, as written, which gives
  every variable its last value. The one step does the eight rounds before the last again and adds only the new lanes to the sums, so it loads
  nothing that the loop does not load, and needs no masked load (`Mach` has none). A test before the loops, one comparison if the lower bound is a constant,
  sends loops of at most 16 rounds (`least`), and bounds for which an address would wrap, to the loop as written. 16 is measured on
  `sum_u64` (equal at 17 to 18 rounds), and one number for all loops; the theorems hold for every `least` from 8 on.
- **`widenStore log limit : K → K`** (`WidenStore.lean`; `widenStore_denote`, `widenStore_inBounds`): the same for a loop
  `for x { s; out[x] = e }` with loads from inputs and no sums. The step for the rounds that are left stores up to seven words again, with equal
  values (`WidenBytes.lean`). Both theorems need `k.inBounds xs`: a run that leaves the buffer may differ, and no theorem about bytes speaks of one.
  `vectors` takes this one if it finds such a loop, else `widen`; a program with both kinds of loops gets vectors only for those that store.
- **`compileFast`** (`Fast.lean`): the first of `choices` that fits in the registers: four vectors for each variable with all constants in registers,
  else two, else one, with fewer and fewer constants in registers; else `compile`. `compileFast_correct` speaks of the meaning of the program as written, for
  every choice. A widened loop needs AVX512F and SSE2 (`features` lists CMOV, AVX512DQ and others where they are used); there is no test of the CPU at run time, so the loader picks `compile` or `compileFast`.
- **`fills`** (`Mach/Full.lean`, for ARM too; `fills_sound`): the buffer is not cleared first if the program writes every byte of it and reads none.
  `compileFast` runs the check on the program as written; `fills_of_sim` carries the result to the one with vectors, since both have the same runs.
- **`index`** (`Index.lean`): a load or store at `b + t`, where `t` was set to `i * 2 ^ k + d`, uses that address. `Off` in `Mach/Code.lean` has the new
  case; the ARM `emit` refuses it, and `comp` never makes it.
- **`fuse`** (`Tidy.lean`): a comparison and the blend that uses its mask become one `sel`, VPCMP into K1 and VPBLENDM, with no mask in a register.
  For this `comp` keeps the operands of the comparison alive if vectors are longer than 128 bits (`above`); for ARM the numbers are as before.
- **`tidy`** (`Tidy.lean`): `t := r; x := t` becomes `x := r; t := x`, and `assign` drops the second if nothing reads `t`.
- **`optimize`** (`Mach/Opt.lean`, for ARM too; `optimize_runs`): an equal value is computed once (level 1), and values that do not change in a loop
  are computed before it (level 2). Level 0 leaves the code as it is. `compile` takes the highest level whose code fits in the registers. `more = false`
  keeps out the operations that only the ARM `emit` has (`sha`, `count`, `test`, `nz`); the x86 `emit` refuses them.
- **`emit`**: no move from a register to itself, a constant always as the second operand if the operation commutes, VPXORQ for a vector 0,
  `and` with 0xffffffff as a 32-bit move, vector shifts by a constant, vector multiplication.

## Hypotheses of `Call` that remain
| `AddConst.Call` | Here |
|---|---|
| `text`, `textLow` | the same: the bytes are mapped execute, below 2^47 |
| `count`, `data` | `Mach.Args`: arguments in the ABI registers, open upper bits, each input readable and holding its bytes |
| `room`, `dataLow`, `notText`, `notSlot` | for the output buffer only: writable and readable, below 2^47; a store into it does not reach a byte of the inputs, the code or the return address (`Clear`) |
| `slot`, `slotLow`, `slotAligned`, `retLow` | the same: return address at RSP, RSP % 8 = 0, below 2^47 |
| `apart` | weaker: only the buffer must not show one byte twice (`once`), nor show a byte of inputs, code or return address (`Clear`). Other aliases are allowed, as Linux makes them. `Before.of_apart` gives the old form |
| `avx512f`, `avxCpu` | `∀ f ∈ needs k, the CPU has f`; SSE2 if RBX, RBP or R12 to R15 are used, CMOV for `sel`, POPCNT for `popcount`, AVX-512 for vectors |
| `avx` (the OS has enabled the state) | `os`: only if `avx512f ∈ needs k`, that is, if `k` uses vectors |

Added: inputs below 2^47 (user half).

## From the linked file
`installed/` joins this with the checker of the linked file (`../image`): from an accepted file, the loader's memory and RIP at a reported `call` or `jmp` to
`K.denote`. What stays assumed about the operating system is in `installed/RESULT.md`.
`entry/` puts the check of the arguments and the choice between two versions in front of the kernels, and goes on to a Lean function: `entry/RESULT.md`.
