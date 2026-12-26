# K1: one function of a program replaced by a proved kernel

**Covers:** `LeanNative/Transform/Replace/**`, `LeanNative/Proofs/Replace/InstallProof.lean`,
`LeanNative/Driver/Kernel{Base,Offer,Route}.lean` and the gate, `LeanNative/Driver/ReplaceGate.lean`.

`build-exe --backend=hybrid` looks in an unchanged program for a function from words to a word whose definition is one
`Nat.fold` over a `UInt64`, and builds `lower f k` in its place. `--no-kernel` turns this off. The receipt has a field
`kernel`: the path that ran, and the kernel with its digests or the reason why there is none.

**Family.** `K`: count, seed, step and result are expressions over the parameters, the index, the value so far, word
literals, eight word operations and conditionals on `=`, `<`, `≤`. The first function in source order that fits is taken.

**Steps.** `KernelOffer` finds `k` and a proof of `f = K.denote k`. A second process has the gate check that theorem again
from two `.olean` files whose digests were taken before, on private copies. The rest of the program is what the first
process ingested, as in the ordinary build. `install` puts `lower f k` in after the optimizer; what goes to LLVM is compared with `lower f k` again.

## Proved (kernel-checked, in `AxiomAudit`)

| Statement | Theorem |
|---|---|
| A call of `lower f k` ends, returns the value of the loop `k` describes and keeps the heap | `Replace.lower_ok` |
| After `install`, every call of `f` does that | `Replace.install_ok` |
| With `f = K.denote k`, which the gate accepted, that value is the source function's | `Replace.install_source` |
| `install` refuses no module that meets its conditions | `Replace.install_some` |

These are about `LNIR0`. For each program, Lean's kernel checks `f = K.denote k` twice: when it is offered and in the gate.

## Refused (tested)

`verification/first-kernel/check.py`: functions that print, or whose code is changed by `@[implemented_by]`, `@[extern]`,
`@[csimp]` or `@[export]`; a C symbol of the same name; a startup initializer; loops outside the family. The build is then
the ordinary one, byte for byte. With a kernel, the functions other than `f` and its callers are too. Theorems made for another program or function, files changed after hashing, a forged name
index, `sorry` and axioms are refused by the gate. `Replace.sample_refused`: modules in which `f` has another type, is
there twice, or has its address taken. The route refuses a kernel without parameters, a caller that does not
pass one `i64` for each parameter, and a symbol that does not start with `l_`. The program `reach` of `check.py`: a startup constant, a boxed closure and an `@[export]` caller run the kernel.

## Unchecked

* `kernel-install` does not authenticate the program handed over to it. The proof is about the function in the hashed
  `.olean`; it authorizes a replacement in another artifact, the module and C text of the first process. Nothing compares
  the two. The receipt says this in `program_authenticated` and `not_checked`.
* That the gate and `Decode` are right, and the passes and LLVM after `install`: see `TRUSTED.md`.
* Effects: definitional equality does not see `dbgTrace`. The functions that stock's code calls are compared with the list
  `KernelOffer.quiet`, no theorem.

## Outside scope

Array parameters, more than one function per program, programs that import more than `Init` and `Std`, `--from-olean`,
the backends other than `hybrid`. The kernel is the loop of the source: nothing is said about speed.
