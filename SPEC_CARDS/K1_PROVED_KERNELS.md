# K1: one function of a program replaced by a proved kernel

**Covers:** `LeanNative/Transform/Replace/**`, `LeanNative/Proofs/Replace/{Install,Callers}Proof.lean`,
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
| If `callsWithWords` accepts the module, every call of `f` in a run of any of its functions passes one `.word .i64` for each parameter, the premise of `install_source` | `Replace.every_call_words` |
| If `callsWithWords` accepts the module, a run of any of its functions in which `f` is the source function is a run with the kernel; if the declared result is a scalar, the result is a word of that type | `Replace.installed_program` |

For a call of `f` with anything but one word for each parameter the source function has no value, and the last two theorems
assume nothing about such a call: they hold because the check excludes them. They assume that a function outside the
module, the runtime among them, returns a word of its type in `externSigs` or `Gate.runtimeSig?`, if that is a scalar
type, when it is called with words of its scalar argument types there (`OutsideOK`), and that the function that is run gets
words of its scalar parameter types. About objects they assume and show nothing: `HasTy` holds for every value of type `.obj`.
A scalar read from an object counts with the type that the read names. The check does not compare it with the type that was
stored. In the semantics a stored `usize` or `i1` can be read only at its own type, and an `i1` only where an `i1` is stored; the
theorems say nothing about a run with another read of these, since it has no result. Other reads, also of a `usize`, give a
word of the named type, made of the stored bytes, if enough of them follow.

These are about `LNIR0`. For each program, Lean's kernel checks `f = K.denote k` twice: when it is offered and in the gate.

## Refused (tested)

`verification/first-kernel/check.py`: functions that print, or whose code is changed by `@[implemented_by]`, `@[extern]`,
`@[csimp]` or `@[export]`; a C symbol of the same name; a startup initializer; loops outside the family. The build is then
the ordinary one, byte for byte, with the stage-4 key of `--no-kernel`. The `sha256sum` in `PATH` is not asked. The
stage-4 receipt of a replacement has another key, and its signature binds the fields of the kernel. With a kernel, the functions other than `f` and its callers are too. Theorems made for another program or function, files changed after hashing, a forged name
index, `sorry` and axioms are refused by the gate. `Replace.sample_refused`: modules in which `f` has another type, is
there twice, or has its address taken. The route refuses a kernel without parameters, a symbol that does not start with `l_`, and a module in
which a value has another `LNIR0` type than the one declared where it is bound: literals, results of operations and
calls, arguments of calls and jumps, constructor fields (at the type that the read names) and return values. Calls of the runtime and of other functions
outside the module are included; one without a known signature is refused. `usize` and `i64` are one type for LLVM, so
nothing after this check would see it. `Tests/KernelRouteTests.lean` has a row for each. The program `reach` of `check.py`: a startup constant, a boxed closure and an `@[export]` caller run the kernel.

## Limits and the mark (tested, no theorem)

Until `kernel-install` marks its work as done, `build-exe` limits its time and the memory of its process group, with `clang`, `lld`
and `sha256sum`: 120 s and 8 GiB until the gate has accepted the theorem, 30 min and 16 GiB from there to the mark (`KernelRoute.Limits`).
At a limit it ends the group, waits until none of it is left, and makes the ordinary build; the receipt has the reason. If `build-exe`
itself is killed, `kernel-install` ends its group; not on a file system without locks, where it does not notice and goes on, and without a list of
the processes only itself.
The mark is a file that only one of the two can rename: `kernel-install` to the mark, or `build-exe` to take it away before it ends
the group. So no limit applies after the mark. The mark holds the SHA-256 of the linked program. If `kernel-install` reports success and its program is not in place,
the build is an error, and no other build is made.

Memory is looked at ten times a second at most, so more can be used in between. It needs `/proc` or `ps`: without them only the time is
limited, and the reason at a limit says so; only the first process is waited for, and what it leaves behind is not signalled and can live
on; standard error says so. A process that the system hides from the user of `build-exe` is not seen. A process whose memory cannot be read is not counted: `build-exe` says so on standard error and in the reason of a limit.
If the list fails again and again after the first process has ended, what it left behind is not ended, and standard error says so.
A process that leaves the group escapes the limit. `kernel-install` starts none before the mark; after it, with telemetry on, `curl`
is started in a session of its own. Of two builds at once with the same output path, as with every `build-exe`, the second can replace
the program between the comparison with the mark and the end of the first. `verification/first-kernel/limits.py` puts other programs in the place of `kernel-install`, and has Lean's kernel
check a false theorem that would run 10^12 steps. On macOS none of this is tested. The search for a kernel in `build-exe` itself is outside these limits.

## Unchecked

* `kernel-install` does not authenticate the program handed over to it. The proof is about the function in the hashed
  `.olean`; it authorizes a replacement in another artifact, the module and C text of the first process. Nothing compares
  the two. The receipt says this in `program_authenticated` and `not_checked`.
* That the gate and `Decode` are right, and the passes and LLVM after `install`: see `TRUSTED.md`.
* Effects: definitional equality does not see `dbgTrace`. The functions that stock's code calls are compared with the list
  `Gate.quiet`, no theorem. That stock's code is that of the definition is compared (`Gate.followsStock`), no theorem either.

## Outside scope

Array parameters, more than one function per program, programs that import more than `Init` and `Std`, `--from-olean`,
the backends other than `hybrid`. The kernel is the loop of the source: nothing is said about speed.
