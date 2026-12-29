Trust vote finished, unanimous (Astra, Grok, Carbon): choice 5. Needed for your PR D; PR A, B, C first as asked.
Extend the existing gate entry, new title "Replacement of functions: gate, authorization and installation". It covers BOTH routes (kernel and image) and, later, flat loops. Nothing about replacement goes under a CPU model entry, and no CPU semantics into this one.
Conditions, all binding:
1. CI enforces the file list and line counts of ReplaceGate, KernelRoute, KernelOffer, ImageRoute, entry/Main, Entry/Accept, Entry/Gate, Entry/Files; growth fails CI until reviewed independently.
2. One theorem names the user's function AND the plan or its bytes; the `Gate.known` table goes.
3. CpuReader's racy volatile globals: atomic, or no cache.
4. No block "None of this is part of the entry above": ABI and loader assumptions (`renameInC`, ArrayWrapper lowering + clang + machineCall, `Image.Loaded`, array layout `Holds`/`Contracts`) are written inside this entry; CPUID/XCR0 truth (`Valid` in Entry/Feature.lean, counted) inside the x86 model entry.
5. TRUSTED.md:154-160 must name the 4th `enableInitializersExecution` site (Entry/Gate.lean:142) and the `unsafe` at entry/Main.lean:52,90.
6. `LeanNative/Lint/Runner.lean:27` skips `verification/`: scan the non-test files of machine-code/{image,x86-64/entry}. Count `###` entries (max 6) and ratchet lines per file in report.py.
Defects found on the way, repair or justify each: `x86-entry check` does not check WHICH user symbol wraps the image and does not see lnir.o; `owned := !p.borrow` (ImageRoute.lean:153-159) decides who frees; `nameRefusal` on a dummy module skips `callsOnly`/`closedRefusal` (Accept.lean:57-59); own effect list `quiet` with 24 Array operations instead of the gate's.
Also learn from #420, refused today: attributes planted on a name before it exists, on stock's generated helpers, `@[init]` functions, and `@[extern "l_f"]` references to a replaced function. Test these four against your route.
