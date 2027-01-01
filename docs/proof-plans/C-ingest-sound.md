# Track C — `ingest_sound_final`: what is proven, under which hypotheses

Branch `prover/trackC-lcnf-semantics` (PR #228), Lean `v4.36.0`. Files: `LeanNative/Proofs/Ingest/IngestSoundFinal.lean`
(statement), `IngestSoundness.lean` (`ingest_sound`, C4), `IngestSimCallFinal.lean` (call cases, C2),
`IngestSoundWitness.lean` (non-vacuity witness). Every theorem named here is in `AxiomAudit.verifiedTheorems`
(standard axioms only: `propext`, `Classical.choice`, `Quot.sound`). No `sorry`, `native_decide` or new axiom.

This replaces the per-run validator plan of `C-ingest.md`: ingest is proved correct for **all** programs in a
checked fragment, against `LCNFEval`, a semantics of the `.impure` LCNF fragment written for this track
(`LeanNative/Semantics/LCNFEval.lean`, pinned to v4.37.1; it is a model of Lean's compiler IR, not something Lean
publishes, so it is itself a trusted modelling choice).

## The statement

```lean
theorem ingest_sound_final {lp : LProg} {progN : ProgEnv} {pkgPfx : String}
    {callees : List (Lean.Name × CalleeInfo)}
    (hP : ProgInFragment lp callees = true) (hPF : progSimFrag lp callees = true)
    (hX : ExtResultsConform callees lp.extCall) (hXA : ApplyResultsConform lp.applyCall)
    (hO : OracleAgree callees lp.extCall progN.extCall) (hOA : ApplyAgree lp.applyCall progN.extCall) (hShim : ShimAgreeOn CtorObj progN)
    (hm : ingestDecls pkgPfx callees lp.decls = .ok progN.decls)
    (hs : MangleInjective pkgPfx (lp.decls.map (·.name)) callees = true)
    {d : Lean.Compiler.LCNF.Decl .impure} (hd : d ∈ lp.decls) {dN : LNIR0.Decl}
    (hlow : lowerImpureDecl d pkgPfx 16384 callees = .ok dN)
    {code : Lean.Compiler.LCNF.Code .impure} (hcode : d.value = .code code)
    {args : List Val} {h : Heap} (hI : InputsConform d args h)
    {ρ : LEnv} (hbind : bindL? d.params.toList args [] = some ρ)
    {Q : Val → Heap → Prop} (hev : LCNFEvalOn CtorObj lp ρ [] h code Q) :
    ∃ envN, bindParamList dN.params args [] = some envN ∧
      OmniEval progN envN [] h dN.body Q ∧
      ∃ r, tclsOf? (retTypeExpr (d.params.size + 4) d.type) = some r ∧
        OmniEval progN envN [] h dN.body (fun v h' => Q v h' ∧ ValConf r v ∧ HeapConf h')
```

Reading: for every declaration `d` of a program in the fragment, if `d` run on conforming inputs satisfies
postcondition `Q` under `LCNFEvalOn CtorObj` (big-step, omni/angelic-oracle style), then its ingested `LNIR0` body, run on the
same inputs in the ingested module, satisfies `Q` under `OmniEval` (the `LNIR0` semantics Track B lowers from), and
its result conforms to the declared return class with a conforming heap. `ingest_sound_final` is C4's
`ingest_sound` with its two call-case hypotheses discharged: `hLoc := fapLocalSim_holds`, `hExt := fapExtSim_holds`.

`LCNFEvalOn CtorObj` is `LCNFEval` with one more condition: `oset`, `uset`, `sset` and `setTag` write to constructor objects
only. A run that writes to another object, such as an array, is no run of it, and the theorem says nothing about that run.
It is not proved that Lean's compiler writes to constructors only. `ingest_sound_final_any` is the form without the condition.

## Hypotheses

### Checked clauses (decidable `Bool`s, evaluated on the program; `decide` closes them on concrete inputs)

| Hypothesis | Meaning |
|---|---|
| `ProgInFragment lp callees` | Every declaration is in `DeclInFragment` (`declInFragB`: a `.code` body, code-level `InFragment` (which excludes `pap` and `.fun`), class-typed body `declTyped`, `worldParamsVoid`, `noReuse`, `resetDisciplined`), ingest does not refuse it as `unsafe` (`refusedUnsafe`, which lets the accepted `while` copies through), every call target is covered (`CalleesCovered`: a scalar intrinsic, a local declaration, or a tabled callee) and every call site is class-correct (`declCallsOK`). |
| `progSimFrag lp callees` | Interim restriction checked by C4 (`IngestSimTyped.simFrag`): no world-token (`lcVoid`) binders or parameters, no `reset`/`reuse`, at most one `default` per `cases`, every non-intrinsic target covered and, when untabled, not named like a runtime shim, every field write one the C setter is defined for: index and byte offset below `2^32`, aligned scalar offset (`scalarOffsetOK`), tag below 244, and every read of a scalar field at an offset below `2^32` that is aligned (`scalarOffsetOK`). |
| `progSimFragW lp callees` | The same without the clause on world-token binders and parameters. The variants of the theorems with this hypothesis (`ingest_sound_final_world`, `ingest_sound_part_world`, `ingest_sound_closed_world`) bind `eraseWorld d.params args` in the lowered function, because ingest drops these parameters. `progSimFrag` implies it. |
| `MangleInjective pkgPfx names callees` | Mangled declaration names are pairwise distinct; a tabled non-extern callee that is also a local declaration calls exactly that declaration's mangled name, any other tabled callee's symbol (and nullary const-read symbol) is not a mangled local name; no local mangles to a `lean_native_rt_*` name. |
| `ingestDecls … = .ok progN.decls`, `lowerImpureDecl d … = .ok dN`, `d ∈ lp.decls`, `d.value = .code code` | The module and the declaration are the ones ingest actually produced (ingest is run, not trusted to succeed). |

### Per-run and environment hypotheses (not checkable from the program)

| Hypothesis | Meaning | Status |
|---|---|---|
| `InputsConform d args h` | Entry arguments have the parameters' classes (canonical words of the right width for scalars, `ptr`/`imm` for objects) and the heap's object fields are objects. Input typing, needed: `CexConf` (below). | Per run; satisfiable (witness). |
| `bindL? … = some ρ`, `LCNFEvalOn CtorObj lp ρ [] h code Q` | The source run being simulated, with stores into constructor objects only. | Per run; not proved for the output of Lean's compiler. |
| `ExtResultsConform callees lp.extCall` | **FFI boundary.** The LCNF-side extern oracle, called with arguments of the declared parameter classes (checked by `extCallOK`), returns values of the class declared in the callee table and keeps the heap conforming: a C function declared `: UInt64` returns a `uint64_t`, one declared to return an object returns a `lean_object*`. Not provable: it is a property of the C code behind `@[extern]`/`@[export]`. | Trusted (FFI); satisfiable (witness). |
| `OracleAgree callees lp.extCall progN.extCall` | The two oracles agree: (a) every tabled callee behaves on the `LNIR0` side, at `calleeCallSym` on the kept (non-erased) arguments, as on the LCNF side (nullary non-extern constants are read through `__lnir_const_<sym>`). The setter shims are `ShimAgree`'s matter. | Environment assumption (C runtime + FFI); satisfiable (witness). |
| `ApplyResultsConform lp.applyCall` | When the source semantics allows the call of a closure with 1 to 16 objects, in a heap whose object fields are objects, the result is an object and the heap it leaves is such a heap. It does not say that the call returns. | Assumed for every closure, also when its code is a function of the same program; satisfiable (witness). |
| `ApplyAgree lp.applyCall progN.extCall` | `lean_native_rt_apply_<n>` does in `LNIR0` what the source semantics says about the call of a closure with `n` arguments, 1 to 16. | Assumed for every closure, also when its code is a function of the same program. With the default `LProg.applyCall`, which allows no call, the theorem says nothing about runs that call a closure. A closure that does not return has no evaluation only if `applyCall` rejects every postcondition for that call; no premise asks this. Satisfiable (witness). |
| `ShimAgreeOn CtorObj progN` | The `lean_native_rt_ctor_set*` shims and `lean_native_rt_del_object` are not module declarations. Where `heapDelShallow` has a result, the latter leaves a tagged scalar and the heap as they are, and frees the cell of a pointer without touching its fields. The setters implement `heapObjSet`/`heapScalarSet`/`heapTagSet` at the ingest literals after `evalLit` clamping (what `lean_ctor_set*` do in `lean.h`), for the arguments the C is defined for: index and byte offset below `2^32`, scalar offset a multiple of the scalar's size, an object value, a tag below 244, and a constructor as the object that is written. | Environment assumption (C runtime); satisfiable (witness). |

Not hypotheses any more: `FapLocalSim` and `FapExtSim` (proved as stated, `IngestSimCallFinal`).

## Non-vacuity (`IngestSoundWitness.lean`)

Program `lp`: C1's `inc64` (`sampleImpureAddOneLCNF`), `callInc a := inc64 a` (local call) and
`callExt a := extAdd2 a` (call of the tabled callee `extAdd2`, C symbol `wit_ext_add2`), `pkgPfx = ""`.

- Checked clauses: `wit_inFrag` (`ProgInFragment`, `decide`), `wit_simFrag` (`progSimFrag`, `decide`),
  `wit_ingest` (`ingestDecls = .ok`, `rfl`), `wit_lower_inc64/_callInc/_callExt` (`lowerImpureDecl = .ok`, `rfl`),
  `wit_mangle` (`MangleInjective`, `decide` once the three names are computed). Caveat: `Lean.Name.mangle` is
  defined through private well-founded helpers (`String.mangleAux`, `checkDisambiguation`) that neither `decide`
  nor the kernel reduces; `mangle_decl` rewrites with their equation lemmas one character at a time
  (`mangle_inc64` etc.). So `MangleInjective` is checkable on real names, but not by bare `decide`.
- Environment: `extL` (`extAdd2 w = w + 2`, heap unchanged) and `extN` (`wit_ext_add2 w = w + 2`, plus `shimN`,
  the field writes of `strictShim`, which is stuck where the C setter is undefined). `wit_extConf`, `wit_oracle`, `wit_shim`
  prove the three environment hypotheses for this pair; `wit_inputs_*` give `InputsConform` for every `x : UInt64`
  on the empty heap. `extN_not_vacuous`: `extN` does not accept `False` as the postcondition of the extern, so the
  conclusions below do not come from an oracle that "returns into `False`".
- Conclusions: `wit_sound_inc64`, `wit_sound_callInc` (`OmniEval … (v = x + 1 ∧ heap = {})`, through
  `callInternal`), `wit_sound_callExt` (`v = x + 2`, through `callExtern`).
- The hypotheses are jointly satisfiable. Before the setter laws were limited to the arguments the C is defined for,
  they were not: tags 0 and 256 are the same `uint8_t` call, so no `ExternSerial` and `ExternDet` oracle met the old
  tag law (`freeSetTag_not_serialDet`). The other old laws fail for `extN`: `extN_not_freeOset`, `extN_not_freeUset`,
  `extN_not_freeSset`, `extN_not_freeSetTag`, and `extN_not_freeSetters` for the old `OracleAgree` (b)–(e).

## `del` and persistent objects

- **`del x`:** in the fragment since #526. Ingest lowers it to a call of `lean_native_rt_del_object`, which frees only the cell, so a field projected before stays live (`del_keeps_field`, `del_ingest_lowered`). As a recursive `rcDec` the same program would be stuck (`del_as_rcDec_stuck`). The shim's contract is the field `del` of `ShimAgree`. For a persistent object the source has no rule, so the theorems say nothing about such a run, although C goes on (`del_persistent_none`, `del_persistent_stuck`).
- **`inc` and `dec` with the flag `persistent`:** `EmitC` emits nothing. The rules `incPersistent` and `decPersistent` leave the heap as it is, and ask that the value is a persistent object or a boxed scalar (`valPersistent`). Nobody proves that this holds where the compiler sets the flag: see the trust row `persistent-flag` in `docs/proof-continuity-map.md`.

## Excluded, and why (each with its counterexample)

| Excluded | Why | Counterexample (file) | Rejected by |
|---|---|---|---|
| `dec` with known fields that is checked for a tagged value or releases a `reset` token | Lean 4.37.1 emits `lean_dec_ref_known(x, n)` without the check, and `EmitC` ignores the flag there. The plain form is in the fragment: if the count is 1, `LCNFEval.decKnown` frees the cell and decrements each field, and asks that the cell is a constructor object with exactly `n` fields. No check compares `n` with the cell. For another `n`, or a closure, the source then has no evaluation, so the theorems say nothing. On a shared cell `n` is ignored and the count goes down by one. | `known_frees`, `known_shared`, `known_wrong_number_stuck`, `known_closure_stuck`, `known_checked_rejected`, `known_token_rejected` (`LCNFEvalWit`) | `InFragment` (in `declInFragB`) |
| `reset` timing | Lean releases the fields at `reset`; ingest's image delays the release to the next `dec tok`, so the window is observable (`isShared` on a child disagrees). Only adjacent reset/dec is simulated (C3's `simH_resetDec*`); a window of heap-free `let`s needs a pending-heap motive. | `cex_reset`, `cex_isShared_lean`, `cex_isShared_ingest`, `cex_window_observable` (`IngestRelHeap`), `cex_window_observable_lcnf` (`IngestRelLCNF`), `resetMutant_rejected` (`IngestRelReset`) | `resetDisciplined`; interim: `simFrag` (no `reset`) |
| `reuse` (R1/R2) | R1: `reuse … (update = false)` keeps the old tag in `LCNFEval` while ingest's `heapReuse` writes the new `cidx`, so a later `cases` picks a different alternative. R2: the in-place path needs token `rc = 1` and well-formed fields in `eraseCell` (C3's faithful branch `prover/trackC-reset-faithful` @ 6c46acc, `simR_reuseInPlace`, not on this branch). | `reuseTagCode`, `reuseTag_only_noReuse`, `reuseTagDecl_rejected` (`LCNFEvalWit`) | `noReuse` (`declInFragB`), `simFrag` |
| two `default`s (`singleDefault`) | `LCNFEval.selectAlt` takes the first default, `lowerAlts` keeps the last. | `CexDefault.cexD_refutes`, `cexD_rejected` (`IngestUnfoldCexDefault`) | `simFrag` (`singleDefault`) |
| shim-named untabled locals | An untabled local declaration named like a runtime shim (e.g. `Nat.add`, 2 args) passes `calleeCoveredB` but `matchRuntimeShimFap?` lowers the call to the shim, not to the local. | `shimName_natAdd`, `shimName_local_covered` (`IngestSimCallLocalSim`); `CexShim.refutes`, `CexShim.s_progSimFrag_rejected` (`IngestUnfoldCexShim`) | `simFrag` (untabled ⇒ not a shim name) |
| untyped `cases` scrutinee / `box` / `Bool` ctors | `LCNFEval` is untyped (an `fvar` copy binds any value; `cases` dispatches on `valTag`), ingest lowers by declared type: an object copied into a `UInt8` makes the lowered `cases` stuck; a `Bool.false` `CtorInfo` with `cidx = 1` returns `1` in LCNF and `0` after ingest. Same for ill-typed entry arguments. | `Cex.cex_lcnf`, `cex_omni_stuck`, `cexBool_lcnf`, `cexBool_omni` (`IngestUnfoldCex`); `cex_untyped_typed_false`, `cex_bool_typed_false`, `cexDecl_untyped_rejected`, `cexDecl_bool_rejected` (`LCNFEvalWit`); `CexConf.cexA_refutes`, `cexA_inputs_rejected` (`IngestUnfoldCexConf`, `IngestUnfoldInputs`) | `declTyped` (`declInFragB`), `InputsConform` |
| field writes outside the C setters' domain | An index or byte offset of `2^32` or more, an unaligned scalar offset, or a tag of 244 or more is undefined or wraps in `lean.h`. Lean's compiler emits none of them. | `extN_not_freeOset`, `extN_not_freeUset`, `extN_not_freeSset`, `extN_not_freeSetTag` (`IngestSoundWitness`) | `simFrag` (`scalarOffsetOK` and the index and tag bounds) |
| world tokens (`lcVoid`) | Ingest erases a parameter whose type classifies to `unit` (e.g. `lcVoid Nat`, an `.app`) as a world token, but `LCNFEval` only treats `isVoidType` parameters as void: the argument lists disagree. The older theorems admit no world-token parameter, `let` binder or join-point parameter (`notVoidTy`). | `worldCexParam_ingest_erases`, `worldCexParam_not_void`, `worldParamsVoid_counterexample`, `worldCexDecl_rejected` (`LCNFEvalWit`), `bindUnits_mutant` (`IngestSimPrimWorld`); `CexWorld.refutesParam` (a world parameter breaks the `bindParamList` conclusion), `CexWorld.refutesCall` + `callWorldMatch_fails` (a call of an untabled callee with a non-world argument at a world parameter; `declCallsOK` refuses it: `argsFit` is `argsFitW`, which gives `CallWorldMatch` by `callWorldMatch_of_fitW`) (`IngestUnfoldCexWorld`) | `worldParamsVoid` (`declInFragB`); in the older theorems also `progSimFrag` (`notVoidTy`). The `_world` variants admit world tokens in parameters, `let` binders and join-point parameters (`progSimFragW`): the lowered function gets `eraseWorld d.params args`. An untabled call must pass a world argument exactly at a world parameter (`argsFit`). A tabled call may pass any argument there (`argsFitKeep`). `IngestPartWorldWitness` has a function with a world parameter. |
| untabled external callees; junk decls with a callee's name | `OracleAgree` constrains only tabled callees; `find?` takes the first declaration with a mangled name. | `cexCall_refutes`, `cexB_refutes` (`IngestUnfoldCexCall`), `mangleInjective_dup_refuted` (`IngestUnfoldHyp`) | `CalleesCovered`, `hm : ingestDecls … = .ok progN.decls`, `MangleInjective` |
| ill-classed call sites | e.g. `let x : UInt8 := g y` with `g : Obj → Obj`. | `callCex_rejected`, `callBadArg_rejected`, `extCall_object_result_rejected` (`LCNFProgFrag`) | `declCallsOK` |
| call of a closure with more than 16 arguments, with an argument or a closure that is not an object, or with a result that is not one | Ingest knows only `lean_apply_1` to `lean_apply_16`, and these take and return objects. | `seventeen_rejected`, `word_arg_rejected`, `word_closure_rejected`, `world_arg_rejected`, `word_result_rejected` (`IngestApplyWitness`) | `letClsOK` (`declTyped`, in `declInFragB`) |
| a module that declares `lean_native_rt_apply_<n>` itself | The lowered call would run that declaration, not the runtime. | `apply_symbol_rejected` (`IngestApplyWitness`) | `closedPartOK`, `closedPartOKW` (`noApplyDecl`) |
| `pap` (making a closure), `.fun`, floats | Not in `LCNFEval`'s fragment. | — | `InFragment` / `simFrag` |

## What remains trusted for Track C

- `LCNFEval` as a model of Lean's `.impure` LCNF (pinned to v4.37.1); the claim is about that model.
- The FFI and C runtime: `ExtResultsConform`, `OracleAgree`, `ShimAgreeOn CtorObj` (the C code behind externs, the
  `lean_native_rt_ctor_set*` shims and `lean_native_rt_del_object`).
- The call of a closure: `ApplyResultsConform`, `ApplyAgree`. They cover `lean_apply_<n>`, the counts of the captured
  values and the code of the closure, also when that is a function of the same program.
- The flag `persistent` on an `inc` or `dec`: that the value is persistent there.
- Floats and multithreaded RC are outside the fragment.
- The interim `progSimFrag` restrictions (world tokens, reset/reuse windows) are being lifted by C3/C4; each lift
  must come with the simulation lemma, not a weaker statement.
