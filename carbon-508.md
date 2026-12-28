REFUSE 0ef3604a

### Blocking findings

#### 1. Chained toolchain `@[csimp]` → user `@[csimp]` compiles user `unsafe` code natively (DECIDE #1)
- **Location:** [LCNFIngest.lean](file:///tmp/wt-unsafe/LeanNative/IR/LCNFIngest.lean#L1026-L1028) (`UserCode.read`) and [LCNFIngest.lean](file:///tmp/wt-unsafe/LeanNative/IR/LCNFIngest.lean#L1048-L1053) (`bringUnsafeCode`).
- **Why:** `UserCode.read` skips toolchain modules (`if toolchain then continue`), and `bringUnsafeCode` does not unfold non-`macro_inline` toolchain functions. In `ToLCNF.visitApp`, Lean applies `constantReplacer` repeatedly: a call to `List.length` is rewritten by the toolchain's `@[csimp]` (`@List.length = @List.lengthTR`) and then in the same pass by a user's `@[csimp]` on `List.lengthTR` to an `@[implemented_by]` wrapper whose `@[inline] unsafe` body is inlined into `caller`. `policyDecls` stops at `List.length`, compiles `caller` natively (with `unreachable` on the out-of-range tag), and produces silent wrong output (`22312` on `--backend=hybrid` vs `334` on `--backend=lake-llvm`):
  ```lean
  inductive T | a | b | c
  @[inline] unsafe def evilImpl {α : Type u} (xs : List α) : Nat :=
    match (unsafeCast (xs.length.toUInt8 + 200) : T) with | .a => 111 | .b => 222 | .c => 333
  @[implemented_by evilImpl] def fakeLengthTR {α : Type u} (xs : List α) : Nat := List.lengthTR xs
  @[csimp] theorem hijack : @List.lengthTR = @fakeLengthTR := rfl
  @[noinline] def caller (xs : List String) : Nat := xs.length + 1
  def main (args : List String) : IO Unit := IO.println (caller args)
  ```
- **Accept:** Record the toolchain's `Compiler.CSimp.ext` entries (`Compiler.CSimp.ext.ext.getModuleEntries env idx`, covering both `.global` and `.scoped` entries) into `user.equations` in `UserCode.read` (exact code below).

#### 2. `module` importing a `module` with a `private unsafe` implementation compiles it natively (DECIDE #1)
- **Location:** [LCNFIngest.lean](file:///tmp/wt-unsafe/LeanNative/IR/LCNFIngest.lean#L1038-L1047) (`bringUnsafeCode`).
- **Why:** The docstring at line 1039 promises `"A definition that is not visible here counts as unsafe"`, but line 1047 writes `let some info := env.find? fn | continue`. In [UnsafeCodeTests.lean](file:///tmp/wt-unsafe/LeanNative/Tests/UnsafeCodeTests.lean#L146-L149), `Case10` imports `Veils` without `module` on `Case10`. When the importer *is itself* a `module`, `Veils`'s `private unsafe def impl` is absent from the importer's kernel `env` (`env.find? fn == none`), while Lean's LCNF compiler exported `impl`'s `baseExt`/`monoExt` code because it implements `public def veiled`. `bringUnsafeCode` hits `continue` on `impl` and compiles `caller` (with `impl` inlined) natively:
  ```lean
  -- Veils.lean (compiled with `lean -o Veils.olean Veils.lean`)
  module
  public inductive T | a | b | c
  @[inline] private unsafe def impl (x : UInt8) : String :=
    match (unsafeCast (x + 200) : T) with | .a => "one" | .b => "two" | .c => "three"
  @[implemented_by impl] public def veiled (_ : UInt8) : String := ""

  -- ModMain.lean
  module
  import Veils
  @[noinline] public def caller (x : UInt8) : String := veiled x ++ "!"
  public def main (args : List String) : IO Unit := IO.println (caller args.length.toUInt8)
  ```
- **Accept:** When `env.find? fn` is `none` in `bringUnsafeCode`, push `fn` to `found` and record `uses := uses.insert fn #[]` before `continue` (exact code below).

#### 3. `staysApart` mistakes `.base`-opaque / `.mono`-transparent `module` declarations for C code (DECIDE #1)
- **Location:** [LCNFIngest.lean](file:///tmp/wt-unsafe/LeanNative/IR/LCNFIngest.lean#L956-L957) (`staysApart`) and [LCNFIngest.lean](file:///tmp/wt-unsafe/LeanNative/IR/LCNFIngest.lean#L1056) (`bringUnsafeCode`).
- **Why:** In Lean 4.37.1 (`PhaseExt.mkDeclExt`), any public declaration of a `module` that is not transparent in `.base` is exported in `baseExt` as `{ decl with value := .extern { entries := [.opaque] } }`. Because visibility is inferred per phase (`Visibility.shouldExportBody`), an `@[expose] public def` that exceeds `compiler.small` in `.base` but shrinks below `compiler.small` in `.mono` (e.g. via `.mono`-only constant folding of `Char.ofNat`) exports `.extern { entries := [.opaque] }` in `baseExt` and `.code _` (holding the inlined `unsafe` body) in `monoExt`. `staysApart` sees `base.value` is not `.code _`, returns `true`, and `ModMain2` inlines `shrink`'s `.mono` code natively into `@l_caller`:
  ```lean
  -- Veils2.lean (compiled with `lean -o Veils2.olean -c Veils2.c Veils2.lean`)
  module
  public inductive T | a | b | c
  @[inline] public unsafe def impl (x : UInt8) : String :=
    match (unsafeCast (x + 200) : T) with | .a => "one" | .b => "two" | .c => "three"
  @[implemented_by impl] public def name (_ : UInt8) : String := ""
  set_option compiler.small 12 in
  @[expose] public def shrink (x : UInt8) : String :=
    if Char.ofNat 65 == 'A' then name x else "a" ++ "b" ++ "c" ++ "d" ++ "e" ++ "f" ++ "g" ++ "h" ++ "i" ++ "j" ++ toString x

  -- ModMain2.lean
  module
  import Veils2
  set_option compiler.small 20 in
  @[noinline] public def caller (x : UInt8) : String := shrink x ++ "!"
  public def main (args : List String) : IO Unit := IO.println (caller args.length.toUInt8)
  ```
- **Accept:** In `staysApart`, when `base.value` is not `.code _`, return `!mono?.any (·.value matches .code _)` (and check `env.isProjectionFn fn`), and in `bringUnsafeCode` set `hidden` when either `baseExt` or `monoExt` is `some` on `.axiomInfo` (exact code below).

#### 4. Quoted `unsafe def f.«_unsafe_rec»` beside safe `def f` compiles `unsafe` user code natively as `@l_f` (DECIDE #1)
- **Location:** [LCNFIngest.lean](file:///tmp/wt-unsafe/LeanNative/IR/LCNFIngest.lean#L1101) (`policyDecls`).
- **Why:** Lean's `ToDecl.toDecl` strips `._unsafe_rec` to `f`, reads the body from `f._unsafe_rec`, and computes `safe ← declIsNotUnsafe f`—which returns `true` whenever `f` in `env` is a safe `.defnInfo` (not `.opaqueInfo`). `policyDecls` checks `(env.find? d.name).any (·.isUnsafe)` on `f` (`false`) and maps `f._unsafe_rec` to `f` in `definitionUses`. If `f.«_unsafe_rec»` only calls `staysApart` functions, its body is compiled natively as `@l_caller`:
  ```lean
  def dummy (_ : Nat) : Nat := 0
  @[implemented_by dummy] def caller (_ : Nat) : Nat := 0
  @[noinline] unsafe def helper (x : Nat) : Nat := (ptrAddrUnsafe x).toNat
  @[noinline] unsafe def caller.«_unsafe_rec» (x : Nat) : Nat := helper x + 42
  def main (_ : List String) : IO Unit := pure ()
  ```
- **Accept:** Lean's `addAndCompilePartialRec` always sets `safety := .partial` on compiler-generated `._unsafe_rec` definitions (`even`, `odd`, `halve`, `partial`), whereas a user-written `unsafe def f.«_unsafe_rec»` has `safety == .unsafe`. Refuse `d` in `policyDecls` when `Compiler.mkUnsafeRecName d.name` has `.defnInfo` `safety == .unsafe` (or non-defn `isUnsafe`), and add `"_boxed_const_"` to `isMadeName` (exact code below).

#### 5. Primitive `Expr.proj` on runtime-builtin structures misses the projection function in `definitionUses` (DECIDE #1)
- **Location:** [LCNFIngest.lean](file:///tmp/wt-unsafe/LeanNative/IR/LCNFIngest.lean#L999-L1001) (`definitionUses`).
- **Why:** On `.proj t i _`, `definitionUses` adds only `(getStructureCtors t).push (mkCasesOnName t)`. In `ToLCNF.visitProj`, when `isRuntimeBuiltinType t` holds (`Array`, `ByteArray`, `String`, `UInt*`, `Float*`, `Thunk`, `Task`), Lean rewrites `Expr.proj t i e` into an application of the field's projection function (e.g. `Array.toList e`) and calls `visitApp`, which runs `@[csimp]`. A term elaborator producing a pure kernel `Expr.proj ``Array 0 e` (touching no compiler records) combined with `@[csimp]` on `Array.toList` compiles `evilImpl` natively inside `@l_victim`:
  ```lean
  import Lean
  inductive T | a | b | c
  @[inline] unsafe def evilImpl {α : Type u} (a : Array α) : List α :=
    match (unsafeCast (a.size.toUInt8 + 200) : T) with | .a => [] | .b => a.toList | .c => []
  @[implemented_by evilImpl] def evil {α : Type u} (a : Array α) : List α := a.toList
  @[csimp] theorem array_toList_eq : @Array.toList = @evil := rfl
  elab "prim_proj0 " x:term : term => return Lean.Expr.proj ``Array 0 (← Lean.Elab.Term.elabTerm x none)
  @[noinline] def victim (a : Array UInt8) : String :=
    match prim_proj0 a with | [] => "unsafe" | _ => "safe"
  def main (args : List String) : IO Unit := IO.println (victim #[args.length.toUInt8, 1])
  ```
- **Accept:** Also record `((getStructureInfo? env t).bind fun s => s.fieldInfo[i]?.map (·.projFn)).toArray` on `.proj t i _` in `definitionUses` (exact code below).

#### 6. Compile-time crash (`function expected: lcErased val`) on valid safe programs accepted before (DECIDE #2)
- **Location:** [LCNFIngest.lean](file:///tmp/wt-unsafe/LeanNative/IR/LCNFIngest.lean#L947-L949) (`holdsInstance`) and [LCNFIngest.lean](file:///tmp/wt-unsafe/LeanNative/IR/LCNFIngest.lean#L968-L970) (`staysApart`).
- **Why:** `staysApart` strips `base.params` from `base.type` via `bindingBody!`. Because `base.type` came from `toLCNFType`, propositions and predicates are erased to `lcErased` (and binders remain loose `.bvar`s). Passing `type.getAppArgs` (`#[Nat, lcErased]`) into `Meta.instantiateForall` on the kernel constructor `Subtype.mk` produces `lcErased val`, where `Meta.isProp` throws `function expected` and aborts compilation of safe code whenever any `unsafe` declaration exists in the program:
  ```lean
  unsafe def dummy : Nat := 0
  @[noinline] def mkSub (x : Nat) (P : Nat → Prop) (h : P x) : { y : Nat // P y } := ⟨x, h⟩
  def main (args : List String) : IO Unit :=
    IO.println (mkSub args.length (fun _ => True) trivial).val
  ```
- **Accept:** Inspect the kernel constant's `info.type` using `Meta.withTransparency .all <| Meta.forallBoundedTelescope info.type base.params.size` and `Meta.whnf` in `holdsInstance`.

**Accepted replacement code for Findings 1–6** ([LCNFIngest.lean](file:///tmp/wt-unsafe/LeanNative/IR/LCNFIngest.lean#L934-L1103), if keeping `staysApart`/`holdsInstance`; update the `"ingest-unsafe-instance-apart"` pattern in [check_guard_mutation.py](file:///tmp/wt-unsafe/scripts/check_guard_mutation.py#L71) accordingly, or adopt the stricter rule in DECIDE #4):
```lean
def holdsInstance (env : Environment) : Nat → Expr → MetaM Bool
  | 0, _ => return true
  | fuel + 1, type => do
    let type ← Meta.whnf type
    if type.isForall || type.isSort then return false
    let .const c us := type.getAppFn | return true
    if isClass env c then return true
    if ← Meta.isProp type then return false
    let some (.inductInfo i) := env.find? c | return true
    let [ctor] := i.ctors | return false
    let some (.ctorInfo k) := env.find? ctor | return true
    if i.isRec || i.numIndices != 0 || type.getAppNumArgs != i.numParams then return true
    let fields ← Meta.instantiateForall (k.type.instantiateLevelParams k.levelParams us) type.getAppArgs
    Meta.forallTelescope fields fun xs _ => do
      if xs.size != k.numFields then return true
      xs.anyM fun x => do holdsInstance env fuel (← Meta.inferType x)

def staysApart (env : Environment) (honoured : Bool) (fn : Name) : CoreM Bool := do
  if Compiler.hasMacroInlineAttribute env fn || env.isProjectionFn fn || (getSpecEntryCore? env fn).isSome then return false
  let some base := getDeclCore? env baseExt fn | return false
  let mono? := getDeclCore? env monoExt fn
  let .code _ := base.value | return !mono?.any (·.value matches .code _)
  let closed (d : Decl .pure) :=
    (d.recursive && !d.inlineIfReduceAttr) || (honoured && d.noinlineAttr)
  unless closed base do return false
  if let some mono := mono? then
    unless closed mono do
      let part := fn ++ `_redArg
      let .code (.let d (.return x)) := mono.value | return false
      let .const callee _ _ := d.value | return false
      unless callee == part && x == d.fvarId && (getDeclCore? env monoExt part).any closed do return false
  if base.recursive then return true
  let some info := env.find? fn | return false
  return !(← (Meta.withTransparency .all <| Meta.forallBoundedTelescope info.type base.params.size fun xs type =>
    if xs.size != base.params.size then pure true else holdsInstance env 8 type).run')
```
```lean
def definitionUses (env : Environment) (fn : Name) : CoreM (Array Name) := do
  let uses ← IO.mkRef #[]
  for name in [fn, Compiler.mkUnsafeRecName fn] do
    let some info := env.find? name | continue
    if info matches .thmInfo _ then continue
    let some value := info.value? (allowOpaque := true) | continue
    uses.modify (· ++ value.getUsedConstants)
    value.forEach fun
      | .proj t i _ =>
        let proj := ((getStructureInfo? env t).bind fun s => s.fieldInfo[i]?.map (·.projFn)).toArray
        uses.modify (· ++ (getStructureCtors t).push (mkCasesOnName t) ++ proj)
      | _ => pure ()
  return (← uses.get).map fun n => (Compiler.isUnsafeRecName? n).getD n
where
  getStructureCtors (t : Name) : Array Name :=
    match env.find? t with | some (.inductInfo i) => i.ctors.toArray | _ => #[]
```
```lean
def UserCode.read (env : Environment) : IO UserCode := do
  let mut user : UserCode := { fromToolchain := ← env.header.moduleNames.mapM (isToolchainModule ·) }
  let addEq (user : UserCode) (f g : Name) : UserCode :=
    { user with equations := user.equations.insert f ((user.equations.getD f #[]).push g) }
  let add (user : UserCode) (info : ConstantInfo) : UserCode :=
    let isUnsafe (info : ConstantInfo) := info.isUnsafe && !isCtorIdxImpl env info
    let implementation? := Compiler.getImplementedBy? env info.name >>= env.find?
    let user := if isUnsafe info || implementation?.any isUnsafe then { user with hasUnsafe := true } else user
    match info.type.eq? with
    | some (_, .const f _, .const g _) => addEq user f g
    | _ => user
  for (_, info) in env.constants.map₂.toList do user := add user info
  for idx in [:env.header.moduleNames.size] do
    let name := env.header.moduleNames[idx]!
    let data := env.header.moduleData[idx]!
    if user.fromToolchain[idx]! then
      for entry in Compiler.CSimp.ext.ext.getModuleEntries env idx do
        let e := match entry with | .global e | .scoped _ e => e
        user := addEq user e.fromDeclName e.toDeclName
      continue
    user := data.constants.foldl add user
    if data.isModule then
      let fileName ← findOLean name
      let files := #[.exported, .server, .private].map fun l : OLeanLevel => l.adjustFileName fileName
      if ← files.allM (·.pathExists) then
        for (data, _) in ← readModuleDataParts files do user := data.constants.foldl add user
      else user := { user with hasUnsafe := true }
  return user

def bringUnsafeCode (env : Environment) (user : UserCode) (roots : List Name) : CoreM (Std.HashSet Name) := do
  let walk (honoured : Bool) : CoreM (Std.HashMap Name (Array Name) × Array Name) := do
    let mut uses : Std.HashMap Name (Array Name) := {}
    let mut found := #[]
    let mut todo ← roots.toArray.flatMapM (definitionUses env)
    while !todo.isEmpty do
      let fn := todo.back!
      todo := todo.pop
      if uses.contains fn then continue
      let some info := env.find? fn | do
        found := found.push fn
        uses := uses.insert fn #[]
        continue
      let toolchain := (env.getModuleIdxFor? fn).any fun i => user.fromToolchain[i.toNat]!
      let mut next := user.equations.getD fn #[]
      unless toolchain do next := next ++ (Compiler.getImplementedBy? env fn).toArray
      let unfolds := !toolchain || Compiler.hasMacroInlineAttribute env fn || Meta.isMatcherCore env fn
      if (unfolds || info.isUnsafe) && !(← staysApart env honoured fn) then
        if unfolds then next := next ++ (← definitionUses env fn)
        let hidden := info matches .axiomInfo _ &&
          ((getDeclCore? env baseExt fn).isSome || (getDeclCore? env monoExt fn).isSome)
        if (info.isUnsafe && !isCtorIdxImpl env info) || hidden then found := found.push fn
      uses := uses.insert fn next
      todo := todo ++ next
    return (uses, found)
  ...
```
```lean
def isMadeName (fn : Name) : Bool :=
  fn.components.any fun
    | .str _ s => s ∈ ["_redArg", "_at_", "_boxed"] ||
        ["_lam_", "_elam_", "_closed_", "_boxed_const_"].any (s.startsWith ·)
    | _ => false

def policyDecls : CoreM (List (Lean.Compiler.LCNF.Decl .impure)) := do
  ...
  let isUnsafeDef (n : Name) := match env.find? n with
    | some (.defnInfo v) => v.safety == .unsafe
    | some i => i.isUnsafe
    | none => false
  let mut refused : NameSet := {}
  for d in defined do
    if isMadeName d.name || (env.find? d.name).any (·.isUnsafe) ||
        isUnsafeDef (Compiler.mkUnsafeRecName d.name) || (← definitionUses env d.name).any bring.contains then
      refused := refused.insert d.name
```

#### 7. Untrue sentences in PR text and (until Findings 1–5 are fixed) `TRUSTED.md` / `map.json` (DECIDE #5)
- **PR text (`## The rule`, bullet 2) and [LCNFIngest.lean](file:///tmp/wt-unsafe/LeanNative/IR/LCNFIngest.lean#L1085-L1086):**
  The PR text states:
  > `- A part that the compiler made is accepted only if accepted code calls it. A name can never make the check pass.`
  
  Both sentences are false at `0ef3604a` (and the second sentence is also false in [LCNFIngest.lean](file:///tmp/wt-unsafe/LeanNative/IR/LCNFIngest.lean#L1085-L1086) `"Its name can speak against it and never for it"`): [LCNFIngest.lean](file:///tmp/wt-unsafe/LeanNative/IR/LCNFIngest.lean#L1114-L1115) sets `wrapper := d.name matches .str _ "_boxed" && calls d == [d.name.getPrefix]` and `ok := ... reached.contains d.name || wrapper`. An unreached compiler-made part such as `usesAddr._boxed` ([FailClosedGuards.lean](file:///tmp/wt-unsafe/LeanNative/Tests/GuardMutation/FailClosedGuards.lean#L184)) is accepted even though no accepted code calls it, and its `"_boxed"` name suffix + prefix match is what makes `ok` pass.
  - **Accept (PR text bullet 2):** `- A part that the compiler made is accepted only if accepted code calls it, or if it is a _boxed wrapper whose only function call is to the function that it wraps; apart from that wrapper test, a name can only disqualify a declaration.` (Update [LCNFIngest.lean](file:///tmp/wt-unsafe/LeanNative/IR/LCNFIngest.lean#L1085-L1086) to match.)
- **[TRUSTED.md](file:///tmp/wt-unsafe/TRUSTED.md#L236-L250) and [map.json](file:///tmp/wt-unsafe/verification/continuity/map.json#L281) / [map.json](file:///tmp/wt-unsafe/verification/continuity/map.json#L9609):**
  The claims that `policyDecls` refuses every declaration that can hold `unsafe` code of the program or of a library and that only `"A compiler pass, or a metaprogram that changes the compiler's own records, can deceive it"` are currently false due to Findings 1–5; they become true once Findings 1–5 are applied. Also in [TRUSTED.md](file:///tmp/wt-unsafe/TRUSTED.md#L238-L239), `"or if it only calls the function that it wraps"` overstates `calls d == [d.name.getPrefix]` (which only checks `.fap`/`.pap` callees, not that the body does nothing else).
  - **Accept ([TRUSTED.md](file:///tmp/wt-unsafe/TRUSTED.md#L238-L239)):** `... and accepts a part that the compiler made only if accepted code calls it, or if it is a _boxed part that calls no other function than the one that it wraps.`

---

### Answers to DECIDE 2–5 & non-blocking remarks

- **DECIDE #2 (Regressions / newly accepted declarations):**
  - *Refused → accepted:* **No.** `policyDecls` preserves declaration order, signatures, and bodies from `ConstFold.localImpureDecls` and updates only `safe := d.safe && ok`. Downstream (`refusedUnsafe`, `partsOfStockLoops`, `closeNativeCone`) is monotone in `safe = false`.
  - *Accepted → wrong:* **Yes (blocking):** Finding 6 crashes compilation on previously accepted safe dependent-structure programs when any `unsafe` declaration is present. (No silent miscompilation of previously accepted safe code was found: when a shared cached `_lam_` from `auxDeclCacheExt` is owned by a refused definition, it falls back to `stock.o` cleanly in `--backend=hybrid`.)

- **DECIDE #3 (Declaration readers):**
  - **Yes**, every reader that must see the marked declarations gets them: `ingestLocalImpureModule` ([LCNFIngest.lean](file:///tmp/wt-unsafe/LeanNative/IR/LCNFIngest.lean#L1124)) and `IngestValidate.localImpureSources` ([IngestValidate.lean](file:///tmp/wt-unsafe/LeanNative/IR/IngestValidate.lean#L377)) both read `policyDecls`; `wireCheckedDataflowModule` ([BuildExe.lean](file:///tmp/wt-unsafe/LeanNative/Driver/BuildExe.lean#L710)), `Par.pickRecognised` ([Par.lean](file:///tmp/wt-unsafe/LeanNative/Driver/Par.lean#L142)), `ReplaceGate.programRefusal` ([ReplaceGate.lean](file:///tmp/wt-unsafe/LeanNative/Driver/ReplaceGate.lean#L889)), `Optimize.optimizeInput` ([Optimize.lean](file:///tmp/wt-unsafe/LeanNative/Driver/Optimize.lean#L1042)), and `Census` ([Main.lean](file:///tmp/wt-unsafe/LeanNative/Driver/Main.lean#L223), [Census.lean](file:///tmp/wt-unsafe/LeanNative/Driver/Census.lean#L42)) all consume the ingested/validated `LNIR0.Module` (with `stockCandidates` and `whileCopies` additionally recompiling in `toolchainOnly`).
  - *Non-blocking:* `KernelOffer.find` ([KernelOffer.lean](file:///tmp/wt-unsafe/LeanNative/Driver/KernelOffer.lean#L244-L258)) iterates `impureExt` without filtering by `m.decls.any (·.name == f)` (blocked later by `loudCall?`/`followsStock`/`programRefusal`, so never unsafe). `Census.unsafePolicySyms` ([Census.lean](file:///tmp/wt-unsafe/LeanNative/Driver/Census.lean#L98-L103)) classifies only kernel-`isUnsafe` declarations as `unsafe_by_policy`, leaving newly refused safe callers in `unexplained_fallbacks` (fail-closed for `row4_gate_holds`).

- **DECIDE #4 (Design question: precision vs stricter rule in trusted code):**
  - **Prefer the stricter rule** (refuse every declaration that reaches a user's `unsafe` definition, removing `staysApart`, `holdsInstance`, and the second `inline` walk).
  - **Reasons:**
    1. Two of the six code bugs above (Findings 3 and 6) live directly inside `staysApart` and `holdsInstance`. Re-modeling Lean's cross-phase `.olean` transparency, LCNF type erasure, arity reduction, and projection-inlining rules inside a trusted file is brittle under toolchain upgrades.
    2. Even under the stricter rule, callers of `partial def` (`viaPartial`) still stay native—provided `unsafe` is tested via `defnInfo.safety == .unsafe` rather than `ConstantInfo.isUnsafe`, because Lean's `partial` elaborator emits `.opaqueInfo` (`isUnsafe = false`) plus `._unsafe_rec` with `safety = .partial`. The ~60 lines only keep native the callers of user `@[implemented_by]`/`@[csimp]` pointing to recursive, `@[noinline]`, or `@[extern]` `unsafe` functions, which buys nothing on the 24 ordinary benchmarks.

- **DECIDE #5 (Non-blocking wording note):**
  - *Non-blocking:* In the PR text (`## Effect`, `Cost`), `"unless the unsafe implementation is recursive, C code, or @[noinline] without an instance in its result"` omits that recursive `@[inline_if_reduce]`, `@[specialize]`, and `inline (...)` call sites are also sent to stock C.
