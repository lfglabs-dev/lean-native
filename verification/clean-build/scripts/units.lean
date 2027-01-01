import CleanBuild.Clean
/-! Small tests of functions of `Clean.lean` that no file reaches in every case. `lake env lean scripts/units.lean` -/
open Lean CleanBuild

/-! Names of the compiler. -/
def own := [`f, `T.ctorElim]
#guard [`f, `f._redArg, `f._redArg._boxed, `f._closed_12, `f._lam_0._boxed, `f._boxed_const_1, `T.ctorElim._redArg, `List.map._at_.f.spec_0,
  `IO.print._at_.IO.println._at_.f.spec_0.spec_0._boxed, `g._at_.f._lam_1.spec_3].all (ofOwn own)
#guard [`g, `f.g, `f._redArg.g, `f._closed_, `f._closed_x, `f._closed, `f._override, `f._impl, `f._unsafe_rec, `T.casesOn, `T.ctorElim.x, `T,
  `f._at_.g.spec_0, `List.map._at_.g.spec_0, `List.map._at_.f.spec_, `List.map._at_.f, `spec_0, `_redArg, .num `f 1, .anonymous].all (!ofOwn own ·)

/-! The symbol in C can be read back to the name, so another name is another symbol, and `Main.lean` has to compare names alone. Measured for all code of
this Lean, and on names made of what is special in symbols. -/
def readBack (n : Name) : Bool := Name.demangle? (n.mangle "") == some n
run_cmd do
  let env ← getEnv
  let mut k : Nat := 0
  for i in [0:env.header.moduleNames.size] do
    for d in IR.declMapExt.getModuleEntries env i ++ IR.declMapExt.getModuleIREntries env i do
      k := k + 1
      unless readBack d.name do throwError "the symbol of {d.name} can be read as another name"
  let parts : List (Name → Name) := (["", "a", "_", "__", "0", "00", "_0", "a_", "_a", "x", "_x41", "u", "_u", "é", "0a", "_boxed", "00a", ".", "a_0", "_00", "_U", "𝔸"].map
    fun s n => .str n s) ++ [0, 1, 10].map fun i n => .num n i
  for f in parts do for g in parts do for h in parts do
    for n in [f .anonymous, g (f .anonymous), h (g (f .anonymous))] do unless readBack n do throwError "the symbol of {repr n} can be read as another name"
  logInfo m!"{k} functions with code"

/-! The comparison of constants: one difference at a time. -/
def u := mkLevelParam `u
def ty (n : Name) (i : BinderInfo) (d : MData) (l : Level) : Expr := .forallE n (.mdata d (.sort l)) (.sort l) i
def c (n : Name := `x) (i : BinderInfo := .default) (d : MData := ⟨[(`borrowed, .ofBool true)]⟩) (us : List Name := [`u]) (l : Level := u)
    (val : Expr := mkConst `a) (h : ReducibilityHints := .abbrev) (s : DefinitionSafety := .safe) (all : List Name := [`c]) : ConstantInfo :=
  .defnInfo { name := `c, levelParams := us, type := ty n i d l, value := val, hints := h, safety := s, all }
unsafe def same' (x y : ConstantInfo) : Bool := sameButNames x y && sameButNames y x
@[implemented_by same'] opaque same (x y : ConstantInfo) : Bool
def letE (n : Name) (nondep : Bool) : Expr := .letE n (mkConst `a) (mkConst `b) (.bvar 0) nondep
def rule (r : Expr) (n : Nat := 0) : ConstantInfo := .recInfo {
  name := `r, levelParams := [], type := mkConst `a, all := [`T], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 0,
  rules := [{ ctor := `k, nfields := n, rhs := r }], k := false, isUnsafe := false }
#guard same (c) (c)
#guard same (c) (c (n := `y))
#guard same (c) (c (us := [`v]) (l := mkLevelParam `v))
#guard same (c (val := letE `x true)) (c (val := letE `y true))
#guard same (c (us := [`u, `v]) (val := mkConst `a [u, mkLevelParam `v])) (c (us := [`v, `u]) (l := mkLevelParam `v) (val := mkConst `a [mkLevelParam `v, u]))
#guard [c (i := .implicit), c (i := .instImplicit), c (d := {}), c (d := ⟨[(`borrowed, .ofBool false)]⟩), c (d := ⟨[(`other, .ofBool true)]⟩),
  c (d := ⟨[(`borrowed, .ofBool true), (`other, .ofBool true)]⟩), c (d := ⟨[(`borrowed, .ofNat 1)]⟩), c (us := [`v]), c (us := [`u, `v]), c (us := []),
  c (l := .succ u), c (val := mkConst `b), c (val := .mdata {} (mkConst `a)), c (h := .opaque), c (h := .regular 1), c (s := .partial),
  c (s := .unsafe), c (all := []), c (all := [`c, `d])].all (!same (c) ·)
#guard !same (c (val := letE `x true)) (c (val := letE `x false))
#guard !same (c (us := [`u, `v]) (val := mkConst `a [u, mkLevelParam `v])) (c (us := [`v, `u]) (val := mkConst `a [mkLevelParam `v, u]))
#guard !same (c (us := [`u, `u])) (c (us := [`u, `v]))
#guard !same (c (val := .bvar 0)) (c (val := .bvar 1))
#guard !same (c (val := mkRawNatLit 1)) (c (val := mkRawNatLit 2))
#guard !same (c (val := .proj `P 0 (mkConst `a))) (c (val := .proj `P 1 (mkConst `a)))
#guard !same (c (val := .proj `P 0 (mkConst `a))) (c (val := .proj `Q 0 (mkConst `a)))
#guard !same (c (val := .lam `x (mkConst `a) (.bvar 0) .default)) (c (val := .lam `x (mkConst `a) (.bvar 0) .implicit))
#guard same (rule (.lam `x (mkConst `a) (.bvar 0) .default)) (rule (.lam `y (mkConst `a) (.bvar 0) .default))
#guard !same (rule (.lam `x (mkConst `a) (.bvar 0) .default)) (rule (.lam `x (mkConst `a) (.bvar 0) .implicit))
#guard !same (rule (mkConst `a)) (rule (mkConst `a) 1)
#guard !same (rule (mkConst `a)) (rule (mkConst `b))

/-! What takes an object apart: all that Lean makes for the structure, the structure's own parts, and no function of `cells`. -/
def apartBy (n : Name) : Bool := takesApart (fun _ => false) (.app (mkConst n) (mkConst `a)) == some n
#guard [``ST.Ref.mk, ``ST.Ref.ref, ``ST.Ref.h, ``ST.Ref.rec, ``ST.Ref.recOn, ``ST.Ref.casesOn, ``ST.Ref.noConfusion, ``ST.Ref.noConfusionType, ``ST.Ref.mk.inj,
  ``ST.RefPointed, ``IO.Promise.casesOn, ``IO.Promise.rec, mkPrivateNameCore `Init.System.Promise `IO.Promise.mk, mkPrivateNameCore `Init.System.Promise `IO.Promise.prom,
  ``ST.Internal.Void, `ST.Ref.new_in_a_later_Lean].all apartBy
#guard [``ST.Ref, ``IO.Ref, ``IO.Promise, `ST.Reference].all (!apartBy ·)
#guard cells.all fun (t, uses) => takesApart (fun _ => false) (.proj t 0 (.bvar 0)) == some t && uses.all fun s => !apartBy (t.str s)
#guard (takesApart (fun _ => false) (.proj ``Prod 0 (mkConst ``ST.Ref))).isNone
#guard (takesApart (· == `ST.Ref.mine) (mkConst `ST.Ref.mine)).isNone -- a function of the file with such a name
run_cmd do
  let env ← getEnv
  for (t, uses) in cells do for s in uses do unless env.contains (t.str s) do throwError "{t} has no {s} in this Lean"
/-- The constant on which the computation of a type stops, if that has no body. -/
partial def stuck (e : Expr) : MetaM (Option Name) := do
  let e ← Meta.withTransparency .all (Meta.whnf e)
  let some info := (← getEnv).find? (e.getAppFn.constName?.getD .anonymous) | (match e.getAppFn with | .proj _ _ b => stuck b | _ => return none)
  if info matches .opaqueInfo _ then return some info.name
  if (← getProjectionFnInfo? info.name).isNone then return none
  let some b := e.getAppArgs.back? | return none
  stuck b
-- each type of `Init` and `Std` with a type as parameter, and with a field whose type is an object of its own
run_meta do
  let env ← getEnv
  let mut found : Array Name := #[]
  for (n, i) in env.constants.map₁.toArray do
    let .ctorInfo v := i | continue
    unless (env.getModuleIdxFor? n).any fun i => [`Init, `Std].contains env.header.moduleNames[i]!.getRoot do continue
    let has ← Meta.forallTelescope v.type fun xs _ => do
      unless ← (xs.extract 0 v.numParams).anyM fun x => return (← Meta.inferType x).isSort do return false
      (xs.extract v.numParams xs.size).anyM fun x => do try Meta.forallTelescopeReducing (← Meta.inferType x) fun _ b => return (← stuck b).isSome catch _ => return false
    if has && !found.contains v.induct then found := found.push v.induct
  let world := [``ST.Out, ``EST.Out]                                -- the state, which has the type `ST.Internal.Void`
  let typed := [``TypeName]                                         -- the type of the object names the parameter
  let beside := [``Std.Mutex, ``Std.RecursiveMutex, ``Std.SharedMutex] -- a lock, and an `IO.Ref` of the parameter beside it
  let sorted (ns : List Name) := (ns.toArray.qsort Name.lt).toList
  unless sorted found.toList == sorted (cells.map (·.1) ++ world ++ typed ++ beside) do throwError "other types have an object and a parameter: {found}"

/-! The lists of extensions: every name is one of this Lean, and no name is in both lists or read by `Claims.lean`. -/
def readNames : List Name := tagNames ++ [Compiler.inlineAttrs.ext.name, reducibilityCoreExt.name, Compiler.specializeAttr.ext.name,
  Meta.instanceExtension.ext.name, classExtension.name, declRangeExt.name, Meta.Match.Extension.extension.name, Compiler.LCNF.baseExt.name,
  projectionFnInfoExt.name, Compiler.CSimp.ext.ext.name, Compiler.implementedByAttr.ext.name]
run_cmd do
  let known := (← (persistentEnvExtensionsRef.get : IO _)).map (·.name)
  let all := readNames ++ madeAgain ++ withoutEffect
  for n in all do unless known.contains n do throwError "{n} is no extension of this Lean"
  unless all.eraseDups.length == all.length do throwError "a name is there twice"
  let others := known.filter (!all.contains ·)
  logInfo m!"{known.size} extensions, {readNames.length} read, {madeAgain.length} made again, {withoutEffect.length} without effect, {others.size} refused:\n{others}"

/-! What shows something and is an argument of its own for the kernel: `shows` has all of `Init` and `Std` but those that are named here. -/
run_cmd do
  let env ← getEnv
  let ours (n : Name) : Bool := (env.getModuleIdxFor? n).any fun i => [`Init, `Std].contains env.header.moduleNames[i]!.getRoot
  let another (n : Name) : Bool := isExtern env n || (Compiler.getImplementedBy? env n).isSome
  let mut argument : Array Name := #[]
  for (n, i) in env.constants.map₁.toArray do
    if let .defnInfo d := i then
      let rec body : Expr → Expr | .lam _ _ b _ | .mdata _ b | .letE _ _ _ b _ => body b | e => e.getAppFn
      if d.safety == .safe && ours n && another n && (body d.value).isBVar then argument := argument.push (privateToUserName n)
  let marks := [``Array, ``ByteArray, ``FloatArray, ``String].flatMap fun t => [t.str "markLinear", t.str "propagateMark"] -- a panic for a shared object, if `LEAN_ABORT_ON_NONLINEAR` is set
  let pointers := [``dbgSleep, ``ShareCommon.shareCommon', ``withIsExclusive, ``withPtrAddr, `Std.Tactic.BVDecide.BVExpr.withPtrEq, `Std.Tactic.BVDecide.BVLogicalExpr.withPtrEq] -- show nothing; `dbgSleep` changes time only
  let sorted (ns : List Name) := (ns.toArray.qsort Name.lt).toList
  unless sorted argument.toList == sorted (shows ++ marks ++ pointers) do throwError "other functions give their argument: {argument}"
  -- a function of `Init` or `Std` does not reach one of `shows` by a replacement alone: `shown?` reads terms
  let reach (start : Name) : Bool := (walk #[start] fun n => if shows.contains n then .error n else match env.find? n with
    | none | some (.thmInfo _) => .ok #[]
    | some i => .ok (LeanNative.Replace.Gate.mentions i)).isSome
  let mut pairs : Array (Name × Name) := (Compiler.CSimp.ext.getState env).map.toList.toArray.map fun (f, e) => (f, e.toDeclName)
  for (n, _) in env.constants.map₁.toArray do
    if let some g := Compiler.getImplementedBy? env n then pairs := pairs.push (n, g)
    if env.contains (Compiler.mkUnsafeRecName n) then pairs := pairs.push (n, Compiler.mkUnsafeRecName n)
  for (f, g) in pairs do if ours f && reach g && !reach f then throwError "{f} reaches what shows something only by {g}"
  logInfo m!"{pairs.size} replacements in this Lean"

/-! Every recursive function of this Lean that has a value and code of its own is seen as a recursion. A `partial def` is opaque, and refused. -/
run_cmd do
  let env ← getEnv
  let consts : Std.HashMap Name ConstantInfo := env.constants.fold (fun m n i => m.insert n i) {}
  let mut count := (0 : Nat)
  for (u, i) in consts do
    if let (some f, .defnInfo d) := (Compiler.isUnsafeRecName? u, i) then
      if let some (.defnInfo g) := consts[f]? then
        if d.value.getUsedConstants.any d.all.contains then
          count := count + 1
          unless recursion env consts g.value do throwError "{f} is not seen as a recursion"
  logInfo m!"{count} recursive functions"

/-! What a claimed function may not reach, for what no source and no file of the corpus gets so far with: raw constants, and the two entries of the list. -/
def raw (n : Name) (v : Expr) (s : DefinitionSafety := .safe) : ConstantInfo :=
  .defnInfo { name := n, levelParams := [], type := mkConst ``UInt64, value := v, hints := .abbrev, safety := s, all := [n] }
def with' (env : Environment) (is : List ConstantInfo) : Environment := .ofKernelEnv (is.foldl (hidden% Lean.Environment Lean.Kernel.Environment.add) env.toKernelEnv)
run_cmd do
  let env := with' (← getEnv) [raw `good (mkConst ``UInt64.add), raw `unsafe_ (mkConst ``UInt64.add) .unsafe, raw `partial_ (mkConst ``UInt64.add) .partial,
    raw `rec_ (mkConst ``UInt64.add), raw (Compiler.mkUnsafeRecName `rec_) (mkConst ``Task.spawn) .partial,
    raw `fine (mkConst ``UInt64.add), raw (Compiler.mkUnsafeRecName `fine) (mkConst (Compiler.mkUnsafeRecName `fine)) .partial,
    .axiomInfo { name := `ax, levelParams := [], type := mkConst ``UInt64, isUnsafe := false }]
  for (n, want) in ([(`good, none), (`unsafe_, some `unsafe_), (`partial_, some `partial_), (`rec_, some ``Task.spawn), (`fine, none), (`ax, some `ax), (`nowhere, some `nowhere),
      (``Option.some, some ``Option), (``Option.rec, some ``Option), (``Nat.rec, none), (``Nat.succ, none), (``Inhabited.mk, none), (``Eq.rec, none), (``rfl, none),
      (``Nat.zero_add, none), (``Quot.mk, some ``Quot.mk), (``withPtrEq, some ``withPtrEq), (``dbgTrace, some ``dbgTrace), (``Nat.repr, some ``Nat.repr), (``Nat.add, none)] : List (Name × Option Name)) do
    unless beyond? env n == want do throwError "{n} leads to {beyond? env n}"
  if isExtern env ``Nat.repr || (Compiler.getImplementedBy? env ``Nat.repr).isNone then throwError "`Nat.repr` has no longer only another body"
-- a proof that rests on an axiom, and a name that its text does not give back
run_meta do
  let word := mkConst ``UInt64
  let false' := mkConst ``False
  let fn (m : Name) (body : Expr) : ConstantInfo := .defnInfo {
    name := m, levelParams := [], type := .forallE `n word word .default, value := .lam `n word body .default,
    hints := .abbrev, safety := .safe, all := [m] }
  let odd := `f ++ .str .anonymous "a»b"
  let consts := [fn `f (.bvar 0), fn odd (.bvar 0), fn `onSorry (mkApp2 (mkConst ``False.elim [1]) word (mkConst `no)),
    .thmInfo { name := `no, levelParams := [], type := false', value := mkApp2 (mkConst ``sorryAx [0]) false' (mkConst ``true), all := [`no] }]
  let env := with' (← getEnv) consts
  let names := consts.map (·.name)
  let ctx : Ctx := {
    base := env, consts := names.zip consts |>.foldl (fun m (n, c) => m.insert n c) {}, claims := {}, compiled := names.foldl (·.insert ·) {}, inline := {}, reducibility := {},
    specialize := {}, tags := {}, instances := {}, implementedBy := {} }
  let (got, st) ← withEnv env ((claimed.run ctx).run {})
  unless got == #[`f] && st.notes.toList == [("not claimed, a proof in it rests on an axiom", `onSorry)] do throwError "claimed: {got}, {st.notes.map (·.1)}"
