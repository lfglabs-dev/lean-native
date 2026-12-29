import LeanNative.Proofs.Lowering.RtScope

/-!
# LNIR0 runs whose reference counts agree with C (`RtKeeps`)

`Keeps Safe prog env h c`: every heap that a run of `c` from `h` goes through is in `Safe`. It is stated with an
invariant, as for any program: a set of configurations that holds the start, that every step keeps, and whose heaps are
`Safe`. `keepsN_keeps` gives the invariant of a run with a bounded depth, and `keeps_true` the one for `Safe := True`.

`ReadsCtors prog env h c`: every field that the run reads is a field of a constructor object, and so is every
object that it reuses. `Keeps.reads` joins the two.
-/

namespace LeanNative.Proofs.Lowering.RtSim

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Proofs.Lowering.ObjRel

/-- A set of configurations: environment, join points, heap, code, and what must hold when the code returns. -/
abbrev Configs := VarEnv → JPEnv → Heap → Code → (Val → Heap → Prop) → Prop

/-- `I` holds only at heaps in `Safe`, and each step of LNIR0 that starts in `I` ends in `I`. `rcInc` and `rcDec` with a
count `n` are `n` calls in the emitted code, so the heaps between them count too. A `guard` is not in the fragment. -/
structure Inv (Safe : SafeHeap) (prog : ProgEnv) (I : Configs) : Prop where
  safe : ∀ {env jps h c S}, I env jps h c S → Safe h
  ret : ∀ {env jps h x v S}, I env jps h (.ret x) S → env.lookup? x = some v → S v h
  letLit : ∀ {env jps h d ty l k S}, I env jps h (.letLit d ty l k) S → I (env.bind d (evalLit l)) jps h k S
  letOp : ∀ {env jps h d ty op args k S vals v}, I env jps h (.letOp d ty op args k) S →
    args.mapM env.lookup? = some vals → evalPrimOp op vals h = some v → I (env.bind d v) jps h k S
  alloc : ∀ {env jps h d tag objs scs k S vals ps v h'}, I env jps h (.alloc d tag objs scs k) S →
    objs.mapM env.lookup? = some vals → scs.mapM (scPair env) = some ps → heapAlloc h tag vals (layoutScalars ps) = some (v, h') →
    I (env.bind d v) jps h' k S
  reuse : ∀ {env jps h d x tag objs scs k S sv vals ps v h'}, I env jps h (.reuse d x tag objs scs k) S →
    env.lookup? x = some sv → objs.mapM env.lookup? = some vals → scs.mapM (scPair env) = some ps →
    heapReuse h sv tag vals (layoutScalars ps) = some (v, h') → I (env.bind d v) jps h' k S
  rcInc : ∀ {env jps h x n k S v h'}, I env jps h (.rcInc x n k) S → env.lookup? x = some v → heapRcInc h v n = some h' →
    (∀ j h1, j ≤ n → heapRcInc h v j = some h1 → Safe h1) ∧ I env jps h' k S
  rcDec : ∀ {env jps h x n k S v h'}, I env jps h (.rcDec x n k) S → env.lookup? x = some v → heapRcDec h v n = some h' →
    (∀ j h1, j ≤ n → heapRcDec h v j = some h1 → Safe h1) ∧ I env jps h' k S
  callInternal : ∀ {env jps h dst ty f args k S vals d cenv}, I env jps h (.call dst ty f args k) S →
    args.mapM env.lookup? = some vals → prog.decls.find? (·.name == f) = some d → bindParamList d.params vals [] = some cenv →
    I cenv [] h d.body fun v h' => I (env.bind dst v) jps h' k S
  /-- Whatever is known of the result of a declared function, the results in `I` are possible ones too. -/
  callExtern : ∀ {env jps h dst ty f args k S vals Q}, I env jps h (.call dst ty f args k) S →
    args.mapM env.lookup? = some vals → prog.decls.find? (·.name == f) = none → prog.extCall f vals h Q →
    ∃ Q', prog.extCall f vals h Q' ∧ ∀ v h', Q' v h' → Q v h' ∧ I (env.bind dst v) jps h' k S
  cases : ∀ {env jps h x alts d? S v env' b}, I env jps h (.cases x alts d?) S → env.lookup? x = some v →
    matchCases v h env alts d? = some (env', b) → I env' jps h b S
  jp : ∀ {env jps h id params body k S}, I env jps h (.jp id params body k) S →
    I env (JPEntry.mk id params env jps body :: jps.filter (fun e => e.id != id)) h k S
  jmp : ∀ {env jps h id args S vals params cenv cjps body env'}, I env jps h (.jmp id args) S →
    args.mapM env.lookup? = some vals → jps.find? (fun e => e.id == id) = some (JPEntry.mk id params cenv cjps body) →
    bindParamList params vals cenv = some env' →
    I env' (JPEntry.mk id params cenv cjps body :: cjps.filter (fun e => e.id != id)) h body S

/-- **Every heap of the run is in `Safe`.** -/
def Keeps (Safe : SafeHeap) (prog : ProgEnv) (env : VarEnv) (h : Heap) (c : Code) : Prop :=
  ∃ I : Configs, Inv Safe prog I ∧ I env [] h c fun _ _ => True

/-- In the configurations of `I`, every field read and every `reuse` has a constructor object as its argument. -/
structure ReadsIn (I : Configs) : Prop where
  letOp : ∀ {env jps h d ty op args k S vals}, I env jps h (.letOp d ty op args k) S →
    args.mapM env.lookup? = some vals → ReadsCtor op vals h
  reuse : ∀ {env jps h d x tag objs scs k S sv}, I env jps h (.reuse d x tag objs scs k) S →
    env.lookup? x = some sv → CtorObj h sv

/-- **The run reads fields of constructor objects only, and reuses no other object.** -/
def ReadsCtors (prog : ProgEnv) (env : VarEnv) (h : Heap) (c : Code) : Prop :=
  ∃ I : Configs, Inv (fun _ => True) prog I ∧ ReadsIn I ∧ I env [] h c fun _ _ => True

/-- Two properties of a run have one invariant. -/
theorem Keeps.reads {Safe : SafeHeap} {prog : ProgEnv} {env : VarEnv} {h : Heap} {c : Code} (hK : Keeps Safe prog env h c)
    (hR : ReadsCtors prog env h c) : ∃ I : Configs, Inv Safe prog I ∧ ReadsIn I ∧ I env [] h c fun _ _ => True := by
  obtain ⟨I, hI, i⟩ := hK
  obtain ⟨J, hJ, hr, j⟩ := hR
  refine ⟨fun env jps h c S => ∃ S1 S2, I env jps h c S1 ∧ J env jps h c S2 ∧ ∀ v h', S1 v h' → S2 v h' → S v h', ?_, ?_,
    _, _, i, j, fun _ _ _ _ => trivial⟩
  · constructor
    case safe => rintro _ _ _ _ _ ⟨_, _, i, j, s⟩; exact hI.safe i
    case ret => rintro _ _ _ _ _ _ ⟨_, _, i, j, s⟩ a; exact s _ _ (hI.ret i a) (hJ.ret j a)
    case letLit => rintro _ _ _ _ _ _ _ _ ⟨_, _, i, j, s⟩; exact ⟨_, _, hI.letLit i, hJ.letLit j, s⟩
    case letOp => rintro _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, i, j, s⟩ a b; exact ⟨_, _, hI.letOp i a b, hJ.letOp j a b, s⟩
    case alloc =>
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, i, j, s⟩ a b c
      exact ⟨_, _, hI.alloc i a b c, hJ.alloc j a b c, s⟩
    case reuse =>
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, i, j, s⟩ a b c d
      exact ⟨_, _, hI.reuse i a b c d, hJ.reuse j a b c d, s⟩
    case rcInc =>
      rintro _ _ _ _ _ _ _ _ _ ⟨_, _, i, j, s⟩ a b
      exact ⟨(hI.rcInc i a b).1, _, _, (hI.rcInc i a b).2, (hJ.rcInc j a b).2, s⟩
    case rcDec =>
      rintro _ _ _ _ _ _ _ _ _ ⟨_, _, i, j, s⟩ a b
      exact ⟨(hI.rcDec i a b).1, _, _, (hI.rcDec i a b).2, (hJ.rcDec j a b).2, s⟩
    case callInternal =>
      rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, i, j, s⟩ a b c
      exact ⟨_, _, hI.callInternal i a b c, hJ.callInternal j a b c, fun _ _ p q => ⟨_, _, p, q, s⟩⟩
    case callExtern =>
      rintro _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, i, j, s⟩ a b c
      obtain ⟨Q1, h1, h2⟩ := hI.callExtern i a b c
      obtain ⟨Q2, h3, h4⟩ := hJ.callExtern j a b h1
      exact ⟨Q2, h3, fun v h' q => ⟨(h2 v h' (h4 v h' q).1).1, _, _, (h2 v h' (h4 v h' q).1).2, (h4 v h' q).2, s⟩⟩
    case cases => rintro _ _ _ _ _ _ _ _ _ _ ⟨_, _, i, j, s⟩ a b; exact ⟨_, _, hI.cases i a b, hJ.cases j a b, s⟩
    case jp => rintro _ _ _ _ _ _ _ _ ⟨_, _, i, j, s⟩; exact ⟨_, _, hI.jp i, hJ.jp j, s⟩
    case jmp =>
      rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, i, j, s⟩ a b c
      exact ⟨_, _, hI.jmp i a b c, hJ.jmp j a b c, s⟩
  · constructor
    case letOp => rintro _ _ _ _ _ _ _ _ _ _ ⟨_, _, i, j, s⟩ a; exact hr.letOp j a
    case reuse => rintro _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, i, j, s⟩ a; exact hr.reuse j a

/-- If the laws hold for all heaps, then nothing is asked of the counts. -/
theorem keeps_true (prog : ProgEnv) (env : VarEnv) (h : Heap) (c : Code) : Keeps (fun _ => True) prog env h c := by
  refine ⟨fun _ _ _ _ S => ∀ v h', S v h', ?_, fun _ _ => trivial⟩
  constructor
  case safe => intros; trivial
  case ret => intro _ _ _ _ _ _ hi _; exact hi _ _
  case rcInc => intro _ _ _ _ _ _ _ _ _ hi _ _; exact ⟨fun _ _ _ _ => trivial, hi⟩
  case rcDec => intro _ _ _ _ _ _ _ _ _ hi _ _; exact ⟨fun _ _ _ _ => trivial, hi⟩
  case callInternal => intro _ _ _ _ _ _ _ _ _ _ _ _ hi _ _ _ _ _; exact hi
  case callExtern => intro _ _ _ _ _ _ _ _ _ _ Q hi _ _ hq; exact ⟨Q, hq, fun v h' q => ⟨q, hi⟩⟩
  case letLit => intro _ _ _ _ _ _ _ _ hi; exact hi
  case letOp => intro _ _ _ _ _ _ _ _ _ _ _ hi _ _; exact hi
  case alloc => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hi _ _ _; exact hi
  case reuse => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi _ _ _ _; exact hi
  case cases => intro _ _ _ _ _ _ _ _ _ _ hi _ _; exact hi
  case jp => intro _ _ _ _ _ _ _ _ hi; exact hi
  case jmp => intro _ _ _ _ _ _ _ _ _ _ _ _ hi _ _ _; exact hi

/-- The run of `c` goes through heaps in `Safe` only and needs at most `n` steps in depth. When it returns, `S` holds. -/
def keepsN (Safe : SafeHeap) (prog : ProgEnv) : Nat → Configs
  | 0, _, _, _, _, _ => False
  | n + 1, env, jps, h, c, S => Safe h ∧ match c with
    | .ret x => ∀ v, env.lookup? x = some v → S v h
    | .letLit d _ l k => keepsN Safe prog n (env.bind d (evalLit l)) jps h k S
    | .letOp d _ op args k => ∀ vals v, args.mapM env.lookup? = some vals → evalPrimOp op vals h = some v →
        keepsN Safe prog n (env.bind d v) jps h k S
    | .alloc d tag objs scs k => ∀ vals ps v h', objs.mapM env.lookup? = some vals → scs.mapM (scPair env) = some ps →
        heapAlloc h tag vals (layoutScalars ps) = some (v, h') → keepsN Safe prog n (env.bind d v) jps h' k S
    | .reuse d x tag objs scs k => ∀ sv vals ps v h', env.lookup? x = some sv → objs.mapM env.lookup? = some vals →
        scs.mapM (scPair env) = some ps → heapReuse h sv tag vals (layoutScalars ps) = some (v, h') →
        keepsN Safe prog n (env.bind d v) jps h' k S
    | .rcInc x m k => ∀ v h', env.lookup? x = some v → heapRcInc h v m = some h' →
        (∀ j h1, j ≤ m → heapRcInc h v j = some h1 → Safe h1) ∧ keepsN Safe prog n env jps h' k S
    | .rcDec x m k => ∀ v h', env.lookup? x = some v → heapRcDec h v m = some h' →
        (∀ j h1, j ≤ m → heapRcDec h v j = some h1 → Safe h1) ∧ keepsN Safe prog n env jps h' k S
    | .call dst _ f args k => ∀ vals, args.mapM env.lookup? = some vals →
        (∀ d cenv, prog.decls.find? (·.name == f) = some d → bindParamList d.params vals [] = some cenv →
          keepsN Safe prog n cenv [] h d.body fun v h' => keepsN Safe prog n (env.bind dst v) jps h' k S) ∧
        (prog.decls.find? (·.name == f) = none → ∀ Q, prog.extCall f vals h Q →
          ∃ Q', prog.extCall f vals h Q' ∧ ∀ v h', Q' v h' → Q v h' ∧ keepsN Safe prog n (env.bind dst v) jps h' k S)
    | .cases x alts d? => ∀ v env' b, env.lookup? x = some v → matchCases v h env alts d? = some (env', b) →
        keepsN Safe prog n env' jps h b S
    | .jp id params body k =>
        keepsN Safe prog n env (JPEntry.mk id params env jps body :: jps.filter (fun e => e.id != id)) h k S
    | .jmp id args => ∀ vals params cenv cjps body env', args.mapM env.lookup? = some vals →
        jps.find? (fun e => e.id == id) = some (JPEntry.mk id params cenv cjps body) →
        bindParamList params vals cenv = some env' →
        keepsN Safe prog n env' (JPEntry.mk id params cenv cjps body :: cjps.filter (fun e => e.id != id)) h body S
    | .guard _ _ _ => False
    | .unreachable => True

theorem keepsN_mono {Safe prog} : ∀ {n env jps h c} {S S' : Val → Heap → Prop}, (∀ v h, S v h → S' v h) →
    keepsN Safe prog n env jps h c S → keepsN Safe prog n env jps h c S'
  | 0, _, _, _, _, _, _, _, h => h.elim
  | n + 1, env, jps, h, c, S, S', hS, ⟨h0, H⟩ => by
    have ih := @keepsN_mono Safe prog n
    refine ⟨h0, ?_⟩
    cases c with
    | ret => exact fun v hv => hS _ _ (H v hv)
    | letLit => exact ih hS H
    | letOp => exact fun a b c d => ih hS (H a b c d)
    | alloc => exact fun a b c d e f g => ih hS (H a b c d e f g)
    | reuse => exact fun a b c d e f g i j => ih hS (H a b c d e f g i j)
    | rcInc => exact fun a b c d => ⟨(H a b c d).1, ih hS (H a b c d).2⟩
    | rcDec => exact fun a b c d => ⟨(H a b c d).1, ih hS (H a b c d).2⟩
    | call => exact fun a b => ⟨fun d e f g => ih (fun _ _ => ih hS) ((H a b).1 d e f g), fun c Q q => by
        obtain ⟨Q', h1, h2⟩ := (H a b).2 c Q q
        exact ⟨Q', h1, fun v h' q => ⟨(h2 v h' q).1, ih hS (h2 v h' q).2⟩⟩⟩
    | cases => exact fun a b c d e => ih hS (H a b c d e)
    | jp => exact ih hS H
    | jmp => exact fun a b c d e f g i j => ih hS (H a b c d e f g i j)
    | guard => exact H
    | unreachable => exact H

/-! `keepsN`, one lemma per code form that a run of straight code and branches needs. -/

section Forms
variable {Safe : SafeHeap} {prog : ProgEnv} {n : Nat} {env : VarEnv} {jps : JPEnv} {h : Heap} {S : Val → Heap → Prop}

theorem keepsN.ret {x} (h0 : Safe h) (H : ∀ v, env.lookup? x = some v → S v h) :
    keepsN Safe prog (n + 1) env jps h (.ret x) S := ⟨h0, H⟩

theorem keepsN.alloc {d tag objs scs k} (h0 : Safe h) (H : ∀ vals ps v h', objs.mapM env.lookup? = some vals →
    scs.mapM (scPair env) = some ps → heapAlloc h tag vals (layoutScalars ps) = some (v, h') →
    keepsN Safe prog n (env.bind d v) jps h' k S) : keepsN Safe prog (n + 1) env jps h (.alloc d tag objs scs k) S := ⟨h0, H⟩

theorem keepsN.cases {x alts d?} (h0 : Safe h) (H : ∀ v env' b, env.lookup? x = some v →
    matchCases v h env alts d? = some (env', b) → keepsN Safe prog n env' jps h b S) :
    keepsN Safe prog (n + 1) env jps h (.cases x alts d?) S := ⟨h0, H⟩

theorem keepsN.callExtern {dst ty f args k} (h0 : Safe h) (hf : prog.decls.find? (·.name == f) = none)
    (H : ∀ vals Q, args.mapM env.lookup? = some vals → prog.extCall f vals h Q →
      ∃ Q', prog.extCall f vals h Q' ∧ ∀ v h', Q' v h' → Q v h' ∧ keepsN Safe prog n (env.bind dst v) jps h' k S) :
    keepsN Safe prog (n + 1) env jps h (.call dst ty f args k) S :=
  ⟨h0, fun vals hv => ⟨fun d _ hd _ => (by rw [hf] at hd; cases hd), fun _ Q hq => H vals Q hv hq⟩⟩

theorem keepsN.rcInc {x k} (h0 : Safe h) (H : ∀ v h', env.lookup? x = some v → heapRcInc h v 1 = some h' →
    Safe h' ∧ keepsN Safe prog n env jps h' k S) : keepsN Safe prog (n + 1) env jps h (.rcInc x 1 k) S :=
  ⟨h0, fun v h' hv hi => ⟨fun j h1 hj e => by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp only [heapRcInc, beq_self_eq_true, ↓reduceIte] at e
      split at e <;> cases e
      exact h0
    · cases hi.symm.trans e; exact (H v h' hv hi).1, (H v h' hv hi).2⟩⟩

theorem keepsN.rcDec {x k} (h0 : Safe h) (H : ∀ v h', env.lookup? x = some v → heapRcDec h v 1 = some h' →
    Safe h' ∧ keepsN Safe prog n env jps h' k S) : keepsN Safe prog (n + 1) env jps h (.rcDec x 1 k) S :=
  ⟨h0, fun v h' hv hi => ⟨fun j h1 hj e => by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp only [heapRcDec, heapRcDecAux] at e
      split at e <;> cases e
      exact h0
    · cases hi.symm.trans e; exact (H v h' hv hi).1, (H v h' hv hi).2⟩⟩

end Forms

/-- A run of bounded depth in `Safe` has an invariant. -/
theorem keepsN_keeps {Safe prog n env h c} (H : keepsN Safe prog n env [] h c fun _ _ => True) : Keeps Safe prog env h c := by
  have pos : ∀ {n env jps h c S}, keepsN Safe prog n env jps h c S → ∃ m, n = m + 1 := by
    intro n _ _ _ _ _ h; cases n with
    | zero => exact h.elim
    | succ m => exact ⟨m, rfl⟩
  refine ⟨fun env jps h c S => ∃ n, keepsN Safe prog n env jps h c S, ?_, n, H⟩
  constructor
  case callInternal =>
    rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨n, H⟩ a b c
    obtain ⟨m, rfl⟩ := pos H
    exact ⟨m, keepsN_mono (fun _ _ h => ⟨m, h⟩) ((H.2 _ a).1 _ _ b c)⟩
  case callExtern =>
    rintro _ _ _ _ _ _ _ _ _ _ _ ⟨n, H⟩ a b c
    obtain ⟨m, rfl⟩ := pos H
    obtain ⟨Q', h1, h2⟩ := (H.2 _ a).2 b _ c
    exact ⟨Q', h1, fun v h' q => ⟨(h2 v h' q).1, m, (h2 v h' q).2⟩⟩
  case safe => rintro _ _ _ _ _ ⟨n, H⟩; obtain ⟨m, rfl⟩ := pos H; exact H.1
  case ret => rintro _ _ _ _ _ _ ⟨n, H⟩ a; obtain ⟨m, rfl⟩ := pos H; exact H.2 _ a
  case letLit => rintro _ _ _ _ _ _ _ _ ⟨n, H⟩; obtain ⟨m, rfl⟩ := pos H; exact ⟨m, H.2⟩
  case letOp => rintro _ _ _ _ _ _ _ _ _ _ _ ⟨n, H⟩ a b; obtain ⟨m, rfl⟩ := pos H; exact ⟨m, H.2 _ _ a b⟩
  case alloc => rintro _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨n, H⟩ a b c; obtain ⟨m, rfl⟩ := pos H; exact ⟨m, H.2 _ _ _ _ a b c⟩
  case reuse => rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨n, H⟩ a b c d; obtain ⟨m, rfl⟩ := pos H; exact ⟨m, H.2 _ _ _ _ _ a b c d⟩
  case rcInc => rintro _ _ _ _ _ _ _ _ _ ⟨n, H⟩ a b; obtain ⟨m, rfl⟩ := pos H; exact ⟨(H.2 _ _ a b).1, m, (H.2 _ _ a b).2⟩
  case rcDec => rintro _ _ _ _ _ _ _ _ _ ⟨n, H⟩ a b; obtain ⟨m, rfl⟩ := pos H; exact ⟨(H.2 _ _ a b).1, m, (H.2 _ _ a b).2⟩
  case cases => rintro _ _ _ _ _ _ _ _ _ _ ⟨n, H⟩ a b; obtain ⟨m, rfl⟩ := pos H; exact ⟨m, H.2 _ _ _ a b⟩
  case jp => rintro _ _ _ _ _ _ _ _ ⟨n, H⟩; obtain ⟨m, rfl⟩ := pos H; exact ⟨m, H.2⟩
  case jmp => rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨n, H⟩ a b c; obtain ⟨m, rfl⟩ := pos H; exact ⟨m, H.2 _ _ _ _ _ _ a b c⟩

end LeanNative.Proofs.Lowering.RtSim
