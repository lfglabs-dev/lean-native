import LeanNative.Proofs.Persistent.Invariant

/-!
# Without persistent objects nothing changed (`LeanNative.Proofs.Persistent.Agree`)

`Old` holds the heap functions as they were before `HeapObj.pers` (`Semantics/HeapAndPrim.lean` of commit `54c429e6`), with
one difference in the text: `valWellFormed` contains the test of `Heap.isLive` instead of a call. They are a second definition on purpose: they are the left side of the theorem, and
no other file uses them. On a heap without marks each one equals the function that replaced it.

`Old.Run` is the big-step relation over them: the least relation with the rules of `OmniEval`, in which every heap
function is the old one. `old_run_iff`: from a heap without marks, a program has the same runs in both, if its
declared functions make no marks. `evalPrimOp`, `evalGuard` and `matchCases` stand in `Old.Rules` in their present
form; their text did not change, and they read the heap only through `Heap.lookup?`.
-/

namespace LeanNative.Proofs.Persistent

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics

/-- No cell has the mark. -/
def NoPers (h : Heap) : Prop := ∀ c ∈ h.cells, c.2.pers = false

theorem noPers_opClosed : OpClosed NoPers := by
  have w {h : Heap} {a : Addr} {c : HeapObj} (H : NoPers h) (hc : c.pers = false) : NoPers (h.writeCell a c) := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hc
    · exact H x (List.mem_filter.1 hx).1
  exact ⟨⟨fun H _ _ hc => w H hc, fun H _ _ x hx => H x (List.mem_filter.1 hx).1⟩, fun H _ hc => w H hc,
    fun H hc => w (h := _) H hc⟩

namespace Old

def lookup? (h : Heap) (a : Addr) : Option HeapObj :=
  match h.cells.find? (·.1 == a) with
  | some (_, o) => if o.rc ≥ 1 then some o else none
  | none => none

def valWellFormed (h : Heap) : Val → Bool
  | .ptr a => (lookup? h a).isSome
  | .word _ _ | .imm _ | .unit => true

def heapAlloc (h : Heap) (tag : Nat) (objs : List Val)
    (scalars : List (ScalarTy × BitVec 64)) : Option (Val × Heap) :=
  if !objs.all (valWellFormed h) then none
  else
    let a := h.nextAddr
    let cell : HeapObj := { rc := 1, tag := tag, objs := objs, scalars := scalars }
    some (.ptr a, { (h.writeCell a cell) with nextAddr := a + 1 })

def heapRcInc (h : Heap) (v : Val) (n : Nat) : Option Heap :=
  if n == 0 then
    if valWellFormed h v then some h else none
  else match v with
    | .word _ _ | .imm _ | .unit => some h
    | .ptr a =>
      match lookup? h a with
      | none => none
      | some o => some (h.writeCell a { o with rc := o.rc + n })

mutual
def heapRcDecAux : Nat → Heap → Val → Nat → Option Heap
  | _, h, v, 0 => if valWellFormed h v then some h else none
  | _, h, .word _ _, _ | _, h, .imm _, _ | _, h, .unit, _ => some h
  | fuel, h, .ptr a, n => do
    let o ← lookup? h a
    if o.rc < n then none
    else if n < o.rc then some (h.writeCell a { o with rc := o.rc - n })
    else
      match fuel with
      | 0 => none
      | fuel' + 1 => heapRcDecList fuel' (h.eraseCell a) o.objs

def heapRcDecList : Nat → Heap → List Val → Option Heap
  | _, h, [] => some h
  | fuel, h, v :: vs => do
    let h1 ← heapRcDecAux fuel h v 1
    heapRcDecList fuel h1 vs
end

def heapRcDec (h : Heap) (v : Val) (n : Nat) : Option Heap :=
  heapRcDecAux h.cells.length h v n

def heapReuse (h : Heap) (slotVal : Val) (tag : Nat) (objs : List Val)
    (scalars : List (ScalarTy × BitVec 64)) : Option (Val × Heap) :=
  match slotVal with
  | .imm _ => heapAlloc h tag objs scalars
  | .ptr a => do
    let o ← lookup? h a
    if o.rc == 1 then
      let hDropped ← heapRcDecList h.cells.length (h.eraseCell a) o.objs
      if !objs.all (valWellFormed hDropped) then none
      else if o.objs.length == objs.length && (layoutScalars o.scalars).map Prod.fst == (layoutScalars scalars).map Prod.fst then
        let cell : HeapObj := { rc := 1, tag := tag, objs := objs, scalars := scalars }
        some (.ptr a, hDropped.writeCell a cell)
      else
        heapAlloc hDropped tag objs scalars
    else
      let hDec ← heapRcDec h (.ptr a) 1
      heapAlloc hDec tag objs scalars
  | _ => none

end Old

/-! ## The functions -/

theorem NoPers.lookup {h : Heap} (H : NoPers h) {a : Addr} {o : HeapObj} (ho : h.lookup? a = some o) : o.pers = false := by
  unfold Heap.lookup? at ho
  split at ho
  · rename_i x y hf
    split at ho <;> cases ho
    exact H _ (List.mem_of_find?_eq_some hf)
  · cases ho

theorem old_lookup? {h : Heap} (H : NoPers h) (a : Addr) : Old.lookup? h a = h.lookup? a := by
  cases hf : h.cells.find? (·.1 == a) with
  | none => simp [Old.lookup?, Heap.lookup?, hf]
  | some c =>
    have hp : c.2.pers = false := H _ (List.mem_of_find?_eq_some hf)
    simp [Old.lookup?, Heap.lookup?, hf, hp, HeapObj.minRc]

theorem old_valWellFormed {h : Heap} (H : NoPers h) (v : Val) : Old.valWellFormed h v = valWellFormed h v := by
  cases v <;> simp [Old.valWellFormed, valWellFormed, Heap.isLive, old_lookup? H]

theorem old_heapAlloc {h : Heap} (H : NoPers h) (t : Nat) (os : List Val) (ss) :
    Old.heapAlloc h t os ss = heapAlloc h t os ss := by
  have e : Old.valWellFormed h = valWellFormed h := funext (old_valWellFormed H)
  simp only [Old.heapAlloc, heapAlloc, e]

theorem old_heapRcInc {h : Heap} (H : NoPers h) (v : Val) (n : Nat) : Old.heapRcInc h v n = heapRcInc h v n := by
  unfold Old.heapRcInc heapRcInc
  rw [old_valWellFormed H]
  split
  · rfl
  · cases v with
    | ptr a =>
      simp only [old_lookup? H]
      cases ho : h.lookup? a with
      | none => rfl
      | some o => simp [H.lookup ho]
    | _ => rfl

theorem old_heapRcDecs : ∀ fuel : Nat,
    (∀ (h : Heap) v n, NoPers h → Old.heapRcDecAux fuel h v n = heapRcDecAux fuel h v n) ∧
    (∀ (vs : List Val) (h : Heap), NoPers h → Old.heapRcDecList fuel h vs = heapRcDecList fuel h vs) := by
  have list {fuel : Nat} (one : ∀ (h : Heap) v n, NoPers h → Old.heapRcDecAux fuel h v n = heapRcDecAux fuel h v n) :
      ∀ (vs : List Val) (h : Heap), NoPers h → Old.heapRcDecList fuel h vs = heapRcDecList fuel h vs := by
    intro vs
    induction vs with
    | nil => intro h _; simp only [Old.heapRcDecList, heapRcDecList]
    | cons v vs ih =>
      intro h H
      simp only [Old.heapRcDecList, heapRcDecList, one h v 1 H]
      cases e : heapRcDecAux fuel h v 1 with
      | none => rfl
      | some h1 => exact ih h1 ((rcDecs_keep noPers_opClosed.toRcClosed fuel).1 _ _ _ _ H e)
  intro fuel
  induction fuel with
  | zero =>
    have one : ∀ (h : Heap) v n, NoPers h → Old.heapRcDecAux 0 h v n = heapRcDecAux 0 h v n := by
      intro h v n H
      cases n with
      | zero => simp only [Old.heapRcDecAux, heapRcDecAux, old_valWellFormed H]
      | succ n =>
        cases v with
        | ptr a =>
          simp only [Old.heapRcDecAux, heapRcDecAux, old_lookup? H]
          cases ho : h.lookup? a with
          | none => rfl
          | some o => simp [H.lookup ho]
        | _ => simp only [Old.heapRcDecAux, heapRcDecAux]
    exact ⟨one, list one⟩
  | succ f ihf =>
    have one : ∀ (h : Heap) v n, NoPers h → Old.heapRcDecAux (f + 1) h v n = heapRcDecAux (f + 1) h v n := by
      intro h v n H
      cases n with
      | zero => simp only [Old.heapRcDecAux, heapRcDecAux, old_valWellFormed H]
      | succ n =>
        cases v with
        | ptr a =>
          simp only [Old.heapRcDecAux, heapRcDecAux, old_lookup? H]
          cases ho : h.lookup? a with
          | none => rfl
          | some o =>
            simp [H.lookup ho, ihf.2 o.objs _ (noPers_opClosed.erase H ho (H.lookup ho))]
        | _ => simp only [Old.heapRcDecAux, heapRcDecAux]
    exact ⟨one, list one⟩

theorem old_heapRcDec {h : Heap} (H : NoPers h) (v : Val) (n : Nat) : Old.heapRcDec h v n = heapRcDec h v n :=
  (old_heapRcDecs _).1 h v n H

theorem old_heapReuse {h : Heap} (H : NoPers h) (s : Val) (t : Nat) (os : List Val) (ss) :
    Old.heapReuse h s t os ss = heapReuse h s t os ss := by
  cases s with
  | ptr a =>
    simp only [Old.heapReuse, heapReuse, old_lookup? H, old_heapRcDec H]
    cases ho : h.lookup? a with
    | none => rfl
    | some o =>
      have HE := noPers_opClosed.erase H ho (H.lookup ho)
      simp only [Option.bind_eq_bind, Option.bind_some, (old_heapRcDecs _).2 o.objs _ HE]
      split
      · cases e : heapRcDecList h.cells.length (h.eraseCell a) o.objs with
        | none => rfl
        | some hD =>
          have HD := (rcDecs_keep noPers_opClosed.toRcClosed _).2 _ _ _ HE e
          have ew : Old.valWellFormed hD = valWellFormed hD := funext (old_valWellFormed HD)
          simp only [Option.bind_some, ew, old_heapAlloc HD]
      · cases e : heapRcDec h (.ptr a) 1 with
        | none => rfl
        | some hD => exact old_heapAlloc (rcDec_keeps noPers_opClosed.toRcClosed H e) t os ss
  | imm => exact old_heapAlloc H t os ss
  | _ => rfl

/-! ## The runs -/

namespace Old

/-- The scalar arguments of `alloc` and `reuse`. -/
def scalarArgs (env : VarEnv) (scalars : List (VarId × ScalarTy)) : Option (List (ScalarTy × BitVec 64)) :=
  scalars.mapM (fun (x, s) => do
    match ← env.lookup? x with
    | .word s' bv => if s == s' then some (s, s.clamp bv) else none
    | _ => none)

abbrev Rel := VarEnv → JPEnv → Heap → Code → (Val → Heap → Prop) → Prop

/-- `R` has the rules of `OmniEval`, over the old heap functions. -/
structure Rules (prog : ProgEnv) (R : Rel) : Prop where
  ret {env jps h x v Q} : env.lookup? x = some v → valWellFormed h v = true → Q v h → R env jps h (.ret x) Q
  letLit {env jps h dst ty lit k Q} : R (env.bind dst (evalLit lit)) jps h k Q → R env jps h (.letLit dst ty lit k) Q
  letOp {env jps h dst ty op args argVals v k Q} : args.mapM env.lookup? = some argVals →
    evalPrimOp op argVals h = some v → R (env.bind dst v) jps h k Q → R env jps h (.letOp dst ty op args k) Q
  alloc {env jps h h' dst tag objs scalars objVals scPairs v k Q} : objs.mapM env.lookup? = some objVals →
    scalarArgs env scalars = some scPairs → heapAlloc h tag objVals (layoutScalars scPairs) = some (v, h') →
    R (env.bind dst v) jps h' k Q → R env jps h (.alloc dst tag objs scalars k) Q
  reuse {env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q} : env.lookup? slot = some slotVal →
    objs.mapM env.lookup? = some objVals → scalarArgs env scalars = some scPairs →
    heapReuse h slotVal tag objVals (layoutScalars scPairs) = some (v, h') →
    R (env.bind dst v) jps h' k Q → R env jps h (.reuse dst slot tag objs scalars k) Q
  rcInc {env jps h h' src v n k Q} : env.lookup? src = some v → heapRcInc h v n = some h' →
    R env jps h' k Q → R env jps h (.rcInc src n k) Q
  rcDec {env jps h h' src v n k Q} : env.lookup? src = some v → heapRcDec h v n = some h' →
    R env jps h' k Q → R env jps h (.rcDec src n k) Q
  callInternal {env jps h dst ty fn args argVals d calleeEnv k Q Qmid} : args.mapM env.lookup? = some argVals →
    prog.decls.find? (·.name == fn) = some d → bindParamList d.params argVals [] = some calleeEnv →
    R calleeEnv [] h d.body Qmid → (∀ v hMid, Qmid v hMid → R (env.bind dst v) jps hMid k Q) →
    R env jps h (.call dst ty fn args k) Q
  callExtern {env jps h dst ty fn args argVals k Q Qmid} : args.mapM env.lookup? = some argVals →
    prog.decls.find? (·.name == fn) = none → prog.extCall fn argVals h Qmid →
    (∀ v hMid, Qmid v hMid → R (env.bind dst v) jps hMid k Q) → R env jps h (.call dst ty fn args k) Q
  cases {env jps h scrut scrutVal alts default? env' branch Q} : env.lookup? scrut = some scrutVal →
    matchCases scrutVal h env alts default? = some (env', branch) → R env' jps h branch Q →
    R env jps h (.cases scrut alts default?) Q
  jp {env jps h id params body k Q} :
    R env (JPEntry.mk id params env jps body :: jps.filter (fun e => e.id != id)) h k Q → R env jps h (.jp id params body k) Q
  jmp {env jps h id args argVals params capEnv capJps body env' Q} : args.mapM env.lookup? = some argVals →
    jps.find? (fun e => e.id == id) = some (JPEntry.mk id params capEnv capJps body) →
    bindParamList params argVals capEnv = some env' →
    R env' (JPEntry.mk id params capEnv capJps body :: capJps.filter (fun e => e.id != id)) h body Q →
    R env jps h (.jmp id args) Q
  guardTrue {env jps h cond fast refFallback Q} : evalGuard cond env h = some true → R env jps h fast Q →
    R env jps h (.guard cond fast refFallback) Q
  guardFalse {env jps h cond fast refFallback Q} : evalGuard cond env h = some false → R env jps h refFallback Q →
    R env jps h (.guard cond fast refFallback) Q

/-- The least relation with these rules: a run in the old semantics. -/
def Run (prog : ProgEnv) : Rel := fun env jps h c Q => ∀ R, Rules prog R → R env jps h c Q

/-- A run can forget a part of what it proves. -/
theorem Run.mono {prog : ProgEnv} {env jps h c Q Q'} (hr : Run prog env jps h c Q) (hQ : ∀ v h, Q v h → Q' v h) :
    Run prog env jps h c Q' := by
  intro R hR
  refine hr (fun env jps h c Q => ∀ Q' : Val → Heap → Prop, (∀ v h, Q v h → Q' v h) → R env jps h c Q') ?_ Q' hQ
  constructor
  case ret => exact fun a b c Q' i => hR.ret a b (i _ _ c)
  case letLit => exact fun a Q' i => hR.letLit (a Q' i)
  case letOp => exact fun a b c Q' i => hR.letOp a b (c Q' i)
  case alloc => exact fun a b c d Q' i => hR.alloc a b c (d Q' i)
  case reuse => exact fun a b c d e Q' i => hR.reuse a b c d (e Q' i)
  case rcInc => exact fun a b c Q' i => hR.rcInc a b (c Q' i)
  case rcDec => exact fun a b c Q' i => hR.rcDec a b (c Q' i)
  case callInternal => exact fun a b c d e Q' i => hR.callInternal a b c (d _ fun _ _ => id) fun v h m => e v h m Q' i
  case callExtern => exact fun a b c d Q' i => hR.callExtern a b c fun v h m => d v h m Q' i
  case cases => exact fun a b c Q' i => hR.cases a b (c Q' i)
  case jp => exact fun a Q' i => hR.jp (a Q' i)
  case jmp => exact fun a b c d Q' i => hR.jmp a b c (d Q' i)
  case guardTrue => exact fun a b Q' i => hR.guardTrue a (b Q' i)
  case guardFalse => exact fun a b Q' i => hR.guardFalse a (b Q' i)

end Old

/-- **Without persistent objects the old and the new semantics have the same runs.** -/
theorem old_run_iff {prog : ProgEnv} (hX : CallKeeps NoPers prog.extCall) {env jps h c Q} (H : NoPers h) :
    Old.Run prog env jps h c Q ↔ OmniEval prog env jps h c Q := by
  have hI := noPers_opClosed
  have hR := hI.toRcClosed
  constructor
  · intro hr
    refine (hr (fun env jps h c Q => NoPers h → OmniEval prog env jps h c fun v h' => Q v h' ∧ NoPers h') ?_ H).mono
      fun _ _ x => x.1
    constructor
    case ret => exact fun a b c H => .ret a (by rwa [old_valWellFormed H] at b) ⟨c, H⟩
    case letLit => exact fun a H => .letLit (a H)
    case letOp => exact fun a b c H => .letOp a b (c H)
    case alloc =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d H
      rw [old_heapAlloc H] at c
      exact .alloc a b c (d (alloc_keeps hI H c))
    case reuse =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d e H
      rw [old_heapReuse H] at d
      exact .reuse a b c d (e (reuse_keeps hI H d))
    case rcInc =>
      intro _ _ _ _ _ _ _ _ _ a b c H
      rw [old_heapRcInc H] at b
      exact .rcInc a b (c (rcInc_keeps hR H b))
    case rcDec =>
      intro _ _ _ _ _ _ _ _ _ a b c H
      rw [old_heapRcDec H] at b
      exact .rcDec a b (c (rcDec_keeps hR H b))
    case callInternal => exact fun a b c d e H => .callInternal a b c (d H) fun v h m => e v h m.1 m.2
    case callExtern => exact fun a b c d H => .callExtern a b (hX _ _ _ _ H c) fun v h m => d v h m.1 m.2
    case cases => exact fun a b c H => .cases a b (c H)
    case jp => exact fun a H => .jp (a H)
    case jmp => exact fun a b c d H => .jmp a b c (d H)
    case guardTrue => exact fun a b H => .guardTrue a (b H)
    case guardFalse => exact fun a b H => .guardFalse a (b H)
  · intro hr
    have key : Old.Run prog env jps h c fun v h' => Q v h' ∧ NoPers h' := by
      intro R r
      induction hr with
      | ret a b c => exact r.ret a (by rwa [old_valWellFormed H]) ⟨c, H⟩
      | letLit _ ih => exact r.letLit (ih H)
      | letOp a b _ ih => exact r.letOp a b (ih H)
      | alloc a b c _ ih => exact r.alloc a b (by rwa [old_heapAlloc H]) (ih (alloc_keeps hI H c))
      | reuse a b c d _ ih => exact r.reuse a b c (by rwa [old_heapReuse H]) (ih (reuse_keeps hI H d))
      | rcInc a b _ ih => exact r.rcInc a (by rwa [old_heapRcInc H]) (ih (rcInc_keeps hR H b))
      | rcDec a b _ ih => exact r.rcDec a (by rwa [old_heapRcDec H]) (ih (rcDec_keeps hR H b))
      | callInternal a b c _ _ ihb ihk => exact r.callInternal a b c (ihb H) fun v h m => ihk v h m.1 m.2
      | callExtern a b c _ ihk => exact r.callExtern a b (hX _ _ _ _ H c) fun v h m => ihk v h m.1 m.2
      | cases a b _ ih => exact r.cases a b (ih H)
      | jp _ ih => exact r.jp (ih H)
      | jmp a b c _ ih => exact r.jmp a b c (ih H)
      | guardTrue a _ ih => exact r.guardTrue a (ih H)
      | guardFalse a _ ih => exact r.guardFalse a (ih H)
    exact key.mono fun _ _ x => x.1

end LeanNative.Proofs.Persistent
