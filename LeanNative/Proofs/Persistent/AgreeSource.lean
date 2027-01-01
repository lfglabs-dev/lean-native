import LeanNative.Proofs.Persistent.Agree

/-!
# No run of the source semantics is lost (`LeanNative.Proofs.Persistent.AgreeSource`)

The counterpart of `old_run_iff` for `LCNFEval`. `Old.SourceRules` has the rules of `LCNFEval` as they were before
`HeapObj.pers` (commit `54c429e6`), over the old heap functions. `old_sourceRun`: from a heap without marks every old run
is a run of the present relation. So a theorem with the premise `LCNFEval ...` covers what it covered before.

Only this direction holds. The present relation has more: `inc` and `dec` with the flag `persistent` had no rule, and
now run on a boxed scalar and on a marked object.
-/

namespace LeanNative.Proofs.Persistent

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Semantics.LCNFImpure
open LeanNative.Semantics.Wave1Specs Lean.Compiler.LCNF

namespace Old

/-- `lean_ctor_release` on fields `0 … n-1`: decrement each field, then store `lean_box(0)`. -/
def releaseFields (h : Heap) (a : Addr) : Nat → Option Heap
  | 0 => some h
  | i + 1 => do
    let h1 ← releaseFields h a i
    let o ← lookup? h1 a
    let v ← o.objs[i]?
    let h2 ← heapRcDec h1 v 1
    let o2 ← lookup? h2 a
    some (h2.writeCell a { o2 with objs := o2.objs.set i (.imm 0) })

abbrev SourceRel := LEnv → List LJPEntry → Heap → Code .impure → (Val → Heap → Prop) → Prop

/-- `R` has the rules that `LCNFEval` had, over the old heap functions. -/
structure SourceRules (prog : LProg) (R : SourceRel) : Prop where
  ret {ρ jps h x v Q} : ρ.lookup? x = some v → valWellFormed h v = true → Q v h → R ρ jps h (.return x) Q
  lit {ρ jps h d lv v k Q} : d.value = .lit lv → litVal lv = some v → R (ρ.bind d.fvarId v) jps h k Q → R ρ jps h (.let d k) Q
  erased {ρ jps h d k Q} : d.value = .erased → R (ρ.bind d.fvarId (.imm 0)) jps h k Q → R ρ jps h (.let d k) Q
  oproj {ρ jps h d i y a o v k Q} : d.value = .oproj i y → ρ.lookup? y = some (.ptr a) → lookup? h a = some o →
    o.objs[i]? = some v → R (ρ.bind d.fvarId v) jps h k Q → R ρ jps h (.let d k) Q
  uproj {ρ jps h d i y a o v k Q} : d.value = .uproj i y → ρ.lookup? y = some (.ptr a) → lookup? h a = some o →
    readScalar? o (i * 8) .usize = some v → R (ρ.bind d.fvarId v) jps h k Q → R ρ jps h (.let d k) Q
  sproj {ρ jps h d n off y a o s v k Q} : d.value = .sproj n off y → scalarOfType? d.type = some s →
    ρ.lookup? y = some (.ptr a) → lookup? h a = some o → readLcnfScalar? o (n * 8 + off) s = some v →
    R (ρ.bind d.fvarId v) jps h k Q → R ρ jps h (.let d k) Q
  ctorBool {ρ jps h d c args k Q} : d.value = .ctor c args → isBoolCtor c = true →
    R (ρ.bind d.fvarId (.word .i8 (BitVec.ofNat 64 c.cidx))) jps h k Q → R ρ jps h (.let d k) Q
  ctorNullary {ρ jps h d c args k Q} : d.value = .ctor c args → isBoolCtor c = false → c.size = 0 → c.usize = 0 → c.ssize = 0 →
    R (ρ.bind d.fvarId (.imm c.cidx)) jps h k Q → R ρ jps h (.let d k) Q
  ctorAlloc {ρ jps h h' d c args vs v k Q} : d.value = .ctor c args → isBoolCtor c = false →
    ¬ (c.size = 0 ∧ c.usize = 0 ∧ c.ssize = 0) → argVals ρ args = some vs → vs.length = c.size →
    heapAlloc h c.cidx vs (ctorScalarArea c) = some (v, h') → R (ρ.bind d.fvarId v) jps h' k Q → R ρ jps h (.let d k) Q
  resetExcl {ρ jps h h' d n y a o k Q} : d.value = .reset n y → ρ.lookup? y = some (.ptr a) → lookup? h a = some o → o.rc = 1 →
    releaseFields h a n = some h' → R (ρ.bind d.fvarId (.ptr a)) jps h' k Q → R ρ jps h (.let d k) Q
  resetShared {ρ jps h h' d n y a o k Q} : d.value = .reset n y → ρ.lookup? y = some (.ptr a) → lookup? h a = some o →
    o.rc ≠ 1 → heapRcDec h (.ptr a) 1 = some h' → R (ρ.bind d.fvarId (.imm 0)) jps h' k Q → R ρ jps h (.let d k) Q
  reuseAlloc {ρ jps h h' d tok c u args t vs v k Q} : d.value = .reuse tok c u args → ρ.lookup? tok = some (.imm t) →
    argVals ρ args = some vs → vs.length = c.size → heapAlloc h c.cidx vs (ctorScalarArea c) = some (v, h') →
    R (ρ.bind d.fvarId v) jps h' k Q → R ρ jps h (.let d k) Q
  reuseInPlace {ρ jps h h' d tok c u args a vs k Q} : d.value = .reuse tok c u args → ρ.lookup? tok = some (.ptr a) →
    argVals ρ args = some vs → reuseInPlace h a c u vs = some h' → R (ρ.bind d.fvarId (.ptr a)) jps h' k Q →
    R ρ jps h (.let d k) Q
  boxSmall {ρ jps h d ty y s b k Q} : d.value = .box ty y → scalarOfType? ty = some s → s.bits ≤ 32 →
    ρ.lookup? y = some (.word s b) → R (ρ.bind d.fvarId (.imm (s.clamp b).toNat)) jps h k Q → R ρ jps h (.let d k) Q
  boxWide {ρ jps h h' d ty y s b v k Q} : d.value = .box ty y → scalarOfType? ty = some s → 32 < s.bits →
    ρ.lookup? y = some (.word s b) → heapAlloc h 0 [] (layoutScalars [(s, s.clamp b)]) = some (v, h') →
    R (ρ.bind d.fvarId v) jps h' k Q → R ρ jps h (.let d k) Q
  unboxSmall {ρ jps h d y s n k Q} : d.value = .unbox y → scalarOfType? d.type = some s → s.bits ≤ 32 →
    ρ.lookup? y = some (.imm n) → R (ρ.bind d.fvarId (.word s (s.clamp (BitVec.ofNat 64 n)))) jps h k Q →
    R ρ jps h (.let d k) Q
  unboxWide {ρ jps h d y s a o v k Q} : d.value = .unbox y → scalarOfType? d.type = some s → 32 < s.bits →
    ρ.lookup? y = some (.ptr a) → lookup? h a = some o → readLcnfScalar? o 0 s = some v → R (ρ.bind d.fvarId v) jps h k Q →
    R ρ jps h (.let d k) Q
  isShared {ρ jps h d y a o k Q} : d.value = .isShared y → ρ.lookup? y = some (.ptr a) → lookup? h a = some o →
    R (ρ.bind d.fvarId (.word .i8 (if o.rc ≠ 1 then 1#64 else 0#64))) jps h k Q → R ρ jps h (.let d k) Q
  fvarCopy {ρ jps h d f v k Q} : d.value = .fvar f #[] → ρ.lookup? f = some v → valWellFormed h v = true →
    R (ρ.bind d.fvarId v) jps h k Q → R ρ jps h (.let d k) Q
  fapPrim {ρ jps h d fn args vs v k Q} : d.value = .fap fn args → argVals ρ args = some vs → lcnfScalarFap fn vs = some v →
    R (ρ.bind d.fvarId v) jps h k Q → R ρ jps h (.let d k) Q
  fapLocal {ρ jps h d fn args vs dd body ρ' k Q Qmid} : d.value = .fap fn args → argVals ρ args = some vs →
    (∀ ws, lcnfScalarFap fn ws = none) → findLocal prog fn = some dd → dd.value = .code body →
    bindL? dd.params.toList vs [] = some ρ' → R ρ' [] h body Qmid → (∀ v hMid, Qmid v hMid →
    R (ρ.bind d.fvarId v) jps hMid k Q) → R ρ jps h (.let d k) Q
  fapExt {ρ jps h d fn args vs k Q Qmid} : d.value = .fap fn args → argVals ρ args = some vs →
    (∀ ws, lcnfScalarFap fn ws = none) → findLocal prog fn = none → prog.extCall fn vs h Qmid → (∀ v hMid, Qmid v hMid →
    R (ρ.bind d.fvarId v) jps hMid k Q) → R ρ jps h (.let d k) Q
  fvarApp {ρ jps h d f args vf vs k Q Qmid} : d.value = .fvar f args → args.isEmpty = false → ρ.lookup? f = some vf →
    argVals ρ args = some vs → prog.applyCall vf vs h Qmid → (∀ v hMid, Qmid v hMid → R (ρ.bind d.fvarId v) jps hMid k Q) →
    R ρ jps h (.let d k) Q
  inc {ρ jps h h' y n chk v k Q} : ρ.lookup? y = some v → (chk = true ∨ isPtrVal v = true) → heapRcInc h v n = some h' →
    R ρ jps h' k Q → R ρ jps h (.inc y n chk false k) Q
  dec {ρ jps h h' y chk v k Q} : ρ.lookup? y = some v → (chk = true ∨ isPtrVal v = true) → heapRcDec h v 1 = some h' →
    R ρ jps h' k Q → R ρ jps h (.dec y 1 chk false none k) Q
  decKnown {ρ jps h h' y n a o k Q} : ρ.lookup? y = some (.ptr a) → lookup? h a = some o → (o.rc = 1 →
    o.tag < 244 ∧ o.objs.length = n) → heapRcDec h (.ptr a) 1 = some h' → R ρ jps h' k Q →
    R ρ jps h (.dec y 1 false false (some n) k) Q
  delPtr {ρ jps h y a o k Q} : ρ.lookup? y = some (.ptr a) → lookup? h a = some o → R ρ jps (h.eraseCell a) k Q →
    R ρ jps h (.del y k) Q
  delScalar {ρ jps h y t k Q} : ρ.lookup? y = some (.imm t) → R ρ jps h k Q → R ρ jps h (.del y k) Q
  oset {ρ jps h h' y i arg a v k Q} : ρ.lookup? y = some (.ptr a) → argVal ρ arg = some v → heapObjSet h a i v = some h' →
    R ρ jps h' k Q → R ρ jps h (.oset y i arg k) Q
  uset {ρ jps h h' y i z a o b j k Q} : ρ.lookup? y = some (.ptr a) → ρ.lookup? z = some (.word .usize b) →
    lookup? h a = some o → fieldSlot? o (i * 8) .usize = some j → heapScalarSet h a j .usize b = some h' → R ρ jps h' k Q →
    R ρ jps h (.uset y i z k) Q
  sset {ρ jps h h' y i off z ty s a o b k Q} : scalarOfType? ty = some s → ρ.lookup? y = some (.ptr a) →
    ρ.lookup? z = some (.word s b) → lookup? h a = some o → writeLcnfScalar? h a (i * 8 + off) s b = some h' → R ρ jps h' k Q →
    R ρ jps h (.sset y i off z ty k) Q
  setTag {ρ jps h h' y c a k Q} : ρ.lookup? y = some (.ptr a) → heapTagSet h a c = some h' → R ρ jps h' k Q →
    R ρ jps h (.setTag y c k) Q
  cases {ρ jps h tn rt x alts v t body Q} : ρ.lookup? x = some v → valTag h v = some t → selectAlt t alts.toList = some body →
    R ρ jps h body Q → R ρ jps h (.cases (.mk tn rt x alts)) Q
  jp {ρ jps h fid bn ps ty body k Q} : R ρ (LJPEntry.mk fid ps.toList ρ jps body :: jps.filter (fun e => e.id != fid)) h k Q →
    R ρ jps h (.jp (.mk fid bn ps ty body) k) Q
  jmp {ρ jps h fid args vs ps capEnv capJps body ρ' Q} : argVals ρ args = some vs →
    jps.find? (fun e => e.id == fid) = some (LJPEntry.mk fid ps capEnv capJps body) → bindL? ps vs capEnv = some ρ' →
    R ρ' (LJPEntry.mk fid ps capEnv capJps body :: capJps.filter (fun e => e.id != fid)) h body Q →
    R ρ jps h (.jmp fid args) Q

/-- The least relation with these rules: a run in the old source semantics. -/
def SourceRun (prog : LProg) : SourceRel := fun ρ jps h c Q => ∀ R, SourceRules prog R → R ρ jps h c Q

end Old

theorem old_releaseFields {h : Heap} (H : NoPers h) (a : Addr) (n : Nat) :
    Old.releaseFields h a n = releaseFields h a n := by
  have hR := noPers_opClosed.toRcClosed
  suffices x : Old.releaseFields h a n = releaseFields h a n ∧ ∀ h', releaseFields h a n = some h' → NoPers h' from x.1
  induction n with
  | zero => exact ⟨rfl, fun h' e => by cases e; exact H⟩
  | succ i ih =>
    simp only [Old.releaseFields, releaseFields, ih.1, Option.bind_eq_bind]
    cases e1 : releaseFields h a i with
    | none => simp
    | some h1 =>
      have H1 := ih.2 h1 e1
      simp only [Option.bind_some, old_lookup? H1, old_heapRcDec H1]
      cases h1.lookup? a with
      | none => simp
      | some o =>
        simp only [Option.bind_some]
        cases o.objs[i]? with
        | none => simp
        | some v =>
          simp only [Option.bind_some]
          cases e2 : heapRcDec h1 v 1 with
          | none => simp
          | some h2 =>
            have H2 := rcDec_keeps hR H1 e2
            simp only [Option.bind_some, old_lookup? H2, true_and]
            intro h' e
            cases ho : h2.lookup? a with
            | none => simp [ho] at e
            | some o2 =>
              simp only [ho, Option.bind_some, Option.some.injEq] at e
              subst e
              have hp := H2.lookup ho
              exact hR.write H2 ho hp hp

/-- **Every old run of the source is a run of the present semantics**, if no object is persistent at the start and the
    declared functions and closures make none. -/
theorem old_sourceRun {prog : LProg} (hX : CallKeeps NoPers prog.extCall) (hA : CallKeeps NoPers prog.applyCall)
    {ρ jps h c Q} (H : NoPers h) (hr : Old.SourceRun prog ρ jps h c Q) : LCNFEval prog ρ jps h c Q := by
  have hI := noPers_opClosed
  have hR := hI.toRcClosed
  refine (hr (fun ρ jps h c Q => NoPers h → LCNFEval prog ρ jps h c fun v h' => Q v h' ∧ NoPers h') ?_ H).mono
    fun _ _ x => x.1
  constructor
  case ret =>
    intro _ _ _ _ _ _ a b c H
    rw [old_valWellFormed H] at b
    exact .ret a b ⟨c, H⟩
  case lit => exact fun a b c H => .lit a b (c H)
  case erased => exact fun a b H => .erased a (b H)
  case oproj =>
    intro _ _ _ _ _ _ _ _ _ _ _ a b c d e H
    rw [old_lookup? H] at c
    exact .oproj a b c d (e H)
  case uproj =>
    intro _ _ _ _ _ _ _ _ _ _ _ a b c d e H
    rw [old_lookup? H] at c
    exact .uproj a b c d (e H)
  case sproj =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d e f H
    rw [old_lookup? H] at d
    exact .sproj a b c d e (f H)
  case ctorBool => exact fun a b c H => .ctorBool a b (c H)
  case ctorNullary => exact fun a b c d e f H => .ctorNullary a b c d e (f H)
  case ctorAlloc =>
    intro _ _ _ _ _ _ _ _ _ _ _ a b c d e f g H
    rw [old_heapAlloc H] at f
    exact .ctorAlloc a b c d e f (g (alloc_keeps hI H f))
  case resetExcl =>
    intro _ _ _ _ _ _ _ _ _ _ _ a b c d e f H
    rw [old_lookup? H] at c
    rw [old_releaseFields H] at e
    exact .resetExcl a b c d e (f (releaseFields_keeps hR H c (Heap.lookup?_one c d) e).1)
  case resetShared =>
    intro _ _ _ _ _ _ _ _ _ _ _ a b c d e f H
    rw [old_lookup? H] at c
    rw [old_heapRcDec H] at e
    exact .resetShared a b c d e (f (rcDec_keeps hR H e))
  case reuseAlloc =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d e f H
    rw [old_heapAlloc H] at e
    exact .reuseAlloc a b c d e (f (alloc_keeps hI H e))
  case reuseInPlace => exact fun a b c d e H => .reuseInPlace a b c d (e (reuseInPlace_keeps hR H d))
  case boxSmall => exact fun a b c d e H => .boxSmall a b c d (e H)
  case boxWide =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ a b c d e f H
    rw [old_heapAlloc H] at e
    exact .boxWide a b c d e (f (alloc_keeps hI H e))
  case unboxSmall => exact fun a b c d e H => .unboxSmall a b c d (e H)
  case unboxWide =>
    intro _ _ _ _ _ _ _ _ _ _ _ a b c d e f g H
    rw [old_lookup? H] at e
    exact .unboxWide a b c d e f (g H)
  case isShared =>
    intro _ _ _ _ _ _ _ _ _ a b c d H
    rw [old_lookup? H] at c
    exact .isShared a b c (d H)
  case fvarCopy =>
    intro _ _ _ _ _ _ _ _ a b c d H
    rw [old_valWellFormed H] at c
    exact .fvarCopy a b c (d H)
  case fapPrim => exact fun a b c d H => .fapPrim a b c (d H)
  case fapLocal => exact fun a b c d e f g k H => .fapLocal a b c d e f (g H) fun v h m => k v h m.1 m.2
  case fapExt => exact fun a b c d e f H => .fapExt a b c d (hX _ _ _ _ H e) fun v h m => f v h m.1 m.2
  case fvarApp => exact fun a b c d e f H => .fvarApp a b c d (hA _ _ _ _ H e) fun v h m => f v h m.1 m.2
  case inc =>
    intro _ _ _ _ _ _ _ _ _ _ a b c d H
    rw [old_heapRcInc H] at c
    exact .inc a b c (d (rcInc_keeps hR H c))
  case dec =>
    intro _ _ _ _ _ _ _ _ _ a b c d H
    rw [old_heapRcDec H] at c
    exact .dec a b c (d (rcDec_keeps hR H c))
  case decKnown =>
    intro _ _ _ _ _ _ _ _ _ _ a b c d e H
    rw [old_lookup? H] at b
    rw [old_heapRcDec H] at d
    exact .decKnown a b c d (e (rcDec_keeps hR H d))
  case delPtr =>
    intro _ _ _ _ _ _ _ _ a b c H
    rw [old_lookup? H] at b
    exact .delPtr a b (H.lookup b) (c (hR.erase H b (H.lookup b)))
  case delScalar => exact fun a b H => .delScalar a (b H)
  case oset => exact fun a b c d H => .oset a b .any c (d (objSet_keeps hR H c))
  case uset =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d e f H
    rw [old_lookup? H] at c
    exact .uset a b c d .any e (f (scalarSet_keeps hR H e))
  case sset =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d e f H
    rw [old_lookup? H] at d
    exact .sset a b c d .any e (f (writeScalar_keeps hR H e))
  case setTag => exact fun a b c H => .setTag a .any b (c (tagSet_keeps hR H b))
  case cases => exact fun a b c d H => .cases a b c (d H)
  case jp => exact fun a H => .jp (a H)
  case jmp => exact fun a b c d H => .jmp a b c (d H)

end LeanNative.Proofs.Persistent
