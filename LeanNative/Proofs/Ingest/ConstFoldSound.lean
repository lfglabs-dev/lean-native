import LeanNative.IR.ConstFold
import LeanNative.Proofs.Ingest.IngestSoundFinal

/-!
# Folded scalar constants (`LeanNative.Proofs.Ingest.ConstFoldSound`)

`ConstFold.foldDecls` replaces the read of a constant by a literal before ingest. In `LCNFEval` such a
read is a step of the oracle `extCall`. `srcExt` fixes the oracle for exactly the replaced constants: it
runs the constant's own LCNF body (`constExt`), where `IntN.ofNat` is Lean's function. All other names
keep the given oracle.

`fold_sound`: what the original code does under `srcExt`, the rewritten code does. `ingest_sound_folded`
composes it with `ingest_sound_final`. Both hold for every choice `ok` of the names that may be evaluated.
They also hold for every condition `st` on the objects that the program stores to; `ingest_sound_folded` has `CtorObj`. The body
of a constant runs in `constExt` without a condition.

What they do not say: that the original program reads the value of that body. Stock's C reads a global, and an
attribute or the order of initialization can give it another value. That the two are equal is a condition for
using the theorems. `ConstFold.foldable` chooses the constants so that it holds, and `TRUSTED.md` states it.
`OracleAgree` speaks only of the constants that are still read.
-/

namespace LeanNative.Proofs.Ingest.ConstFoldSound

open Lean.Compiler.LCNF
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.IR.ConstFold LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

variable {ok : Lean.Name → Bool}

abbrev Ext := Lean.Name → List Val → Heap → (Val → Heap → Prop) → Prop

/-- `IntN.ofNat` is Lean's function; everything else is `ext`. -/
def ofNatExt (ext : Ext) : Ext := fun f vs h Q =>
  match signedOfNat f vs with
  | some v => Q v h
  | none => ext f vs h Q

/-- Oracle that runs a nullary constant's own body, for at most `n` constants in a row. The body calls no closure:
    `evalBody` refuses one that does, so such a constant is not replaced. -/
def constExt (decls : List (Decl .impure)) (ext : Ext) : Nat → Ext
  | 0 => ofNatExt ext
  | n + 1 => fun f vs h Q =>
    match constBody? decls f with
    | some b => if vs = [] then LCNFEval { decls, extCall := constExt decls ext n } [] [] h b Q
      else ofNatExt ext f vs h Q
    | none => ofNatExt ext f vs h Q

/-- The oracle assumed for the original program: `constExt` for the constants that are replaced, `ext` otherwise. -/
def srcExt (ok : Lean.Name → Bool) (decls : List (Decl .impure)) (ext : Ext) : Ext := fun f vs h Q =>
  if ((table ok decls).lookup f).isSome ∧ vs = [] then constExt decls ext fuel f vs h Q else ext f vs h Q

/-- A value of the evaluator as a runtime value. -/
def toVal : CVal → Val
  | .word s b => .word s b
  | .imm n => .imm n

/-- An environment of the evaluator as one of the semantics. -/
def toEnv (ρ : CEnv) : LEnv := ρ.map fun p => (p.1, toVal p.2)

theorem litVal?_eq {l : LitValue} {v : CVal} (h : litVal? l = some v) : litVal l = some (toVal v) := by
  cases l <;> simp only [litVal?, Option.some.injEq, reduceCtorEq] at h <;> try (subst h; rfl)
  split at h
  · rename_i hn; cases h; simp only [litVal, hn, ite_true, toVal]
  · cases h

theorem toEnv_find (ρ : CEnv) (x : Lean.FVarId) :
    (toEnv ρ).lookup? x = ((ρ.find? (·.1 == x)).map (·.2)).map toVal := by
  simp [toEnv, LEnv.lookup?, List.find?_map, Function.comp_def]

theorem toEnv_bind (ρ : CEnv) (x : Lean.FVarId) (v : CVal) :
    (toEnv ρ).bind x (toVal v) = toEnv ((x, v) :: ρ.filter (·.1 != x)) := by
  simp [toEnv, LEnv.bind, List.filter_map, Function.comp_def]

theorem argVal?_eq {ρ : CEnv} {a : Arg .impure} {v : CVal} (h : argVal? ρ a = some v) :
    argVal (toEnv ρ) a = some (toVal v) := by
  cases a with
  | fvar x => simp only [argVal?] at h; simp only [argVal, toEnv_find, h, Option.map_some]
  | _ => cases h

theorem argVals_of {ρ : CEnv} {as : List (Arg .impure)} {vs : List CVal}
    (h : as.mapM (argVal? ρ) = some vs) : as.mapM (argVal (toEnv ρ)) = some (vs.map toVal) := by
  induction as generalizing vs with
  | nil => simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h ⊢; subst h; rfl
  | cons a as ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨v, hv, ws, hw, rfl⟩ := h
    exact ⟨_, argVal?_eq hv, _, ih hw, rfl⟩

/-- No scalar primitive is nullary. -/
theorem lcnfScalarFap_nil (f : Lean.Name) : lcnfScalarFap f [] = none := by
  have hs : ∀ l : List SignedFap, (∀ p ∈ l, p.2 [] = none) → (l.lookup f).bind (· []) = none := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro h
      rw [List.lookup_cons]
      split
      · exact h p (List.mem_cons_self ..)
      · exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
  have hf : lcnfSignedFap f [] = none := by
    refine hs _ ?_
    simp only [signedFaps, List.forall_mem_append]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      simp only [int8Faps, int16Faps, int32Faps, int64Faps, isizeFaps, signedConvFaps, List.forall_mem_cons] <;>
      simp [sBin, sUn]
  simp only [lcnfScalarFap, lcBin, lcUn, hf, ite_self]

theorem signedTypes_mem {T : Lean.Name} {s : ScalarTy} (h : signedTypes.lookup T = some s) : (T, s) ∈ signedTypes := by
  have : ∀ l : List (Lean.Name × ScalarTy), l.lookup T = some s → (T, s) ∈ l := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons p l ih =>
      intro h; rw [List.lookup_cons] at h; split at h
      · rename_i he; cases h; rw [eq_of_beq he]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)
  exact this _ h

theorem natWord_some {s : ScalarTy} {vs : List CVal} {v : CVal} (h : natWord s vs = some v) :
    ∃ n, vs = [.imm n] ∧ v = .word s ((BitVec.ofNat s.bits n).setWidth 64) := by
  unfold natWord at h; split at h
  · cases h; exact ⟨_, rfl, rfl⟩
  · cases h

theorem unWord_some {s : ScalarTy} {g} {vs : List CVal} {v : CVal} (h : unWord s g vs = some v) :
    ∃ a, vs = [.word s a] ∧ v = .word s ((g (a.setWidth _)).setWidth 64) := by
  unfold unWord at h; split at h
  · split at h
    · rename_i he; subst he; cases h; exact ⟨_, rfl, rfl⟩
    · cases h
  · cases h

theorem binWord_some {s : ScalarTy} {g} {vs : List CVal} {v : CVal} (h : binWord s g vs = some v) :
    ∃ a b, vs = [.word s a, .word s b] ∧ v = .word s ((g (a.setWidth _) (b.setWidth _)).setWidth 64) := by
  unfold binWord at h; split at h
  · split at h
    · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases h; exact ⟨_, _, rfl, rfl⟩
    · cases h
  · cases h

/-- **The evaluator's functions are Lean's**: the value is that of the scalar primitive or of `IntN.ofNat`. -/
theorem scalarFap_sound {f : Lean.Name} {vs : List CVal} {v : CVal} (h : scalarFap f vs = some v) :
    lcnfScalarFap f (vs.map toVal) = some (toVal v) ∨
      (lcnfScalarFap f (vs.map toVal) = none ∧ signedOfNat f (vs.map toVal) = some (toVal v)) := by
  cases f with
  | str T op =>
    obtain ⟨s, hT, hv⟩ := Option.bind_eq_some_iff.1 h
    clear h
    have hs := signedTypes_mem hT
    simp only [signedTypes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
    split at hv
    · rename_i ho; subst ho
      obtain ⟨n, rfl, rfl⟩ := natWord_some hv
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .inr ⟨rfl, rfl⟩
    split at hv
    · rename_i ho; subst ho
      obtain ⟨a, rfl, rfl⟩ := unWord_some hv
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .inl rfl
    split at hv
    · rename_i ho; subst ho
      obtain ⟨a, b, rfl, rfl⟩ := binWord_some hv
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .inl rfl
    split at hv
    · rename_i ho; subst ho
      obtain ⟨a, b, rfl, rfl⟩ := binWord_some hv
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .inl rfl
    split at hv
    · rename_i ho; subst ho
      obtain ⟨a, b, rfl, rfl⟩ := binWord_some hv
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .inl rfl
    · cases hv
  | _ => cases h

theorem findLocal_none {decls : List (Decl .impure)} {ext ap} {f : Lean.Name} (h : isLocalFun decls f = false) :
    findLocal { decls, extCall := ext, applyCall := ap } f = none := by
  simp only [findLocal, List.find?_eq_none]
  intro d hd
  simp only [isLocalFun, List.any_eq_false] at h
  exact h d hd

theorem refused_false {decls : List (Decl .impure)} {f : Lean.Name} (h : ¬refused ok decls f = true) :
    isLocalFun decls f = false := by
  simp only [refused, Bool.or_eq_true, not_or, Bool.not_eq_true] at h
  exact h.1

/-- The evaluator is right: every outcome of a run of `c` includes the computed value, on the same heap. -/
theorem evalBody_sound {decls : List (Decl .impure)} {ext : Ext} {cv : Lean.Name → Option CVal}
    (hcv : ∀ f v, cv f = some v → ∀ h Q, ext f [] h Q → Q (toVal v) h)
    (hof : ∀ f vs v, signedOfNat f vs = some v → ∀ h Q, ext f vs h Q → Q v h)
    {ρ : LEnv} {jps : List LJPEntry} {h : Heap} {c : Code .impure} {Q : Val → Heap → Prop}
    (hev : LCNFEval { decls, extCall := ext } ρ jps h c Q) :
    ∀ ρc, ρ = toEnv ρc → ∀ v, evalBody (refused ok decls) cv ρc c = some v → Q (toVal v) h := by
  induction hev with
  | ret hx _ hQ =>
    rintro ρc rfl v hv; simp only [evalBody] at hv
    rw [toEnv_find, hv] at hx; cases hx; exact hQ
  | lit hd hl _ ih =>
    rintro ρc rfl v hv; simp only [evalBody, hd, Option.bind_eq_some_iff] at hv
    obtain ⟨w, hw, hk⟩ := hv
    cases (litVal?_eq hw).symm.trans hl
    exact ih _ (toEnv_bind ..) v hk
  | fapPrim hd ha hp _ ih =>
    rintro ρc rfl v hv
    simp only [evalBody, hd, Option.bind_eq_some_iff] at hv
    obtain ⟨w, ⟨vs, hvs, hw⟩, hk⟩ := hv
    cases (argVals_of hvs).symm.trans ha
    split at hw
    · cases hw
    · rcases Option.or_eq_some_iff.1 hw with hw | ⟨-, hw⟩
      · rcases scalarFap_sound hw with he | ⟨he, -⟩
        · cases he.symm.trans hp; exact ih _ (toEnv_bind ..) v hk
        · cases he.symm.trans hp
      · split at hw
        · rename_i he; rw [List.isEmpty_iff] at he; subst he
          cases (lcnfScalarFap_nil _).symm.trans hp
        · cases hw
  | fapLocal hd ha hn hl _ _ _ _ _ _ =>
    rintro ρc rfl v hv
    simp only [evalBody, hd, Option.bind_eq_some_iff] at hv
    obtain ⟨w, ⟨vs, hvs, hw⟩, hk⟩ := hv
    split at hw
    · cases hw
    · rename_i hf; rw [findLocal_none (refused_false hf)] at hl; cases hl
  | fapExt hd ha hn _ hx _ ih =>
    rintro ρc rfl v hv
    simp only [evalBody, hd, Option.bind_eq_some_iff] at hv
    obtain ⟨w, ⟨vs, hvs, hw⟩, hk⟩ := hv
    cases (argVals_of hvs).symm.trans ha
    split at hw
    · cases hw
    · rcases Option.or_eq_some_iff.1 hw with hw' | ⟨-, hw'⟩
      · rcases scalarFap_sound hw' with he | ⟨-, he⟩
        · cases he.symm.trans (hn _)
        · exact ih _ _ (hof _ _ _ he _ _ hx) _ (toEnv_bind ..) v hk
      · split at hw'
        · rename_i he; rw [List.isEmpty_iff] at he; subst he
          exact ih _ _ (hcv _ _ hw' _ _ hx) _ (toEnv_bind ..) v hk
        · cases hw'
  | dec hx _ hr _ ih =>
    rintro ρc rfl v hv
    rw [toEnv_find] at hx
    simp only [evalBody] at hv
    split at hv
    · rename_i he; rw [he] at hx; cases hx
      simp [toVal, heapRcDec, heapRcDecAux] at hr; subst hr; exact ih _ rfl v hv
    · cases hv
  | decPersistent _ _ _ ih =>
    rintro ρc rfl v hv
    simp only [evalBody] at hv
    split at hv
    · exact ih _ rfl v hv
    · cases hv
  | decKnown hx =>
    rintro ρc rfl v hv
    rw [toEnv_find] at hx
    simp only [evalBody] at hv
    split at hv
    · rename_i he; rw [he] at hx; cases hx
    · cases hv
  | _ => rintro ρc rfl v hv; simp_all [evalBody]

theorem signedOfNat_nil (f : Lean.Name) : signedOfNat f [] = none := rfl

theorem constExt_ofNat {decls : List (Decl .impure)} {ext : Ext} {n : Nat} {f : Lean.Name} {vs : List Val} {v : Val}
    (hv : signedOfNat f vs = some v) {h : Heap} {Q : Val → Heap → Prop}
    (hx : constExt decls ext n f vs h Q) : Q v h := by
  have hne : vs ≠ [] := by rintro rfl; cases hv
  have ho : ofNatExt ext f vs h Q → Q v h := fun ho => by simpa only [ofNatExt, hv] using ho
  cases n with
  | zero => exact ho hx
  | succ n =>
    simp only [constExt, hne, ite_false] at hx
    split at hx <;> exact ho hx

theorem evalConst_sound {decls : List (Decl .impure)} {ext : Ext} : ∀ {n : Nat} {c : Lean.Name} {v : CVal},
    evalConst ok decls n c = some v → ∀ h Q, constExt decls ext n c [] h Q → Q (toVal v) h
  | n + 1, c, v, hv, h, Q, hx => by
    simp only [evalConst, Option.bind_eq_some_iff] at hv
    obtain ⟨b, hb, hv⟩ := hv
    simp only [constExt, hb, ite_true] at hx
    exact evalBody_sound (fun _ _ h => evalConst_sound h) (fun _ _ _ h _ _ hx => constExt_ofNat h hx) hx [] rfl v hv

theorem table_lookup {decls : List (Decl .impure)} {c : Lean.Name} {l : LitValue}
    (h : (table ok decls).lookup c = some l) : constLit? ok decls c = some l := by
  have : ∀ ds : List (Decl .impure), (ds.filterMap fun d =>
      if d.params.isEmpty then (constLit? ok decls d.name).map (d.name, ·) else none).lookup c = some l →
      constLit? ok decls c = some l := by
    intro ds
    induction ds with
    | nil => intro h; cases h
    | cons d ds ih =>
      intro h
      rw [List.filterMap_cons] at h
      split at h
      · exact ih h
      · rename_i p hp
        split at hp
        · obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.1 hp
          rw [List.lookup_cons] at h
          split at h
          · rename_i hc; cases h; rw [eq_of_beq hc]; exact hl'
          · exact ih h
        · cases hp
  exact this decls h

theorem wordLit?_val {v : CVal} {l : LitValue} (h : wordLit? v = some l) : litVal l = some (toVal v) := by
  unfold wordLit? at h
  cases v with
  | word s b =>
    cases s <;> simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h <;>
      (split at h <;> first | (rename_i hl; cases h; exact litVal?_eq hl) | cases h)
  | _ => cases h

/-- What a replaced constant is: neither primitive nor local function, and every outcome of running its body
    includes the value of its literal. -/
theorem replaced_sound {decls : List (Decl .impure)} {c : Lean.Name} {l : LitValue}
    (h : (table ok decls).lookup c = some l) :
    lcnfScalarFap c [] = none ∧ isLocalFun decls c = false ∧ ∃ v, litVal l = some v ∧
      ∀ ext h Q, srcExt ok decls ext c [] h Q → Q v h := by
  have hc := table_lookup h
  unfold constLit? at hc
  split at hc
  · cases hc
  · rename_i hn
    obtain ⟨v, hv, hl⟩ := Option.bind_eq_some_iff.1 hc
    refine ⟨lcnfScalarFap_nil c, refused_false hn, toVal v, wordLit?_val hl, fun ext hp Q hx => ?_⟩
    simp only [srcExt, h, Option.isSome_some, true_and, ite_true] at hx
    exact evalConst_sound hv hp Q hx

/-! ## The rewritten code -/

mutual
def foldJp (t : Table) : LJPEntry → LJPEntry
  | .mk i ps ρ js b => .mk i ps ρ (foldJps t js) (foldCode t b)
def foldJps (t : Table) : List LJPEntry → List LJPEntry
  | [] => []
  | j :: js => foldJp t j :: foldJps t js
end

theorem foldJps_eq (t : Table) (js : List LJPEntry) : foldJps t js = js.map (foldJp t) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [foldJps, List.map_cons, ih]

theorem foldJp_id (t : Table) (j : LJPEntry) : (foldJp t j).id = j.id := by cases j; rfl

theorem foldJps_filter (t : Table) (x : Lean.FVarId) (js : List LJPEntry) :
    foldJps t (js.filter fun e => e.id != x) = (foldJps t js).filter fun e => e.id != x := by
  simp only [foldJps_eq, List.filter_map, Function.comp_def, foldJp_id]

theorem foldJps_find (t : Table) (x : Lean.FVarId) (js : List LJPEntry) :
    (foldJps t js).find? (fun e => e.id == x) = (js.find? fun e => e.id == x).map (foldJp t) := by
  simp only [foldJps_eq, List.find?_map, Function.comp_def, foldJp_id]

theorem findCtorAlt_fold (t : Table) (n : Nat) (as : List (Alt .impure)) :
    findCtorAlt n (foldAlts t as) = (findCtorAlt n as).map (foldCode t) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases a <;> simp only [foldAlts, foldAlt, findCtorAlt, ih]
    split <;> rfl

theorem findDefault_fold (t : Table) (as : List (Alt .impure)) :
    findDefault (foldAlts t as) = (findDefault as).map (foldCode t) := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp only [foldAlts, foldAlt, findDefault, ih, Option.map_some]

theorem selectAlt_fold {t : Table} {n : Nat} {as : List (Alt .impure)} {b : Code .impure}
    (h : selectAlt n as = some b) : selectAlt n (foldAlts t as) = some (foldCode t b) := by
  unfold selectAlt at h ⊢
  rw [findCtorAlt_fold, findDefault_fold]
  cases hc : findCtorAlt n as with
  | some k => simp only [hc] at h; cases h; rfl
  | none => simp only [hc] at h; rw [h]; rfl

theorem foldDecl_name (t : Table) (d : Decl .impure) : (foldDecl t d).name = d.name := by
  unfold foldDecl; split <;> rfl
theorem foldDecl_params (t : Table) (d : Decl .impure) : (foldDecl t d).params = d.params := by
  unfold foldDecl; split <;> rfl
theorem foldDecl_type (t : Table) (d : Decl .impure) : (foldDecl t d).type = d.type := by
  unfold foldDecl; split <;> rfl
theorem foldDecl_value {t : Table} {d : Decl .impure} {c : Code .impure} (h : d.value = .code c) :
    (foldDecl t d).value = .code (foldCode t c) := by
  unfold foldDecl; rw [h]

theorem findLocal_fold (decls : List (Decl .impure)) (e1 e2 : Ext) (ap) (t : Table) (f : Lean.Name) :
    findLocal { decls := decls.map (foldDecl t), extCall := e2, applyCall := ap } f =
      (findLocal { decls, extCall := e1, applyCall := ap } f).map (foldDecl t) := by
  simp only [findLocal, List.find?_map, Function.comp_def, foldDecl_name, foldDecl_params]

/-- A `fap` is either a replaced constant or stays. -/
theorem foldValue_fap (t : Table) (f : Lean.Name) (as : Array (Arg .impure)) :
    (∃ l, as = #[] ∧ t.lookup f = some l ∧ foldValue t (.fap f as) = .lit l) ∨
    (¬ (as = #[] ∧ (t.lookup f).isSome) ∧ foldValue t (.fap f as) = .fap f as) := by
  unfold foldValue
  by_cases he : as.isEmpty
  · have he' : as = #[] := Array.isEmpty_iff.1 he
    cases hl : t.lookup f with
    | some l => exact .inl ⟨l, he', rfl, by simp [he, hl]⟩
    | none => exact .inr ⟨by simp, by simp [he, hl]⟩
  · exact .inr ⟨fun h => he (by simp [h.1]), by simp [he]⟩

/-- The rewritten `let`. -/
def foldLet (t : Table) (d : LetDecl .impure) : LetDecl .impure := { d with value := foldValue t d.value }

theorem foldLet_to {t : Table} {d : LetDecl .impure} {v w : LetValue .impure} (h : d.value = v)
    (hv : foldValue t v = w) : (foldLet t d).value = w := by unfold foldLet; rw [h]; exact hv

theorem foldLet_of {t : Table} {d : LetDecl .impure} {v : LetValue .impure} (h : d.value = v)
    (hv : foldValue t v = v) : (foldLet t d).value = v := by unfold foldLet; rw [h]; exact hv

/-- **Every run of the original code is a run of the rewritten code**, with the same outcomes. -/
theorem fold_sound {st : HeapObj → Prop} {decls : List (Decl .impure)} {ext : Ext}
    {ap : Val → List Val → Heap → (Val → Heap → Prop) → Prop}
    {ρ : LEnv} {jps : List LJPEntry} {h : Heap} {c : Code .impure} {Q : Val → Heap → Prop}
    (hev : LCNFEvalOn st { decls, extCall := srcExt ok decls ext, applyCall := ap } ρ jps h c Q) :
    LCNFEvalOn st { decls := foldDecls ok decls, extCall := ext, applyCall := ap } ρ (foldJps (table ok decls) jps) h
      (foldCode (table ok decls) c) Q := by
  induction hev with
  | ret h1 h2 h3 => exact .ret h1 h2 h3
  | lit h1 h2 _ ih => exact .lit (d := foldLet _ _) (foldLet_of h1 rfl) h2 ih
  | erased h1 _ ih => exact .erased (d := foldLet _ _) (foldLet_of h1 rfl) ih
  | oproj h1 h2 h3 h4 _ ih => exact .oproj (d := foldLet _ _) (foldLet_of h1 rfl) h2 h3 h4 ih
  | uproj h1 h2 h3 h4 _ ih => exact .uproj (d := foldLet _ _) (foldLet_of h1 rfl) h2 h3 h4 ih
  | sproj h1 h2 h3 h4 h5 _ ih => exact .sproj (d := foldLet _ _) (foldLet_of h1 rfl) h2 h3 h4 h5 ih
  | ctorBool h1 h2 _ ih => exact .ctorBool (d := foldLet _ _) (foldLet_of h1 rfl) h2 ih
  | ctorNullary h1 h2 h3 h4 h5 _ ih =>
    exact .ctorNullary (d := foldLet _ _) (foldLet_of h1 rfl) h2 h3 h4 h5 ih
  | ctorAlloc h1 h2 h3 h4 h5 h6 _ ih =>
    exact .ctorAlloc (d := foldLet _ _) (foldLet_of h1 rfl) h2 h3 h4 h5 h6 ih
  | resetExcl h1 h2 h3 h4 h5 _ ih =>
    exact .resetExcl (d := foldLet _ _) (foldLet_of h1 rfl) h2 h3 h4 h5 ih
  | resetShared h1 h2 h3 h4 h5 _ ih =>
    exact .resetShared (d := foldLet _ _) (foldLet_of h1 rfl) h2 h3 h4 h5 ih
  | reuseAlloc h1 h2 h3 h4 h5 _ ih =>
    exact .reuseAlloc (d := foldLet _ _) (foldLet_of h1 rfl) h2 h3 h4 h5 ih
  | reuseInPlace h1 h2 h3 h4 _ ih =>
    exact .reuseInPlace (d := foldLet _ _) (foldLet_of h1 rfl) h2 h3 h4 ih
  | boxSmall h1 h2 h3 h4 _ ih => exact .boxSmall (d := foldLet _ _) (foldLet_of h1 rfl) h2 h3 h4 ih
  | boxWide h1 h2 h3 h4 h5 _ ih =>
    exact .boxWide (d := foldLet _ _) (foldLet_of h1 rfl) h2 h3 h4 h5 ih
  | unboxSmall h1 h2 h3 h4 _ ih =>
    exact .unboxSmall (d := foldLet _ _) (foldLet_of h1 rfl) h2 h3 h4 ih
  | unboxWide h1 h2 h3 h4 h5 h6 _ ih =>
    exact .unboxWide (d := foldLet _ _) (foldLet_of h1 rfl) h2 h3 h4 h5 h6 ih
  | isShared h1 h2 h3 _ ih => exact .isShared (d := foldLet _ _) (foldLet_of h1 rfl) h2 h3 ih
  | fvarCopy h1 h2 h3 _ ih => exact .fvarCopy (d := foldLet _ _) (foldLet_of h1 rfl) h2 h3 ih
  | fvarApp h1 h2 h3 h4 h5 _ ih => exact .fvarApp (d := foldLet _ _) (foldLet_of h1 rfl) h2 h3 h4 h5 ih
  | @fapPrim _ _ _ _ fn args _ _ _ _ h1 h2 h3 _ ih =>
    rcases foldValue_fap (table ok decls) fn args with ⟨l, rfl, hl, -⟩ | ⟨-, hf⟩
    · cases h2; exact absurd ((replaced_sound hl).1.symm.trans h3) (by simp)
    · exact .fapPrim (d := foldLet _ _) (foldLet_to h1 hf) h2 h3 ih
  | @fapLocal _ _ _ _ fn args _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 _ _ ih1 ih2 =>
    rcases foldValue_fap (table ok decls) fn args with ⟨l, rfl, hl, -⟩ | ⟨-, hf⟩
    · rw [findLocal_none (replaced_sound hl).2.1] at h4; cases h4
    · refine .fapLocal (d := foldLet _ _) (foldLet_to h1 hf) h2 h3
        ((findLocal_fold decls (srcExt ok decls ext) ext _ _ _).trans (by rw [h4]; rfl)) (foldDecl_value h5)
        (by rw [foldDecl_params]; exact h6) ih1 ih2
  | @fapExt _ _ _ _ fn args _ _ _ _ h1 h2 h3 h4 h5 _ ih =>
    rcases foldValue_fap (table ok decls) fn args with ⟨l, rfl, hl, hf⟩ | ⟨hn, hf⟩
    · cases h2
      obtain ⟨-, -, v, hv, hx⟩ := replaced_sound hl
      exact .lit (d := foldLet _ _) (foldLet_to h1 hf) hv (ih _ _ (hx _ _ _ h5))
    · refine .fapExt (d := foldLet _ _) (foldLet_to h1 hf) h2 h3
        ((findLocal_fold decls (srcExt ok decls ext) ext _ _ _).trans (by rw [h4]; rfl)) ?_ ih
      change srcExt ok decls ext _ _ _ _ at h5
      unfold srcExt at h5
      split at h5
      · rename_i hc
        obtain ⟨hs, rfl⟩ := hc
        have : args = #[] := by
          rcases args with ⟨_ | ⟨a, as⟩⟩
          · rfl
          · simp [argVals, List.mapM_cons, Option.bind_eq_some_iff] at h2
        exact absurd ⟨this, hs⟩ hn
      · exact h5
  | inc h1 h2 h3 _ ih => exact .inc h1 h2 h3 ih
  | dec h1 h2 h3 _ ih => exact .dec h1 h2 h3 ih
  | incPersistent h1 h2 _ ih => exact .incPersistent h1 h2 ih
  | decPersistent h1 h2 _ ih => exact .decPersistent h1 h2 ih
  | decKnown h1 h2 h3 h4 _ ih => exact .decKnown h1 h2 h3 h4 ih
  | delPtr h1 h2 h3 _ ih => exact .delPtr h1 h2 h3 ih
  | delScalar h1 _ ih => exact .delScalar h1 ih
  | oset h1 h2 h3 h4 _ ih => exact .oset h1 h2 h3 h4 ih
  | uset h1 h2 h3 h4 h5 h6 _ ih => exact .uset h1 h2 h3 h4 h5 h6 ih
  | sset h1 h2 h3 h4 h5 h6 _ ih => exact .sset h1 h2 h3 h4 h5 h6 ih
  | setTag h1 h2 h3 _ ih => exact .setTag h1 h2 h3 ih
  | cases h1 h2 h3 _ ih => exact .cases h1 h2 (selectAlt_fold h3) ih
  | jp _ ih =>
    refine .jp ?_
    simpa only [foldJps, foldJp, foldJps_filter] using ih
  | jmp h1 h2 h3 _ ih =>
    refine .jmp h1 (by rw [foldJps_find, h2]; rfl) h3 ?_
    simpa only [foldJps, foldJp, foldJps_filter] using ih

/-- `ingest_sound_final` for the declarations as ingest reads them. All checks and the oracle hypotheses are
    about the rewritten program; the run is one of the original. -/
theorem ingest_sound_folded_on {st : HeapObj → Prop} {decls : List (Decl .impure)} {ext : Ext}
    {ap : Val → List Val → Heap → (Val → Heap → Prop) → Prop} {progN : ProgEnv} {pkgPfx : String}
    {callees : List (Lean.Name × CalleeInfo)}
    (hP : ProgInFragment { decls := foldDecls ok decls, extCall := ext, applyCall := ap } callees = true)
    (hPF : progSimFrag { decls := foldDecls ok decls, extCall := ext, applyCall := ap } callees = true)
    (hX : ExtResultsConform callees ext) (hXA : ApplyResultsConform ap)
    (hO : OracleAgree callees ext progN.extCall) (hOA : ApplyAgree ap progN.extCall) (hShim : ShimAgreeOn st progN)
    (hm : ingestDecls pkgPfx callees (foldDecls ok decls) = .ok progN.decls)
    (hs : MangleInjective pkgPfx (decls.map (·.name)) callees = true)
    {d : Decl .impure} (hd : d ∈ decls) {dN : LNIR0.Decl}
    (hlow : lowerImpureDecl (foldDecl (table ok decls) d) pkgPfx 16384 callees = .ok dN)
    {code : Code .impure} (hcode : d.value = .code code)
    {args : List Val} {h : Heap} (hI : InputsConform d args h)
    {ρ : LEnv} (hbind : bindL? d.params.toList args [] = some ρ)
    {Q : Val → Heap → Prop} (hev : LCNFEvalOn st { decls, extCall := srcExt ok decls ext, applyCall := ap } ρ [] h code Q) :
    ∃ envN, bindParamList dN.params args [] = some envN ∧
      OmniEval progN envN [] h dN.body Q ∧
      ∃ r, tclsOf? (retTypeExpr (d.params.size + 4) d.type) = some r ∧
        OmniEval progN envN [] h dN.body (fun v h' => Q v h' ∧ ValConf r v ∧ HeapConf h') := by
  have hn : (foldDecls ok decls).map (·.name) = decls.map (·.name) := by
    simp only [foldDecls, List.map_map, Function.comp_def, foldDecl_name]
  have := ingest_sound (lp := { decls := foldDecls ok decls, extCall := ext, applyCall := ap }) hP hPF hX hXA hO hOA hShim hm
    (by rw [hn]; exact hs) fapLocalSim_holds fapExtSim_holds (d := foldDecl (table ok decls) d)
    (List.mem_map_of_mem hd) hlow (foldDecl_value hcode)
    (args := args) (h := h) (by simpa only [InputsConform, foldDecl_params] using hI)
    (by rw [foldDecl_params]; exact hbind) (fold_sound hev)
  simpa only [foldDecl_params, foldDecl_type] using this

/-- `ingest_sound_folded_on` for runs that store into constructors only. -/
theorem ingest_sound_folded : type_of% (@ingest_sound_folded_on ok CtorObj) := @ingest_sound_folded_on ok CtorObj

/-- `ingest_sound_folded_on` without a condition on stores. -/
theorem ingest_sound_folded_any : type_of% (@ingest_sound_folded_on ok AnyObj) := @ingest_sound_folded_on ok AnyObj

end LeanNative.Proofs.Ingest.ConstFoldSound
