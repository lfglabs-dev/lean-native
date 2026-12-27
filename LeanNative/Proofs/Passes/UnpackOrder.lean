import LeanNative.Proofs.Passes.UnpackLoopsPass

/-!
# Unpacked loops make the same calls in the same order

`ModRefines` speaks of the result and of the heap. A function outside the module may also print or write a file,
and the semantics has no place for that. So this file writes a log into the heap: `logged enc ext` is `ext`, but each
call first appends one entry to the object at address 0, made from the name of the function and the values of its
arguments. `runModule_logged` says that the pass is right for this oracle too. A caller that holds address 0 can read
the log, so the new module makes the calls of the old one, with the same arguments, in the same order.

The runtime's setter of object fields is not logged: the pass may drop a call of it. As everywhere, this is about runs
that end.
-/

namespace LeanNative.Proofs.Passes.UnpackLoopsPass

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform.UnpackLoops
open LeanNative.Proofs.Passes.ModRefines LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.HiddenCells
open LeanNative.Proofs.Passes.UnpackState LeanNative.Proofs.Passes.UnpackWorker LeanNative.Proofs.Passes.UnpackExt
open LeanNative.Proofs.Passes.ExtOn
open LeanNative.Proofs.Passes.ObjTypes (ObjExt objAdm)

/-- Append the entry `e` to the object at address 0, if there is one. -/
def note (e : Nat) (h : Heap) : Heap :=
  match h.lookup? 0 with
  | some o => if 1 ≤ o.rc then h.writeCell 0 { o with objs := o.objs ++ [.imm e] } else h
  | none => h

/-- `ext` with a log. `enc` turns the name of the function and the values of the arguments into a number. -/
def logged (enc : String → List (Option ValTree) → Nat) (ext : ExtOracle) : ExtOracle := fun fn args h Q =>
  if fn = setter then ext fn args h Q else ext fn args (note (enc fn (args.map (denote h))) h) Q

theorem denotes_eq {n₀ : Nat} {ρ : AMap} {G : Addr → Bool} {hR hO : Heap} (H : Rel n₀ ρ G hR hO) :
    ∀ {vs ws : List Val}, ValsRel ρ vs ws → ws.map (denote hO) = vs.map (denote hR)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    have h1 := H.obs h.1 (roots := []) (by simp)
    simp only [ObsEquiv, observe, List.map_nil, Prod.mk.injEq, and_true] at h1
    simp only [List.map_cons, denotes_eq H h.2, h1]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem note_rel {n₀ : Nat} {ρ : AMap} {G : Addr → Bool} {hR hO : Heap} (hn : 0 < n₀) (H : Rel n₀ ρ G hR hO) (e : Nat) :
    Rel n₀ ρ G (note e hR) (note e hO) ∧ Same G hR (note e hR) := by
  have hg : G 0 = false := by
    cases h : G 0 with
    | false => rfl
    | true => exact absurd (H.low 0 h).1 (by omega)
  have hlook : (hide G hR).lookup? 0 = hR.lookup? 0 := by simp [lookup_hide, hg]
  cases hl : hR.lookup? 0 with
  | some o =>
    obtain ⟨b, hb⟩ := H.base.liveR 0 (by simp [Heap.isLive, hlook, hl])
    have h0 : 0 = b := H.base.2.1 0 b hb (.inl hn)
    subst h0
    obtain ⟨o', hl', hr⟩ := H.lookup hb hl
    simp only [note, hl, hl', hr.1]
    by_cases hrc : 1 ≤ o.rc
    · simp only [hrc, ↓reduceIte]
      exact H.write hb hrc ⟨rfl, hr.2.1, hr.2.2.1, valsRel_append hr.2.2.2 ⟨rfl, trivial⟩⟩
    · simp only [hrc, ↓reduceIte]
      exact ⟨H, Same.refl _ _⟩
  | none =>
    have hl' : hO.lookup? 0 = none := by
      cases h : hO.lookup? 0 with
      | none => rfl
      | some o' =>
        obtain ⟨a, ha⟩ := H.base.2.2.2.2.2.2.1 0 (by simp [Heap.isLive, h])
        have h0 : a = 0 := H.base.2.1 a 0 ha (.inr hn)
        subst h0
        have hr := H.base.2.2.2.2.2.2.2.1 0 0 ha
        rw [hlook, hl, h] at hr
        exact hr.elim
    simp only [note, hl, hl']
    exact ⟨H, Same.refl _ _⟩

theorem logged_local {enc : String → List (Option ValTree) → Nat} {ext : ExtOracle} (hloc : ∀ n₀, ExtLocal n₀ ext)
    (n₀ : Nat) (hn : 0 < n₀) : ExtLocal n₀ (logged enc ext) := by
  intro fn args args' hR hO ρ G Q hc H hV
  unfold logged at hc ⊢
  by_cases hf : fn = setter
  · simp only [hf, ↓reduceIte] at hc ⊢
    exact hloc n₀ _ args args' hR hO ρ G Q hc H hV
  · simp only [hf, ↓reduceIte] at hc ⊢
    rw [denotes_eq H hV]
    obtain ⟨H', hs⟩ := note_rel hn H (enc fn (args.map (denote hR)))
    have h := hloc n₀ _ args args' _ _ ρ G Q hc H' hV
    have e : (fun w hO' => ∃ ρ' v hR', AExt ρ ρ' ∧ Q v hR' ∧ ValRel ρ' v w ∧ Rel n₀ ρ' G hR' hO' ∧
        Same G (note (enc fn (args.map (denote hR))) hR) hR') =
        fun w hO' => ∃ ρ' v hR', AExt ρ ρ' ∧ Q v hR' ∧ ValRel ρ' v w ∧ Rel n₀ ρ' G hR' hO' ∧ Same G hR hR' := by
      funext w hO'
      refine propext ⟨?_, ?_⟩
      · rintro ⟨ρ', v, hR', h1, h2, h3, h4, h5⟩
        exact ⟨ρ', v, hR', h1, h2, h3, h4, hs.trans h5⟩
      · rintro ⟨ρ', v, hR', h1, h2, h3, h4, h5⟩
        exact ⟨ρ', v, hR', h1, h2, h3, h4, fun a ha => (h5 a ha).trans (hs a ha).symm⟩
    rw [e] at h
    exact h

theorem logged_objExt {sigs} {ext : ExtOracle} (enc : String → List (Option ValTree) → Nat) (X : ObjExt sigs ext) :
    ObjExt sigs (logged enc ext) := by
  intro f s hs vs h Q hv hh hc
  unfold logged at hc ⊢
  split at hc
  · rename_i hf; simp only [hf, ↓reduceIte] at hs hc ⊢; exact X _ s hs vs h Q hv hh hc
  · rename_i hf
    simp only [hf, ↓reduceIte]
    refine X f s hs vs _ Q hv ?_ hc
    unfold note
    split
    · rename_i o hl
      split
      · refine hh.writeCell 0 fun x hx => ?_
        rcases List.mem_append.mp hx with hx | hx
        · exact hh.lookup hl x hx
        · cases List.mem_singleton.mp hx; rfl
      · exact hh
    · exact hh

/-- **The pass keeps the calls of functions outside the module, their arguments and their order**, for every plan. -/
theorem runModule_logged {A : String → Bool} {ext : ExtOracle} (hset : ObjSetterSpec ext) (hA : A setter = true)
    (hX : ∀ n₀, ExtRenameOn A ext n₀) (hF : ExtFrameOn A ext) (enc : String → List (Option ValTree) → Nat)
    (plan : Module → Plan) {m : Module} (hCalls : extCallsIn A m = true) (objects : ObjExt m.externSigs ext) :
    ModRefines (logged enc ext) (fun f ps r e h => (unpackAdm f ps r e h ∧ 0 < h.nextAddr) ∧ objAdm f ps r e h) m
      (runModule plan m) := by
  refine modRefines_of_extOn hCalls ?_
  have e : extOn A (logged enc ext) = logged enc (extOn A ext) := by
    funext fn args h Q
    unfold extOn logged
    split <;> rfl
  rw [e]
  refine runModule_refines_at (N := (0 < ·)) ?_ (logged_local fun n₀ => extLocal_extOn (hX n₀) hF) plan
    (logged_objExt enc (objExt_extOn A objects))
  intro a w v h o Q hl hr hi
  simp only [logged, ↓reduceIte]
  exact setter_extOn hA hset a w v h o Q hl hr hi

/-! ## The log sees the order -/

/-- Every function outside the module returns `unit` and leaves the heap alone, as one that prints does. -/
def silent : ExtOracle := fun _ _ h Q => Q .unit h

def number : String → List (Option ValTree) → Nat := fun fn _ => if fn = "a" then 1 else 2

/-- `main` calls `f` and then `g`. -/
def twoCalls (f g : String) : Module :=
  { moduleName := "two", decls := [
    { name := "main", params := [], retTy := .unit, body :=
        .call 0 .unit f [] <| .call 1 .unit g [] <| .ret 1 }] }

/-- Without the log a module that swaps two calls passes, with the log it does not. -/
theorem swap_seen :
    ModRefines silent unpackAdm (twoCalls "a" "b") (twoCalls "b" "a") ∧
    ¬ ModRefines (logged number silent) (fun f ps r e h => unpackAdm f ps r e h ∧ 0 < h.nextAddr)
      (twoCalls "a" "b") (twoCalls "b" "a") := by
  constructor
  · intro fn d hd
    have hf : fn = "main" ∧ d = (twoCalls "a" "b").decls.head (by simp [twoCalls]) := by
      by_cases e : "main" = fn
      · subst e; simp [twoCalls] at hd ⊢; exact hd.symm
      · simp [twoCalls, e] at hd
    obtain ⟨rfl, rfl⟩ := hf
    refine ⟨_, rfl, rfl, ?_⟩
    intro roots env h Q _ _ hE
    cases hE with
    | callInternal _ hf => cases hf
    | callExtern ha _ hx hk =>
      cases ha
      cases hk _ _ hx with
      | callInternal _ hf => cases hf
      | callExtern ha _ hx hk =>
        cases ha
        have hr := hk _ _ hx
        refine .callExtern (Qmid := fun v h' => v = .unit ∧ h' = h) rfl rfl ⟨rfl, rfl⟩ ?_
        rintro _ h1 ⟨rfl, e1⟩
        refine .callExtern (Qmid := fun v h' => v = .unit ∧ h' = h1) rfl rfl ⟨rfl, rfl⟩ ?_
        rintro _ h2 ⟨rfl, e2⟩
        subst e2; subst e1
        cases hr with
        | ret hv hw hq => cases hv; exact .ret rfl hw hq
  · intro H
    let h : Heap := { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [] })], nextAddr := 1 }
    let Q : Val → Heap → Prop := fun _ h' => denote h' (.ptr 0) = some (.node 0 [.imm 1, .imm 2] [])
    obtain ⟨d', hd', -, hr⟩ := H "main" _ (rfl : (twoCalls "a" "b").decls.find? _ = some _)
    cases hd'
    have hW : HeapWF h := by
      have e : ∀ a o, h.lookup? a = some o → a = 0 ∧ o.objs = [] := by
        intro a o hl
        by_cases ha : 0 = a
        · subst ha; simp [h, Heap.lookup?] at hl; subst hl; exact ⟨rfl, rfl⟩
        · simp [h, Heap.lookup?, ha] at hl
      refine ⟨by simp [h, CellsPos], by simp [h, KeysNodup], fun a ha => ?_, fun a o hl b hb => ?_⟩
      · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ha
        rw [(e a o ho).1]; exact Nat.one_pos
      · rw [(e a o hl).2] at hb; cases hb
    have hE := hr [0] [] h Q ⟨⟨hW, (by intro x a h; cases h), by simp [h], (by intro x hx; cases hx)⟩, Nat.one_pos⟩
      (by
        intro v1 h1 v2 h2 ho hq
        simp only [ObsEquiv, observe, List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq, and_true] at ho
        exact ho.2.2.2.symm.trans hq)
      (by
        refine .callExtern (Qmid := fun v h' => v = .unit ∧ h' = note 1 h) rfl rfl ⟨rfl, rfl⟩ ?_
        rintro _ _ ⟨rfl, rfl⟩
        refine .callExtern (Qmid := fun v h' => v = .unit ∧ h' = note 2 (note 1 h)) rfl rfl ⟨rfl, rfl⟩ ?_
        rintro _ _ ⟨rfl, rfl⟩
        refine .ret rfl rfl ?_
        simp [Q, h, note, denote, denoteAux, denoteListAux, Heap.lookup?, Heap.writeCell])
    cases hE with
    | callInternal _ hf => cases hf
    | callExtern ha _ hx hk =>
      cases ha
      cases hk _ _ hx with
      | callInternal _ hf => cases hf
      | callExtern ha _ hx hk =>
        cases ha
        cases hk _ _ hx with
        | ret _ _ hq =>
          simp [Q, h, note, number, denote, denoteAux, denoteListAux, Heap.lookup?, Heap.writeCell] at hq

end LeanNative.Proofs.Passes.UnpackLoopsPass
