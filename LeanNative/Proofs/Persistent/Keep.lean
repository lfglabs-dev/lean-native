import LeanNative.Proofs.Persistent.Invariant
import LeanNative.Semantics.Persistent

/-!
# A run leaves persistent objects alone (`LeanNative.Proofs.Persistent.Keep`)

`Frame h₀ h`: `h` has exactly the marked cells of `h₀`, each with the same contents. Every operation keeps it
(`frame_opClosed`), so a run neither updates nor frees a persistent object, and makes none (`OmniEval.frame`,
`LCNFEval.frame`). From this follows that what a persistent object points to stays persistent (`Frame.persClosed`).

Two conditions of these theorems are assumed. The marked cells of the first heap lie below `nextAddr` (`PersBelow`); otherwise
an allocation could take the address of one (`Witness.alloc_over_marked`). And the declared functions, in LCNF also the calls of
closures, keep the frame (`CallKeeps`).

The theorems speak of runs that exist. `del` of a marked cell has none (`LCNFEvalWit.del_persistent_stuck`), although
`lean_del_object` frees the memory without a look at the count. So they do not say that a program never does this.
-/

namespace LeanNative.Proofs.Persistent

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Semantics.LCNFImpure
open LeanNative.Proofs.Passes.HeapRename

/-- The allocator has not reached a marked address yet. -/
def PersBelow (h : Heap) : Prop := ∀ a, h.Marked a → a < h.nextAddr

/-- `h` has the marked cells of `h₀`, unchanged, and no others. -/
structure Frame (h₀ h : Heap) : Prop where
  below : PersBelow h
  same : ∀ a o, o.pers = true → (h₀.lookup? a = some o ↔ h.lookup? a = some o)

theorem Frame.refl {h : Heap} (H : PersBelow h) : Frame h h := ⟨H, fun _ _ _ => .rfl⟩

/-- Writing a cell without a mark over no marked cell. -/
theorem lookup_write_marked {h : Heap} {a : Addr} {c : HeapObj} (ha : ∀ o, h.lookup? a = some o → o.pers = false)
    (hc : c.pers = false) (b : Addr) (o : HeapObj) (ho : o.pers = true) :
    h.lookup? b = some o ↔ (h.writeCell a c).lookup? b = some o := by
  by_cases e : a = b
  · subst e
    constructor
    · intro h1; rw [ha o h1] at ho; cases ho
    · intro h1
      by_cases hr : c.minRc ≤ c.rc
      · rw [lookup_writeCell_self h a c hr] at h1; cases h1; rw [hc] at ho; cases ho
      · simp [Heap.lookup?, Heap.writeCell, hr] at h1
  · rw [lookup_writeCell_ne h c e]

theorem lookup_erase_marked {h : Heap} {a : Addr} (ha : ∀ o, h.lookup? a = some o → o.pers = false)
    (b : Addr) (o : HeapObj) (ho : o.pers = true) :
    h.lookup? b = some o ↔ (h.eraseCell a).lookup? b = some o := by
  by_cases e : a = b
  · subst e
    rw [lookup_eraseCell_self]
    exact ⟨fun h1 => by (rw [ha o h1] at ho; cases ho), fun h1 => by cases h1⟩
  · rw [lookup_eraseCell_ne h e]

/-- **No operation changes, frees or makes a marked cell.** -/
theorem frame_opClosed (h₀ : Heap) : OpClosed (Frame h₀) := by
  have upd {h h' : Heap} (H : Frame h₀ h) (hn : h.nextAddr ≤ h'.nextAddr)
      (hs : ∀ b o, o.pers = true → (h.lookup? b = some o ↔ h'.lookup? b = some o)) : Frame h₀ h' :=
    ⟨fun a ⟨o, ho, hp⟩ => Nat.lt_of_lt_of_le (H.below a ⟨o, (hs a o hp).2 ho, hp⟩) hn,
      fun a o hp => (H.same a o hp).trans (hs a o hp)⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro h a o c H ho hp hc
    exact upd H (Nat.le_refl _) (lookup_write_marked (fun o' ho' => by rw [ho] at ho'; cases ho'; exact hp) hc)
  · intro h a o H ho hp
    exact upd H (Nat.le_refl _) (lookup_erase_marked fun o' ho' => by rw [ho] at ho'; cases ho'; exact hp)
  · intro h a c H hn hc
    exact upd H (Nat.le_refl _) (lookup_write_marked (fun o' ho' => by rw [hn] at ho'; cases ho') hc)
  · intro h c H hc
    refine upd H (Nat.le_succ _) (lookup_write_marked (h := h) (fun o' ho' => ?_) hc)
    cases hp : o'.pers with
    | false => rfl
    | true => exact absurd (H.below _ ⟨o', ho', hp⟩) (Nat.lt_irrefl _)

theorem Frame.marked {h₀ h : Heap} (H : Frame h₀ h) (a : Addr) : h.Marked a ↔ h₀.Marked a :=
  ⟨fun ⟨o, ho, hp⟩ => ⟨o, (H.same a o hp).2 ho, hp⟩, fun ⟨o, ho, hp⟩ => ⟨o, (H.same a o hp).1 ho, hp⟩⟩

/-- **What a persistent object points to stays persistent.** -/
theorem Frame.persClosed {h₀ h : Heap} (H : Frame h₀ h) (C : h₀.PersClosed) : h.PersClosed :=
  fun a o ho hp b hb => (H.marked b).2 (C a o ((H.same a o hp).2 ho) hp b hb)

/-- **A run of LNIR0 leaves every persistent object as it was**, if the declared functions do and the marked cells lie below
`nextAddr`. -/
theorem OmniEval.frame {prog : ProgEnv} {env jps h c Q} (hb : PersBelow h) (hX : CallKeeps (Frame h) prog.extCall)
    (hr : OmniEval prog env jps h c Q) : OmniEval prog env jps h c fun v h' => Q v h' ∧ Frame h h' :=
  OmniEval.keeps (frame_opClosed h) hX hr (.refl hb)

/-- The same for impure LCNF. A run that would `del` a persistent object does not exist. -/
theorem LCNFEval.frame {ok : HeapObj → Prop} {prog : LProg} {ρ jps h c Q} (hb : PersBelow h)
    (hX : CallKeeps (Frame h) prog.extCall)
    (hA : CallKeeps (Frame h) prog.applyCall) (hr : LCNFEvalOn ok prog ρ jps h c Q) :
    LCNFEvalOn ok prog ρ jps h c fun v h' => Q v h' ∧ Frame h h' :=
  LCNFEval.keeps (frame_opClosed h) hX hA hr (.refl hb)

end LeanNative.Proofs.Persistent
