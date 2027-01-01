import LeanNative.Proofs.Passes.OwnPass

/-!
# A table of ownership for outside functions

`ExtOwnSig extSig ext` speaks about every name. A table has rows for some names only. `tableSig` turns a table into a
signature that claims nothing for the other names, and `extOwnSig_tableSig` says that the law is then exactly the law of each
row (`RowLaw`). No row is proved here: each one stays an assumption about the runtime.
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename LeanNative.Proofs.Passes.ModRefines

/-- One row: the symbol, its parameters (object or not, borrowed or owned), and whether the result is a non-pointer. -/
abbrev OwnRow := String × List Param × Bool

/-- The signature of a table. A call without a row gets a parameter list that is one too long: `CallPre` is false for it, and
    `okCode` refuses it. -/
def tableSig (t : List OwnRow) : Sig := fun fn n =>
  match t.find? (fun r => r.1 == fn && r.2.1.length == n) with
  | some r => r.2
  | none => (List.replicate (n + 1) default, false)

/-- What one row claims: the call takes the owned arguments, leaves the borrowed ones, returns an owned object or a
    non-pointer, and changes no cell that the caller can still reach. -/
def RowLaw (ext : ExtOracle) (r : OwnRow) : Prop :=
  ∀ (args : List Val) (h : Heap) (Q : Val → Heap → Prop) (R : List Val),
    ext r.1 args h Q → CallPre r.2.1 args h R → ext r.1 args h (fun v h' => Q v h' ∧ OPost r.2.2 R h v h')

/-- **The law of a table is the law of its rows.** -/
theorem extOwnSig_tableSig {ext : ExtOracle} {t : List OwnRow} (hrows : ∀ r ∈ t, RowLaw ext r) :
    ExtOwnSig (tableSig t) ext := fun fn args h Q R hx hC => by
  unfold tableSig at hC ⊢
  split at hC
  · next r hf =>
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨rfl, -⟩ := hp
    simpa only [hf] using hrows r (List.mem_of_find?_eq_some hf) args h Q R hx hC
  · next hf =>
    have hl := hC.1
    simp only [List.length_replicate] at hl
    omega

/-- The other direction: a table without two rows for one name and count hides no claim. -/
theorem rowLaw_of_tableSig {ext : ExtOracle} {t : List OwnRow}
    (hU : ∀ r ∈ t, ∀ s ∈ t, r.1 = s.1 → r.2.1.length = s.2.1.length → r = s)
    (hE : ExtOwnSig (tableSig t) ext) {r : OwnRow} (hr : r ∈ t) : RowLaw ext r := fun args h Q R hx hC => by
  have hs : tableSig t r.1 args.length = r.2 := by
    unfold tableSig
    split
    · next s hf =>
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      rw [hU s (List.mem_of_find?_eq_some hf) r hr hp.1 (hp.2.trans hC.1.symm)]
    · next hf =>
      have := List.find?_eq_none.1 hf r hr
      simp only [Bool.and_eq_true, beq_iff_eq, true_and] at this
      exact absurd hC.1 this
  have := hE r.1 args h Q R hx (by rw [hs]; exact hC)
  rwa [hs] at this

/-- The empty table claims nothing: every runtime obeys it. -/
theorem extOwnSig_empty (ext : ExtOracle) : ExtOwnSig (tableSig []) ext :=
  extOwnSig_tableSig fun _ hr => absurd hr List.not_mem_nil

/-- A runtime that obeys every row: it returns the immediate number 0 and leaves the heap alone. -/
theorem rowLaw_const (r : OwnRow) : RowLaw extConst r := fun args h Q R hx hC =>
  extOwnSig_const (fun _ _ => r.2) r.1 args h Q R hx hC

/-- A function that returns its borrowed argument and takes no reference for it, as `lean_array_fget_borrowed` does for a
    field. -/
def extGiveBorrowed : ExtOracle := fun _ args h Q => ∃ v, args = [v] ∧ Q v h

/-- **The row that marks this parameter as borrowed is false for such a function**, because each row says that the
    result is owned. The row that marks it as owned would be true, but then the caller gives up its reference. -/
theorem giveBorrowed_not_rowLaw (fn : String) :
    ¬ RowLaw extGiveBorrowed (fn, [{ id := 0, ty := .obj, borrow := true }], false) := fun H => by
  let h : Heap := { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [] })], nextAddr := 1 }
  have hC : CallPre [{ id := 0, ty := .obj, borrow := true }] [.ptr 0] h [.ptr 0] := by
    refine ⟨rfl, ⟨?_, ?_, fun a => ?_⟩, ?_, ?_⟩
    · simp [CellsPos, h]
    · simp [KeysNodup, h]
    · by_cases ha : 0 = a
      · subst ha; simp [pc, rcOf, h, refs, refsL, Heap.lookup?, ownedArgs]
      · simp [pc, h, refs, refsL, ownedArgs, ha]
    · intro c o hc v hv
      by_cases h0 : 0 = c
      · subst h0; simp [h, Heap.lookup?] at hc; subst hc; simp at hv
      · simp [h, Heap.lookup?, h0] at hc
    · intro p v hm
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨fun e => absurd rfl e, fun _ => trivial, fun _ _ a e => ⟨0, by cases e; simp [reachN, pc]⟩⟩
  obtain ⟨v, hv, -, hO⟩ := H [.ptr 0] h (fun _ _ => True) [.ptr 0] ⟨_, rfl, trivial⟩ hC
  cases hv
  have := hO.1.2.2 0
  simp [pc, rcOf, persAt, h, refs, refsL, Heap.lookup?] at this

end LeanNative.Proofs.Passes.Own
