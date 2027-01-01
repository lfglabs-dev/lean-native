import LeanNative.Proofs.Ingest.StoreCondition
import LeanNative.Proofs.Ingest.IngestSoundWitness

/-!
# Witnesses for the condition on stores

`arrayC` is an oracle that stores into an array as C does. `lean_ctor_set` writes the word at byte `8 + 8 * i` of the
object. In an array the words at 8 and 16 are the size and the capacity, and the elements begin at 24. So the store with
index 0 or 1 changes the header and no element, and the store with index `i + 2` changes element `i`.

* `arrayC_not_shimAgree`: this oracle breaks `ShimAgree`, the laws without a condition.
* `arrayC_shimAgree`: it keeps `ShimAgreeOn CtorObj`, which the final theorems ask for.
* `array_store_runs`, `array_store_stuck`: a store into an array has a run in `LCNFEval`, which reads the new element back,
  and none under the condition.
* `ctor_store_runs`: the same code runs on a constructor under the condition.
-/

namespace LeanNative.Proofs.Ingest.StoreWitness

open LeanNative.IR LeanNative.Semantics LeanNative.Semantics.LCNFImpure
open LeanNative.Semantics.Wave1Specs
open LeanNative.IR.LCNFIngest (ssetShim?)
open IngestSoundWitness (strictShim shimN sset_sym_of clampLit clampTag)

/-- The tag of an array, `LeanArray` in `lean.h`. -/
def arrayTag : Nat := 246

/-- The elements of an array after `lean_ctor_set` with index `i`. -/
def arrayAfter (objs : List Val) (i : Nat) (v : Val) : List Val := if i < 2 then objs else objs.set (i - 2) v

/-- `lean_ctor_set` on an array. The heap after it is any heap in which the object has the elements that `arrayAfter`
    says; nothing is said about the header. -/
def ArrayStore (sym : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  ∃ a i v o, sym = "lean_native_rt_ctor_set" ∧ args = [.ptr a, .word .i32 i, v] ∧ h.lookup? a = some o ∧
    o.tag = arrayTag ∧ ∀ h' o', h'.lookup? a = some o' →
      (∀ j < o.objs.length, o'.objs[j]? = (arrayAfter o.objs i.toNat v)[j]?) → Q .unit h'

/-- The setters as `shimN` has them on a constructor, `ArrayStore` on an array, and no result on another object. -/
def arrayC (sym : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  ArrayStore sym args h Q ∨
    ((sym = "lean_native_rt_del_object" ∨ ∀ a r, args = .ptr a :: r → StoreOk CtorObj h a) ∧ shimN sym args h Q)

def progC : ProgEnv := { decls := [], extCall := arrayC }

/-- **The laws for constructors hold.** -/
theorem arrayC_shimAgree : ShimAgreeOn CtorObj progC where
  ext := fun _ _ => rfl
  oset := fun h h' a i v _ hi hv ho hs hQ => .inr ⟨.inr fun _ _ e => by cases e; exact ho, h', by
    cases v <;> simp [isObjVal] at hv <;> simp [strictShim, isObjVal, clampLit hi, hs], hQ⟩
  uset := fun h h' a o i j b _ hi hl hf ho hs hQ => .inr ⟨.inr fun _ _ e => by cases e; exact ho, h', by
    simp [strictShim, clampLit hi, hl, hf, hs], hQ⟩
  sset := fun ty shim sw s h h' a o i off b _ hsh hsc hi hal hl ho hs hQ =>
    .inr ⟨.inr fun _ _ e => by cases e; exact ho, h', by
      obtain ⟨he, hu⟩ := sset_sym_of hsh hsc
      rw [Nat.mul_comm] at hs
      simp only [strictShim, clampLit hi]
      rw [ite_eq_right fun h => hu h.2, ite_eq_left ⟨he, hal⟩, hs], hQ⟩
  setTag := fun h h' a c _ hc ho hs hQ => .inr ⟨.inr fun _ _ e => by cases e; exact ho, h', by
    simp [strictShim, clampTag hc, hc, hs], hQ⟩
  del := fun h h' v _ hs hQ => .inr ⟨.inl rfl, h', by simp [strictShim, hs], hQ⟩

/-- One exclusive object with the tag `tag` and the element `box(1)`. -/
def oneObj (tag : Nat) : Heap :=
  { cells := [(0, { rc := 1, tag := tag, objs := [.imm 1], scalars := [] })], nextAddr := 1 }

/-- `ShimAgree.oset` for this heap: after the store of `box(5)` the element is `box(5)`. -/
def Stored (_ : Val) (h : Heap) : Prop := ∀ o, h.lookup? 0 = some o → o.objs[0]? = some (.imm 5)

/-- **The laws without a condition are false**: after the store the array has its old element. -/
theorem arrayC_not_shimAgree : ¬ ShimAgree progC := by
  intro hS
  have h := hS.oset (oneObj arrayTag) _ 0 0 (.imm 5) Stored (by decide) rfl .any rfl
    (fun o ho => by cases ho; rfl)
  rcases h with ⟨a, i, v, o, -, he, hl, -, hQ⟩ | ⟨h | h, -⟩
  · cases he; cases hl
    exact absurd (hQ (oneObj arrayTag) _ rfl (fun j _ => by rfl) _ rfl) (by decide)
  · exact absurd h (by decide)
  · exact absurd (h 0 _ rfl _ rfl) (by decide)

/-! ## The source runs -/

def fx : Lean.FVarId := ⟨`x⟩
def fr : Lean.FVarId := ⟨`r⟩
def tObj : Lean.Expr := .const `obj []

/-- Store `box(5)` in field 0 of `x`, then read the field and return it. -/
def storeCode : Lean.Compiler.LCNF.Code .impure :=
  .let ⟨fr, `r, tObj, .lit (.nat 5)⟩ (.oset fx 0 (.fvar fr) (.let ⟨fr, `r, tObj, .oproj 0 fx⟩ (.return fr)))

theorem store_runs {ok : HeapObj → Prop} (prog : LProg) {tag : Nat}
    (ho : ok { rc := 1, tag := tag, objs := [.imm 1], scalars := [] }) :
    LCNFEvalOn ok prog [(fx, .ptr 0)] [] (oneObj tag) storeCode (fun v _ => v = .imm 5) :=
  .lit rfl rfl (.oset rfl rfl (.of rfl ho) rfl (.oproj rfl rfl rfl rfl (.ret rfl rfl rfl)))

/-- Without the condition the store into an array has a run, and it reads the new element back. -/
theorem array_store_runs (prog : LProg) :
    LCNFEval prog [(fx, .ptr 0)] [] (oneObj arrayTag) storeCode (fun v _ => v = .imm 5) := store_runs prog trivial

/-- **Under the condition it has no run**, whatever is asked of the result. -/
theorem array_store_stuck (prog : LProg) (Q : Val → Heap → Prop) :
    ¬ LCNFEvalOn CtorObj prog [(fx, .ptr 0)] [] (oneObj arrayTag) storeCode Q := by
  intro hev
  cases hev with
  | lit hd hv hk =>
    cases hd; cases hv
    obtain ⟨a, v, h', ha, -, ho, -⟩ := LCNFEvalOn.oset_iff.1 hk
    cases ha
    exact absurd (ho _ rfl) (by decide)
  | _ => rename_i hd _; cases hd

/-- **A store into a constructor still has one.** -/
theorem ctor_store_runs (prog : LProg) :
    LCNFEvalOn CtorObj prog [(fx, .ptr 0)] [] (oneObj 0) storeCode (fun v _ => v = .imm 5) :=
  store_runs prog (by decide)

end LeanNative.Proofs.Ingest.StoreWitness
