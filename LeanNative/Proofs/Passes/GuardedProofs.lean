import LeanNative.Transform.Guarded
import LeanNative.Semantics.Equiv
import LeanNative.Proofs.Passes.AiPccJoinProofs

/-!
# Guarded replacement is sound (`LeanNative.Proofs.Passes.GuardedProofs`)

`Runs` says that a test ends, leaves the heap alone (so also every reference count) and calls only shims
that do the same: this is the purity a test needs. `guarded_ok`: the outcome of the test may choose between
two correct continuations.
-/

namespace LeanNative.Proofs.Passes.Guarded
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Transform.Guarded
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

variable {t : ProgEnv} {e e' : VarEnv} {ks : JPEnv} {h : Heap} {ts : List Instr} {g x : VarId}
  {fast slow k : Code} {Q : Val → Heap → Prop} {T T' : VarEnv → Prop}

/-- Every run of `ts` from `e` ends, in the heap `h` where it began, with variables that satisfy `T`. A shim may
    have more than one answer: `A` holds of each, and the rest of the run is as described for each. -/
def Runs (t : ProgEnv) (h : Heap) (T : VarEnv → Prop) : List Instr → VarEnv → Prop
  | [], e => T e
  | .lit d _ l :: ts, e => Runs t h T ts (e.bind d (evalLit l))
  | .op d _ o xs :: ts, e => ∃ vs v, xs.mapM e.lookup? = some vs ∧ evalPrimOp o vs h = some v ∧ Runs t h T ts (e.bind d v)
  | .read d _ f xs :: ts, e => ∃ vs, ∃ A : Val → Prop, xs.mapM e.lookup? = some vs ∧
      t.decls.find? (·.name == f) = none ∧ (∀ q : Val → Heap → Prop, (∀ v, A v → q v h) → t.extCall f vs h q) ∧
      ∀ v, A v → Runs t h T ts (e.bind d v)

theorem wrap_ok : ∀ {ts : List Instr} {e : VarEnv}, Runs t h (fun e' => OmniEval t e' ks h k Q) ts e →
    OmniEval t e ks h (wrap ts k) Q
  | [], _, r => r
  | .lit .. :: _, _, r => .letLit (wrap_ok r)
  | .op .. :: _, _, ⟨_, _, ha, hv, r⟩ => .letOp ha hv (wrap_ok r)
  | .read .. :: _, _, ⟨_, A, ha, hf, hx, r⟩ =>
    .callExtern (Qmid := fun v h' => A v ∧ h' = h) ha hf (hx _ fun _ hv => ⟨hv, rfl⟩) fun v _ ⟨hv, hh⟩ =>
      hh ▸ wrap_ok (r v hv)

theorem Runs.mono (hT : ∀ e', T e' → T' e') : ∀ {ts : List Instr} {e : VarEnv}, Runs t h T ts e → Runs t h T' ts e
  | [], _, r => hT _ r
  | .lit .. :: ts, _, r => Runs.mono hT (ts := ts) r
  | .op .. :: _, _, ⟨vs, v, ha, hv, r⟩ => ⟨vs, v, ha, hv, r.mono hT⟩
  | .read .. :: _, _, ⟨vs, A, ha, hf, hx, r⟩ => ⟨vs, A, ha, hf, hx, fun v hv => (r v hv).mono hT⟩

/-- The byte that a test leaves. -/
abbrev byte (b : Bool) : Val := .word .i8 (if b then 1 else 0)

/-- **Guard soundness.** The outcome may choose between two continuations that are both correct. -/
theorem guarded_ok (r : Runs t h (fun e' => ∃ b, e'.lookup? g = some (byte b) ∧
      (b = true → OmniEval t e' ks h fast Q) ∧ (b = false → OmniEval t e' ks h slow Q)) ts e) :
    OmniEval t e ks h (guarded ts g fast slow) Q :=
  wrap_ok <| r.mono fun e' ⟨b, hg, hf, hs⟩ => by
    cases b with
    | true => exact .cases hg rfl (hf rfl)
    | false => exact .cases hg rfl (hs rfl)

end LeanNative.Proofs.Passes.Guarded
