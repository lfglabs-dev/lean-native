import LeanNative.Proofs.Passes.DeadSim
import LeanNative.Proofs.Passes.ObsUp
import LeanNative.Proofs.Passes.SinkBoxDropProofs

/-!
# Perceus refines every module (`LeanNative.Proofs.Passes.DeadPass`)

`perceusReuse_modRefinesUp`: for every module `m`, `PerceusReuse.runModule m` refines `m` for
postconditions about defined results (`ObsUp`). There is no premise on the program: reuse of a
parameter, a field, a join parameter or an aliased cell is included. The oracle must satisfy
`ExtRename 0` and `ExtDead`.
-/

namespace LeanNative.Proofs.Passes.DeadRel

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.PerceusSim
open LeanNative.Proofs.Passes.ObsUp
open LeanNative.Proofs.Passes.ExtOn

section Denote
variable {ρ : AMap} {hR hO : Heap}

mutual
theorem denoteAux_look (H : LookRel ρ hR hO) :
    ∀ (f : Nat) {v w : Val} {t : ValTree}, ValRel ρ v w → denoteAux f hR v = some t →
      denoteAux f hO w = some t
  | f, .word s x, w, t, h, ht => by rw [show w = _ from h]; cases f <;> simpa [denoteAux] using ht
  | f, .imm k, w, t, h, ht => by rw [show w = _ from h]; cases f <;> simpa [denoteAux] using ht
  | f, .unit, w, t, h, ht => by rw [show w = _ from h]; cases f <;> simpa [denoteAux] using ht
  | 0, .ptr a, w, t, _, ht => by simp [denoteAux] at ht
  | f + 1, .ptr a, w, t, h, ht => by
    obtain ⟨b, hab, rfl⟩ := h
    simp only [denoteAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht ⊢
    obtain ⟨o, hl, ts, hts, he⟩ := ht
    obtain ⟨o', ho', hrel⟩ := H a b o hab hl
    exact ⟨o', ho', ts, denoteListAux_look H f hrel.2.2.2.1 hts, by rw [hrel.2.1, hrel.2.2.1]; exact he⟩

theorem denoteListAux_look (H : LookRel ρ hR hO) :
    ∀ (f : Nat) {vs ws : List Val} {ts : List ValTree}, ValsRel ρ vs ws →
      denoteListAux f hR vs = some ts → denoteListAux f hO ws = some ts
  | _, [], [], _, _, ht => by simpa [denoteListAux] using ht
  | f, _ :: _, _ :: _, _, h, ht => by
    simp only [denoteListAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht ⊢
    obtain ⟨t, h1, ts, h2, he⟩ := ht
    exact ⟨t, denoteAux_look H f h.1 h1, ts, denoteListAux_look H f h.2 h2, he⟩
  | _, [], _ :: _, _, h, _ => h.elim
  | _, _ :: _, [], _, h, _ => h.elim
end

theorem treeLe_drel (H : DRel ρ hR hO) {v w : Val} (hv : ValRel ρ v w) : TreeLe hR v hO w := fun t ht => by
  unfold denote at ht ⊢
  rw [← H.length_eq]
  exact denoteAux_look H.look _ hv ht

/-- Roots that `ρ` fixes: the optimized state shows all that the reference state does. -/
theorem liftD_obsUp {N : Nat} {roots : List Addr} {Q : Val → Heap → Prop} (hQ : ObsUp roots Q)
    (hroots : ∀ r ∈ roots, r < N) {w : Val} (hL : LiftD (idBelow N) Q w hO) : Q w hO := by
  obtain ⟨ρ', he, v, h, hq, hv, H⟩ := hL
  refine hQ v h w hO ⟨treeLe_drel H hv, fun r hr => ?_⟩ hq
  have hrr := he r r (idBelow_of_lt (hroots r hr))
  exact ⟨H.live hrr, treeLe_drel H ⟨r, hrr, rfl⟩⟩

end Denote

/-- Cancellation and fusion refine every module, for runs that start with all addresses below `n₀` allocated. The
    oracle needs its laws only for renamings that keep these addresses. -/
theorem fuse_modRefinesUpFrom {ext : ExtOracle} {n₀ : Nat} (hX : ∀ m, ExtRename n₀ (progOf ext m))
    (hXD : ∀ m, ExtDeadFrom n₀ (progOf ext m)) (m : Module) :
    ModRefinesUp ext (startsFrom n₀ perceusAdm) m (fuseModule m) := by
  intro fn d hd
  refine ⟨runDecl d, find_runDecl hd, rfl, ?_⟩
  rintro roots env h Q ⟨⟨hW, henv, hroots⟩, hle⟩ hQ hE
  have hS := perceus_dsimFrom (progR := progOf ext m) (progO := progOf ext (fuseModule m)) rfl rfl (hX _)
    (hXD _) hE (drel_of_heapRel (heapRel_init hW)) (keeps_idBelow hle) (jpsO := []) (envRel_init henv) trivial
    (boxInv_nil _)
  exact OmniEval.mono hS (fun _ _ hL => liftD_obsUp hQ hroots hL)

theorem fuse_modRefinesUp {ext : ExtOracle} (hX : ∀ m, ExtRename 0 (progOf ext m))
    (hXD : ∀ m, ExtDead (progOf ext m)) (m : Module) : ModRefinesUp ext perceusAdm m (fuseModule m) :=
  ModRefinesUp.mono_adm (fun _ _ _ _ _ hA => ⟨hA, Nat.zero_le _⟩)
    (fuse_modRefinesUpFrom hX (fun m => (hXD m).from 0) m)

/-- **The whole pass refines every module**: it moves drops first, then cancels and fuses. -/
theorem perceusReuse_modRefinesUpFrom {ext : ExtOracle} {n₀ : Nat} (hX : ∀ m, ExtRename n₀ (progOf ext m))
    (hXD : ∀ m, ExtDeadFrom n₀ (progOf ext m)) (m : Module) :
    ModRefinesUp ext (startsFrom n₀ perceusAdm) m (runModule m) :=
  (ModRefines.up (SinkBoxDropProofs.sinkBoxDrop_passSound ext _ m trivial).2).trans
    (fuse_modRefinesUpFrom hX hXD _)

theorem perceusReuse_modRefinesUp {ext : ExtOracle} (hX : ∀ m, ExtRename 0 (progOf ext m))
    (hXD : ∀ m, ExtDead (progOf ext m)) (m : Module) : ModRefinesUp ext perceusAdm m (runModule m) :=
  ModRefinesUp.mono_adm (fun _ _ _ _ _ hA => ⟨hA, Nat.zero_le _⟩)
    (perceusReuse_modRefinesUpFrom hX (fun m => (hXD m).from 0) m)

/-! ## The oracle law, for the external functions a module calls -/

/-- `ExtDead` for the functions named by `A`. -/
def ExtDeadOn (A : String → Bool) (ext : ExtOracle) : Prop :=
  ∀ (fn : String) (args args' : List Val) (hR hO : Heap) (ρ : AMap) (Q : Val → Heap → Prop), A fn = true →
    ext fn args hR Q → DRel ρ hR hO → ValsRel ρ args args' → ext fn args' hO (LiftD ρ Q)

theorem extDead_extOn {A : String → Bool} {ext : ExtOracle} (hX : ExtDeadOn A ext) (m : Module) :
    ExtDead (progOf (extOn A ext) m) :=
  fun fn args args' hR hO ρ Q hx H hv => ⟨hx.1, hX fn args args' hR hO ρ Q hx.1 hx.2 H hv⟩

/-! ## The laws, only for renamings that keep the objects which exist before the start

`get_stdout` returns the address of an object that the Lean runtime holds, so it meets neither law for a renaming
that moves that object. No stage moves an address that is allocated at entry. -/

/-- `ExtRenameOn` for each `n₀` from `N` on. -/
def ExtRenameFrom (A : String → Bool) (ext : ExtOracle) (N : Nat) : Prop :=
  ∀ n₀, N ≤ n₀ → ExtRenameOn A ext n₀

/-- `ExtDeadOn`, only for renamings that keep each address below `N`. -/
def ExtDeadOnFrom (A : String → Bool) (ext : ExtOracle) (N : Nat) : Prop :=
  ∀ (fn : String) (args args' : List Val) (hR hO : Heap) (ρ : AMap) (Q : Val → Heap → Prop), A fn = true →
    ext fn args hR Q → DRel ρ hR hO → Keeps N ρ → ValsRel ρ args args' → ext fn args' hO (LiftD ρ Q)

theorem extDeadFrom_extOn {A : String → Bool} {ext : ExtOracle} {N : Nat} (hX : ExtDeadOnFrom A ext N) (m : Module) :
    ExtDeadFrom N (progOf (extOn A ext) m) :=
  fun fn args args' hR hO ρ Q hx H hK hv => ⟨hx.1, hX fn args args' hR hO ρ Q hx.1 hx.2 H hK hv⟩

/-- **The laws for renamings that keep addresses follow from the laws for all renamings.** -/
theorem laws_from {A : String → Bool} {ext : ExtOracle} (N : Nat) (hX : ∀ n₀, ExtRenameOn A ext n₀)
    (hXD : ExtDeadOn A ext) : ExtRenameFrom A ext N ∧ ExtDeadOnFrom A ext N :=
  ⟨fun n₀ _ => hX n₀, fun fn args args' hR hO ρ Q hA hx H _ hv => hXD fn args args' hR hO ρ Q hA hx H hv⟩

/-- Without a kept address they are the same laws. -/
theorem laws_from_zero {A : String → Bool} {ext : ExtOracle} :
    ExtRenameFrom A ext 0 ∧ ExtDeadOnFrom A ext 0 ↔ (∀ n₀, ExtRenameOn A ext n₀) ∧ ExtDeadOn A ext :=
  ⟨fun h => ⟨fun n₀ => h.1 n₀ (Nat.zero_le _), fun fn args args' hR hO ρ Q hA hx H hv =>
    h.2 fn args args' hR hO ρ Q hA hx H (keeps_zero ρ) hv⟩, fun h => laws_from 0 h.1 h.2⟩

/-- More kept addresses make both laws weaker. -/
theorem laws_from_mono {A : String → Bool} {ext : ExtOracle} {N N' : Nat} (h : N ≤ N')
    (hL : ExtRenameFrom A ext N ∧ ExtDeadOnFrom A ext N) : ExtRenameFrom A ext N' ∧ ExtDeadOnFrom A ext N' :=
  ⟨fun n₀ hn => hL.1 n₀ (Nat.le_trans h hn), fun fn args args' hR hO ρ Q hA hx H hK hv =>
    hL.2 fn args args' hR hO ρ Q hA hx H (hK.anti h) hv⟩

theorem extDeadOn_all {ext : ExtOracle} (hX : ∀ m, ExtDead (progOf ext m)) :
    ExtDeadOn (fun _ => true) ext :=
  fun fn args args' hR hO ρ Q _ => hX { moduleName := "", decls := [] } fn args args' hR hO ρ Q

theorem extDead_false (m : Module) : ExtDead (progOf (fun _ _ _ _ => False) m) :=
  fun _ _ _ _ _ _ _ hF _ _ => hF

end LeanNative.Proofs.Passes.DeadRel
