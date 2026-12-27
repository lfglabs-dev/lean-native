import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Transform.CloseCases

/-!
# `CloseCases` refines (`LeanNative.Proofs.Passes.CloseCasesProofs`)

`closeCases_modRefines` holds for every module, oracle and admission. Which `cases` are closed plays no part
in the proof. `close_defines` shows what is gained: an outcome where there was none.
-/

namespace LeanNative.Proofs.Passes.CloseCasesProofs

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform.CloseCases
open LeanNative.Proofs.Passes.ModRefines

theorem match_code {B : VarId → Bool} {s : Val} {h : Heap} {env env' : VarEnv} {b : Code} {df : Option Code} :
    ∀ {as : List (Alt Code)}, matchCases s h env as df = some (env', b) →
      matchCases s h env (codeAlts B as) (df.map (code B)) = some (env', code B b)
  | [], hm => by
    simp only [matchCases, codeAlts, Option.map_eq_some_iff, Prod.mk.injEq] at hm ⊢
    obtain ⟨c, rfl, rfl, rfl⟩ := hm; exact ⟨_, ⟨_, rfl, rfl⟩, rfl, rfl⟩
  | .litAlt l c :: as, hm => by
    simp only [matchCases, codeAlts] at hm ⊢
    split at hm
    · rename_i e; simp only [e, Bool.false_eq_true, ↓reduceIte]; cases hm; rfl
    · rename_i e; simp only [e, Bool.false_eq_true, ↓reduceIte]; exact match_code hm
  | .ctorAlt t os ss c :: as, hm => by
    simp only [matchCases, codeAlts] at hm ⊢
    cases s with
    | word _ _ => cases hm
    | unit => cases hm
    | imm n =>
      simp only at hm ⊢
      split at hm
      · rename_i e; simp only [e, Bool.false_eq_true, ↓reduceIte]; cases hm; rfl
      · rename_i e; simp only [e, Bool.false_eq_true, ↓reduceIte]; exact match_code hm
    | ptr a =>
      simp only at hm ⊢
      cases hl : h.lookup? a with
      | none => simp [hl] at hm
      | some o =>
        simp only [hl] at hm ⊢
        split at hm
        · rename_i e0
          split at hm
          · rename_i e; simp only [e0, e, Bool.false_eq_true, ↓reduceIte]; cases hm; rfl
          · rename_i e1
            split at hm
            · rename_i e; simp only [e0, e1, e, ↓reduceIte]; cases hm; rfl
            · cases hm
        · rename_i e; simp only [e, Bool.false_eq_true, ↓reduceIte]; exact match_code hm

theorem match_close {s : Val} {h : Heap} {env : VarEnv} {r : VarEnv × Code} :
    ∀ {as : List (Alt Code)}, matchCases s h env as none = some r →
      matchCases s h env (close as).1 (close as).2 = some r
  | [], hm => by simp [matchCases] at hm
  | [.litAlt l b], hm => by
    simp only [matchCases, close] at hm ⊢
    split at hm
    · exact hm
    · cases hm
  | [.ctorAlt t os ss b], hm => by
    cases os with
    | cons x xs => simpa only [close] using hm
    | nil =>
      cases ss with
      | cons x xs => simpa only [close] using hm
      | nil =>
        cases s with
        | word _ _ => cases hm
        | unit => cases hm
        | imm n =>
          simp only [matchCases, close] at hm ⊢
          split at hm
          · exact hm
          · cases hm
        | ptr a =>
          simp only [matchCases, close] at hm ⊢
          cases hl : h.lookup? a with
          | none => simp [hl] at hm
          | some o =>
            simp only [hl, List.isEmpty_nil, Bool.and_self, ↓reduceIte] at hm
            split at hm
            · exact hm
            · cases hm
  | a :: a' :: as, hm => by
    have step : close (a :: a' :: as) = (a :: (close (a' :: as)).1, (close (a' :: as)).2) := by
      cases a with
      | litAlt => rfl
      | ctorAlt _ os ss => cases os <;> cases ss <;> rfl
    rw [step]
    cases a with
    | litAlt l b =>
      simp only [matchCases] at hm ⊢
      split at hm
      · rename_i e; simp only [e, ↓reduceIte]; exact hm
      · rename_i e; simp only [e, Bool.false_eq_true, ↓reduceIte]; exact match_close (as := a' :: as) hm
    | ctorAlt t os ss b =>
      cases s with
      | word _ _ => simp [matchCases] at hm
      | unit => simp [matchCases] at hm
      | imm n =>
        simp only [matchCases] at hm ⊢
        split at hm
        · rename_i e; simp only [e, ↓reduceIte]; exact hm
        · rename_i e; simp only [e, Bool.false_eq_true, ↓reduceIte]; exact match_close (as := a' :: as) hm
      | ptr a =>
        simp only [matchCases] at hm ⊢
        cases hl : h.lookup? a with
        | none => simp [hl] at hm
        | some o =>
          simp only [hl] at hm ⊢
          split at hm
          · rename_i e; simp only [e, ↓reduceIte]; exact hm
          · rename_i e; simp only [e, Bool.false_eq_true, ↓reduceIte]; exact match_close (as := a' :: as) hm

mutual
/-- A join in scope, with its code after the pass. -/
def entry (B : VarId → Bool) : JPEntry → JPEntry
  | .mk i ps env jps b => .mk i ps env (entries B jps) (code B b)
def entries (B : VarId → Bool) : List JPEntry → List JPEntry
  | [] => []
  | e :: es => entry B e :: entries B es
end

theorem entry_id (B : VarId → Bool) (e : JPEntry) : (entry B e).id = e.id := by cases e; rfl

theorem entries_filter (B : VarId → Bool) (i : JoinPointId) : ∀ l : List JPEntry,
    entries B (l.filter (fun e => e.id != i)) = (entries B l).filter (fun e => e.id != i)
  | [] => rfl
  | e :: l => by
    simp only [List.filter_cons, entries, entry_id]
    split
    · rw [entries, entries_filter B i l]
    · exact entries_filter B i l

theorem entries_find (B : VarId → Bool) (i : JoinPointId) {e : JPEntry} : ∀ {l : List JPEntry},
    l.find? (fun e => e.id == i) = some e → (entries B l).find? (fun e => e.id == i) = some (entry B e)
  | [], h => by cases h
  | a :: l, h => by
    simp only [List.find?_cons, entries, entry_id] at h ⊢
    split at h
    · cases h; rfl
    · exact entries_find B i h

theorem find_runDecl {fn : String} : ∀ {l : List Decl},
    (l.map runDecl).find? (·.name == fn) = (l.find? (·.name == fn)).map runDecl
  | [] => rfl
  | d :: l => by
    simp only [List.map_cons, List.find?_cons, runDecl]
    split
    · rfl
    · exact find_runDecl

theorem code_sim {ext : ExtOracle} {m : Module} {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hE : OmniEval (progOf ext m) env jps h c Q) : ∀ B, OmniEval (progOf ext (runModule m)) env (entries B jps) h (code B c) Q := by
  induction hE with
  | ret h1 h2 h3 => intro B; rw [code]; exact .ret h1 h2 h3
  | letLit _ ih => intro B; rw [code]; exact .letLit (ih B)
  | letOp h1 h2 _ ih => intro B; rw [code]; exact .letOp h1 h2 (ih B)
  | alloc h1 h2 h3 _ ih => intro B; rw [code]; exact .alloc h1 h2 h3 (ih B)
  | reuse h1 h2 h3 h4 _ ih => intro B; rw [code]; exact .reuse h1 h2 h3 h4 (ih B)
  | rcInc h1 h2 _ ih => intro B; rw [code]; exact .rcInc h1 h2 (ih B)
  | rcDec h1 h2 _ ih => intro B; rw [code]; exact .rcDec h1 h2 (ih B)
  | callInternal h1 h2 h3 _ _ ih1 ih2 =>
    intro B; rw [code]
    exact .callInternal h1 (d := runDecl _) (find_runDecl.trans (congrArg _ h2)) h3 (show OmniEval _ _ [] _ (code _ _) _ by simpa only [entries] using ih1 _) fun v h' q => ih2 v h' q B
  | callExtern h1 h2 h3 _ ih =>
    intro B; rw [code]; exact .callExtern h1 (find_runDecl.trans (congrArg _ h2)) h3 fun v h' q => ih v h' q B
  | @cases env jps h x v as df env' b Q h1 h2 _ ih =>
    intro B
    cases df with
    | none =>
      rw [code]
      split
      · exact .cases h1 (match_code (df := none) h2) (ih B)
      · exact .cases h1 (match_close (match_code (df := none) h2)) (ih B)
    | some d => rw [code]; exact .cases h1 (match_code (df := some d) h2) (ih B)
  | jp _ ih => intro B; rw [code]; exact .jp (by simpa only [entries, entry, entries_filter] using ih B)
  | jmp h1 h2 h3 _ ih =>
    intro B; rw [code]
    exact .jmp h1 (entries_find B _ h2) h3 (by simpa only [entries, entry, entries_filter] using ih B)
  | guardTrue h1 _ ih => intro B; rw [code]; exact .guardTrue h1 (ih B)
  | guardFalse h1 _ ih => intro B; rw [code]; exact .guardFalse h1 (ih B)

/-- **`CloseCases` refines**: whatever has an outcome keeps it. -/
theorem closeCases_modRefines (ext : ExtOracle) (Adm : DeclAdmitted) (m : Module) :
    ModRefines ext Adm m (runModule m) := fun _ d hd =>
  ⟨runDecl d, find_runDecl.trans (congrArg _ hd), rfl, fun _ _ _ _ _ _ hE => code_sim hE _⟩

/-- `7` read as an enumeration of three. Before the pass there is no outcome, afterwards it is that of the last alternative,
as in stock C. -/
theorem close_defines (prog : ProgEnv) :
    let c := Code.cases 0 [.litAlt (.word .i8 0) (.ret 1), .litAlt (.word .i8 1) (.ret 2)] none
    let env : VarEnv := [(0, .word .i8 7), (1, .imm 1), (2, .imm 2)]
    (∀ Q, ¬ OmniEval prog env [] ⟨[], 0⟩ c Q) ∧ OmniEval prog env [] ⟨[], 0⟩ (code (fun _ => false) c) fun v _ => v = .imm 2 := by
  refine ⟨fun Q hE => ?_, ?_⟩
  · cases hE with
    | cases h1 h2 _ => cases h1; cases h2
  · exact .cases rfl rfl (.ret rfl rfl rfl)

end LeanNative.Proofs.Passes.CloseCasesProofs
