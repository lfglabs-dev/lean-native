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

theorem match_code {B : List VarId} {s : Val} {h : Heap} {env env' : VarEnv} {b : Code} {df : Option Code} :
    ∀ {as : List (Alt Code)}, matchCases s h env as df = some (env', b) →
      ∃ B', matchCases s h env (codeAlts B as) (df.map (code B)) = some (env', code B' b)
  | [], hm => by
    simp only [matchCases, codeAlts, Option.map_eq_some_iff, Prod.mk.injEq] at hm ⊢
    obtain ⟨c, rfl, rfl, rfl⟩ := hm; exact ⟨B, _, ⟨_, rfl, rfl⟩, rfl, rfl⟩
  | .litAlt l c :: as, hm => by
    simp only [matchCases, codeAlts] at hm ⊢
    split at hm
    · rename_i e; simp only [e, Bool.false_eq_true, ↓reduceIte]; cases hm; exact ⟨_, rfl⟩
    · rename_i e; simp only [e, Bool.false_eq_true, ↓reduceIte]; exact match_code hm
  | .ctorAlt t os ss c :: as, hm => by
    simp only [matchCases, codeAlts] at hm ⊢
    cases s with
    | word _ _ => cases hm
    | unit => cases hm
    | imm n =>
      simp only at hm ⊢
      split at hm
      · rename_i e; simp only [e, Bool.false_eq_true, ↓reduceIte]; cases hm; exact ⟨_, rfl⟩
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
          · rename_i e; simp only [e0, e, Bool.false_eq_true, ↓reduceIte]; cases hm; exact ⟨_, rfl⟩
          · rename_i e1
            split at hm
            · rename_i e; simp only [e0, e1, e, ↓reduceIte]; cases hm; exact ⟨_, rfl⟩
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
/-- A join in scope, before and after the pass. -/
def Entry : JPEntry → JPEntry → Prop
  | .mk i ps env jps b, .mk i' ps' env' jps' b' => i' = i ∧ ps' = ps ∧ env' = env ∧ Entries jps jps' ∧ ∃ B, b' = code B b
def Entries : List JPEntry → List JPEntry → Prop
  | [], [] => True
  | e :: es, e' :: es' => Entry e e' ∧ Entries es es'
  | _, _ => False
end

theorem entry_id : ∀ {e e' : JPEntry}, Entry e e' → e'.id = e.id
  | .mk .., .mk .., h => by rw [Entry] at h; exact h.1

theorem entries_filter (i : JoinPointId) : ∀ {l l' : List JPEntry}, Entries l l' →
    Entries (l.filter (fun e => e.id != i)) (l'.filter (fun e => e.id != i))
  | [], [], _ => by simp only [List.filter_nil, Entries]
  | [], _ :: _, h | _ :: _, [], h => by simp only [Entries] at h
  | e :: l, e' :: l', h => by
    rw [Entries] at h
    simp only [List.filter_cons, entry_id h.1]
    split
    · rw [Entries]; exact ⟨h.1, entries_filter i h.2⟩
    · exact entries_filter i h.2

theorem entries_find (i : JoinPointId) {e : JPEntry} : ∀ {l l' : List JPEntry}, Entries l l' →
    l.find? (fun e => e.id == i) = some e → ∃ e', l'.find? (fun e => e.id == i) = some e' ∧ Entry e e'
  | [], _, _, h => by cases h
  | _ :: _, [], h, _ => by simp only [Entries] at h
  | a :: l, a' :: l', h, hf => by
    rw [Entries] at h
    simp only [List.find?_cons, entry_id h.1] at hf ⊢
    split at hf
    · cases hf; exact ⟨a', rfl, h.1⟩
    · exact entries_find i h.2 hf

theorem find_runDecl {fn : String} : ∀ {l : List Decl},
    (l.map runDecl).find? (·.name == fn) = (l.find? (·.name == fn)).map runDecl
  | [] => rfl
  | d :: l => by
    simp only [List.map_cons, List.find?_cons, runDecl]
    split
    · rfl
    · exact find_runDecl

theorem code_sim {ext : ExtOracle} {m : Module} {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hE : OmniEval (progOf ext m) env jps h c Q) :
    ∀ B {jps'}, Entries jps jps' → OmniEval (progOf ext (runModule m)) env jps' h (code B c) Q := by
  induction hE with
  | ret h1 h2 h3 => intro B _ _; rw [code]; exact .ret h1 h2 h3
  | letLit _ ih => intro B _ hj; rw [code]; exact .letLit (ih _ hj)
  | letOp h1 h2 _ ih => intro B _ hj; rw [code]; exact .letOp h1 h2 (ih _ hj)
  | alloc h1 h2 h3 _ ih => intro B _ hj; rw [code]; exact .alloc h1 h2 h3 (ih _ hj)
  | reuse h1 h2 h3 h4 _ ih => intro B _ hj; rw [code]; exact .reuse h1 h2 h3 h4 (ih _ hj)
  | rcInc h1 h2 _ ih => intro B _ hj; rw [code]; exact .rcInc h1 h2 (ih _ hj)
  | rcDec h1 h2 _ ih => intro B _ hj; rw [code]; exact .rcDec h1 h2 (ih _ hj)
  | callInternal h1 h2 h3 _ _ ih1 ih2 =>
    intro B _ hj; rw [code]
    exact .callInternal h1 (d := runDecl _) (find_runDecl.trans (congrArg _ h2)) h3
      (show OmniEval _ _ [] _ (code _ _) _ from ih1 _ (by rw [Entries]; trivial)) fun v h' q => ih2 v h' q _ hj
  | callExtern h1 h2 h3 _ ih =>
    intro B _ hj; rw [code]
    exact .callExtern h1 (find_runDecl.trans (congrArg _ h2)) h3 fun v h' q => ih v h' q _ hj
  | @cases env jps h x v as df env' b Q h1 h2 _ ih =>
    intro B _ hj
    obtain ⟨B', hm⟩ := match_code (B := B) h2
    cases df with
    | none =>
      rw [code]
      split
      · exact .cases h1 hm (ih B' hj)
      · exact .cases h1 (match_close hm) (ih B' hj)
    | some d => rw [code]; exact .cases h1 hm (ih B' hj)
  | jp _ ih =>
    intro B _ hj; rw [code]
    exact .jp (ih _ (by rw [Entries, Entry]; exact ⟨⟨rfl, rfl, rfl, hj, _, rfl⟩, entries_filter _ hj⟩))
  | jmp h1 h2 h3 _ ih =>
    intro B _ hj; rw [code]
    obtain ⟨⟨i, ps, env, js, b⟩, hf, he⟩ := entries_find _ hj h2
    have he' := he
    rw [Entry] at he
    obtain ⟨rfl, rfl, rfl, hjs, B', rfl⟩ := he
    exact .jmp h1 hf h3 (ih B' (by rw [Entries]; exact ⟨he', entries_filter _ hjs⟩))
  | guardTrue h1 _ ih => intro B _ hj; rw [code]; exact .guardTrue h1 (ih _ hj)
  | guardFalse h1 _ ih => intro B _ hj; rw [code]; exact .guardFalse h1 (ih _ hj)

/-- **`CloseCases` refines**: whatever has an outcome keeps it. -/
theorem closeCases_modRefines (ext : ExtOracle) (Adm : DeclAdmitted) (m : Module) :
    ModRefines ext Adm m (runModule m) := fun _ d hd =>
  ⟨runDecl d, find_runDecl.trans (congrArg _ hd), rfl, fun _ _ _ _ _ _ hE => code_sim hE _ (by rw [Entries]; trivial)⟩

/-- `7` read as an enumeration of three. Before the pass there is no outcome, afterwards it is that of the last alternative,
as in stock C. -/
theorem close_defines (prog : ProgEnv) :
    let c := Code.cases 0 [.litAlt (.word .i8 0) (.ret 1), .litAlt (.word .i8 1) (.ret 2)] none
    let env : VarEnv := [(0, .word .i8 7), (1, .imm 1), (2, .imm 2)]
    (∀ Q, ¬ OmniEval prog env [] ⟨[], 0⟩ c Q) ∧ OmniEval prog env [] ⟨[], 0⟩ (code [] c) fun v _ => v = .imm 2 := by
  refine ⟨fun Q hE => ?_, ?_⟩
  · cases hE with
    | cases h1 h2 _ => cases h1; cases h2
  · exact .cases rfl rfl (.ret rfl rfl rfl)

end LeanNative.Proofs.Passes.CloseCasesProofs
