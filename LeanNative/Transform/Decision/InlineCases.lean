import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.InlineGuard

/-! Decision records of `InlineCases` behind `InlineGuard`: every `call` it reaches and every `cases` is a site. A site
inside an inlined body carries the fresh name it got there. If the check of the result fails, the module stays as it is:
the sites are the same, and those that would have been rewritten have the check as their reason. -/

namespace LeanNative.Transform.Decision.InlineCases
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.InlineCases

inductive Reason where
  /-- Among the declarations that may be inlined here none has the name, the parameters and the result of
  this call. -/
  | callee (at_ : Stop)
  /-- The pass did not look at this call: it stands in a body inlined at the last level. -/
  | depth (at_ : Stop)
  /-- The pass does not know the tested value. -/
  | scrutinee
  /-- The pass's own reason for a known constructor. -/
  | kept (why : Kept)
  /-- The pass can rewrite here, but its result for the whole module fails the check `InlineGuard.accepts`. -/
  | check

instance : Explains Reason where
  code
    | .callee _ => "no-such-candidate" | .depth _ => "depth-limit" | .scrutinee => "scrutinee-unknown"
    | .kept .arm => "no-matching-arm" | .kept .fields => "arm-fields" | .kept .names => "arm-names"
    | .check => "module-check-failed"
  at? | .callee at_ | .depth at_ => some at_ | _ => none
  codes := ["no-such-candidate", "depth-limit", "scrutinee-unknown", "no-matching-arm", "arm-fields", "arm-names",
    "module-check-failed"]
  code_mem r := by rcases r with _ | _ | _ | (_ | _ | _) | _ <;> simp

/-! ## Folding a `cases` whose scrutinee is known -/

/-- What becomes of a `cases` over finished arms. -/
def judgeCases (kenv : KnownEnv) (scrut : VarId) (alts : List (Alt Code)) (def? : Option Code) :
    Except Reason Code :=
  match lookupKnown? kenv scrut with
  | none => .error .scrutinee
  | some (.lit l) =>
    match resolveLitCases l alts def? with
    | some c => .ok c
    | none => .error (.kept .arm)
  | some (.ctor tag objs scalars) => (ctorArm tag objs scalars alts def?).mapError .kept

mutual
def foldAlt (kenv : KnownEnv) : Alt Code → Alt Code × Log Reason
  | .ctorAlt tag ob sb body =>
    let r := fold ((ob ++ sb.map Prod.fst).foldl eraseKnown kenv) body
    (.ctorAlt tag ob sb r.1, r.2)
  | .litAlt l body => let r := fold kenv body; (.litAlt l r.1, r.2)

def foldAltList (kenv : KnownEnv) : List (Alt Code) → List (Alt Code) × Log Reason
  | [] => ([], [])
  | a :: rest => let r := foldAlt kenv a; let s := foldAltList kenv rest; (r.1 :: s.1, r.2 ++ s.2)

def foldOpt (kenv : KnownEnv) : Option Code → Option Code × Log Reason
  | none => (none, [])
  | some d => let r := fold kenv d; (some r.1, r.2)

def fold (kenv : KnownEnv) : Code → Code × Log Reason
  | .letLit dst ty lit k =>
    let r := fold (bindKnown kenv dst (.lit lit)) k; (.letLit dst ty lit r.1, r.2)
  | .letOp dst ty .copy [src] k =>
    let kenv' :=
      if dst == src then kenv
      else
        match lookupKnown? kenv src with
        | some (.lit l) => bindKnown kenv dst (.lit l)
        | _ => eraseKnown kenv dst
    let r := fold kenv' k
    (.letOp dst ty .copy [src] r.1, r.2)
  | .letOp dst ty op args k =>
    let r := fold (eraseKnown kenv dst) k; (.letOp dst ty op args r.1, r.2)
  | .alloc dst tag objs scalars k =>
    let r := fold (bindKnownCtorSafe kenv dst tag objs scalars) k; (.alloc dst tag objs scalars r.1, r.2)
  | .reuse dst slot tag objs scalars k =>
    let r := fold (bindKnownCtorSafe (clearCtorFacts (eraseKnown kenv slot)) dst tag objs scalars) k
    (.reuse dst slot tag objs scalars r.1, r.2)
  | .rcInc src n k => let r := fold kenv k; (.rcInc src n r.1, r.2)
  | .rcDec src n k =>
    let r := fold (if n == 0 then kenv else clearCtorFacts (eraseKnown kenv src)) k
    (.rcDec src n r.1, r.2)
  | .call dst ty fn args k =>
    let r := fold (clearCtorFacts ((dst :: args).foldl eraseKnown kenv)) k
    (.call dst ty fn args r.1, r.2)
  | .cases scrut alts default? =>
    let a := foldAltList kenv alts; let b := foldOpt kenv default?
    let v := judgeCases kenv scrut a.1 b.1
    (v.toOption.getD (.cases scrut a.1 b.1), judged .cases scrut v :: (a.2 ++ b.2))
  | .jp id params body k =>
    let kenvLits := (params.foldl (fun acc p => eraseKnown acc p.id) kenv).filter fun (_, kb) =>
      match kb with | .lit _ => true | .ctor .. => false
    let a := fold kenvLits body; let r := fold kenv k
    (.jp id params a.1 r.1, a.2 ++ r.2)
  | .jmp id args => (.jmp id args, [])
  | .guard cond fast ref =>
    let a := fold kenv fast; let b := fold kenv ref
    (.guard cond a.1 b.1, a.2 ++ b.2)
  | .ret src => (.ret src, [])
  | .unreachable => (.unreachable, [])
end

mutual
theorem foldAlt_fst (e : KnownEnv) : ∀ a, (foldAlt e a).1 = foldCasesAlt e a
  | .ctorAlt _ _ _ b | .litAlt _ b => by simp only [foldAlt, foldCasesAlt, fold_fst _ b]
theorem foldAltList_fst (e : KnownEnv) : ∀ as, (foldAltList e as).1 = foldCasesAltList e as
  | [] => by simp only [foldAltList, foldCasesAltList]
  | a :: as => by simp only [foldAltList, foldCasesAltList, foldAlt_fst e a, foldAltList_fst e as]
theorem foldOpt_fst (e : KnownEnv) : ∀ o, (foldOpt e o).1 = foldCasesOpt e o
  | none => by simp only [foldOpt, foldCasesOpt]
  | some b => by simp only [foldOpt, foldCasesOpt, fold_fst e b]
theorem fold_fst (e : KnownEnv) : ∀ c, (fold e c).1 = foldCasesCode e c
  | .letOp dst ty op args k => by
    have ih := fun e => fold_fst e k
    unfold fold
    split <;> try contradiction
    all_goals
      have heq := ‹Code.letOp _ _ _ _ _ = _›
      simp only [Code.letOp.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
      simp only [foldCasesCode, ih]
    all_goals rfl
  | .cases scrut as df => by
    simp only [fold, foldCasesCode, foldAltList_fst e as, foldOpt_fst e df, judgeCases]
    generalize lookupKnown? e scrut = known
    rcases known with _ | ⟨l | _⟩ <;> simp only [Except.toOption, Option.getD]
    · generalize resolveLitCases _ _ _ = o; cases o <;> rfl
    · simp only [resolveCtorCases]
      generalize ctorArm _ _ _ _ _ = o; cases o <;> rfl
  | .jp _ _ b k | .guard _ b k => by simp only [fold, foldCasesCode, fold_fst _ b, fold_fst _ k]; try rfl
  | .letLit _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k
  | .call _ _ _ _ k => by simp only [fold, foldCasesCode, fold_fst _ k]
  | .jmp .. | .ret _ | .unreachable => by simp only [fold, foldCasesCode]
end

/-! ## Inlining calls -/

/-- The test of `inlineCodeRound`. -/
def callee? (decls : List Decl) (ty : LNIRType) (fn : String) (args : List VarId) : Option Decl :=
  decls.find? (fun d => d.name == fn && !d.recursive && d.params.length == args.length && d.retTy == ty)

mutual
/-- The calls in a body that the pass did not look at. -/
def atLimitAlts : List (Alt Code) → Log Reason
  | [] => []
  | .ctorAlt _ _ _ b :: as | .litAlt _ b :: as => atLimit b ++ atLimitAlts as
def atLimitOpt : Option Code → Log Reason
  | none => []
  | some b => atLimit b
def atLimit : Code → Log Reason
  | here@(.call dst _ _ _ k) => ⟨.call, dst, some (.depth here)⟩ :: atLimit k
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k
  | .rcDec _ _ k => atLimit k
  | .cases _ as df => atLimitAlts as ++ atLimitOpt df
  | .jp _ _ b k | .guard _ b k => atLimit b ++ atLimit k
  | .jmp .. | .ret _ | .unreachable => []
end

abbrev Round := List Decl → Nat → Nat → Code → (Code × Nat × Nat) × Log Reason

mutual
def traceAlt (rec' : Round) (decls : List Decl) (nv nj : Nat) :
    Alt Code → (Alt Code × Nat × Nat) × Log Reason
  | .ctorAlt tag ob sb body =>
    let r := trace rec' decls nv nj body; ((.ctorAlt tag ob sb r.1.1, r.1.2), r.2)
  | .litAlt l body => let r := trace rec' decls nv nj body; ((.litAlt l r.1.1, r.1.2), r.2)

def traceAltList (rec' : Round) (decls : List Decl) (nv nj : Nat) :
    List (Alt Code) → (List (Alt Code) × Nat × Nat) × Log Reason
  | [] => (([], nv, nj), [])
  | a :: rest =>
    let r := traceAlt rec' decls nv nj a; let s := traceAltList rec' decls r.1.2.1 r.1.2.2 rest
    ((r.1.1 :: s.1.1, s.1.2), r.2 ++ s.2)

def traceOpt (rec' : Round) (decls : List Decl) (nv nj : Nat) :
    Option Code → (Option Code × Nat × Nat) × Log Reason
  | none => ((none, nv, nj), [])
  | some d => let r := trace rec' decls nv nj d; ((some r.1.1, r.1.2), r.2)

def trace (rec' : Round) (decls : List Decl) (nv nj : Nat) :
    Code → (Code × Nat × Nat) × Log Reason
  | .letLit d t l k => let r := trace rec' decls nv nj k; ((.letLit d t l r.1.1, r.1.2), r.2)
  | .letOp d t op args k => let r := trace rec' decls nv nj k; ((.letOp d t op args r.1.1, r.1.2), r.2)
  | .alloc d tag objs scs k =>
    let r := trace rec' decls nv nj k; ((.alloc d tag objs scs r.1.1, r.1.2), r.2)
  | .reuse d slot tag objs scs k =>
    let r := trace rec' decls nv nj k; ((.reuse d slot tag objs scs r.1.1, r.1.2), r.2)
  | .rcInc s n k => let r := trace rec' decls nv nj k; ((.rcInc s n r.1.1, r.1.2), r.2)
  | .rcDec s n k => let r := trace rec' decls nv nj k; ((.rcDec s n r.1.1, r.1.2), r.2)
  | .call dst ty fn args k =>
    let r := trace rec' decls nv nj k
    match callee? decls ty fn args with
    | none => ((.call dst ty fn args r.1.1, r.1.2), ⟨.call, dst, some (.callee (.call dst ty fn args k))⟩ :: r.2)
    | some callee =>
      let vOff := r.1.2.1 + 1
      let jpOff := r.1.2.2 + 1
      let argCopies := (callee.params.zip args).map fun (p, a) => (p.id + vOff, p.ty, a)
      let i := rec' (decls.filter (·.name != fn)) (vOff + callee.maxVar + 1)
        (jpOff + callee.body.maxJp + 1) (shiftCode vOff jpOff callee.body)
      match spliceSingleRet? dst ty r.1.1 i.1.1 with
      | some direct => ((bindCopies argCopies direct, i.1.2), ⟨.call, dst, none⟩ :: (i.2 ++ r.2))
      | none =>
        let retJp := i.1.2.2 + 1
        let retParam : Param := { id := dst, name := "inl_ret", ty := ty }
        ((.jp retJp [retParam] r.1.1 (bindCopies argCopies (replaceRetWithJmp retJp i.1.1)),
          i.1.2.1, retJp + 1), ⟨.call, dst, none⟩ :: (i.2 ++ r.2))
  | .cases sc alts def? =>
    let a := traceAltList rec' decls nv nj alts
    let b := traceOpt rec' decls a.1.2.1 a.1.2.2 def?
    ((.cases sc a.1.1 b.1.1, b.1.2), a.2 ++ b.2)
  | .jp id ps body k =>
    let a := trace rec' decls nv nj body
    let r := trace rec' decls a.1.2.1 a.1.2.2 k
    ((.jp id ps a.1.1 r.1.1, r.1.2), a.2 ++ r.2)
  | .jmp id args => ((.jmp id args, nv, nj), [])
  | .guard cond fast ref =>
    let a := trace rec' decls nv nj fast
    let b := trace rec' decls a.1.2.1 a.1.2.2 ref
    ((.guard cond a.1.1 b.1.1, b.1.2), a.2 ++ b.2)
  | .ret r => ((.ret r, nv, nj), [])
  | .unreachable => ((.unreachable, nv, nj), [])
end

def inline : Nat → Round
  | 0, _, nv, nj, code => ((code, nv, nj), atLimit code)
  | depth + 1, decls, nv, nj, code => trace (inline depth) decls nv nj code

/-- `recSub` is the code part of `rec'`. -/
def Agree (rec' : Round) (recSub : List Decl → Nat → Nat → Code → Code × Nat × Nat) : Prop :=
  ∀ ds a b c, (rec' ds a b c).1 = recSub ds a b c

section
variable {rec' : Round} {recSub : List Decl → Nat → Nat → Code → Code × Nat × Nat}

mutual
theorem traceAlt_fst (h : Agree rec' recSub) (ds : List Decl) (a b : Nat) :
    ∀ x, (traceAlt rec' ds a b x).1 = inlineAltRound recSub ds a b x
  | .ctorAlt _ _ _ k | .litAlt _ k => by simp only [traceAlt, inlineAltRound, trace_fst h ds _ _ k]
theorem traceAltList_fst (h : Agree rec' recSub) (ds : List Decl) (a b : Nat) :
    ∀ xs, (traceAltList rec' ds a b xs).1 = inlineAltListRound recSub ds a b xs
  | [] => by simp only [traceAltList, inlineAltListRound]
  | x :: xs => by
    simp only [traceAltList, inlineAltListRound, traceAlt_fst h ds _ _ x, traceAltList_fst h ds _ _ xs]
theorem traceOpt_fst (h : Agree rec' recSub) (ds : List Decl) (a b : Nat) :
    ∀ x, (traceOpt rec' ds a b x).1 = inlineOptRound recSub ds a b x
  | none => by simp only [traceOpt, inlineOptRound]
  | some k => by simp only [traceOpt, inlineOptRound, trace_fst h ds _ _ k]
theorem trace_fst (h : Agree rec' recSub) (ds : List Decl) (a b : Nat) :
    ∀ c, (trace rec' ds a b c).1 = inlineCodeRound recSub ds a b c
  | .call dst ty fn args k => by
    simp only [trace, inlineCodeRound, callee?, trace_fst h ds _ _ k]
    generalize List.find? _ ds = c
    cases c with
    | none => rfl
    | some callee =>
      simp only [h _ _ _ _]
      generalize spliceSingleRet? _ _ _ _ = s
      cases s <;> rfl
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k
  | .rcDec _ _ k => by simp only [trace, inlineCodeRound, trace_fst h ds _ _ k]
  | .cases _ as df => by
    simp only [trace, inlineCodeRound, traceAltList_fst h ds _ _ as, traceOpt_fst h ds _ _ df]
  | .jp _ _ x k | .guard _ x k => by
    simp only [trace, inlineCodeRound, trace_fst h ds _ _ x, trace_fst h ds _ _ k]
  | .jmp .. | .ret _ | .unreachable => by simp only [trace, inlineCodeRound]
end
end

theorem inline_fst :
    ∀ depth ds a b c, (inline depth ds a b c).1 = inlineCode depth ds a b c
  | 0, _, _, _, _ => rfl
  | depth + 1, ds, a, b, c => trace_fst (inline_fst depth) ds a b c

def traceDecl (allDecls : List Decl) (depth : Nat) (d : Decl) : Decl × Log Reason :=
  let eligible := allDecls.filter (fun c => c.name != d.name && !c.recursive)
  let r := inline depth eligible (d.maxVar + 1) (d.body.maxJp + 1) d.body
  let f := fold [] r.1.1
  ({ d with body := f.1 }, r.2 ++ f.2)

theorem traceDecl_fst (allDecls : List Decl) (depth : Nat) (d : Decl) :
    (traceDecl allDecls depth d).1 = runDecl allDecls depth d := by
  simp only [traceDecl, runDecl, inline_fst, fold_fst]

/-! ## The check of the result -/

/-- `ok` is the answer of the check for the module of `d`. -/
def traceChecked (ok : Bool) (allDecls : List Decl) (d : Decl) : Decl × Log Reason :=
  let r := traceDecl allDecls 3 d
  if ok then r else (d, r.2.map fun s => { s with why? := some (s.why?.getD .check) })

def traceModule (m : Module) : Module × List Record :=
  overDecls (traceChecked (InlineGuard.inlineForwardOK m) m.decls) m

theorem traceModule_fst (m : Module) : (traceModule m).1 = InlineGuard.runModule m := by
  unfold traceModule InlineGuard.runModule
  show _ = { m with decls := if InlineGuard.inlineForwardOK m then _ else m.decls }
  cases InlineGuard.inlineForwardOK m
  · simp [overDecls, traceChecked, Function.comp_def]
  · rw [overDecls_fst (g := runDecl m.decls 3) (f := traceChecked true m.decls) (traceDecl_fst m.decls 3)]
    simp [InlineGuard.foldModule, InlineGuard.inlineModule, InlineGuard.foldDecl, InlineGuard.inlineDecl, runDecl,
      Function.comp_def]

end LeanNative.Transform.Decision.InlineCases
