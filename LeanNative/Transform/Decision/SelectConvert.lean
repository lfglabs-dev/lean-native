import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.SelectConvert

/-! Decision records of `SelectConvert`: every `cases` (at `scrut`) and `guard` (at its first tested variable
`cond.readVars.head?`, or `0` for variable-free `.constBool`) is a site. -/

namespace LeanNative.Transform.Decision.SelectConvert
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.SelectConvert

inductive Reason where
  /-- `tryCasesSelect?` or `tryGuardSelect?` kept the branch. -/
  | unchanged

instance : Explains Reason where
  code | .unchanged => "unchanged"
  codes := ["unchanged"]
  code_mem r := by cases r; simp

mutual
def traceAlt (tenv : TyEnv) (nv : VarId) : Alt Code → (Alt Code × VarId) × Log Reason
  | .ctorAlt tag ob sb body =>
    let r := trace ((ob ++ sb.map Prod.fst).foldl eraseTy tenv) nv body
    ((.ctorAlt tag ob sb r.1.1, r.1.2), r.2)
  | .litAlt l body =>
    let r := trace tenv nv body
    ((.litAlt l r.1.1, r.1.2), r.2)

def traceAltList (tenv : TyEnv) (nv : VarId) : List (Alt Code) → (List (Alt Code) × VarId) × Log Reason
  | [] => (([], nv), [])
  | a :: rest =>
    let r := traceAlt tenv nv a
    let s := traceAltList tenv r.1.2 rest
    ((r.1.1 :: s.1.1, s.1.2), r.2 ++ s.2)

def traceOpt (tenv : TyEnv) (nv : VarId) : Option Code → (Option Code × VarId) × Log Reason
  | none => ((none, nv), [])
  | some d =>
    let r := trace tenv nv d
    ((some r.1.1, r.1.2), r.2)

def trace (tenv : TyEnv) (nv : VarId) : Code → (Code × VarId) × Log Reason
  | .letLit dst ty (.word s bv) k =>
    let r := trace (bindTy tenv dst s) nv k
    ((.letLit dst ty (.word s bv) r.1.1, r.1.2), r.2)
  | .letLit dst ty lit k =>
    let r := trace (eraseTy tenv dst) nv k
    ((.letLit dst ty lit r.1.1, r.1.2), r.2)
  | .letOp dst ty op args k =>
    let r := trace (stepOpTys tenv dst op args) nv k
    ((.letOp dst ty op args r.1.1, r.1.2), r.2)
  | .alloc dst tag objs scs k =>
    let r := trace (eraseTy tenv dst) nv k
    ((.alloc dst tag objs scs r.1.1, r.1.2), r.2)
  | .reuse dst slot tag objs scs k =>
    let r := trace (eraseTy (eraseTy tenv slot) dst) nv k
    ((.reuse dst slot tag objs scs r.1.1, r.1.2), r.2)
  | .rcInc src n k =>
    let r := trace tenv nv k
    ((.rcInc src n r.1.1, r.1.2), r.2)
  | .rcDec src n k =>
    let r := trace tenv nv k
    ((.rcDec src n r.1.1, r.1.2), r.2)
  | .call dst ty fn args k =>
    let r := trace (eraseTy tenv dst) nv k
    ((.call dst ty fn args r.1.1, r.1.2), r.2)
  | .cases scrut alts def? =>
    let a := traceAltList tenv nv alts
    let b := traceOpt tenv a.1.2 def?
    match tryCasesSelect? tenv b.1.2 scrut a.1.1 b.1.1 with
    | some (selCode, nv3) => ((selCode, nv3), a.2 ++ b.2 ++ [⟨.cases, scrut, none⟩])
    | none => ((.cases scrut a.1.1 b.1.1, b.1.2), a.2 ++ b.2 ++ [⟨.cases, scrut, some .unchanged⟩])
  | .jp id params body k =>
    let tBody := params.foldl (fun acc p => eraseTy acc p.id) tenv
    let a := trace tBody nv body
    let b := trace tenv a.1.2 k
    ((.jp id params a.1.1 b.1.1, b.1.2), a.2 ++ b.2)
  | .jmp id args => ((.jmp id args, nv), [])
  | .guard cond fast ref =>
    let tG := learnGuardTys tenv cond
    let a := trace tG nv fast
    let b := trace tG a.1.2 ref
    let site := cond.readVars.head?.getD 0
    match tryGuardSelect? tG b.1.2 cond a.1.1 b.1.1 with
    | some (selCode, nv3) => ((selCode, nv3), a.2 ++ b.2 ++ [⟨.word, site, none⟩])
    | none => ((.guard cond a.1.1 b.1.1, b.1.2), a.2 ++ b.2 ++ [⟨.word, site, some .unchanged⟩])
  | .ret src => ((.ret src, nv), [])
  | .unreachable => ((.unreachable, nv), [])
end

mutual
theorem traceAlt_fst (tenv : TyEnv) (nv : VarId) : ∀ a, (traceAlt tenv nv a).1 = convertAlt tenv nv a
  | .ctorAlt _ _ _ b | .litAlt _ b => by simp only [traceAlt, convertAlt, trace_fst _ _ b]
theorem traceAltList_fst (tenv : TyEnv) (nv : VarId) :
    ∀ as, (traceAltList tenv nv as).1 = convertAltList tenv nv as
  | [] => by simp only [traceAltList, convertAltList]
  | a :: as => by simp only [traceAltList, convertAltList, traceAlt_fst _ _ a, traceAltList_fst _ _ as]
theorem traceOpt_fst (tenv : TyEnv) (nv : VarId) : ∀ o, (traceOpt tenv nv o).1 = convertOpt tenv nv o
  | none => by simp only [traceOpt, convertOpt]
  | some b => by simp only [traceOpt, convertOpt, trace_fst _ _ b]
theorem trace_fst (tenv : TyEnv) (nv : VarId) : ∀ c, (trace tenv nv c).1 = convertCode tenv nv c
  | .letLit _ _ lit k => by cases lit <;> simp only [trace, convertCode, trace_fst _ _ k]
  | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k
  | .call _ _ _ _ k => by simp only [trace, convertCode, trace_fst _ _ k]
  | .cases scrut alts def? => by
    simp only [trace, convertCode, traceAltList_fst _ _ alts, traceOpt_fst _ _ def?]
    cases tryCasesSelect? tenv (convertOpt tenv (convertAltList tenv nv alts).2 def?).2
      scrut (convertAltList tenv nv alts).1 (convertOpt tenv (convertAltList tenv nv alts).2 def?).1 <;> rfl
  | .jp _ _ b k => by simp only [trace, convertCode, trace_fst _ _ b, trace_fst _ _ k]
  | .guard cond fast ref => by
    simp only [trace, convertCode, trace_fst _ _ fast, trace_fst _ _ ref]
    cases tryGuardSelect? (learnGuardTys tenv cond)
      (convertCode (learnGuardTys tenv cond) (convertCode (learnGuardTys tenv cond) nv fast).2 ref).2
      cond (convertCode (learnGuardTys tenv cond) nv fast).1
      (convertCode (learnGuardTys tenv cond) (convertCode (learnGuardTys tenv cond) nv fast).2 ref).1 <;> rfl
  | .jmp .. | .ret _ | .unreachable => by simp only [trace, convertCode]
end

def traceDecl (d : Decl) : Decl × Log Reason :=
  let r := trace [] (d.maxVar + 1) d.body
  ({ d with body := r.1.1 }, r.2)

theorem traceDecl_fst (d : Decl) : (traceDecl d).1 = runDecl d := by
  simp only [traceDecl, runDecl, trace_fst]

end LeanNative.Transform.Decision.SelectConvert
