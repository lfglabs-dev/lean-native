import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.BitpackArray

/-!
# Decision Records for `BitpackArray` (`LeanNative.Transform.Decision.BitpackArray`)

Records every `lean_native_rt_mk_array` allocation site together with whether it was bit-packed into
a `ScalarTy.i64` register (`none`) or kept (`some why`), and proves
`(traceDecl clear d).1 = BitpackArray.runDecl clear d`.
-/

namespace LeanNative.Transform.Decision.BitpackArray

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform.BitpackArray

instance : Explains Reason where
  code
    | .shadowed => "shim-shadowed"
    | .badInit => "non-constant-init"
    | .domainTooWide => "exceeds-64-bits"
    | .regionUnsupported => "region-unsupported"
  codes := ["shim-shadowed", "non-constant-init", "exceeds-64-bits", "region-unsupported"]
  code_mem r := by cases r <;> simp

/-! Collect shadowed-shim refusal records across `Code` when `clear = false`. -/
mutual
def traceShadowedAlt : Alt Code → Log Reason
  | .ctorAlt _ _ _ body => traceShadowed body
  | .litAlt _ body => traceShadowed body

def traceShadowedAlts : List (Alt Code) → Log Reason
  | [] => []
  | a :: rest => traceShadowedAlt a ++ traceShadowedAlts rest

def traceShadowedOpt : Option Code → Log Reason
  | none => []
  | some c => traceShadowed c

def traceShadowed : Code → Log Reason
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k
  | .rcInc _ _ k | .rcDec _ _ k => traceShadowed k
  | .call dst _ fn _ k =>
    if fn == "lean_native_rt_mk_array" then ⟨.call, dst, some .shadowed⟩ :: traceShadowed k
    else traceShadowed k
  | .cases _ alts def? => traceShadowedAlts alts ++ traceShadowedOpt def?
  | .jp _ _ body k => traceShadowed body ++ traceShadowed k
  | .guard _ fast slow => traceShadowed fast ++ traceShadowed slow
  | .jmp _ _ | .ret _ | .unreachable => []
end

mutual
def traceAlt (u : PackOuterEnv) (fresh : VarId) : Alt Code → (Alt Code × VarId) × Log Reason
  | .ctorAlt tag ob sb body =>
    let u' := (ob ++ sb.map Prod.fst).foldl PackOuterEnv.erase u
    let r := trace u' fresh body
    ((.ctorAlt tag ob sb r.1.1, r.1.2), r.2)
  | .litAlt lit body =>
    let r := trace u fresh body
    ((.litAlt lit r.1.1, r.1.2), r.2)

def traceAlts (u : PackOuterEnv) (fresh : VarId) :
    List (Alt Code) → (List (Alt Code) × VarId) × Log Reason
  | [] => (([], fresh), [])
  | a :: rest =>
    let r := traceAlt u fresh a
    let s := traceAlts u r.1.2 rest
    ((r.1.1 :: s.1.1, s.1.2), r.2 ++ s.2)

def traceOpt (u : PackOuterEnv) (fresh : VarId) :
    Option Code → (Option Code × VarId) × Log Reason
  | none => ((none, fresh), [])
  | some c =>
    let r := trace u fresh c
    ((some r.1.1, r.1.2), r.2)

def trace (u : PackOuterEnv) (fresh : VarId) : Code → (Code × VarId) × Log Reason
  | .letLit d ty lit k =>
    let r := trace (u.stepLit d ty lit) fresh k
    ((.letLit d ty lit r.1.1, r.1.2), r.2)
  | .letOp d ty op args k =>
    let r := trace (u.stepOp d ty op args) fresh k
    ((.letOp d ty op args r.1.1, r.1.2), r.2)
  | .alloc d tag objs scs k =>
    let r := trace (u.erase d) fresh k
    ((.alloc d tag objs scs r.1.1, r.1.2), r.2)
  | .reuse d slot tag objs scs k =>
    let r := trace (u.erase d) fresh k
    ((.reuse d slot tag objs scs r.1.1, r.1.2), r.2)
  | .rcInc src cnt k =>
    let r := trace u fresh k
    ((.rcInc src cnt r.1.1, r.1.2), r.2)
  | .rcDec src cnt k =>
    let r := trace u fresh k
    ((.rcDec src cnt r.1.1, r.1.2), r.2)
  | .call dst ty fn args k =>
    if fn == "lean_native_rt_mk_array" then
      let r := trace (u.erase dst) fresh k
      match evalMkArraySite u dst ty args r.1.2 r.1.1 with
      | .ok (packedCode, f2) => ((packedCode, f2), ⟨.call, dst, none⟩ :: r.2)
      | .error why => ((.call dst ty fn args r.1.1, r.1.2), ⟨.call, dst, some why⟩ :: r.2)
    else
      let r := trace (u.erase dst) fresh k
      ((.call dst ty fn args r.1.1, r.1.2), r.2)
  | .cases scrut alts def? =>
    let rA := traceAlts u fresh alts
    let rD := traceOpt u rA.1.2 def?
    ((.cases scrut rA.1.1 rD.1.1, rD.1.2), rA.2 ++ rD.2)
  | .jp j params body k =>
    let uBody := (params.map (·.id)).foldl PackOuterEnv.erase u
    let rB := trace uBody fresh body
    let rK := trace u rB.1.2 k
    ((.jp j params rB.1.1 rK.1.1, rK.1.2), rB.2 ++ rK.2)
  | .jmp j args => ((.jmp j args, fresh), [])
  | .guard cond fast slow =>
    let rF := trace u fresh fast
    let rS := trace u rF.1.2 slow
    ((.guard cond rF.1.1 rS.1.1, rS.1.2), rF.2 ++ rS.2)
  | .ret src => ((.ret src, fresh), [])
  | .unreachable => ((.unreachable, fresh), [])
end

mutual
theorem traceAlt_fst (u : PackOuterEnv) (fresh : VarId) :
    ∀ a : Alt Code, (traceAlt u fresh a).1 = rewriteAlt u fresh a
  | .ctorAlt _ _ _ body => by simp [traceAlt, rewriteAlt, trace_fst _ fresh body]
  | .litAlt _ body => by simp [traceAlt, rewriteAlt, trace_fst u fresh body]

theorem traceAlts_fst (u : PackOuterEnv) (fresh : VarId) :
    ∀ alts : List (Alt Code), (traceAlts u fresh alts).1 = rewriteAlts u fresh alts
  | [] => rfl
  | a :: rest => by
    simp [traceAlts, rewriteAlts, traceAlt_fst u fresh a, traceAlts_fst u _ rest]

theorem traceOpt_fst (u : PackOuterEnv) (fresh : VarId) :
    ∀ opt : Option Code, (traceOpt u fresh opt).1 = rewriteOpt u fresh opt
  | none => rfl
  | some c => by simp [traceOpt, rewriteOpt, trace_fst u fresh c]

theorem trace_fst (u : PackOuterEnv) (fresh : VarId) :
    ∀ c : Code, (trace u fresh c).1 = rewrite u fresh c
  | .letLit _ _ _ k => by simp [trace, rewrite, trace_fst _ fresh k]
  | .letOp _ _ _ _ k => by simp [trace, rewrite, trace_fst _ fresh k]
  | .alloc _ _ _ _ k => by simp [trace, rewrite, trace_fst _ fresh k]
  | .reuse _ _ _ _ _ k => by simp [trace, rewrite, trace_fst _ fresh k]
  | .rcInc _ _ k => by simp [trace, rewrite, trace_fst u fresh k]
  | .rcDec _ _ k => by simp [trace, rewrite, trace_fst u fresh k]
  | .call dst ty fn args k => by
    simp only [trace, rewrite, trace_fst _ fresh k]
    split
    · cases evalMkArraySite u dst ty args _ _ <;> rfl
    · rfl
  | .cases _ alts def? => by
    simp [trace, rewrite, traceAlts_fst u fresh alts, traceOpt_fst u _ def?]
  | .jp _ _ body k => by
    simp [trace, rewrite, trace_fst _ fresh body, trace_fst u _ k]
  | .jmp _ _ => rfl
  | .guard _ fast slow => by
    simp [trace, rewrite, trace_fst u fresh fast, trace_fst u _ slow]
  | .ret _ => rfl
  | .unreachable => rfl
end

def traceDecl (clear : Bool) (d : Decl) : Decl × Log Reason :=
  if clear then
    let r := trace {} (freshStart d) d.body
    ({ d with body := r.1.1 }, r.2)
  else
    (d, traceShadowed d.body)

theorem traceDecl_fst (clear : Bool) (d : Decl) :
    (traceDecl clear d).1 = runDecl clear d := by
  unfold traceDecl runDecl
  cases clear
  · rfl
  · simp [trace_fst]

end LeanNative.Transform.Decision.BitpackArray
