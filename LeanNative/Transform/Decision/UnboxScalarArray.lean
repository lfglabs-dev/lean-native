import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.UnboxScalarArray

/-!
# Decision Records for `UnboxScalarArray` (`LeanNative.Transform.Decision.UnboxScalarArray`)

Records every considered scalar-array allocation, read, size, and store call site together with
whether it was rewritten/eliminated (`none`) or kept (`some why`), and proves
`(traceDecl clear d).1 = UnboxScalarArray.runDecl clear d`.
-/

namespace LeanNative.Transform.Decision.UnboxScalarArray

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform.UnboxScalarArray

instance : Explains Reason where
  code
    | .shadowed => "shim-shadowed"
    | .badArgs => "unexpected-signature"
    | .unknownSlot => "slot-unknown"
    | .arrayLive => "array-live"
  codes := ["shim-shadowed", "unexpected-signature", "slot-unknown", "array-live"]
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
    if recordedSyms.contains fn then ⟨.call, dst, some .shadowed⟩ :: traceShadowed k
    else traceShadowed k
  | .cases _ alts def? => traceShadowedAlts alts ++ traceShadowedOpt def?
  | .jp _ _ body k => traceShadowed body ++ traceShadowed k
  | .guard _ fast slow => traceShadowed fast ++ traceShadowed slow
  | .jmp _ _ | .ret _ | .unreachable => []
end

mutual
def traceAlt (u : ArrEnv) : Alt Code → Alt Code × Log Reason
  | .ctorAlt tag ob sb body =>
    let u' := (ob ++ sb.map Prod.fst).foldl ArrEnv.erase u
    let r := trace u' body
    (.ctorAlt tag ob sb r.1, r.2)
  | .litAlt lit body =>
    let r := trace u body
    (.litAlt lit r.1, r.2)

def traceAlts (u : ArrEnv) : List (Alt Code) → List (Alt Code) × Log Reason
  | [] => ([], [])
  | a :: rest =>
    let r := traceAlt u a
    let s := traceAlts u rest
    (r.1 :: s.1, r.2 ++ s.2)

def traceOpt (u : ArrEnv) : Option Code → Option Code × Log Reason
  | none => (none, [])
  | some c =>
    let r := trace u c
    (some r.1, r.2)

def trace (u : ArrEnv) : Code → Code × Log Reason
  | .letLit dst ty lit k =>
    let r := trace (stepLit u dst ty lit) k
    (.letLit dst ty lit r.1, r.2)
  | .letOp dst ty op args k =>
    let r := trace (stepOp u dst ty op args) k
    (.letOp dst ty op args r.1, r.2)
  | .alloc dst tag objs scs k =>
    let r := trace (u.erase dst) k
    (.alloc dst tag objs scs r.1, r.2)
  | .reuse dst slot tag objs scs k =>
    let r := trace (u.erase dst).clearArrays k
    (.reuse dst slot tag objs scs r.1, r.2)
  | .rcInc src n k =>
    if u.forwardedImms.contains src then trace u k
    else
      let r := trace u.demoteExclusive k
      (.rcInc src n r.1, r.2)
  | .rcDec src n k =>
    if u.forwardedImms.contains src then trace u k
    else
      let r := trace u.clearArrays k
      (.rcDec src n r.1, r.2)
  | .call dst ty fn args k =>
    let c := classifyCall u dst ty fn args
    let r := trace c.1 k
    let out := c.2 r.1
    match out.2 with
    | some why? => (out.1, ⟨.call, dst, why?⟩ :: r.2)
    | none => (out.1, r.2)
  | .cases scrut alts def? =>
    let rA := traceAlts u alts
    let rD := traceOpt u def?
    (.cases scrut rA.1 rD.1, rA.2 ++ rD.2)
  | .jp j params body k =>
    let uBody := (params.foldl (fun acc p => acc.erase p.id) u).clearArrays
    let rB := trace uBody body
    let rK := trace u k
    (.jp j params rB.1 rK.1, rB.2 ++ rK.2)
  | .jmp j args => (.jmp j args, [])
  | .guard cond fast slow =>
    let rF := trace u fast
    let rS := trace u slow
    (.guard cond rF.1 rS.1, rF.2 ++ rS.2)
  | .ret src => (.ret src, [])
  | .unreachable => (.unreachable, [])
end

mutual
theorem traceAlt_fst (u : ArrEnv) : ∀ a : Alt Code, (traceAlt u a).1 = rewriteAlt u a
  | .ctorAlt _ _ _ body => by simp [traceAlt, rewriteAlt, trace_fst _ body]
  | .litAlt _ body => by simp [traceAlt, rewriteAlt, trace_fst _ body]

theorem traceAlts_fst (u : ArrEnv) : ∀ alts : List (Alt Code), (traceAlts u alts).1 = rewriteAlts u alts
  | [] => rfl
  | a :: rest => by simp [traceAlts, rewriteAlts, traceAlt_fst u a, traceAlts_fst u rest]

theorem traceOpt_fst (u : ArrEnv) : ∀ opt : Option Code, (traceOpt u opt).1 = rewriteOpt u opt
  | none => rfl
  | some c => by simp [traceOpt, rewriteOpt, trace_fst u c]

theorem trace_fst (u : ArrEnv) : ∀ c : Code, (trace u c).1 = rewrite u c
  | .letLit dst ty lit k => by simp [trace, rewrite, trace_fst _ k]
  | .letOp dst ty op args k => by simp [trace, rewrite, trace_fst _ k]
  | .alloc dst tag objs scs k => by simp [trace, rewrite, trace_fst _ k]
  | .reuse dst slot tag objs scs k => by simp [trace, rewrite, trace_fst _ k]
  | .rcInc src n k => by
    simp only [trace, rewrite]
    split
    · exact trace_fst u k
    · simp [trace_fst u.demoteExclusive k]
  | .rcDec src n k => by
    simp only [trace, rewrite]
    split
    · exact trace_fst u k
    · simp [trace_fst u.clearArrays k]
  | .call dst ty fn args k => by
    simp only [trace, rewrite, trace_fst _ k]
    cases (classifyCall u dst ty fn args).2 _ |>.2 <;> rfl
  | .cases scrut alts def? => by
    simp [trace, rewrite, traceAlts_fst u alts, traceOpt_fst u def?]
  | .jp j params body k => by
    simp [trace, rewrite, trace_fst _ body, trace_fst u k]
  | .jmp _ _ => rfl
  | .guard cond fast slow => by
    simp [trace, rewrite, trace_fst u fast, trace_fst u slow]
  | .ret _ => rfl
  | .unreachable => rfl
end

def traceDecl (clear : Bool) (d : Decl) : Decl × Log Reason :=
  if clear then
    let r := trace {} d.body
    ({ d with body := r.1 }, r.2)
  else
    (d, traceShadowed d.body)

theorem traceDecl_fst (clear : Bool) (d : Decl) :
    (traceDecl clear d).1 = runDecl clear d := by
  unfold traceDecl runDecl
  cases clear
  · rfl
  · simp [trace_fst]

end LeanNative.Transform.Decision.UnboxScalarArray
