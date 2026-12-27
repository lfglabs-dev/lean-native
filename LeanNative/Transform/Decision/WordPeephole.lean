import LeanNative.Transform.Decision.Basic
import LeanNative.Transform.WordPeephole

/-! Decision records of `WordPeephole`: every word operation is a site. The outcome is read off
`rewriteOp` itself; only the reason for an unchanged operation is worked out here. -/

namespace LeanNative.Transform.Decision.WordPeephole
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform.WordPeephole

inductive Reason where
  | noRule
  | operandsUnknown
  | noIdentity (constant : Nat)
  deriving Repr, DecidableEq

instance : Explains Reason where
  code | .noRule => "no-rule" | .operandsUnknown => "operands-unknown" | .noIdentity _ => "no-identity"
  refusal | .noIdentity _ => true | _ => false
  numbers | .noIdentity c => [("constant", c)] | _ => []
  codes := [("no-rule", false), ("operands-unknown", false), ("no-identity", true)]
  code_mem r := by cases r <;> simp

/-- Operations on words. Copies and operations on objects are no sites. -/
def isWordOp : PrimOp → Bool
  | .copy | .box _ | .unbox _ | .projObj _ | .projScalar .. | .ctorTag | .isShared | .fnAddr _ => false
  | _ => true

/-- Why `rewriteOp` left the operation alone. Like it, this only sees constants of the operation's own size, and a
constant on the left only if the operands may be swapped. A constant always settles `not` and `neg`, and a known
condition a `select`. -/
def unchanged (wenv : WordEnv) (op : PrimOp) (args : List VarId) : Reason :=
  let given (s : ScalarTy) (xs : List VarId) : Reason :=
    ((xs.findSome? (lookupConst? wenv · s)).map (.noIdentity ·.toNat)).getD .operandsUnknown
  match op, args with
  | .add s, [_, _] | .mul s, [_, _] | .band s, [_, _] | .bor s, [_, _] | .bxor s, [_, _] => given s args
  | .sub s, [_, b] | .udiv s, [_, b] | .urem s, [_, b] | .shl s, [_, b] | .lshr s, [_, b] => given s [b]
  | .not _, [_] | .neg _, [_] | .select _, [_, _, _] => .operandsUnknown
  | _, _ => .noRule

def judge (wenv : WordEnv) (dst : VarId) (op : PrimOp) (args : List VarId) : Log Reason :=
  if isWordOp op then
    [⟨.word, dst, if rewriteOp wenv op args = .op op args then some (unchanged wenv op args) else none⟩]
  else []

mutual
def traceAlt (wenv : WordEnv) (nextVar : Nat) : Alt Code → (Alt Code × Nat) × Log Reason
  | .ctorAlt tag ob sb body =>
    let r := trace ((ob ++ sb.map Prod.fst).foldl eraseFact wenv) nextVar body
    ((.ctorAlt tag ob sb r.1.1, r.1.2), r.2)
  | .litAlt l body => let r := trace wenv nextVar body; ((.litAlt l r.1.1, r.1.2), r.2)

def traceAltList (wenv : WordEnv) (nextVar : Nat) : List (Alt Code) → (List (Alt Code) × Nat) × Log Reason
  | [] => (([], nextVar), [])
  | a :: rest =>
    let r := traceAlt wenv nextVar a; let s := traceAltList wenv r.1.2 rest
    ((r.1.1 :: s.1.1, s.1.2), r.2 ++ s.2)

def traceOpt (wenv : WordEnv) (nextVar : Nat) : Option Code → (Option Code × Nat) × Log Reason
  | none => ((none, nextVar), [])
  | some d => let r := trace wenv nextVar d; ((some r.1.1, r.1.2), r.2)

def trace (wenv : WordEnv) (nextVar : Nat) : Code → (Code × Nat) × Log Reason
  | .letLit dst ty lit k =>
    let wenv' :=
      match lit with
      | .word s bv => bindFact wenv dst (.constWord s (s.clamp bv))
      | _ => eraseFact wenv dst
    let r := trace wenv' nextVar k
    ((.letLit dst ty lit r.1.1, r.1.2), r.2)
  | .letOp dst ty op args k =>
    let log := judge wenv dst op args
    match rewriteOp wenv op args with
    | .lit (.word s bv) =>
      let r := trace (bindFact wenv dst (.constWord s (s.clamp bv))) nextVar k
      ((.letLit dst ty (.word s (s.clamp bv)) r.1.1, r.1.2), log ++ r.2)
    | .lit l =>
      let r := trace (eraseFact wenv dst) nextVar k
      ((.letLit dst ty l r.1.1, r.1.2), log ++ r.2)
    | .litThenOp (.word s bv) newOp lhs =>
      let wenv1 := bindFact wenv nextVar (.constWord s (s.clamp bv))
      let r := trace (eraseFact wenv1 dst) (nextVar + 1) k
      ((.letLit nextVar (.scalar s) (.word s (s.clamp bv))
        (.letOp dst ty newOp [lhs, nextVar] r.1.1), r.1.2), log ++ r.2)
    | .litThenOp l newOp lhs =>
      let r := trace (eraseFact wenv dst) (nextVar + 1) k
      ((.letLit nextVar ty l (.letOp dst ty newOp [lhs, nextVar] r.1.1), r.1.2), log ++ r.2)
    | .litThenFactOp s bv newOp src =>
      let tmp := max nextVar (src + 1)
      let wenv1 := bindFact wenv tmp (.constWord s (s.clamp bv))
      let r := trace (wordOpFacts wenv1 dst newOp [src, tmp]) (tmp + 1) k
      ((.letLit tmp (.scalar s) (.word s (s.clamp bv))
        (.letOp dst ty newOp [src, tmp] r.1.1), r.1.2), log ++ r.2)
    | .op newOp newArgs =>
      let r := trace (wordOpFacts wenv dst newOp newArgs) nextVar k
      ((.letOp dst ty newOp newArgs r.1.1, r.1.2), log ++ r.2)
  | .alloc dst tag objs scs k =>
    let r := trace (eraseFact wenv dst) nextVar k; ((.alloc dst tag objs scs r.1.1, r.1.2), r.2)
  | .reuse dst slot tag objs scs k =>
    let r := trace (eraseFact (eraseFact wenv slot) dst) nextVar k
    ((.reuse dst slot tag objs scs r.1.1, r.1.2), r.2)
  | .rcInc src n k => let r := trace wenv nextVar k; ((.rcInc src n r.1.1, r.1.2), r.2)
  | .rcDec src n k => let r := trace (eraseFact wenv src) nextVar k; ((.rcDec src n r.1.1, r.1.2), r.2)
  | .call dst ty fn args k =>
    let r := trace (eraseFact wenv dst) nextVar k; ((.call dst ty fn args r.1.1, r.1.2), r.2)
  | .cases scrut alts def? =>
    let a := traceAltList wenv nextVar alts; let b := traceOpt wenv a.1.2 def?
    ((.cases scrut a.1.1 b.1.1, b.1.2), a.2 ++ b.2)
  | .jp id params body k =>
    let a := trace (params.foldl (fun acc p => eraseFact acc p.id) wenv) nextVar body
    let r := trace wenv a.1.2 k
    ((.jp id params a.1.1 r.1.1, r.1.2), a.2 ++ r.2)
  | .jmp id args => ((.jmp id args, nextVar), [])
  | .guard cond fast ref =>
    let a := trace wenv nextVar fast; let b := trace wenv a.1.2 ref
    ((.guard cond a.1.1 b.1.1, b.1.2), a.2 ++ b.2)
  | .ret src => ((.ret src, nextVar), [])
  | .unreachable => ((.unreachable, nextVar), [])
end

mutual
theorem traceAlt_fst (w : WordEnv) (n : Nat) : ∀ a, (traceAlt w n a).1 = peepholeAlt w n a
  | .ctorAlt _ _ _ b | .litAlt _ b => by simp only [traceAlt, peepholeAlt, trace_fst _ _ b]
theorem traceAltList_fst (w : WordEnv) (n : Nat) : ∀ as, (traceAltList w n as).1 = peepholeAltList w n as
  | [] => by simp only [traceAltList, peepholeAltList]
  | a :: as => by simp only [traceAltList, peepholeAltList, traceAlt_fst _ _ a, traceAltList_fst _ _ as]
theorem traceOpt_fst (w : WordEnv) (n : Nat) : ∀ o, (traceOpt w n o).1 = peepholeOpt w n o
  | none => by simp only [traceOpt, peepholeOpt]
  | some b => by simp only [traceOpt, peepholeOpt, trace_fst _ _ b]
theorem trace_fst (w : WordEnv) (n : Nat) : ∀ c, (trace w n c).1 = peepholeCode w n c
  | .letOp _ _ op args k => by
    simp only [trace, peepholeCode]
    generalize rewriteOp _ op args = step
    rcases step with (_ | _) | _ | _ | ⟨_ | _, _, _⟩ <;> simp only [trace_fst _ _ k]
  | .letLit _ _ lit k => by simp only [trace, peepholeCode, trace_fst _ _ k]; cases lit <;> rfl
  | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k
  | .call _ _ _ _ k => by simp only [trace, peepholeCode, trace_fst _ _ k]
  | .cases _ as df => by simp only [trace, peepholeCode, traceAltList_fst _ _ as, traceOpt_fst _ _ df]
  | .jp _ _ b k | .guard _ b k => by simp only [trace, peepholeCode, trace_fst _ _ b, trace_fst _ _ k]
  | .jmp .. | .ret _ | .unreachable => by simp only [trace, peepholeCode]
end

def traceDecl (d : Decl) : Decl × Log Reason :=
  let r := trace [] (d.maxVar + 1) d.body
  ({ d with body := r.1.1 }, r.2)

theorem traceDecl_fst (d : Decl) : (traceDecl d).1 = runDecl d := by
  simp only [traceDecl, runDecl, trace_fst]

end LeanNative.Transform.Decision.WordPeephole
