import LeanNative.Transform.ParSum
import Lean.Elab.Term
import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.AppBuilder

/-! # The library loops from which a sum is written back

`both% t` gives a closed term twice: as the kernel sees it and as a value. So a `Head` is what `Proofs/Par/Sum` says
it is by construction, not by a second text that would have to agree with the first. -/

namespace ThreadRules
open Lean (Expr mkApp mkApp3 mkApp4 mkConst)

def quoteLevel : Lean.Level → Expr
  | .succ l => mkApp (mkConst ``Lean.Level.succ) (quoteLevel l)
  | .max a b => mkApp (mkApp (mkConst ``Lean.Level.max) (quoteLevel a)) (quoteLevel b)
  | .imax a b => mkApp (mkApp (mkConst ``Lean.Level.imax) (quoteLevel a)) (quoteLevel b)
  | .param n => mkApp (mkConst ``Lean.Level.param) (Lean.toExpr n)
  | .zero | .mvar _ => mkConst ``Lean.Level.zero

/-- The term that builds a closed term. `none` for what does not occur in one after elaboration. -/
def quoteExpr : Expr → Option Expr
  | .bvar i => some (mkApp (mkConst ``Expr.bvar) (Lean.toExpr i))
  | .sort l => some (mkApp (mkConst ``Expr.sort) (quoteLevel l))
  | .const c us => do
    let us := us.foldr (fun l r => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Lean.Level) (quoteLevel l) r)
      (mkApp (mkConst ``List.nil [0]) (mkConst ``Lean.Level))
    return mkApp (mkApp (mkConst ``Expr.const) (Lean.toExpr c)) us
  | .app f a => do return mkApp (mkApp (mkConst ``Expr.app) (← quoteExpr f)) (← quoteExpr a)
  | .lam n t b _ => do
    return mkApp4 (mkConst ``Expr.lam) (Lean.toExpr n) (← quoteExpr t) (← quoteExpr b) (mkConst ``Lean.BinderInfo.default)
  | .forallE n t b _ => do
    return mkApp4 (mkConst ``Expr.forallE) (Lean.toExpr n) (← quoteExpr t) (← quoteExpr b) (mkConst ``Lean.BinderInfo.default)
  | .lit l => do return mkApp (mkConst ``Expr.lit) (← match l with
    | .natVal n => some (mkApp (mkConst ``Lean.Literal.natVal) (Lean.mkRawNatLit n)) | .strVal _ => none)
  | .mdata _ e => quoteExpr e
  | .letE .. | .proj .. | .fvar _ | .mvar _ => none

/-- `both% t`: the closed term `t` as the kernel sees it, and its value. -/
elab "both% " t:term : term => do
  let e ← Lean.Elab.Term.elabTerm t none
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← Lean.instantiateMVars e
  let some q := quoteExpr e | throwError "not a closed term"
  let ty ← Lean.instantiateMVars (← Lean.Meta.inferType e)
  let pair ← Lean.Meta.mkAppOptM ``Sigma.mk #[none, some (.lam `α (.sort 1) (.bvar 0) .default), some ty, some e]
  Lean.Meta.mkAppM ``Prod.mk #[q, pair]

/-- The closed terms from which a sum is written back. The loops take one turn as a function of words. -/
inductive Head where
  | fold | range | forIn | yield
  | ite (c : Cnd)
  /-- `if` between two turns. -/
  | iteTurn (c : Cnd)

/-- Term and value of a head, both from the same text. -/
def Head.both : Head → Expr × ((α : Type) × α)
  | .fold => both% fun (f : UInt64 → UInt64 → UInt64) (n : UInt64) => n.toNat.fold (fun i _ a => f (UInt64.ofNat i) a) (UInt64.ofNat 0)
  | .range => both% fun (f : UInt64 → UInt64 → UInt64) (n : UInt64) =>
      (List.range n.toNat).foldl (fun a i => f (UInt64.ofNat i) a) (UInt64.ofNat 0)
  | .forIn => both% fun (f : UInt64 → UInt64 → ForInStep UInt64) (n : UInt64) =>
      Id.run (ForIn.forIn [0:n.toNat] (UInt64.ofNat 0) fun i a => pure (f (UInt64.ofNat i) a))
  | .yield => both% fun a : UInt64 => ForInStep.yield a
  | .ite c => match c with
    | .eq => both% fun a b t e : UInt64 => if a = b then t else e
    | .ne => both% fun a b t e : UInt64 => if a ≠ b then t else e
    | .beq => both% fun a b t e : UInt64 => if a == b then t else e
    | .bne => both% fun a b t e : UInt64 => if a != b then t else e
    | .lt => both% fun a b t e : UInt64 => if a < b then t else e
    | .le => both% fun a b t e : UInt64 => if a ≤ b then t else e
  | .iteTurn c => match c with
    | .eq => both% fun (a b : UInt64) (t e : ForInStep UInt64) => if a = b then t else e
    | .ne => both% fun (a b : UInt64) (t e : ForInStep UInt64) => if a ≠ b then t else e
    | .beq => both% fun (a b : UInt64) (t e : ForInStep UInt64) => if a == b then t else e
    | .bne => both% fun (a b : UInt64) (t e : ForInStep UInt64) => if a != b then t else e
    | .lt => both% fun (a b : UInt64) (t e : ForInStep UInt64) => if a < b then t else e
    | .le => both% fun (a b : UInt64) (t e : ForInStep UInt64) => if a ≤ b then t else e

def Head.expr (h : Head) : Expr := h.both.1

end ThreadRules
