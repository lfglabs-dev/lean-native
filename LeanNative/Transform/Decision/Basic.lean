import LeanNative.IR.LNIR0

/-!
# Decision Records (`LeanNative.Transform.Decision.Basic`)

A pass receipt says that a declaration changed. A decision record says what a pass did at each site it
looked at, and if it did nothing, why. Every pass has its own closed inductive type of reasons
(`Explains`), and its recording version is proved to give the program of the ordinary one.
-/

namespace LeanNative.Transform.Decision
open LeanNative.IR LeanNative.IR.LNIR0

/-- The places in the code a pass looks at. -/
inductive SiteKind where
  | call | cases | copy | record | join | box | unbox | objField | scalarField | tuple
  | retain | release | word | declaration
  deriving Repr, DecidableEq, Inhabited

def SiteKind.code : SiteKind → String
  | .call => "call" | .cases => "cases" | .copy => "copy" | .record => "record" | .join => "join"
  | .box => "box" | .unbox => "unbox" | .objField => "obj-field" | .scalarField => "scalar-field"
  | .tuple => "tuple" | .retain => "retain" | .release => "release" | .word => "word"
  | .declaration => "declaration"

/-- One site: the variable or join point it binds, and why nothing was done there. `none` is an applied rewrite. -/
structure Decision (ρ : Type) where
  kind : SiteKind
  site : Nat
  why? : Option ρ
  deriving Repr, DecidableEq

abbrev Log (ρ : Type) := List (Decision ρ)

/-- A closed type of reasons. `refusal` tells a site the pass could have used from one that
    never had the shape it looks for; `codes` lists every reason there is. -/
class Explains (ρ : Type) where
  code : ρ → String
  refusal : ρ → Bool
  numbers : ρ → List (String × Nat) := fun _ => []
  codes : List (String × Bool)
  code_mem : ∀ r, (code r, refusal r) ∈ codes

/-- The decision at a site from the pass's own answer there. -/
def judged {ρ α : Type} (kind : SiteKind) (site : Nat) : Except ρ α → Decision ρ
  | .ok _ => ⟨kind, site, none⟩
  | .error r => ⟨kind, site, some r⟩

/-- The first requirement that fails, with its reason. -/
def firstFailed {ρ : Type} : List (Bool × ρ) → Option ρ
  | [] => none
  | (ok, r) :: rest => if ok then firstFailed rest else some r

theorem firstFailed_eq_none {ρ : Type} (needs : List (Bool × ρ)) :
    firstFailed needs = none ↔ ∀ n ∈ needs, n.1 = true := by
  induction needs with
  | nil => simp [firstFailed]
  | cons n ns ih => obtain ⟨_ | _, r⟩ := n <;> simp [firstFailed, ih]

mutual
/-- `c` and everything after it, on all paths, as far as no name in `xs` is bound again. A pass that stops early asks
here whether what it looks for follows at all. -/
def steps (xs : List VarId) (c : Code) : List Code :=
  c :: match c with
    | .letLit d _ _ k | .letOp d _ _ _ k | .alloc d _ _ _ k | .reuse d _ _ _ _ k | .call d _ _ _ k =>
      if xs.contains d then [] else steps xs k
    | .rcInc _ _ k | .rcDec _ _ k => steps xs k
    | .cases _ as df => altSteps xs as ++ optSteps xs df
    | .jp _ ps b k => (if ps.any (xs.contains ·.id) then [] else steps xs b) ++ steps xs k
    | .guard _ f r => steps xs f ++ steps xs r
    | .jmp .. | .ret _ | .unreachable => []
def altSteps (xs : List VarId) : List (Alt Code) → List Code
  | [] => []
  | .litAlt _ b :: as => steps xs b ++ altSteps xs as
  | .ctorAlt _ os ss b :: as =>
    (if (os ++ ss.map Prod.fst).any xs.contains then [] else steps xs b) ++ altSteps xs as
def optSteps (xs : List VarId) : Option Code → List Code
  | none => []
  | some b => steps xs b
end

/-- A decision with its reason as a code of the pass's list. -/
structure Record where
  decl : String
  kind : SiteKind
  site : Nat
  why? : Option (String × Bool × List (String × Nat))
  deriving Repr, DecidableEq

def record {ρ : Type} [Explains ρ] (decl : String) (d : Decision ρ) : Record :=
  ⟨decl, d.kind, d.site, d.why?.map fun r => (Explains.code r, Explains.refusal r, Explains.numbers r)⟩

/-- Record a pass that works declaration by declaration. -/
def overDecls {ρ : Type} [Explains ρ] (f : Decl → Decl × Log ρ) (m : Module) : Module × List Record :=
  let rs := m.decls.map f
  ({ m with decls := rs.map Prod.fst }, rs.flatMap fun r => r.2.map (record r.1.name))

theorem overDecls_fst {ρ : Type} [Explains ρ] {f : Decl → Decl × Log ρ} {g : Decl → Decl}
    (h : ∀ d, (f d).1 = g d) (m : Module) : (overDecls f m).1 = { m with decls := m.decls.map g } := by
  simp [overDecls, Function.comp_def, h]

end LeanNative.Transform.Decision
