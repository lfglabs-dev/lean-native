import LeanNative.Transform.Stop

/-!
# Decision Records (`LeanNative.Transform.Decision.Basic`)

A pass receipt says that a declaration changed. A decision record says for each site whether the pass
rewrote it, and if not, why. A pass that decides by a walk over code returns the new code or the place where
it stopped, and the record names the instruction there: that reason is the pass's own.

A recording version repeats the recursion of its pass, and the simple tests in it: which callee fits a call
(`InlineCases.callee?` and `inlineCodeRound`), whether a count is one or zero, whether a variable is in a list
that the pass keeps, whether a scalar has 32 bits. It is proved to give the program of the ordinary pass, so
such a test cannot differ where that changes the code. That a reason is right is tested, not proved.
-/

namespace LeanNative.Transform.Decision
open LeanNative.IR LeanNative.IR.LNIR0

/-- The places in the code a pass looks at. -/
inductive SiteKind where
  | call | cases | copy | record | join | box | unbox | objField | scalarField | tuple
  | rcInc | rcDec | word | declaration
  /-- What a site of clang's vectorizers is (`--clang-remarks`): a loop, and a group of scalar operations. -/
  | loop | group
  deriving Repr, DecidableEq, Inhabited

def SiteKind.code : SiteKind → String
  | .call => "call" | .cases => "cases" | .copy => "copy" | .record => "record" | .join => "join"
  | .box => "box" | .unbox => "unbox" | .objField => "obj-field" | .scalarField => "scalar-field"
  | .tuple => "tuple" | .rcInc => "rc-inc" | .rcDec => "rc-dec" | .word => "word"
  | .declaration => "declaration" | .loop => "loop" | .group => "group"

/-- The instruction where a walk stopped: its name in the IR, the variable it binds, changes or tests (for a
join and a jump the join point), and for a call the callee. -/
structure Place where
  instruction : String
  target? : Option Nat := none
  callee? : Option String := none
  deriving Repr, DecidableEq

/-- The first instruction of the code that a walk left. -/
def place : Stop → Place
  | .letLit d .. => { instruction := "literal", target? := d }
  | .letOp d .. => { instruction := "operation", target? := d }
  | .alloc d .. => { instruction := "alloc", target? := d }
  | .reuse d .. => { instruction := "reuse", target? := d }
  | .rcInc x .. => { instruction := "rc-inc", target? := x }
  | .rcDec x .. => { instruction := "rc-dec", target? := x }
  | .call d _ fn .. => { instruction := "call", target? := d, callee? := fn }
  | .cases x .. => { instruction := "cases", target? := x }
  | .jp j .. => { instruction := "join", target? := j }
  | .jmp j .. => { instruction := "jump", target? := j }
  | .guard .. => { instruction := "guard" }
  | .ret x => { instruction := "return", target? := x }
  | .unreachable => { instruction := "unreachable" }

/-- The one reason of a walk that ended at an instruction it cannot pass. Which one it was is not a reason of its own:
the record holds the `Place`. -/
abbrev stopped : String := "stopped"

/-- One site: the variable or join point it is about, and why nothing was done there. `none` is an applied
rewrite. -/
structure Decision (ρ : Type) where
  kind : SiteKind
  site : Nat
  why? : Option ρ

abbrev Log (ρ : Type) := List (Decision ρ)

/-- A closed type of reasons. `codes` lists every reason there is. -/
class Explains (ρ : Type) where
  code : ρ → String
  /-- The code from the instruction where the pass stopped, if the reason is such a place. -/
  at? : ρ → Option Stop := fun _ => none
  codes : List String
  code_mem : ∀ r, code r ∈ codes

/-- The decision at a site from the pass's own answer there. -/
def judged {ρ α : Type} (kind : SiteKind) (site : Nat) : Except ρ α → Decision ρ
  | .ok _ => ⟨kind, site, none⟩
  | .error r => ⟨kind, site, some r⟩

/-- A pass came back to its first `kind` that is still in the code: `why?` replaces the earlier answer there. -/
def answerAgain {ρ : Type} (kind : SiteKind) (why? : Option ρ) : Log ρ → Log ρ
  | [] => []
  | d :: log =>
    if d.kind = kind ∧ d.why?.isSome then { d with why? } :: log else d :: answerAgain kind why? log

/-- A decision with its reason as a code of the pass's list. -/
structure Record where
  decl : String
  kind : SiteKind
  site : Nat
  why? : Option (String × Option Place)
  deriving Repr, DecidableEq

def record {ρ : Type} [Explains ρ] (decl : String) (d : Decision ρ) : Record :=
  ⟨decl, d.kind, d.site, d.why?.map fun r => (Explains.code r, (Explains.at? r).map place)⟩

/-- Record a pass that works declaration by declaration. -/
def overDecls {ρ : Type} [Explains ρ] (f : Decl → Decl × Log ρ) (m : Module) : Module × List Record :=
  let rs := m.decls.map f
  ({ m with decls := rs.map Prod.fst }, rs.flatMap fun r => r.2.map (record r.1.name))

theorem overDecls_fst {ρ : Type} [Explains ρ] {f : Decl → Decl × Log ρ} {g : Decl → Decl}
    (h : ∀ d, (f d).1 = g d) (m : Module) : (overDecls f m).1 = { m with decls := m.decls.map g } := by
  simp [overDecls, Function.comp_def, h]

end LeanNative.Transform.Decision
