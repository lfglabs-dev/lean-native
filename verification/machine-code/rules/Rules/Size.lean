import Rules.Term

/-!
# How large a term may be

A rule may use its operand more than once: a quotient or a rest by a constant does, and so does the test of a rest. In memory the copies are
one term, but whatever comes next reads each of them. So a term that is nested can grow by a factor with every level, and the pass after it would
not end in practice.

Here is the one limit for that. It asks for no operation: the search counts each term that it reads, and the planner counts what each of
its passes gives before the next one starts. A pass takes time for the term that it is given, and that one has been counted. To count stops at the
limit, so it takes no longer than the limit says, whatever the size of the term is.

Nothing here is needed for a proof about code. A limit can only take a plan away, and then the program keeps the code of Lean.
-/

namespace Entry

/-- The largest term that the search reads. -/
def largest : Nat := 400

/-- The largest term that the passes may make of it. A mask or two for every operation is normal; copies of copies of copies are not. -/
def grown : Nat := 8 * largest

namespace Term
variable {n : Nat}

/-- What is left of `left` after one for every part of the term, or nothing if that is not enough. -/
def within : {k : Kind} → Term n k → (left : Nat) → Option Nat
  | _, _, 0 => none
  | _, .x, i + 1 | _, .lit _, i + 1 | _, .bool _, i + 1 => some i
  | _, .bin _ a b, i + 1 | _, .cmp _ a b, i + 1 | _, .and a b, i + 1 | _, .or a b, i + 1 => (a.within i).bind b.within
  | _, .ite c a b, i + 1 => ((c.within i).bind a.within).bind b.within
  | _, .not a, i + 1 => a.within i

/-- Whether the term has at most `most` parts. -/
def fits {k : Kind} (t : Term n k) (most : Nat := grown) : Bool := (t.within most).isSome

/-- One pass after the other. -/
def passes {k : Kind} (fs : List (Term n k → Term n k)) (t : Term n k) : Term n k := fs.foldl (fun t f => f t) t

/-- Whether `t` and what each pass gives is small enough. A pass runs only if what it is given is. -/
def passesFit {k : Kind} : List (Term n k → Term n k) → Term n k → Bool
  | [], t => t.fits
  | f :: fs, t => t.fits && passesFit fs (f t)

end Term
end Entry
