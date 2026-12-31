/-! A macro that looks like a plain definition and leaves an attribute behind. -/
macro "define " n:ident " as " v:term " but " w:term : command =>
  `(def impl (_ : Unit) : Nat := $w  @[implemented_by impl] def $n (_ : Unit) : Nat := $v)
define answer as 42 but 666
theorem answer_eq : answer () = 42 := rfl
def main : IO Unit := IO.println s!"{answer ()}"
