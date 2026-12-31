macro "defs" a:ident b:ident : command => `(def $b (n : Nat) : Nat := n + 1  def $a (n : Nat) : Nat := $b n * 2)
defs first second
defs aaa zzz
def z1 := 1 def a1 := z1 + 2
@[noinline] def late (n : Nat) := n + 1
@[noinline] def early (n : Nat) := late n * 2
def main : IO Unit := IO.println s!"{first 1} {aaa 1} {a1} {early 3}"
