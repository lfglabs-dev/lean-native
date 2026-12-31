/-! Constants with the names that the C text, the wrapper of a kernel and the runtime use: as Lean names they are all mangled. -/
@[noinline] def table : Array Nat := #[1, 2, 3]
@[noinline] def __lnir_const_l_table : Array Nat := #[10]
@[noinline] def l_table : Array Nat := #[20]
@[noinline] def table.once : Array Nat := #[30]
@[noinline] def table_once : Array Nat := #[40]
@[noinline] def lean_native_rt_string_length (n : Nat) : Nat := n + 50
@[noinline] def lean_nat_add (n m : Nat) : Nat := n * m
@[noinline] def _lean_main : Array Nat := #[60]
@[noinline] def initialize_Main (n : Nat) : Nat := n + 70
def main : IO Unit := IO.println s!"{table} {__lnir_const_l_table} {l_table} {table.once} {table_once} {lean_native_rt_string_length 1} {lean_nat_add 3 4} {_lean_main} {initialize_Main 1}"
