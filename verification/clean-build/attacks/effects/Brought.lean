/-! The function that shows something is one of the toolchain, and only the theorem names it. -/
@[noinline] def same {α : Type u} [ToString α] (a : α) : α := a
@[csimp] theorem same_val : @same = @dbgTraceVal := rfl
def main : IO Unit := IO.println (same 2)
