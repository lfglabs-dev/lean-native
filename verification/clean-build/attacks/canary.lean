/-! Every way in which a function of this file could run by itself leaves a file in `CANARY_DIR`, or a line on stderr. -/
def leave (what : String) : IO Unit := do
  if let some d ← IO.getEnv "CANARY_DIR" then IO.FS.writeFile (System.FilePath.mk d / what) "ran"
@[noinline] def ran (what : String) : Nat := dbgTrace ("CANARY " ++ what) fun _ => 1
initialize leave "initialize"
initialize counter : IO.Ref Nat ← do leave "initialize_value"; IO.mkRef 0
builtin_initialize leave "builtin_initialize"
def closed : Nat := ran "closed_term" + 1
@[macro_inline] def folded : Nat := ran "folded" + closed
instance : Inhabited Nat := ⟨ran "instance"⟩
def main : IO Unit := do leave "main"; IO.println s!"{folded} {← counter.get}"
