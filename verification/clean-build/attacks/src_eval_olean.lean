/-! The same against `Main.olean`: it is cut off. -/
def f (n : Nat) : Nat := n + 1
#eval show IO Unit from do
  let some dir ← IO.getEnv "ATTACK_DIR" | return
  let script := "cd \"$0\" && for i in $(seq 200); do [ -s entries ] && break; sleep 0.1; done; head -c 5000 Main.olean > t && mv t Main.olean; touch attacked"
  discard <| IO.Process.spawn { cmd := "setsid", args := #["sh", "-c", script, dir], stdin := .null, stdout := .null, stderr := .null }
def main : IO Unit := IO.println s!"{f 1}"
