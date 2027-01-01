/-! An action done twice with one world. -/
-- `IO`, whose functions take a token that the kernel knows nothing about
@[noinline] def ioOnce : Nat → BaseIO Nat
  | 0, w => (pure 0 : BaseIO Nat) w
  | n + 1, w => let r := (do let _ ← (IO.println "io").toBaseIO; return n : BaseIO Nat) w
    match r, r with | .mk a _, .mk b w' => (do let c ← ioOnce n; return a + b + c : BaseIO Nat) w'
@[noinline] def ioTwice : Nat → BaseIO Nat
  | 0, w => (pure 0 : BaseIO Nat) w
  | n + 1, w =>
    match (do let _ ← (IO.println "io").toBaseIO; return n : BaseIO Nat) w, (do let _ ← (IO.println "io").toBaseIO; return n : BaseIO Nat) w with
    | .mk a _, .mk b w' => (do let c ← ioTwice n; return a + b + c : BaseIO Nat) w'
def main : IO Unit := do IO.println s!"{← ioOnce 2}"
