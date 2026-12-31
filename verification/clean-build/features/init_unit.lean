initialize log : IO.Ref (Array String) ← IO.mkRef #[]
initialize log.modify (·.push "first")
initialize do
  log.modify (·.push "second")
  IO.println "at the start"

def main : IO Unit := do IO.println s!"{← log.get}"
