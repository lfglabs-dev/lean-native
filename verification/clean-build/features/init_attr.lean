def readSeed : IO Nat := return 41
@[init readSeed] opaque seed : Nat

def hello : IO Unit := IO.println "hello"
@[init] def greet : IO Unit := hello

def main : IO Unit := IO.println s!"{seed + 1}"
