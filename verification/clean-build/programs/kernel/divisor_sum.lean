abbrev Input := UInt64
abbrev Output := UInt64
def setup (n k : UInt64) : Input := n + k

def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0

def run (n : Input) : Output := divisorSum n
def digest (r : Output) : UInt64 := r

def main (args : List String) : IO UInt32 := do
  let mut last := 0
  for a in args do
    last := digest (run (setup (a.toNat?.getD 0).toUInt64 0))
    IO.println s!"{last}"
  IO.eprintln s!"{args.length} inputs"
  return (last % 251).toUInt32
