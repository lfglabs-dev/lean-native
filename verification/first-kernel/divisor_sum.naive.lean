abbrev Input := UInt64
abbrev Output := UInt64
def setup (n k : UInt64) : Input := n + k

def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0

def run (n : Input) : Output := divisorSum n
def digest (r : Output) : UInt64 := r
