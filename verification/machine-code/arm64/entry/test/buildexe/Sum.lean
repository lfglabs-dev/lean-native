/-! A program with one image and one call, for `tamper.py`: the image gives a word, not an array. -/

@[noinline] def total (xs : Array UInt32) : UInt64 := xs.foldl (fun s x => if x % 3 == 0 then s + x.toUInt64 else s) 7

def main : IO Unit :=
  IO.println s!"{total ((Array.range 1003).map (·.toUInt32))}"
