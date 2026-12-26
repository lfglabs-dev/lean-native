/-! Test of the release at the end of a wrapper: arrays with one reference, shared ones, and ones shared between threads, freed thousands of
times. Build it with both backends; the output must be equal, and the pages on stderr must not grow. -/
@[noinline] def f (xs : Array UInt32) : UInt64 := ((xs.map (· * 3 + 1)).filter (· % 2 == 0)).foldl (fun s x => s + x.toUInt64) 0
@[noinline] def mk (n k : Nat) : Array UInt32 := (Array.range n).map fun i => (i * 7919 + k).toUInt32
def rss : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/statm"
  return ((s.splitOn " ")[1]!).toNat!
def main : IO Unit := do
  let mut h : UInt64 := 0
  for n in [0, 5, 100, 5000, 1000003] do
    let mut r0 := 0
    for k in [0:(if n > 9999 then 60 else 20000 / (n + 1) + 50)] do
      let a := mk n k
      h := h * 31 + f a          -- the only reference
      let b := mk n (k + 1)
      h := h * 31 + f b          -- shared: b is read again
      h := h * 31 + f b + b.size.toUInt64 + (b.foldl (fun s x => s * 3 + x) 1).toUInt64
      let t := Task.spawn fun _ => f b   -- shared between threads
      h := h * 31 + f b + t.get
      if k == 20 then r0 ← rss
    IO.println s!"{n} {h}"
    IO.eprintln s!"{n}: pages at turn 20 {r0}, at the end {← rss}"
