structure Machine where
  stack : Array UInt64
  acc : UInt64
  executed : Nat

abbrev M := StateM Machine

def push (v : UInt64) : M Unit := modify fun m => { m with stack := m.stack.push v }

def pop : M UInt64 := do
  let m ← get
  let v := m.stack.back?.getD 1
  set { m with stack := m.stack.pop }
  return v

def step (i : Nat) : M Unit := do
  match i % 5 with
  | 0 => push (UInt64.ofNat i)
  | 1 => push 3
  | 2 => do
    let a ← pop
    let b ← pop
    push (a * b + 1)
  | 3 => do
    let a ← pop
    modify fun m => { m with acc := m.acc + a }
  | _ => modify fun m => { m with executed := m.executed + 1 }

def program (n : Nat) : M Unit := do
  for i in [0:n] do
    step i

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000").toNat!
  let r := (args.getD 1 "1").toNat!
  let mut total : UInt64 := 0
  for k in [0:r] do
    let (_, m) := (program n).run { stack := #[], acc := UInt64.ofNat k, executed := 0 }
    total := total + m.acc + UInt64.ofNat m.executed + UInt64.ofNat m.stack.size
  IO.println s!"state {total}"
