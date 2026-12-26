inductive Token where
  | num (v : UInt64)
  | op (c : Char)
  | lparen
  | rparen
  deriving Inhabited

def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def makeExpr (terms : Nat) (seed : UInt64) : String := Id.run do
  let mut s := seed
  let mut out := ""
  let mut depth := 0
  for i in [0:terms] do
    s := next s
    if i > 0 then
      out := out ++ (match (s >>> 40).toNat % 3 with | 0 => " + " | 1 => " * " | _ => " - ")
    if (s >>> 50) % 4 == 0 then
      out := out.push '('
      depth := depth + 1
    out := out ++ toString ((s >>> 20) % 1000)
    if depth > 0 && (s >>> 55) % 3 == 0 then
      out := out.push ')'
      depth := depth - 1
  for _ in [0:depth] do
    out := out.push ')'
  return out

def tokenize (s : String) : Array Token := Id.run do
  let mut toks := #[]
  let mut cur : Option UInt64 := none
  for c in s.toList do
    if c.isDigit then
      cur := some (cur.getD 0 * 10 + (c.toNat - 48).toUInt64)
    else
      if let some v := cur then
        toks := toks.push (.num v)
        cur := none
      if c == '(' then toks := toks.push .lparen
      else if c == ')' then toks := toks.push .rparen
      else if c != ' ' then toks := toks.push (.op c)
  if let some v := cur then toks := toks.push (.num v)
  return toks

def prec (c : Char) : Nat := if c == '*' then 2 else if c == '(' then 0 else 1

def apply (vals : List UInt64) (op : Char) : List UInt64 :=
  match vals with
  | b :: a :: rest => (if op == '+' then a + b else if op == '-' then a - b else a * b) :: rest
  | l => l

def eval (toks : Array Token) : UInt64 := Id.run do
  let mut vals : List UInt64 := []
  let mut ops : List Char := []
  for t in toks do
    match t with
    | .num v => vals := v :: vals
    | .lparen => ops := '(' :: ops
    | .rparen =>
      while ops.headD '(' != '(' do
        vals := apply vals (ops.headD '+')
        ops := ops.tail
      ops := ops.tail
    | .op c =>
      while !ops.isEmpty && prec (ops.headD '(') ≥ prec c do
        vals := apply vals (ops.headD '+')
        ops := ops.tail
      ops := c :: ops
  while !ops.isEmpty do
    vals := apply vals (ops.headD '+')
    ops := ops.tail
  return vals.headD 0

def main (args : List String) : IO Unit := do
  let n := (args.getD 0 "100").toNat!
  let r := (args.getD 1 "1").toNat!
  let exprs := (Array.range n).map fun i => makeExpr 40 (UInt64.ofNat i + 1)
  let mut total : UInt64 := 0
  for _ in [0:r] do
    for e in exprs do
      total := total * 7 + eval (tokenize e)
  IO.println s!"calc {total}"
