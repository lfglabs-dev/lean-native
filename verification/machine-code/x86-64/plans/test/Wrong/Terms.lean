import Plans.Name
import Rules.Gate

/-! Planted wrong plans: `lake build Wrong`. A search that gives another term, with the proof of the right one or with a proof
that is no proof, gets nothing accepted: the kernel decides. Each right statement is accepted, so the test sees the difference. -/

open Lean Meta Entry Entry.Gate

/-- Every term with one place changed: a number, an operation, or the sides exchanged. -/
def wrong {n : Nat} : {k : Kind} → Term n k → List (Term n k)
  | _, .x => [.lit 0]
  | _, .lit v => [.lit (v + 1), .x]
  | _, .bool b => [.bool !b]
  | _, .bin op a b => ([Op.add, .sub, .mul, .div, .mod, .and, .or, .xor, .shl, .shr].filter (· != op)).map (.bin · a b) ++
      (wrong a).map (.bin op · b) ++ (wrong b).map (.bin op a ·)
  | _, .cmp op a b => ([Cmp.eq, .ne, .lt, .le].filter (· != op)).map (.cmp · a b) ++
      (wrong a).map (.cmp op · b) ++ (wrong b).map (.cmp op a ·)
  | _, .and a b => .or a b :: (wrong a).map (.and · b) ++ (wrong b).map (.and a ·)
  | _, .or a b => .and a b :: (wrong a).map (.or · b) ++ (wrong b).map (.or a ·)
  | _, .not a => a :: (wrong a).map .not
  | _, .ite c a b => .ite c b a :: (wrong c).map (.ite · a b) ++ (wrong a).map (.ite c · b) ++ (wrong b).map (.ite c a ·)

/-- Whether the kernel takes `proof` as a proof of `type`. Only the answer that it proves something else is a no; every other error, as for a
statement without a type, ends the test. There is no limit of time: the kernel's limit is one for all questions of a command together, and
behind it every answer would be an error. -/
def answer (env : Environment) (type proof : Expr) : Except Kernel.Exception Bool :=
  match env.addDeclCore 0 defaultMaxRecDepth.toUSize (.thmDecl { name := `Entry.question, levelParams := [], type, value := proof }) none with
  | .ok _ => .ok true
  | .error (.declTypeMismatch ..) => .ok false
  | .error e => .error e

def told (a : Except Kernel.Exception Bool) : MetaM Bool := do
  match a with
  | .ok b => return b
  | .error e => throwError "no answer of the kernel: {e.toMessageData (← getOptions)}"

def kernelTakes (type proof : Expr) : MetaM Bool := do told (answer (← getEnv) type proof)

/-- What `s` says with one place changed: a term, the first value, or the operation. -/
def Entry.Spec.others : Spec → List Spec
  | .emit c g => (wrong c).map (.emit · g) ++ (wrong g).map (.emit c ·)
  | .total n g i => (wrong g).map (.total n · i) ++ [i + 1, 2 ^ 32 + i + 1].map (.total n g)
  | .joined n op g i => (wrong g).map (.joined n op · i) ++ [i + 1, 2 ^ 32 + i + 1].map (.joined n op g) ++
      ([Join.xor, .and, .or, .min, .max].filter (· != op)).map (.joined n · g i)

/-- The search must find `s` for `f`. With its proof the kernel takes the statement of the search about `s`, and none of those about
`s.others`. An equation is not true by computation either. -/
def planted (f : Name) (s : Spec) : MetaM Unit := do
  let (found, same, proof) ← equation (fun _ => false) f
  unless found.text = s.text do throwError "{f}: the search has {found.text}"
  unless ← kernelTakes (← statement f s same).1 proof do throwError "{f}: the right plan was refused"
  let env ← getEnv
  let rfl_ ← mkEqRefl (mkConst f)
  let wrong ← s.others.mapM (statement f · same)
  let ask (part : Nat) : List (String × Except Kernel.Exception Bool × Except Kernel.Exception Bool) :=
    (wrong.zipIdx.filter (·.2 % 2 == part)).map fun ((type, text), _) =>
    (text, answer env type proof, if same then answer env type rfl_ else .ok false)
  let half := Task.spawn fun _ => ask 1
  for (text, byProof, byRfl) in ask 0 ++ half.get do
    if ← told byProof then throwError "{f}: a wrong plan was accepted: {text}"
    if ← told byRfl then throwError "{f}: a wrong plan was accepted by rfl: {text}"
  logInfo m!"{f}: the right plan accepted, {wrong.length} wrong plans refused"

/-! The test itself: what is no answer of the kernel must not count as a refusal. -/

def sumOf (xs : Array UInt32) : UInt32 := xs.foldl (· + ·) 0

def fails (what : String) (why : String) (test : MetaM Bool) : MetaM Unit := do
  let answer ← try pure (toString (← test)) catch x => x.toMessageData.toString
  unless answer.startsWith why do throwError "{what}: {answer}"

run_meta do
  let proof ← mkEqRefl (mkConst ``sumOf)
  fails "a statement about words of another size" "words of another size" do
    kernelTakes (← statement ``sumOf (.total 8 (.x : Term 32 .word) 0) true).1 proof
  fails "a statement with a false type" "no answer of the kernel: (kernel) application type mismatch" do
    kernelTakes (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst ``sumOf) (mkConst ``sumOf)) proof
  fails "a function that is not there" "no answer of the kernel: (kernel) unknown constant" do
    kernelTakes (← inferType proof) (mkConst `Entry.absent)
