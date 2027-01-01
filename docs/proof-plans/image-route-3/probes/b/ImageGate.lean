import LeanNative.Driver.ReplaceGate

/-!
# The statement step that DESIGN-3 describes

`Gate.check` of the product takes the statement step as an argument. `computes` is that step for
`Entry.ComputesArray size bytes mask f`. All other steps are those of the product, unchanged.
-/

namespace LeanNative.Replace.ImageGate
open Lean Gate

/-! ## The meaning of a constant as text

One line for each different term, in the order of a walk from the constant; equal terms have one number, whatever they share in
memory. Names of bound variables, binder brackets, metadata, reducibility hints and proofs of theorems are left out: they do not change what a statement says.
A constant of the base is only named: the manifest fixes it. -/

def nameText : Name → String
  | .anonymous => "_"
  | .str p s => s!"{nameText p}.s{s.utf8ByteSize}:{s}"
  | .num p i => s!"{nameText p}.n{i}"

def levelText : Level → String
  | .zero => "0"
  | .succ u => s!"(s {levelText u})"
  | .max u v => s!"(m {levelText u} {levelText v})"
  | .imax u v => s!"(i {levelText u} {levelText v})"
  | .param n => s!"(p {nameText n})"
  | .mvar _ => "?"

structure Text where
  ids : Std.HashMap Expr Nat := {}
  lines : Array String := #[]

partial def term (e : Expr) : StateM Text Nat := do
  if let .mdata _ b := e then return ← term b
  if let some i := (← get).ids[e]? then return i
  let line ← match e with
    | .app f a => return ← put' e s!"a {← term f} {← term a}"
    | .lam _ t b _ => pure s!"l {← term t} {← term b}"
    | .forallE _ t b _ => pure s!"f {← term t} {← term b}"
    | .letE _ t v b _ => pure s!"d {← term t} {← term v} {← term b}"
    | .const n us => pure s!"c {nameText n} {us.map levelText}"
    | .sort u => pure s!"s {levelText u}"
    | .bvar i => pure s!"b {i}"
    | .lit (.natVal n) => pure s!"n {n}"
    | .lit (.strVal s) => pure s!"t {s.utf8ByteSize}:{s}"
    | .proj s i b => pure s!"p {nameText s} {i} {← term b}"
    | .fvar _ | .mvar _ => pure "?"
    | .mdata _ b => return ← term b
  put' e line
where put' (e : Expr) (line : String) : StateM Text Nat :=
  modifyGet fun s => (s.lines.size, { ids := s.ids.insert e s.lines.size, lines := s.lines.push line })

def constant (c : ConstantInfo) : StateM Text Unit := do
  let ns (l : List Name) := toString (l.map nameText)
  let t ← term c.type
  let line ← match c with
    | .axiomInfo v => pure s!"axiom {v.isUnsafe}"
    | .defnInfo v => pure s!"def {← term v.value} {v.safety == .safe}"
    | .thmInfo _ => pure "theorem"
    | .opaqueInfo v => pure s!"opaque {← term v.value} {v.isUnsafe}"
    | .quotInfo _ => pure "quot"
    | .inductInfo v => pure s!"inductive {v.numParams} {v.numIndices} {ns v.all} {ns v.ctors} {v.numNested} {v.isRec} {v.isUnsafe} {v.isReflexive}"
    | .ctorInfo v => pure s!"constructor {nameText v.induct} {v.cidx} {v.numParams} {v.numFields} {v.isUnsafe}"
    | .recInfo v => do
      let rs ← v.rules.mapM fun r => do pure s!"{nameText r.ctor} {r.nfields} {← term r.rhs}"
      pure s!"recursor {ns v.all} {v.numParams} {v.numIndices} {v.numMotives} {v.numMinors} {rs} {v.k} {v.isUnsafe}"
  modify fun s => { s with lines := s.lines.push s!"= {nameText c.name} {ns c.levelParams} {t} {line}" }

/-- Like `Gate.mentions`, without the proof of a theorem. -/
def meant : ConstantInfo → Array Name
  | .thmInfo v => v.type.getUsedConstants
  | c => mentions c

/-- `start` and everything its meaning depends on, without the constants of the base. The second part: names that do not exist. -/
def meaningOf (find : Name → Option ConstantInfo) (inBase : Name → Bool) (start : Name) : Array ConstantInfo × Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out := #[]
  let mut missing := #[]
  let mut todo := #[start]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if inBase n then continue
    let some c := find n | missing := missing.push n
    out := out.push c
    for m in meant c do unless seen.contains m do todo := todo.push m
  return (out, missing)

def meaningText (cs : Array ConstantInfo) : String :=
  let cs := (cs.map fun c => (nameText c.name, c)).qsort (·.1 < ·.1)
  let s := ((cs.forM fun x => constant x.2).run {}).2
  "\n".intercalate s.lines.toList

/-- What is accepted: the code, the features it asks for, the function. -/
structure Code where
  size : Nat
  bytes : Nat
  mask : Nat
  constants : Nat := 0

def statementName : Name := `Entry.ComputesArray
def checkName : Name := `Image.check

/-- SSE2, CMOV, POPCNT, AVX-512F, AVX-512DQ: bits 0 to 4. A mask with another bit could say that the code always declines. -/
def known : Nat := 31

/-- `want`: digest of the meaning of `ComputesArray`. `wantCheck`: digest of the meaning of the `Image.check` that this program runs.
`program`: the module of the program in the table. Without digests the constant must be one of the base, which the manifest fixes. -/
def computes (want wantCheck : Option String) (program : Name) (dir : System.FilePath) (base : Kernel.Environment) (u : User) (fn thm : Name) : G Code := do
  let some (.thmInfo t) := u.consts[thm]? | refuse "SHAPE" s!"{thm} is no theorem of the table"
  let .app (.app (.app (.app (.const s []) (.lit (.natVal size))) (.lit (.natVal bytes))) (.lit (.natVal mask))) (.const f []) := t.type
    | refuse "SHAPE" s!"{thm} is not of the form {statementName} size bytes mask f with raw literals and a constant f"
  unless s == statementName do refuse "SHAPE" s!"{thm} states {s}"
  unless f == fn do refuse "SHAPE" s!"{thm} is about {f}, not about {fn}"
  unless u.home[fn]? == some program do refuse "HOME" s!"{fn} is not a constant of {program}"
  unless 0 < size && size < 2 ^ 16 && bytes < 2 ^ (8 * size) do refuse "CODE" s!"{size} bytes do not hold the number"
  unless mask ||| known == known do refuse "MASK" s!"the code asks for features outside the table: {mask}"
  let inBase n := (base.find? n).isSome
  let mut constants := 0
  for (n, want) in [(statementName, want), (checkName, wantCheck)] do
    let some want := want | if inBase n then continue else refuse "MEANING" s!"{n} is not in the base"
    let (cs, missing) := meaningOf (u.consts[·]?) inBase n
    if let some m := missing[0]? then refuse "MEANING" s!"{n} needs {m}, which does not exist"
    if n == statementName then constants := cs.size
    let file := dir / s!"meaning-{n}.txt"
    IO.FS.writeFile file (meaningText cs)
    let got := (← digests #[file])[0]!
    unless got == want do refuse "MEANING" s!"{n}: {cs.size} constants with digest {got}, not {want}"
  return { size, bytes, mask, constants }

end LeanNative.Replace.ImageGate
