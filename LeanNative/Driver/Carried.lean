import Lean
import Std.Data.HashMap

/-! # Theorems of this library for the environment of a program

A program imports Lean's library, not this one. `carried% [thm, …]` is the text of the theorems with all that their proofs use besides
Lean's library, made when this library is built. `Carried.add` gives them to the kernel in the environment of the program, which
checks them there again. So nothing here is trusted: a wrong text is not a proof. There they have names that no source can write, so
the rest of the program can neither use them nor collide with them. -/

namespace LeanNative.Driver.Carried
open Lean Meta

/-- The name in the environment of a program for the declaration `n` of this library. -/
def here (n : Name) : Name := n.replacePrefix `LeanNative (.num `LeanNative 0)

/-- One line per distinct name, level or term, which refer to earlier lines of their kind by number. -/
structure Text where
  lines : Array String := #[]
  names : Std.HashMap Name Nat := {}
  levels : Std.HashMap Level Nat := {}
  terms : Std.HashMap Expr Nat := {}

abbrev Writer := StateM Text

/-- Numbers in a name set it apart from all names that a source can write. -/
def name (n : Name) : Writer Nat := do
  if let some i := (← get).names[n]? then return i
  let line ← match n with
    | .anonymous => pure "N"
    | .str p s => return ← put n s!"S {← name p} {s}"
    | .num p k => pure s!"I {← name p} {k}"
  put n line
where put (n : Name) (line : String) : Writer Nat :=
  modifyGet fun t => (t.names.size, { t with lines := t.lines.push line, names := t.names.insert n t.names.size })

def level (l : Level) : Writer Nat := do
  if let some i := (← get).levels[l]? then return i
  let line ← match l with
    | .zero => pure "z"
    | .succ a => pure s!"s {← level a}"
    | .max a b => pure s!"m {← level a} {← level b}"
    | .imax a b => pure s!"i {← level a} {← level b}"
    | .param n => pure s!"p {← name n}"
    | .mvar _ => pure "z"
  modifyGet fun t => (t.levels.size, { t with lines := t.lines.push line, levels := t.levels.insert l t.levels.size })

def kind : BinderInfo → Nat
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

def term (e : Expr) : Writer Nat := do
  if let some i := (← get).terms[e]? then return i
  let line ← match e with
    | .bvar i => pure s!"b {i}"
    | .sort l => pure s!"o {← level l}"
    | .const n us => pure (" ".intercalate (["c", toString (← name (here n))] ++ (← us.mapM level).map toString))
    | .app f a => pure s!"a {← term f} {← term a}"
    | .lam n t b i => pure s!"l {← name n} {← term t} {← term b} {kind i}"
    | .forallE n t b i => pure s!"f {← name n} {← term t} {← term b} {kind i}"
    | .letE n t v b _ => pure s!"e {← name n} {← term t} {← term v} {← term b}"
    | .lit (.natVal k) => pure s!"k {k}"
    | .lit (.strVal s) => pure s!"q {s}"
    | .proj n i b => pure s!"r {← name (here n)} {i} {← term b}"
    | .mdata _ b => return ← term b
    | .fvar _ | .mvar _ => pure "b 0"
  modifyGet fun t => (t.terms.size, { t with lines := t.lines.push line, terms := t.terms.insert e t.terms.size })

/-- The declarations that `n` rests on and that are not in Lean's library, first the ones that others need. -/
def closure (env : Environment) (n : Name) (fuel : Nat := 64) : StateM (Array ConstantInfo × NameSet) Unit := do
  let fuel + 1 := fuel | return
  if (← get).2.contains n || (env.getModuleIdxFor? n).any fun i => !(`LeanNative).isPrefixOf env.header.moduleNames[i.toNat]! then return
  modify fun (a, s) => (a, s.insert n)
  let some c := env.find? n | return
  let value := (c.value? (allowOpaque := true)).getD c.type
  for d in c.type.getUsedConstants ++ value.getUsedConstants do closure env d fuel
  modify fun (a, s) => (a.push c, s)

elab "carried% " "[" ids:ident,* "]" : term => do
  let env ← getEnv
  let roots ← ids.getElems.mapM fun i => Elab.realizeGlobalConstNoOverloadWithInfo i
  let ((), all, _) := (roots.forM (closure env ·)).run (#[], {})
  let write : Writer Unit := all.forM fun c => do
    let tag := if c matches .thmInfo _ then "T" else "D"
    let some v := c.value? (allowOpaque := true) | return
    let params ← c.levelParams.mapM name
    let line := " ".intercalate <| [tag] ++ ([← name (here c.name), ← term c.type, ← term v] ++ params).map toString
    modify fun t => { t with lines := t.lines.push line }
  return mkStrLit ("\n".intercalate (write.run {}).2.lines.toList)

/-- Give the declarations of `text` to the kernel, except those that are there. -/
def add (text : String) : CoreM Unit := do
  let mut names : Array Name := #[]
  let mut levels : Array Level := #[]
  let mut terms : Array Expr := #[]
  for line in text.splitOn "\n" do
    let tag :: parts := line.splitOn " " | throwError "empty line"
    let k := parts.map (·.toNat?.getD 0)
    let n (i : Nat) := names[k[i]!]!
    let l (i : Nat) := levels[k[i]!]!
    let e (i : Nat) := terms[k[i]!]!
    let info := match k[3]? with | some 1 => BinderInfo.implicit | some 2 => .strictImplicit | some 3 => .instImplicit | _ => .default
    match tag with
    | "N" => names := names.push .anonymous
    | "S" => names := names.push (.str (n 0) (" ".intercalate (parts.drop 1)))
    | "I" => names := names.push (.num (n 0) k[1]!)
    | "z" => levels := levels.push .zero
    | "s" => levels := levels.push (.succ (l 0))
    | "m" => levels := levels.push (.max (l 0) (l 1))
    | "i" => levels := levels.push (.imax (l 0) (l 1))
    | "p" => levels := levels.push (.param (n 0))
    | "b" => terms := terms.push (.bvar k[0]!)
    | "o" => terms := terms.push (.sort (l 0))
    | "c" => terms := terms.push (.const (n 0) ((k.drop 1).map (levels[·]!)))
    | "a" => terms := terms.push (.app (e 0) (e 1))
    | "l" => terms := terms.push (.lam (n 0) (e 1) (e 2) info)
    | "f" => terms := terms.push (.forallE (n 0) (e 1) (e 2) info)
    | "e" => terms := terms.push (.letE (n 0) (e 1) (e 2) (e 3) false)
    | "k" => terms := terms.push (.lit (.natVal k[0]!))
    | "q" => terms := terms.push (.lit (.strVal (" ".intercalate parts)))
    | "r" => terms := terms.push (.proj (n 0) k[1]! (e 2))
    | _ =>
      if (← getEnv).contains (n 0) then continue
      let c : ConstantVal := { name := n 0, levelParams := (k.drop 3).map (names[·]!), type := e 1 }
      addDecl <| if tag == "T" then .thmDecl { c with value := e 2 } else .defnDecl { c with value := e 2, hints := .abbrev, safety := .safe }

/-- Compile the carried runtime definition `here root` (and any carried non-`Prop` helpers it calls, bottom-up) with `@[inline]`
    so higher-order combinators specialize into monomorphic loops without compiling unused proof definitions. -/
def compileInline (root : Name) : CoreM Unit := do
  let rec go (g : Name) : Nat → CoreM Unit
    | 0 => return
    | fuel + 1 => do
      unless (Name.num `LeanNative 0).isPrefixOf g do return
      if (Compiler.getInlineAttribute? (← getEnv) g).isSome then return
      let some (.defnInfo info) := (← getEnv).find? g | return
      if ← Meta.MetaM.run' (Meta.isProp info.type) then return
      for dep in info.value.getUsedConstants do
        if dep != g then go dep fuel
      if (Compiler.getInlineAttribute? (← getEnv) g).isNone then
        setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) g .inline))
        compileDecls #[g]
  go (here root) 32

/-- Compile `g` as a function that is never part of a caller, which could have a `let` for what the loop reads. -/
def compileApart (g : Name) : CoreM Unit := do
  setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) g .noinline))
  Compiler.nospecializeAttr.setTag g
  compileDecls #[g]

end LeanNative.Driver.Carried
