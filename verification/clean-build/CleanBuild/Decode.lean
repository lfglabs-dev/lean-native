import Lean

/-! `Main.olean` read as bytes. Lean maps the file into memory and takes it for objects of its own: a forged pointer, or a closure in it,
could then make the process run anything. Here each object is looked up by its address in the file, its kind and its number of fields are
compared with what the type asks for, and names, levels, terms and constants are built with their ordinary constructors.

The layout is that of Lean 4.37.1 on 64 bits, little endian (`lean.h`, format 4). `check-decode` compares this reader with Lean's own on
the files of the toolchain. An object may only refer to objects before it, as Lean writes them, so there is no cycle. -/

namespace CleanBuild.Decode
open Lean

structure File where
  bytes : ByteArray
  base : Nat

structure Memo where
  names : Std.HashMap Nat Name := {}
  levels : Std.HashMap Nat Level := {}
  exprs : Std.HashMap Nat Expr := {}

abbrev D := ReaderT File (EStateM String Memo)

/-- A field: a small number, or the place of an object in the file. -/
inductive Obj where
  | small (n : Nat)
  | at (off : Nat)
  deriving Inhabited, BEq

/-- Deeper terms could overflow the stack. -/
def maxDepth : Nat := 4000

def u8 (off : Nat) : D Nat := do
  match (← read).bytes[off]? with
  | some b => return b.toNat
  | none => throw "past the end of the file"

def word (off : Nat) : D UInt64 := do
  let b := (← read).bytes
  if h : off + 8 ≤ b.size then
    return b[off].toUInt64 ||| b[off+1].toUInt64 <<< 8 ||| b[off+2].toUInt64 <<< 16 ||| b[off+3].toUInt64 <<< 24 |||
      b[off+4].toUInt64 <<< 32 ||| b[off+5].toUInt64 <<< 40 ||| b[off+6].toUInt64 <<< 48 ||| b[off+7].toUInt64 <<< 56
  else throw "past the end of the file"

/-- The word at `off`, as a field of an object at `parent`. -/
def ref (parent off : Nat) : D Obj := do
  let w ← word off
  if w &&& 1 == 1 then return .small (w >>> 1).toNat
  let base := (← read).base
  let w := w.toNat
  unless w ≥ base + 104 && w % 8 == 0 && w - base < parent do throw "a pointer to nowhere"
  return .at (w - base)

/-- Tag, number of fields. -/
def head (off : Nat) : D (Nat × Nat) := return (← u8 (off + 7), ← u8 (off + 6))

/-- The fields of a constructor with number `tag`, `n` fields and `scalars` bytes behind them. -/
def ctor (o : Obj) (tag n : Nat) (scalars : Nat := 0) : D (Array Obj) := do
  let .at off := o | throw "a constructor was expected"
  let (t, k) ← head off
  unless t == tag && k == n do throw s!"constructor {tag} with {n} fields was expected, found {t} with {k}"
  unless off + 8 + 8 * n + scalars ≤ (← read).bytes.size do throw "past the end of the file"
  (Array.range n).mapM fun i => ref off (off + 8 + 8 * i)

def tagOf : Obj → D Nat
  | .small n => return n
  | .at off => return (← head off).1

/-- A byte behind `n` fields. -/
def byte (o : Obj) (n : Nat) (i : Nat := 0) : D Nat := do
  let .at off := o | throw "a constructor was expected"
  u8 (off + 8 + 8 * n + i)

def flag (o : Obj) (n : Nat) (i : Nat := 0) : D Bool := do
  match ← byte o n i with
  | 0 => return false
  | 1 => return true
  | _ => throw "no truth value"

def nat (o : Obj) : D Nat := do
  match o with
  | .small n => return n
  | .at off =>
    -- a number of GMP: allocated and used limbs, the address of the limbs
    unless (← head off).1 == 250 do throw "a number was expected"
    let used := (← word (off + 8)).toNat >>> 32
    let base := (← read).base
    let p := (← word (off + 16)).toNat
    unless 0 < used && used < 2 ^ 20 && p ≥ base + 104 && p % 8 == 0 do throw "no natural number"
    let mut n := 0
    for i in [0:used] do n := n <<< 64 ||| (← word (p - base + 8 * (used - 1 - i))).toNat
    return n

def string (o : Obj) : D String := do
  let .at off := o | throw "a string was expected"
  unless (← head off).1 == 249 do throw "a string was expected"
  let size := (← word (off + 8)).toNat
  let b := (← read).bytes
  unless 0 < size && off + 32 + size ≤ b.size do throw "past the end of the file"
  match String.fromUTF8? (b.extract (off + 32) (off + 31 + size)) with
  | some s => return s
  | none => throw "a string is not UTF-8"

def array (o : Obj) : D (Array Obj) := do
  let .at off := o | throw "an array was expected"
  unless (← head off).1 == 246 do throw "an array was expected"
  let size := (← word (off + 8)).toNat
  unless off + 24 + 8 * size ≤ (← read).bytes.size do throw "past the end of the file"
  (Array.range size).mapM fun i => ref off (off + 24 + 8 * i)

def list (o : Obj) : D (List Obj) := do
  let mut out := #[]
  let mut o := o
  repeat
    if let .small n := o then
      unless n == 0 do throw "a list was expected"
      break
    let xs ← ctor o 1 2
    out := out.push xs[0]!
    o := xs[1]!
  return out.toList

def option (o : Obj) : D (Option Obj) := do
  match o with
  | .small 0 => return none
  | _ => return (← ctor o 1 1)[0]?

partial def name (o : Obj) (depth : Nat := 0) : D Name := do
  match o with
  | .small 0 => return .anonymous
  | .small _ => throw "a name was expected"
  | .at off =>
    if let some n := (← get).names[off]? then return n
    if depth > maxDepth then throw "a name is too deep"
    let t ← tagOf o
    let xs ← ctor o t 2
    let p ← name xs[0]! (depth + 1)
    let n ← match t with
      | 1 => return .str p (← string xs[1]!)
      | 2 => return .num p (← nat xs[1]!)
      | _ => throw "a name was expected"
    modify fun m => { m with names := m.names.insert off n }
    return n

partial def level (o : Obj) (depth : Nat := 0) : D Level := do
  let .at off := o | match o with
    | .small 0 => return .zero
    | _ => throw "a level was expected"
  if let some u := (← get).levels[off]? then return u
  if depth > maxDepth then throw "a level is too deep"
  let sub (o : Obj) := level o (depth + 1)
  let u : Level ← match ← tagOf o with
    | 1 => do let xs ← ctor o 1 1 8; pure (.succ (← sub xs[0]!))
    | 2 => do let xs ← ctor o 2 2 8; pure (.max (← sub xs[0]!) (← sub xs[1]!))
    | 3 => do let xs ← ctor o 3 2 8; pure (.imax (← sub xs[0]!) (← sub xs[1]!))
    | 4 => do let xs ← ctor o 4 1 8; pure (.param (← name xs[0]!))
    | _ => throw "a level was expected"
  modify fun m => { m with levels := m.levels.insert off u }
  return u

/-- The remarks that a term can carry. Of a piece of syntax only the key is kept, with an empty piece for its value: elaborators leave it for
their messages (`_recApp`, `_patWithRef`). Lean's compiler asks for one remark only, `borrowed`: that it is the only entry of its remark
and that its value is `true` (`isMarkedBorrowed`, `annotation?`). So the number of entries has to be right, and it is. An integer is
refused, no file of the toolchain has one; so is a key that occurs twice, which Lean never writes. -/
def remarks (o : Obj) : D MData := do
  let mut out : MData := {}
  for e in ← list o do
    let kv ← ctor e 0 2
    let k ← name kv[0]!
    if out.contains k then throw s!"two remarks {k} at one place"
    let v := kv[1]!
    let value : DataValue ← match ← tagOf v with
      | 0 => pure (.ofString (← string (← ctor v 0 1)[0]!))
      | 1 => pure (.ofBool (← flag v 0))
      | 2 => pure (.ofName (← name (← ctor v 2 1)[0]!))
      | 3 => pure (.ofNat (← nat (← ctor v 3 1)[0]!))
      | 5 => pure (.ofSyntax .missing)
      | _ => throw s!"the remark {k} has a value of a kind that is not read"
    out := out.insert k value
  return out

partial def expr (o : Obj) (depth : Nat := 0) : D Expr := do
  let .at off := o | throw "a term was expected"
  if let some e := (← get).exprs[off]? then return e
  if depth > maxDepth then throw "a term is too deep"
  let sub (o : Obj) := expr o (depth + 1)
  let binder (n : Nat) : D BinderInfo := do
    match ← byte o n 8 with
    | 0 => return .default
    | 1 => return .implicit
    | 2 => return .strictImplicit
    | 3 => return .instImplicit
    | _ => throw "no binder"
  let e : Expr ← match ← tagOf o with
    | 0 => do
      let i ← nat (← ctor o 0 1 8)[0]!
      -- from here on the constructor itself would panic
      if i ≥ 2 ^ 20 - 2 then throw "bound variable index too big"
      pure (.bvar i)
    | 3 => do pure (.sort (← level (← ctor o 3 1 8)[0]!))
    | 4 => do let xs ← ctor o 4 2 8; pure (.const (← name xs[0]!) (← (← list xs[1]!).mapM fun u => level u))
    | 5 => do let xs ← ctor o 5 2 8; pure (.app (← sub xs[0]!) (← sub xs[1]!))
    | 6 => do let xs ← ctor o 6 3 9; pure (.lam (← name xs[0]!) (← sub xs[1]!) (← sub xs[2]!) (← binder 3))
    | 7 => do let xs ← ctor o 7 3 9; pure (.forallE (← name xs[0]!) (← sub xs[1]!) (← sub xs[2]!) (← binder 3))
    | 8 => do let xs ← ctor o 8 4 9; pure (.letE (← name xs[0]!) (← sub xs[1]!) (← sub xs[2]!) (← sub xs[3]!) (← flag o 4 8))
    | 9 => do
      let l := (← ctor o 9 1 8)[0]!
      match ← tagOf l with
      | 0 => pure (.lit (.natVal (← nat (← ctor l 0 1)[0]!)))
      | _ => pure (.lit (.strVal (← string (← ctor l 1 1)[0]!)))
    | 10 => do let xs ← ctor o 10 2 8; pure (.mdata (← remarks xs[0]!) (← sub xs[1]!))
    | 11 => do let xs ← ctor o 11 3 8; pure (.proj (← name xs[0]!) (← nat xs[1]!) (← sub xs[2]!))
    | t => throw s!"a closed term was expected, found kind {t}"
  modify fun m => { m with exprs := m.exprs.insert off e }
  return e

def names (o : Obj) : D (List Name) := do (← list o).mapM fun n => name n

def constant (o : Obj) : D ConstantInfo := do
  let t ← tagOf o
  let v := (← ctor o t 1)[0]!
  let cv (o : Obj) : D ConstantVal := do
    let xs ← ctor o 0 3
    return { name := ← name xs[0]!, levelParams := ← names xs[1]!, type := ← expr xs[2]! }
  match t with
  | 0 => let xs ← ctor v 0 1 1; return .axiomInfo { ← cv xs[0]! with isUnsafe := ← flag v 1 }
  | 1 =>
    let xs ← ctor v 0 4 1
    let hints ← match xs[2]! with
      | .small 0 => pure .opaque
      | .small 1 => pure .abbrev
      | h => do
        discard <| ctor h 2 0 4
        let mut n := 0
        for i in [0:4] do n := n <<< 8 ||| (← byte h 0 (3 - i))
        pure (.regular n.toUInt32)
    let safety ← match ← byte v 4 with
      | 0 => pure .unsafe
      | 1 => pure .safe
      | 2 => pure .partial
      | _ => throw "no safety"
    return .defnInfo { ← cv xs[0]! with value := ← expr xs[1]!, hints, safety, all := ← names xs[3]! }
  | 2 => let xs ← ctor v 0 3; return .thmInfo { ← cv xs[0]! with value := ← expr xs[1]!, all := ← names xs[2]! }
  | 3 => let xs ← ctor v 0 3 1; return .opaqueInfo { ← cv xs[0]! with value := ← expr xs[1]!, all := ← names xs[2]!, isUnsafe := ← flag v 3 }
  | 4 => throw "a quotient constant"
  | 5 =>
    let xs ← ctor v 0 6 3
    return .inductInfo { ← cv xs[0]! with
      numParams := ← nat xs[1]!, numIndices := ← nat xs[2]!, all := ← names xs[3]!, ctors := ← names xs[4]!, numNested := ← nat xs[5]!
      isRec := ← flag v 6, isUnsafe := ← flag v 6 1, isReflexive := ← flag v 6 2 }
  | 6 =>
    let xs ← ctor v 0 5 1
    return .ctorInfo { ← cv xs[0]! with
      induct := ← name xs[1]!, cidx := ← nat xs[2]!, numParams := ← nat xs[3]!, numFields := ← nat xs[4]!, isUnsafe := ← flag v 5 }
  | 7 =>
    let xs ← ctor v 0 7 2
    let rules ← (← list xs[6]!).mapM fun r => do
      let r ← ctor r 0 3
      return { ctor := ← name r[0]!, nfields := ← nat r[1]!, rhs := ← expr r[2]! : RecursorRule }
    return .recInfo { ← cv xs[0]! with
      all := ← names xs[1]!, numParams := ← nat xs[2]!, numIndices := ← nat xs[3]!, numMotives := ← nat xs[4]!, numMinors := ← nat xs[5]!
      rules, k := ← flag v 7, isUnsafe := ← flag v 7 1 }
  | _ => throw "a constant was expected"

/-- `o` is the tree `t`. -/
partial def isTree (o : Obj) (t : ConstTrie Obj) : D Bool := do
  let all (o : Obj) (ts : Array (ConstTrie Obj)) : D Bool := do
    let os ← array o
    return os.size == ts.size && (← (os.zip ts).allM fun (o, t) => isTree o t)
  match t with
  | .leaf k v => let xs ← ctor o 0 2; return (← name xs[0]!) == k && xs[1]! == v
  | .inner k ts => let xs ← ctor o 1 2; return (← name xs[0]!) == k && (← all xs[1]! ts)
  | .node k v ts => let xs ← ctor o 2 3; return (← name xs[0]!) == k && xs[1]! == v && (← all xs[2]! ts)

structure Module where
  isModule : Bool
  imports : Array Import
  constants : Array ConstantInfo
  /-- the entries stay as they are until somebody asks for them with a type -/
  entries : Array (Name × Array Obj)

def module (bytes : ByteArray) : Except String (File × Module × Memo) := do
  unless bytes.size ≥ 104 && bytes.extract 0 5 == "olean".toUTF8 && bytes[5]! == 4 do throw "no .olean file of format 4"
  let start : File := { bytes, base := 0 }
  let run {α : Type} (f : File) (m : Memo) (x : D α) : Except String (α × Memo) := match (x.run f).run m with
    | .ok a m => .ok (a, m)
    | .error e _ => .error e
  let ((base, size), _) ← run start {} (return ((← word 80).toNat, (← word 88).toNat))
  unless size + 104 == bytes.size do throw "the size in the header is wrong"
  let f := { start with base }
  let (m, memo) ← run f {} do
    let top ← ref bytes.size 96
    let xs ← ctor top 0 7 1
    let imports ← (← array xs[0]!).mapM fun i => do
      let ys ← ctor i 0 1 3
      return { module := ← name ys[0]!, importAll := ← flag i 1, isExported := ← flag i 1 1, isMeta := ← flag i 1 2 : Import }
    let entries ← (← array xs[4]!).mapM fun e => do
      let ys ← ctor e 0 2
      return (← name ys[0]!, ← array ys[1]!)
    let places ← array xs[2]!
    let constants ← places.mapM constant
    -- Lean's import does not read the names from the constants but from these four. Here nothing uses them. That each tree is the one of the list beside it, and the first list the one of
    -- the constants, is compared, so that another reader sees the same constants. `extra`, the names that only the compiler knows, is compared with nothing else: a name of `Init` or one
    -- that exists nowhere is accepted. Lean's import answers the first with the module of `Init`, and the second with `Main`: who imports the file must not ask it
    let given ← (← array xs[1]!).mapM (name ·)
    let extra ← (← array xs[3]!).mapM (name ·)
    unless given == constants.map (·.name) do throw "the names of the constants are others than those of the list beside them"
    for (tree, names, values) in [(xs[5]!, given, places), (xs[6]!, extra, extra.map fun _ => .small 0)] do
      let some tree ← option tree | throw "no tree of names"
      unless ← isTree tree (.ofArrays names values) do throw "a tree of names is not the one of the list beside it"
    return { isModule := ← flag top 7, imports, constants, entries : Module }
  return (f, m, memo)

end CleanBuild.Decode
