import Lean.Replay
import Lean.Compiler.CSimpAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.ExportAttr
import Lean.Compiler.ExternAttr
import LeanNative.Driver.BuildExe
import LeanNative.Driver.ParRecognise
import LeanNative.Transform.Replace.Decode
import LeanNative.Transform.Replace.Install

/-! # The replacement gate

The checks that the replacement of a function `f` by a kernel relies on. TRUSTED.md, "Replacement of functions", states them.
1. `accept`: the theorem `f = K.denote k` holds for the function in a hashed `.olean`. Contract: `CONTRACT.md` of the gate
   with its amendments A1 to A8. The order of the checks is the order of the sections; the first defect in that order is
   reported. Trusted with it: `Decode.lean`, the Lean kernel and runtime, `/usr/bin/sha256sum`, the manifest
   (`KernelBase`), and that nobody else writes in the gate's private directory (A3.1).
2. The last section, about the program that is built: `loudCall?` and `followsStock` run in `build-exe`
   (`KernelOffer.lean`), `programRefusal`, `closedRefusal` and `textRefusal` in `kernel-install` (`KernelRoute.lean`). -/

namespace LeanNative.Replace.Gate

open Lean

/-- Why the gate stops. -/
inductive Stop where
  | refused (code detail : String)
  | usage (msg : String)

variable {α : Type}

abbrev G := ExceptT Stop IO

def refuse {α : Type} (code detail : String) : G α := throw (.refused code detail)
def usage {α : Type} (msg : String) : G α := throw (.usage msg)

/-- An internal failure: exit 3, never a refusal. -/
def internal {α : Type} (msg : String) : G α := liftM (throw (IO.userError msg) : IO α)

/-- An `IO` error inside `act` is a refusal with this code. -/
def guardIO (code : String) (act : IO α) : G α := do
  match ← (act.toBaseIO : BaseIO _) with
  | .ok a => return a
  | .error e => refuse code (toString e)

/-- White space, control characters and the Unicode line separators. -/
def isBreak (c : Char) : Bool :=
  c.isWhitespace || c.val < 32 || (127 ≤ c.val && c.val < 160) || c.val == 0x2028 || c.val == 0x2029

/-- One line, single spaces. -/
def oneLine (s : String) : String :=
  " ".intercalate ((s.split isBreak).toList.map (·.copy) |>.filter (· ≠ ""))

/-! ## Input -/

structure Args where
  toolchain : System.FilePath
  lib : System.FilePath
  manifest : System.FilePath
  table : System.FilePath
  fn : String
  thm : String

/-- A constant name as written on the command line. -/
def constName (flag s : String) : G Name := do
  let n := s.toName
  if n.isAnonymous || s.any isBreak then usage s!"{flag}: {s} is no name"
  return n

def isDigest (s : String) : Bool :=
  s.length == 64 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- Non-empty lines, split at tabs into exactly three fields. -/
def readTsv (what : String) (p : System.FilePath) : G (Array (String × String × String)) := do
  let text ← match ← (IO.FS.readFile p).toBaseIO with
    | .ok t => pure t
    | .error e => usage s!"{what}: {e}"
  let mut out := #[]
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    match line.splitOn "\t" with
    | [a, b, c] => out := out.push (a, b, c)
    | _ => usage s!"{what}: not three fields: {line}"
  return out

/-! ## Digests -/

/-- `/usr/bin/sha256sum` by absolute path with an empty environment (A1.8), many files per process. -/
def digests (files : Array System.FilePath) : IO (Array String) := do
  let size := 512
  let mut tasks := #[]
  for i in [0:(files.size + size - 1) / size] do
    let part := (files.extract (i * size) ((i + 1) * size)).map toString
    tasks := tasks.push (← IO.asTask do
      let out ← IO.Process.output { cmd := "/usr/bin/sha256sum", args := #["--"] ++ part, inheritEnv := false }
      if out.exitCode != 0 then throw <| .userError s!"sha256sum: {out.stderr}"
      -- A leading backslash marks an escaped file name.
      let ds := ((out.stdout.splitOn "\n").filter (· ≠ "")).toArray.map fun l =>
        ((if l.startsWith "\\" then (l.drop 1).copy else l).take 64).copy
      unless ds.size == part.size && ds.all isDigest do throw <| .userError "sha256sum: unexpected output"
      return ds)
  let mut out := #[]
  for t in tasks do out := out ++ (← IO.ofExcept t.get)
  return out

/-! ## Rebuild (A1.1)

An `.olean` carries words that Lean computed when it was written: hashes, flags, string lengths. They are
not to be trusted, so names, levels and terms are built again through their ordinary constructors.
All traversals keep their own stack, so a deep term cannot overflow the interpreter's.
The memo tables are keyed by address; this is sound because module data is never unmapped. -/

structure Memo where
  names : Std.HashMap USize Name := {}
  levels : Std.HashMap USize Level := {}
  exprs : Std.HashMap USize Expr := {}

abbrev R := EStateM String Memo

@[noinline] def addN (a b : Nat) : Nat := a + b
@[noinline] def subN (a b : Nat) : Nat := a - b
/-- The same number, normalized by the runtime (a small number stored as a big one is different to `==`). -/
def reNat (n : Nat) : Nat := subN (addN n 1) 1

/-- The same bytes, length counted again. -/
def reString (s : String) : R String :=
  match String.fromUTF8? s.toUTF8 with
  | some s => return s
  | none => throw "a string is not UTF-8"

unsafe def reName (n : Name) : R Name := do
  let mut chain := #[]
  let mut cur := n
  let mut out := Name.anonymous
  repeat
    if let some r := (← get).names[ptrAddrUnsafe cur]? then out := r; break
    match cur with
    | .anonymous => break
    | .str p _ | .num p _ => chain := chain.push cur; cur := p
  for c in chain.reverse do
    out ← match c with
      | .str _ s => pure (.str out (← reString s))
      | .num _ i => pure (.num out (reNat i))
      | .anonymous => pure out
    modify fun m => { m with names := m.names.insert (ptrAddrUnsafe c) out }
  return out

unsafe def reLevel (root : Level) : R Level := do
  let mut todo := #[root]
  while h : todo.size > 0 do
    let u := todo.back
    let known := (← get).levels
    if known.contains (ptrAddrUnsafe u) then todo := todo.pop; continue
    let get? (x : Level) := known[ptrAddrUnsafe x]?
    let mut r : Option Level := none
    match u with
    | .zero => r := some .zero
    | .param n => r := some (.param (← reName n))
    | .mvar i => r := some (.mvar ⟨← reName i.name⟩)
    | .succ a => match get? a with
      | some a => r := some (.succ a)
      | none => todo := todo.push a
    | .max a b => match get? a, get? b with
      | some a, some b => r := some (.max a b)
      | _, _ => todo := (todo.push b).push a
    | .imax a b => match get? a, get? b with
      | some a, some b => r := some (.imax a b)
      | _, _ => todo := (todo.push b).push a
    if let some new := r then
      -- One more would make the constructor itself panic.
      if new.depth ≥ 2 ^ 24 - 2 then throw "universe level too deep"
      modify fun m => { m with levels := m.levels.insert (ptrAddrUnsafe u) new }
      todo := todo.pop
  match (← get).levels[ptrAddrUnsafe root]? with
  | some r => return r
  | none => throw "level not rebuilt"

unsafe def reExpr (root : Expr) : R Expr := do
  let mut todo := #[root]
  while h : todo.size > 0 do
    let e := todo.back
    let known := (← get).exprs
    if known.contains (ptrAddrUnsafe e) then todo := todo.pop; continue
    let get? (x : Expr) := known[ptrAddrUnsafe x]?
    let mut r : Option Expr := none
    match e with
    | .bvar i =>
        -- From here on the constructor itself would panic.
        if i ≥ 2 ^ 20 - 2 then throw "bound variable index too big"
        r := some (.bvar (reNat i))
    | .fvar i => r := some (.fvar ⟨← reName i.name⟩)
    | .mvar i => r := some (.mvar ⟨← reName i.name⟩)
    | .sort u => r := some (.sort (← reLevel u))
    | .const n us => r := some (.const (← reName n) (← us.mapM fun u => reLevel u))
    | .lit (.natVal n) => r := some (.lit (.natVal (reNat n)))
    | .lit (.strVal s) => r := some (.lit (.strVal (← reString s)))
    | .app f a => match get? f, get? a with
      | some f, some a => r := some (.app f a)
      | _, _ => todo := (todo.push a).push f
    | .lam n t b i => match get? t, get? b with
      | some t, some b => r := some (.lam (← reName n) t b i)
      | _, _ => todo := (todo.push b).push t
    | .forallE n t b i => match get? t, get? b with
      | some t, some b => r := some (.forallE (← reName n) t b i)
      | _, _ => todo := (todo.push b).push t
    | .letE n t v b d => match get? t, get? v, get? b with
      | some t, some v, some b => r := some (.letE (← reName n) t v b d)
      | _, _, _ => todo := ((todo.push b).push v).push t
    -- The content stays as it is (A6.5): only the comparison after the replay reads it.
    | .mdata d b => match get? b with
      | some b => r := some (.mdata d b)
      | none => todo := todo.push b
    | .proj s i b => match get? b with
      | some b => r := some (.proj (← reName s) (reNat i) b)
      | none => todo := todo.push b
    if let some new := r then
      modify fun m => { m with exprs := m.exprs.insert (ptrAddrUnsafe e) new }
      todo := todo.pop
  match (← get).exprs[ptrAddrUnsafe root]? with
  | some r => return r
  | none => throw "term not rebuilt"

unsafe def reConst (c : ConstantInfo) : R ConstantInfo := do
  let names (ns : List Name) : R (List Name) := ns.mapM fun n => reName n
  let cv (v : ConstantVal) : R ConstantVal :=
    return { name := ← reName v.name, levelParams := ← names v.levelParams, type := ← reExpr v.type }
  match c with
  | .axiomInfo v => return .axiomInfo { v with toConstantVal := ← cv v.toConstantVal }
  | .defnInfo v => return .defnInfo { v with
      toConstantVal := ← cv v.toConstantVal, value := ← reExpr v.value, all := ← names v.all }
  | .thmInfo v => return .thmInfo { v with
      toConstantVal := ← cv v.toConstantVal, value := ← reExpr v.value, all := ← names v.all }
  | .opaqueInfo v => return .opaqueInfo { v with
      toConstantVal := ← cv v.toConstantVal, value := ← reExpr v.value, all := ← names v.all }
  | .quotInfo v => return .quotInfo { v with toConstantVal := ← cv v.toConstantVal }
  | .inductInfo v => return .inductInfo { v with
      toConstantVal := ← cv v.toConstantVal, numParams := reNat v.numParams, numIndices := reNat v.numIndices
      all := ← names v.all, ctors := ← names v.ctors, numNested := reNat v.numNested }
  | .ctorInfo v => return .ctorInfo { v with
      toConstantVal := ← cv v.toConstantVal, induct := ← reName v.induct, cidx := reNat v.cidx
      numParams := reNat v.numParams, numFields := reNat v.numFields }
  | .recInfo v => return .recInfo { v with
      toConstantVal := ← cv v.toConstantVal, all := ← names v.all, numParams := reNat v.numParams
      numIndices := reNat v.numIndices, numMotives := reNat v.numMotives, numMinors := reNat v.numMinors
      rules := ← v.rules.mapM fun r =>
        return { ctor := ← reName r.ctor, nfields := reNat r.nfields, rhs := ← reExpr r.rhs } }

/-- Runs a rebuild and keeps the memo; a value that cannot be rebuilt is refused with `code`. -/
def rebuild (code what : String) (memo : IO.Ref Memo) (x : R α) : G α := do
  -- Taken out of the reference, so that the tables are updated in place.
  match x.run (← memo.swap {}) with
  | .ok a m => memo.set m; return a
  | .error e _ => refuse code s!"{what}: {e}"

/-! ## Step 1: table -/

def kernelMod : Name := `LeanNative.Transform.Replace.Kernel

/-- A user module as the table names it, its bytes copied to a private file. -/
structure Entry where
  mod : Name
  path : System.FilePath
  copy : System.FilePath

structure UserModule where
  mod : Name
  imports : Array Name
  data : ModuleData

/-- Path components of a module name. A dot inside `«»` does not separate and a blank is allowed there (A6.3);
the quotes are dropped. -/
def moduleName (s : String) : Option Name := Id.run do
  let mut n := Name.anonymous
  let mut unclosed : Option String := none
  for piece in s.splitOn "." do
    let c := unclosed.elim piece (· ++ "." ++ piece)
    if c.startsWith "«" && !c.endsWith "»" then
      unclosed := some c
      continue
    unclosed := none
    let quoted := c.startsWith "«"
    let c := if quoted then ((c.drop 1).dropEnd 1).copy else c
    if c.isEmpty || c.any (fun x => x == '/' || x == '«' || x == '»' || (!quoted && x.isWhitespace)) then return none
    n := .str n c
  return if unclosed.isSome then none else some n

/-- The module name hash in the base address of an `.olean` (A2, T-A3): finds mix-ups, protects nothing. -/
def baseAddr (n : Name) : UInt64 := (n.hash % 0x7f0000000000) &&& ~~~0xffff

def partSuffixes : List String := [".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"]

/-- The directory has an entry with this name; a link counts whether or not its target exists (A6.6). "Too long"
(`ENAMETOOLONG`, 36 on Linux) can mean the name, which then cannot exist (A7.5), or the whole path, which says nothing;
the list of the directory decides. Any other failure counts as an entry. -/
def isEntry (p : System.FilePath) : IO Bool := do
  match ← p.symlinkMetadata.toBaseIO with
  | .error (.noFileOrDirectory ..) => return false
  | .error (.invalidArgument _ 36 _) =>
    let some dir := p.parent | return true
    match ← dir.readDir.toBaseIO with
    | .ok es => return es.any fun e => some e.fileName == p.fileName
    | .error _ => return true
  | _ => return true

/-- Depth-first search for an import cycle among the user modules. -/
partial def findCycle (mods : Std.HashMap Name (Array Name)) : Option Name :=
  let rec visit (n : Name) : StateM (NameSet × NameSet) (Option Name) := do
    let (opened, done) ← get
    if done.contains n then return none
    if opened.contains n then return some n
    let some is := mods[n]? | return none
    modify fun (o, d) => (o.insert n, d)
    for i in is do
      if let some c ← visit i then return some c
    modify fun (o, d) => (o, d.insert n)
    return none
  (do for (n, _) in mods do
        if let some c ← visit n then return some c
      return none : StateM (NameSet × NameSet) (Option Name)).run' ({}, {})

/-- The same name, with the same stored hash at every prefix; `==` alone does not look at those of the prefixes. -/
def sameName : Name → Name → Bool
  | .anonymous, .anonymous => true
  | a@(.str p s), b@(.str q t) => a.hash == b.hash && s == t && sameName p q
  | a@(.num p i), b@(.num q j) => a.hash == b.hash && i == j && sameName p q
  | _, _ => false

/-- The same tree: shape, keys, and `same` values at each key. The recursion follows `a`, which the gate built. -/
partial def sameTree (same : α → α → Bool) (a b : ConstTrie α) : Bool :=
  sameName a.key b.key && a.children.size == b.children.size &&
  (match a, b with
    | .leaf _ x, .leaf _ y | .node _ x _, .node _ y _ => same x y
    | .inner .., .inner .. => true
    | _, _ => false) &&
  (a.children.zip b.children).all fun (x, y) => sameTree same x y

unsafe def loadTable (memo : IO.Ref Memo) (table : System.FilePath) (isBase : Name → Bool)
    (dir : System.FilePath) : G (Array UserModule) := do
  let rows ← readTsv "table" table
  for (_, p, d) in rows do
    unless (p : System.FilePath).isAbsolute do usage s!"table: path is not absolute: {p}"
    unless isDigest d.toLower do usage s!"table: no sha256: {d}"
  -- Each path is read once (A6.7). What is hashed and loaded below is the private copy.
  let mut copies := #[]
  let mut firstRead : Std.HashMap String System.FilePath := {}
  for (m, p, _) in rows, i in [0:rows.size] do
    let copy := dir / s!"{i}.olean"
    match ← (IO.FS.readBinFile (firstRead.getD p p)).toBaseIO with
    | .ok b => IO.FS.writeBinFile copy b
    | .error e => refuse "DIGEST" s!"{m}: {e}"
    firstRead := firstRead.insertIfNew p copy
    copies := copies.push copy
  for (m, _, want) in rows, got in ← digests copies do
    unless got == want.toLower do refuse "DIGEST" s!"{m}: table says {want}, file has {got}"
  let mut entries : Array Entry := #[]
  let mut seen : NameSet := {}
  for (m, p, _) in rows, copy in copies do
    let some mod := moduleName m | refuse "MODNAME" s!"{m} is no module name"
    if [`Init, `Std, `Lean, `LeanNative].contains mod.getRoot then refuse "MODNAME" s!"{m} is a reserved name"
    if seen.contains mod then refuse "MODNAME" s!"{m} is listed twice"
    seen := seen.insert mod
    entries := entries.push { mod, path := p, copy }
  for e in entries do
    -- A5.1: the file name comes from the module name, so the other parts are looked for under the right stem.
    let .str _ last := e.mod | refuse "MODNAME" s!"{e.mod} is no module name"
    unless partSuffixes.any fun s => e.path.fileName == some (last ++ s) do
      refuse "PARTS" s!"{e.mod}: {e.path} is not named like a part of this module"
    for s in partSuffixes do
      -- By name, not by path: `withFileName` can write the same path with another number of `/`.
      if e.path.fileName == some (last ++ s) then continue
      let part := e.path.withFileName (last ++ s)
      if ← isEntry part then refuse "PARTS" s!"{e.mod}: {part} lies beside the file"
  -- `isModule` of every module comes before any `IMPORT`, so failures to load wait.
  let mut loaded : Array (Entry × Except String (ModuleData × UInt64)) := #[]
  for e in entries do
    let b ← IO.FS.readBinFile e.copy
    if b.size < 88 || b.extract 0 5 != "olean".toUTF8 then
      loaded := loaded.push (e, .error "not an .olean file")
      continue
    -- Little endian, bytes 80 to 87.
    let mut addr : UInt64 := 0
    for i in [0:8] do
      let some byte := b[87 - i]? | internal s!"{e.mod}: the header is too short"
      addr := addr <<< 8 ||| byte.toUInt64
    match ← (readModuleData e.copy).toBaseIO with
    | .ok (d, _) => loaded := loaded.push (e, .ok (d, addr))
    | .error x => loaded := loaded.push (e, .error (toString x))
  for (e, r) in loaded do
    if let .ok (d, _) := r then
      if d.isModule then refuse "PARTS" s!"{e.mod} takes part in the module system"
  let mut mods := #[]
  for (e, r) in loaded do
    match r with
    | .error x => refuse "IMPORT" s!"{e.mod}: {x}"
    | .ok (data, addr) =>
      unless addr == baseAddr e.mod do refuse "IMPORT" s!"the file listed as {e.mod} was built under another name"
      let imports ← rebuild "IMPORT" s!"{e.mod}" memo (data.imports.mapM fun i => reName i.module)
      for i in imports do
        unless isBase i || seen.contains i do
          refuse "IMPORT" s!"{e.mod} imports {i}, which is neither in the base nor in the table"
      -- A1.3: `constNames` repeats the names inside the constants.
      unless data.constNames.size == data.constants.size do
        refuse "IMPORT" s!"{e.mod}: {data.constNames.size} names for {data.constants.size} constants"
      for n in data.constNames, c in data.constants do
        let (n, c) ← rebuild "IMPORT" s!"{e.mod}" memo (return (← reName n, ← reName c.name))
        unless n == c do refuse "IMPORT" s!"{e.mod}: constant {c} is listed as {n}"
      -- A8.1: since Lean 4.37 `import` reads these trees and not the arrays. They must be what Lean writes for the arrays.
      let names ← rebuild "IMPORT" s!"{e.mod}" memo (data.constNames.mapM reName)
      let extra ← rebuild "IMPORT" s!"{e.mod}" memo (data.extraConstNames.mapM reName)
      unless data.constTrie?.any (sameTree (ptrAddrUnsafe · == ptrAddrUnsafe ·) (.ofArrays names data.constants)) &&
          data.extraConstTrie?.any (sameTree (· == ·) (.ofNames extra)) do
        refuse "IMPORT" s!"{e.mod}: the name index does not agree with the constants"
      mods := mods.push { mod := e.mod, imports, data }
  if let some n := findCycle (.ofList (mods.toList.map fun m => (m.mod, m.imports))) then
    refuse "IMPORT" s!"{n} imports itself"
  return mods

/-! ## Step 2: base -/

/-- The parts of a base module that exist; `.ir` files are never read. -/
structure BaseFiles where
  /-- Module, whether from the toolchain, path relative to its root. -/
  files : Array (Name × Bool × String)
  names : NameSet

def oleanParts : List String := [".olean", ".olean.server", ".olean.private"]

def kernelRel : String := "LeanNative/Transform/Replace/Kernel"

partial def listBase (root : System.FilePath) (n : Name) (rel : String) :
    StateT (Array (Name × Bool × String)) IO Unit := do
  for s in oleanParts do
    if ← (root / (rel ++ s)).pathExists then modify (·.push (n, true, rel ++ s))
  if ← (root / rel).isDir then
    let mut subs : Std.TreeSet String := {}
    for e in ← (root / rel).readDir do
      if ← e.path.isDir then subs := subs.insert e.fileName
      for s in oleanParts do
        if e.fileName.endsWith s then subs := subs.insert (e.fileName.dropEnd s.length).copy
    for s in subs do listBase root (.str n s) (rel ++ "/" ++ s)

def sysLib (a : Args) : System.FilePath := a.toolchain / "lib" / "lean"

def findBase (a : Args) : IO BaseFiles := do
  let ((), files) ← (do listBase (sysLib a) `Init "Init"; listBase (sysLib a) `Std "Std").run #[]
  let mut files := files
  -- A directory of the base that cannot be listed is an error, also this one (A7.6).
  if let some dir := (a.lib / kernelRel).parent then
    if ← dir.isDir then let _ ← dir.readDir
  for s in oleanParts do
    if ← (a.lib / (kernelRel ++ s)).pathExists then files := files.push (kernelMod, false, kernelRel ++ s)
  return { files, names := files.foldl (fun s f => s.insert f.1) {} }

/-- The paths a base line may name (A3.2). -/
def isBasePath (toolchain : Bool) (rel : String) : Bool :=
  if toolchain then
    ["Init", "Std"].any fun top => oleanParts.any (rel == top ++ ·) ||
      (rel.startsWith (top ++ "/") && oleanParts.any (rel.endsWith ·) && !(rel.splitOn "/").contains "..")
  else oleanParts.any (rel == kernelRel ++ ·)

/-- The validated base lines: origin and relative path to digest. All other lines mean nothing. -/
structure BaseLines where
  digest : Std.HashMap (Bool × String) String := {}
  /-- A path with two digests; reported with the other `BASE` defects. -/
  conflict : Option String := none

def baseLines (rows : Array (String × String × String)) : G BaseLines := do
  let mut m : BaseLines := {}
  for (d, origin, rel) in rows do
    unless isDigest d && (origin == "T" || origin == "L") do usage s!"manifest: bad line for {rel}"
    if rel.isEmpty || rel.startsWith "/" then usage s!"manifest: the path {rel} is not relative"
    let t := origin == "T"
    unless isBasePath t rel do continue
    if (m.digest[(t, rel)]?).any (· != d) then m := { m with conflict := m.conflict <|> some rel }
    m := { m with digest := m.digest.insert (t, rel) d }
  return m

def lineModule (rel : String) : Name :=
  let stem := (oleanParts.find? (rel.endsWith ·)).elim rel fun s => (rel.dropEnd s.length).copy
  (stem.splitOn "/").foldl .str .anonymous

/-- Every part is copied into `dir`; the copy is what is hashed and what is loaded (A3.1). -/
def loadBase (a : Args) (base : BaseFiles) (lines : BaseLines) (dir : System.FilePath) :
    G Kernel.Environment := do
  if let some rel := lines.conflict then refuse "BASE" s!"the manifest has two digests for {rel}"
  let onDisk : Std.HashSet (Bool × String) := base.files.foldl (fun s f => s.insert f.2) {}
  for (k, _) in lines.digest do
    unless onDisk.contains k do refuse "BASE" s!"{k.2} is in the manifest but not on disk"
  let root (t : Bool) := if t then sysLib a else a.lib
  let paths := base.files.map fun (_, t, rel) => dir / (if t then "T" else "L") / rel
  for (_, t, rel) in base.files, copy in paths do
    -- Only reading the original can be a refusal; failing to write the copy is an internal failure.
    let bytes ← guardIO "BASE" (IO.FS.readBinFile (root t / rel))
    if let some parent := copy.parent then IO.FS.createDirAll parent
    IO.FS.writeBinFile copy bytes
  for (_, t, rel) in base.files, got in ← digests paths do
    match lines.digest[(t, rel)]? with
    | none => refuse "BASE" s!"the manifest has no line for {rel}"
    | some want => unless got == want do refuse "BASE" s!"{rel}: manifest says {want}, file has {got}"
  for n in [`Init, `Std, kernelMod] do
    unless base.names.contains n do refuse "BASE" s!"{n} not found"
  let mut parts : NameMap (Array System.FilePath) := {}
  for (n, _, _) in base.files, p in paths do
    parts := parts.insert n ((parts.find? n |>.getD #[]).push p)
  let mut arts : NameMap ImportArtifacts := {}
  for (n, ps) in parts do arts := arts.insert n (.ofArrays #[ps])
  -- Every file is named, so the (empty) search path is not consulted. No extension is loaded.
  let imports := base.names.toArray.map fun n => ({ module := n } : Import)
  let env ← guardIO "BASE" (importModules (arts := arts) (leakEnv := true) (loadExts := false) (trustLevel := 0) imports {})
  for m in env.header.moduleNames do
    unless base.names.contains m do refuse "BASE" s!"{m} was loaded but is not part of the base"
  return env.toKernelEnv

/-! ## Step 3: constants -/

structure User where
  consts : Std.HashMap Name ConstantInfo := {}
  /-- In table order, first definition of each name. -/
  order : Array Name := #[]
  /-- The module that stores the constant. -/
  home : Std.HashMap Name Name := {}
  shadow : Option String := none

unsafe def rebuildAll (memo : IO.Ref Memo) (base : Kernel.Environment) (mods : Array UserModule) : G User := do
  let mut u : User := {}
  for m in mods do
    for c in m.data.constants do
      let c ← rebuild "KERNEL" s!"{m.mod}: constant {c.name}" memo (reConst c)
      let n := c.name
      if (base.find? n).isSome then
        u := { u with shadow := u.shadow <|> some s!"{m.mod} defines {n}, which is in the base" }
      if u.consts.contains n then
        u := { u with shadow := u.shadow <|> some s!"{m.mod} defines {n}, which is in the table already" }
      else
        u := { u with consts := u.consts.insert n c, order := u.order.push n, home := u.home.insert n m.mod }
  return u

/-- Every constant that `c` mentions, in types, values, proofs, constructors and recursor rules. The `all`
of a definition or theorem only says what was written in the same `mutual` block, so it is left out. -/
def mentions (c : ConstantInfo) : Array Name :=
  let r := c.type.getUsedConstants
  let r := match c.value? (allowOpaque := true) with
    | some v => r ++ v.getUsedConstants
    | none => r
  match c with
  | .inductInfo v => r ++ v.all.toArray ++ v.ctors.toArray
  | .ctorInfo v => r.push v.induct
  | .recInfo v => v.rules.foldl (fun r x => r.push x.ctor ++ x.rhs.getUsedConstants) (r ++ v.all.toArray)
  | _ => r

/-- `start` and everything it depends on; second, the names that do not exist and who asks for them. -/
def closure (find : Name → Option ConstantInfo) (start : Name) :
    Std.HashMap Name ConstantInfo × Array (Name × Name) := Id.run do
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut missing := #[]
  let mut todo := #[(start, start)]
  while h : todo.size > 0 do
    let (n, by_) := todo.back
    todo := todo.pop
    if seen.contains n then continue
    match find n with
    | none => missing := missing.push (n, by_)
    | some c =>
      seen := seen.insert n c
      for m in mentions c do
        unless seen.contains m do todo := todo.push (m, n)
  return (seen, missing)

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The smallest name, so that the message does not depend on hash order. -/
def least (ns : Array Name) : Option Name :=
  ns.foldl (fun r n => match r with
    | some m => if n.lt m then some n else r
    | none => some n) none

def checkConstants (base : Kernel.Environment) (u : User) (fn thm : Name) : G Unit := do
  let find n := u.consts[n]? <|> base.find? n
  for n in [thm, fn] do
    if (find n).isNone then refuse "MISSING" s!"{n} not found"
  let (seen, missing) := closure find thm
  -- `thm` may be about another function, so `fn` is looked at by itself (A6.2).
  let missing := missing ++ (closure find fn).2
  if let some (n, by_) := missing[0]? then refuse "MISSING" s!"{n} not found, needed by {by_}"
  let all := seen.toArray
  if let some n := least (all.filterMap fun (n, c) =>
      if c.isAxiom && !allowedAxioms.contains n then some n else none) then
    refuse "AXIOM" s!"{thm} depends on the axiom {n}"
  if let some n := least (all.filterMap fun (n, c) =>
      if c.isUnsafe || c.isPartial || (c matches .opaqueInfo _ && u.consts.contains n) then some n else none) then
    refuse "UNSAFE" s!"{thm} depends on {n}, which is unsafe, partial or opaque"
  if let some s := u.shadow then refuse "SHADOW" s

/-! ## Step 4: kernel -/

/-- What `replay` takes for granted: blocks of inductive types are complete. It panics otherwise. The module that
stores a type stores its whole block (A6.1). -/
def checkBlocks (u : User) : G Unit := do
  for n in u.order do
    match u.consts[n]? with
    | some (.quotInfo _) => refuse "KERNEL" s!"{n}: quotient constant outside the base"
    | some (.inductInfo v) =>
      let here (r : Name) := if u.home[r]? == u.home[n]? then u.consts[r]? else none
      unless v.all.contains n do refuse "KERNEL" s!"{n} is not in its own block"
      for o in v.all do
        let some (.inductInfo w) := here o | refuse "KERNEL" s!"{n}: {o} is no inductive type of its module"
        unless w.all == v.all && w.levelParams == v.levelParams && w.numParams == v.numParams &&
            w.isUnsafe == v.isUnsafe do refuse "KERNEL" s!"{n} and {o} disagree about their block"
      for c in v.ctors do
        let some (.ctorInfo w) := here c | refuse "KERNEL" s!"{n}: {c} is no constructor of its module"
        unless w.induct == n do refuse "KERNEL" s!"{c} does not belong to {n}"
      -- The kernel makes the recursors itself, so `replay` does not notice a missing one: one for each type,
      -- and `rec_1`, `rec_2`, ... under the first type for the nested ones.
      let isRec (r : Name) := here r matches some (.recInfo _)
      unless isRec (n.str "rec") do refuse "KERNEL" s!"{n}: {n.str "rec"} is no recursor of its module"
      for i in [0:v.numNested] do
        let r := (v.all.headD n).str s!"rec_{i + 1}"
        unless isRec r do refuse "KERNEL" s!"{n}: {r} is no recursor of its module"
    | _ => pure ()

def sameSub (a b : Substring.Raw) : Bool :=
  a.str == b.str && a.startPos == b.startPos && a.stopPos == b.stopPos

def sameInfo : SourceInfo → SourceInfo → Bool
  | .original l p t e, .original l' p' t' e' => sameSub l l' && p == p' && sameSub t t' && e == e'
  | .synthetic p e c, .synthetic p' e' c' => p == p' && e == e' && c == c'
  | .none, .none => true
  | _, _ => false

/-- `==` on syntax ignores source positions and what surrounds the text of an identifier; A7.1 does not. -/
partial def sameSyntax : Syntax → Syntax → Bool
  | .missing, .missing => true
  | .node i k as, .node i' k' as' => sameInfo i i' && k == k' && as.isEqv as' sameSyntax
  | .atom i v, .atom i' v' => sameInfo i i' && v == v'
  | .ident i r v ps, .ident i' r' v' ps' => sameInfo i i' && sameSub r r' && v == v' && ps == ps'
  | _, _ => false

def sameData (a b : KVMap) : Bool :=
  a.entries.length == b.entries.length && (a.entries.zip b.entries).all fun ((k, v), (k', v')) =>
    k == k' && match v, v' with
      | .ofSyntax s, .ofSyntax s' => sameSyntax s s'
      | _, _ => v == v'

/-- `x.equal y`, and the metadata is the same to the last position. `Expr.equal` alone compares metadata with `==`. -/
unsafe def sameExpr (x y : Expr) : Bool := x.equal y && Id.run do
  let mut seen : Std.HashSet (USize × USize) := {}
  let mut todo := #[(x, y)]
  while h : todo.size > 0 do
    let (a, b) := todo.back
    todo := todo.pop
    let key := (ptrAddrUnsafe a, ptrAddrUnsafe b)
    if key.1 == key.2 || seen.contains key then continue
    seen := seen.insert key
    match a, b with
    | .mdata d a, .mdata d' b =>
      unless sameData d d' do return false
      todo := todo.push (a, b)
    | .app f a, .app f' a' => todo := (todo.push (f, f')).push (a, a')
    | .lam _ t b _, .lam _ t' b' _ => todo := (todo.push (t, t')).push (b, b')
    | .forallE _ t b _, .forallE _ t' b' _ => todo := (todo.push (t, t')).push (b, b')
    | .letE _ t v b _, .letE _ t' v' b' _ => todo := ((todo.push (t, t')).push (v, v')).push (b, b')
    | .proj _ _ a, .proj _ _ b => todo := todo.push (a, b)
    | .bvar _, .bvar _ | .fvar _, .fvar _ | .mvar _, .mvar _ | .sort _, .sort _ | .const .., .const ..
    | .lit _, .lit _ => pure ()
    | _, _ => return false
  return true

/-- `==` on expressions ignores binder names, binder information and metadata; A5.3 does not. -/
unsafe def sameConst (a b : ConstantInfo) : Bool :=
  let rules : ConstantInfo → List Expr
    | .recInfo r => r.rules.map (·.rhs)
    | _ => []
  let value (c : ConstantInfo) := (c.value? (allowOpaque := true)).toList
  let all (c : ConstantInfo) := c.type :: value c ++ rules c
  a == b && (all a).length == (all b).length && ((all a).zip (all b)).all fun (x, y) => sameExpr x y

unsafe def replayUser (base : Kernel.Environment) (u : User) : G Unit := do
  checkBlocks u
  let env ← match ← (base.replay u.consts).toBaseIO with
    | .ok env => pure env
    | .error e => refuse "KERNEL" (toString e)
  -- What the later steps read is what the kernel holds. `replay` leaves out unsafe and partial constants (A6.4)
  -- and does not compare the fields of an inductive type. The kernel makes the constructors and recursors of a safe type
  -- itself, so one that is stored as unsafe would stand for another, safe constant of that name (A7.4).
  for n in u.order do
    let some c := u.consts[n]? | internal s!"{n} is listed but not stored"
    if c.isUnsafe || c.isPartial then
      if (env.find? n).isSome then refuse "KERNEL" s!"{n} is stored as unsafe or partial, the kernel holds a safe one"
      continue
    unless (env.find? n).any (sameConst c) do refuse "KERNEL" s!"{n}: the kernel holds something else"

/-! ## Step 5: statement -/

def checkStatement (base : Kernel.Environment) (u : User) (fn thm : Name) : G K := do
  let some (.thmInfo t) := u.consts[thm]? <|> base.find? thm | refuse "SHAPE" s!"{thm} is no theorem"
  let some k := (match t.type with
    | .app (.app (.app (.const ``Eq [_]) _) (.const f [])) (.app (.const ``K.denote []) k) =>
        if f == fn then some k else none
    | _ => none) | refuse "SHAPE" s!"{thm} is not of the form {fn} = K.denote k"
  let some k := decode k | refuse "DECODE" "k is not made of constructors and raw literals only"
  unless k.wf do refuse "WF" "K.wf k is false"
  return k

/-- The other form, `fn = s` or `fn = s c`, for a definition `s` of one of the modules `homes` and a constant `c`. The caller gets the
right side and decides about it. Every constant that it depends on is in the base or in `homes`. The caller chooses `homes` and writes
digests that it knows for them into the table. -/
def checkEquation (homes : List Name) (base : Kernel.Environment) (u : User) (fn thm : Name) : G Expr := do
  let some (.thmInfo t) := u.consts[thm]? <|> base.find? thm | refuse "SHAPE" s!"{thm} is no theorem"
  let some (s, right) := (match t.type with
    | .app (.app (.app (.const ``Eq [_]) _) (.const f [])) right =>
      if f != fn then none else match right with
        | .const s [] | .app (.const s []) (.const _ []) => some (s, right)
        | _ => none
    | _ => none) | refuse "SHAPE" s!"{thm} is not of the form {fn} = s, with a constant s"
  let atHome (n : Name) := u.home[n]?.any homes.contains
  unless u.consts[s]? matches some (.defnInfo _) && atHome s do refuse "SHAPE" s!"{s} is no definition of the caller's modules"
  let used := right.getUsedConstants.flatMap fun c => (closure (fun n => u.consts[n]? <|> base.find? n) c).1.toArray.map (·.1)
  if let some n := least (used.filter fun n => (base.find? n).isNone && !atHome n) then
    refuse "SHAPE" s!"{right} depends on {n}, which no module of the caller defines"
  return right

/-! ## Step 6: attributes -/

/-- Constants whose compiled code a module replaces, with the attribute that does it. The names of the
extensions and of the constants are rebuilt before they are compared. -/
unsafe def replaced (d : ModuleData) : R (Array (Name × String)) := do
  let pairs : List (Name × String) := [
    (Compiler.implementedByAttr.ext.name, "implemented_by"), (externAttr.ext.name, "extern"),
    (regularInitAttr.ext.name, "init"), (builtinInitAttr.ext.name, "builtin_init")]
  let mut out := #[]
  for (ext, es) in d.entries do
    let ext ← reName ext
    if let some what := pairs.lookup ext then
      -- `Name × _` in all four; the second component is not looked at.
      let es : Array (Name × NonScalar) := unsafeCast es
      for (n, _) in es do out := out.push (← reName n, what)
    else if ext == Compiler.CSimp.ext.ext.name then
      let es : Array (ScopedEnvExtension.Entry Compiler.CSimp.Entry) := unsafeCast es
      for e in es do
        let e := match e with | .global e => e | .scoped _ e => e
        out := out.push (← reName e.fromDeclName, "csimp")
  return out

/-- Stricter than needed: also a proof or a type inside `fn` counts as reached, and so do base constants for
all attributes, not for `csimp` alone. -/
unsafe def checkAttributes (memo : IO.Ref Memo) (base : Kernel.Environment) (u : User) (mods : Array UserModule)
    (fn : Name) : G Unit := do
  let (reached, _) := closure (fun n => u.consts[n]? <|> base.find? n) fn
  for m in mods do
    for (n, what) in ← rebuild "ATTR" s!"{m.mod}" memo (replaced m.data) do
      if reached.contains n then refuse "ATTR" s!"{n}, reached from {fn}, has {what} in {m.mod}"

/-! ## All steps -/

/-- What the route binds together: what step 5 gives, and the names a C symbol could collide with. -/
structure AcceptedOf (α : Type) where
  k : α
  /-- The type of the theorem, as it was read. -/
  statement : Expr
  /-- Constants of the table and the base, with those only the code generator knows. -/
  names : Array Name
  /-- C names that an `@[export]` or `@[extern]` claims, with the constant. -/
  cNames : Array (String × Name)
  /-- Constants of the table whose `@[extern]` is not a plain C name. -/
  patterns : Array Name

/-- `k` is the kernel of the accepted equation. -/
abbrev Accepted := AcceptedOf K

/-- `@[export]` and `@[extern]` of one module. -/
unsafe def claims (d : ModuleData) : R (Array (String × Name) × Array Name) := do
  let mut cNames := #[]
  let mut patterns := #[]
  for (ext, es) in d.entries do
    let ext ← reName ext
    if ext == exportAttr.ext.name then
      let es : Array (Name × Name) := unsafeCast es
      for (n, c) in es do cNames := cNames.push (toString (← reName c), ← reName n)
    else if ext == externAttr.ext.name then
      let es : Array (Name × ExternAttrData) := unsafeCast es
      for (n, x) in es do
        for e in x.entries do
          match e with
          | .standard _ c => cNames := cNames.push (← reString c, ← reName n)
          | _ => patterns := patterns.push (← reName n)
  return (cNames, patterns)

/-- `statementOf` is step 5; the other steps do not depend on it. -/
unsafe def check (statementOf : Kernel.Environment → User → (fn thm : Name) → G α) (a : Args) (dir : System.FilePath) :
    G (AcceptedOf α) := do
  let fn ← constName "--fn" a.fn
  let thm ← constName "--thm" a.thm
  let memo ← IO.mkRef {}
  let manifest ← readTsv "manifest" a.manifest
  -- Step 1 comes first, so a base directory that cannot be read waits for step 2 (A7.6).
  let found ← (findBase a).toBaseIO
  let files := match found with
    | .ok f => f
    | .error _ => { files := #[], names := {} }
  let lines ← baseLines manifest
  -- A base file that lacks its line, or a valid line that lacks its file, is `BASE`, not `IMPORT`.
  let listed : NameSet := lines.digest.fold (fun s (_, rel) _ => s.insert (lineModule rel)) {}
  -- If the base could not be listed, a name below its roots is not called foreign: the answer will be `BASE`.
  let unread := found matches .error _
  let isBase (n : Name) := files.names.contains n || listed.contains n ||
    (unread && ([`Init, `Std].contains n.getRoot || n == kernelMod))
  let mods ← loadTable memo a.table isBase dir
  if let .error e := found then refuse "BASE" (toString e)
  let base ← loadBase a files lines (dir / "base")
  let u ← rebuildAll memo base mods
  checkConstants base u fn thm
  replayUser base u
  let k ← statementOf base u fn thm
  checkAttributes memo base u mods fn
  let some statement := (u.consts[thm]? <|> base.find? thm).map (·.type) | internal "the theorem is gone"
  let mut names := base.header.moduleData.flatMap fun d => d.constNames ++ d.extraConstNames
  let mut cNames := #[]
  let mut patterns := #[]
  for d in base.header.moduleData do
    cNames := cNames ++ (← rebuild "BASE" "attributes" memo (claims d)).1
  for m in mods do
    let (c, p) ← rebuild "ATTR" s!"{m.mod}" memo (claims m.data)
    cNames := cNames ++ c
    patterns := patterns ++ p
    names := names ++ (← rebuild "IMPORT" s!"{m.mod}" memo ((m.data.constNames ++ m.data.extraConstNames).mapM fun n => reName n))
  return { k, statement, names, cNames, patterns }

unsafe def answer (check : G α) : IO (Except String α) := do
  -- Without it a panic goes on with a default value (A3.6).
  unless (← IO.getEnv "LEAN_ABORT_ON_PANIC") == some "1" do return .error "USAGE LEAN_ABORT_ON_PANIC is not 1"
  match ← check.run with
  | .ok r => return .ok r
  | .error (.refused code detail) => return .error s!"{code} {oneLine detail}"
  | .error (.usage msg) => return .error s!"USAGE {oneLine msg}"

unsafe def acceptUnsafe (a : Args) (dir : System.FilePath) : IO (Except String Accepted) :=
  answer (check checkStatement a dir)

/-- Runs the gate on the files `a` names, with private copies in `dir`. An exception is no acceptance either. -/
@[implemented_by acceptUnsafe]
opaque accept (a : Args) (dir : System.FilePath) : IO (Except String Accepted)

unsafe def acceptEquationUnsafe (homes : List Name) (a : Args) (dir : System.FilePath) : IO (Except String (AcceptedOf Expr)) :=
  answer (check (checkEquation homes) a dir)

/-- The same for a theorem `fn = s` or `fn = s c`; see `checkEquation`. -/
@[implemented_by acceptEquationUnsafe]
opaque acceptEquation (homes : List Name) (a : Args) (dir : System.FilePath) : IO (Except String (AcceptedOf Expr))

/-! ## The program around the function

The gate's answer is about `f` in a hashed file. These checks are about the program that `build-exe` hands over, and what
becomes of it. `build-exe` runs the first two, `kernel-install` the others, in this order. -/

section
open LeanNative.IR

/-- What the compiled code may call. Definitional equality does not see the effect of a function such as `dbgTrace`,
    whose definition is its value and whose code prints, so the calls are looked at. -/
def quiet (n : Name) : Bool :=
  [``UInt64.add, ``UInt64.sub, ``UInt64.mul, ``UInt64.div, ``UInt64.mod, ``UInt64.land, ``UInt64.lor, ``UInt64.xor,
    ``UInt64.decEq, ``UInt64.decLt, ``UInt64.decLe, ``UInt64.shiftLeft, ``UInt64.shiftRight, ``UInt64.ofNat, ``UInt64.toNat,
    ``Nat.decEq, ``Nat.decLt, ``Nat.add, ``Nat.sub].contains n

/-- A function that the code of `n` reaches and that is not known to be without effect. `also` are further functions that the caller knows
    to have none. -/
def loudCall? (n : Name) (also : Name → Bool := fun _ => false) : CoreM (Option Name) := do
  let calls ← try Driver.BuildExe.reachedCalls n catch _ => pure #[.anonymous]
  return calls.find? fun c => !quiet c && !also c

/-- Those of the symbols `fs` whose code in the program is what the toolchain alone makes of the definition. -/
def followsStock (fs : List String) : CoreM (List String) := do
  let cands ← Driver.BuildExe.stockCandidates "" (fun f _ => fs.contains f) (ThreadRules.addFresh (← getEnv))
  return fs.filter fun f => cands.any (·.1 == f)

/-- The C names that stand for `fn` and for nothing else. `callsOnly` and `install` look at the module itself. Symbols of
    declarations start with `l_`; no function of the runtime or of the thread pool does (`Tests/KernelRouteTests`). -/
def nameRefusal {α : Type} (a : AcceptedOf α) (fn : Name) (f : String) (m : LNIR0.Module) : Option String :=
  if !f.startsWith "l_" || fn == `main || fn.components.any (·.toString.startsWith "_") then some "name: reserved"
  else if a.names.any fun n => n != fn && LCNFIngest.mangleDeclName "" n == f then some "name: two constants with this symbol"
  else if !a.patterns.isEmpty then some "name: an extern with a C pattern"
  else if a.cNames.any fun (c, n) => n == fn || c == f || m.decls.any (·.name == c) then
    some "name: an export or extern has the symbol of a declaration"
  else none

/-- The program before the replacement: `f` is a function with parameters (stock's code of a constant is a variable that
    the initializer fills), defined once in the module and once in stock's C text, and only called. -/
def programRefusal (a : Accepted) (fn : Name) (f : String) (m : LNIR0.Module) (fallbacks : List String) (stockC : String) :
    Option String :=
  if a.k.params.isEmpty then some "install: no parameter"
  else if let some why := nameRefusal a fn f m then some why
  else if (m.decls.filter (·.name == f)).length != 1 || fallbacks.contains f then some "install: not one declaration"
  else if ((stockC.splitOn "\n").filterMap Driver.BuildExe.extractExportedDefSym?).count f != 1 then
    some "install: not one definition in C"
  else if !callsOnly f m then some "install: the address is taken"
  else none

/-! ### Types

`assembleModule` compares LLVM types, where `usize` and `i64` are the same, and the semantics binds a value as it is. So
the declared types are checked here for every binding and every use that hands a value on. `ts` has the variables in scope,
the last bound first, `js` the join points. `Proofs/Replace/CallersProof` has what this gives. -/

abbrev Types := List (VarId × LNIRType)
abbrev Joins := List (JoinPointId × List LNIRType)

/-- The type of a result of an operation. The operands decide it only for a copy; a field read has the type it names. -/
def primTy? : LNIR0.PrimOp → List (Option LNIRType) → Option LNIRType
  | .copy, [t] => t
  | .add s, _ | .sub s, _ | .mul s, _ | .udiv s, _ | .urem s, _ | .sdiv s, _ | .srem s, _ | .band s, _ | .bor s, _
  | .bxor s, _ | .shl s, _ | .lshr s, _ | .ashr s, _ | .not s, _ | .neg s, _ | .zext _ s, _ | .sext _ s, _ | .trunc _ s, _
  | .select s, _ | .unbox s, _ | .projScalar _ s, _ => some (.scalar s)
  | .eq _, _ | .ne _, _ | .ult _, _ | .ule _, _ | .slt _, _ | .sle _, _ => some (.scalar .i1)
  | .ctorTag, _ => some (.scalar .i32)
  | .isShared, _ => some (.scalar .i8)
  | .box _, _ | .projObj _, _ | .fnAddr _, _ => some .obj
  | .copy, _ => none

def litTy : LNIR0.Lit → LNIRType
  | .word s _ => .scalar s
  | .imm _ => .obj
  | .unit => .unit

/-- What a function takes and returns. -/
abbrev Signature := List LNIRType × LNIRType

/-- Of a function of the runtime. LLVM's `i64` stands for two types, so the functions that have one are listed. -/
def runtimeSig? (g : String) : Option Signature := do
  let abi ← Backend.RuntimeAbi.lookupRuntimeShim? g
  let g := g.drop "lean_native_rt_".length |>.toString
  let ty? : Backend.LLVMAst.LLVMType → Option LNIRType
    | .void => some .unit
    | .ptr _ => some .obj
    | .int .i8 => some (.scalar .i8)
    | .int .i16 => some (.scalar .i16)
    | .int .i32 => some (.scalar .i32)
    | .int .i64 =>
      if ["box", "unbox", "box_uint64", "unbox_uint64", "ctor_get_uint64", "ctor_set_uint64", "uint64_of_nat", "uint64_to_nat",
          "int64_of_int", "string_hash", "uint64_mix_hash"].contains g then some (.scalar .i64)
      else if ["box_usize", "unbox_usize", "ctor_set_usize", "array_size", "sarray_size", "array_uget", "array_uget_borrowed",
          "array_uset", "byte_array_uget", "byte_array_uset", "usize_of_nat", "usize_to_nat", "uint32_to_usize"].contains g then
        some (.scalar .usize)
      else none
    | _ => none
  return (← abi.paramTys.mapM ty?, ← ty? abi.retTy)

/-- Of a function that is no declaration of the module. -/
def outsideSig? (m : LNIR0.Module) (g : String) : Option Signature :=
  if g.startsWith "lean_native_rt_" then runtimeSig? g else (m.externSigs.find? (·.1 == g)).map (·.2)

/-- A call passes exactly the declared types and binds the declared result. A function without a known signature is refused. -/
def callFits (m : LNIR0.Module) (g : String) (args : List (Option LNIRType)) (ty : LNIRType) : Bool :=
  match m.decls.find? (·.name == g) with
  | some d => args == d.params.map (some ·.ty) && ty == d.retTy
  | none => (outsideSig? m g).any fun s => args == s.1.map some && ty == s.2

/-- More variables, bound from the first to the last. -/
def bound (ts : Types) (new : Types) : Types := new.reverse ++ ts

def paramTys (ps : List LNIR0.Param) : Types := ps.map fun p => (p.id, p.ty)

mutual

/-- Every value in the code of a function with result `ret` has the type declared for it. -/
def wordCalls (m : LNIR0.Module) (ret : LNIRType) (js : Joins) (ts : Types) : LNIR0.Code → Bool
  | .letLit x ty l c => ty == litTy l && wordCalls m ret js ((x, ty) :: ts) c
  | .letOp x ty op xs c => primTy? op (xs.map (List.lookup · ts)) == some ty && wordCalls m ret js ((x, ty) :: ts) c
  | .alloc x _ _ _ c | .reuse x _ _ _ _ c => wordCalls m ret js ((x, .obj) :: ts) c
  | .rcInc _ _ c | .rcDec _ _ c => wordCalls m ret js ts c
  | .call x ty g xs c => callFits m g (xs.map (List.lookup · ts)) ty && wordCalls m ret js ((x, ty) :: ts) c
  | .cases _ alts none => wordCallsAlts m ret js ts alts
  | .cases _ alts (some c) => wordCallsAlts m ret js ts alts && wordCalls m ret js ts c
  | .jp j ps b c =>
    let js := (j, ps.map (·.ty)) :: js.filter (·.1 != j)
    wordCalls m ret js (bound ts (paramTys ps)) b && wordCalls m ret js ts c
  | .jmp j xs => (js.find? (·.1 == j)).any fun e => xs.map (List.lookup · ts) == e.2.map some
  | .guard _ a b => wordCalls m ret js ts a && wordCalls m ret js ts b
  | .ret x => ts.lookup x == some ret
  | .unreachable => true

def wordCallsAlts (m : LNIR0.Module) (ret : LNIRType) (js : Joins) (ts : Types) : List (LNIR0.Alt LNIR0.Code) → Bool
  | [] => true
  | .ctorAlt _ os ss c :: rest =>
    wordCalls m ret js (bound (bound ts (os.map (·, .obj))) (ss.map fun (x, s) => (x, .scalar s))) c &&
      wordCallsAlts m ret js ts rest
  | .litAlt _ c :: rest => wordCalls m ret js ts c && wordCallsAlts m ret js ts rest

end

/-- `f` takes one `i64` for each parameter of `k` and returns one, and all declarations keep to the declared types. -/
def callsWithWords (f : String) (k : K) (m : LNIR0.Module) : Bool :=
  (m.decls.find? (·.name == f)).any (fun d => d.params.map (·.ty) == List.replicate k.params.length i64 && d.retTy == i64) &&
    m.decls.all fun d => wordCalls m d.retTy [] (bound [] (paramTys d.params)) d.body

/-- The program after the replacement and the passes that follow it. -/
def closedRefusal (f : String) (k : K) (closed : LNIR0.Module) : Option String :=
  match closed.decls.filter (·.name == f) with
  | [d] =>
    let want := lower f k
    if !d.exactEq want then some "install: not the kernel"
    else if !callsOnly f closed then some "install: the address is taken"
    else if !callsWithWords f k closed then some "install: a value without its declared type"
    else none
  | _ => some "install: not in the native module"

/-- Every use of the symbol in LLVM text is as the name of a definition or the callee of a call. -/
def onlyCalled (f text : String) : Bool :=
  (text.splitOn s!"@{f}").drop 1 |>.all fun rest =>
    match rest.toList.head? with
    | some c => c == '(' || c.isAlphanum || c == '_' || c == '.' || c == '$'
    | none => false

/-- The text for LLVM is the one just made of `closed`, not only one the cache holds, and takes no address of `f`. -/
def textRefusal (f : String) (closed : LNIR0.Module) (arch : TargetArch) (text : String) : Option String :=
  let fresh := (Backend.LLVMLower.assembleModule closed arch).bind (Backend.ExtAttrs.verifyAnnotatedExtAttrs? arch)
  if fresh.map Backend.LLVMAst.PP.ppModule != some text then some "llvm: the cache holds something else"
  else if !onlyCalled f text then some "llvm: the address is taken"
  else none

end

end LeanNative.Replace.Gate
