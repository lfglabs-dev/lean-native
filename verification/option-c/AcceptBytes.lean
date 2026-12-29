import LeanNative.Driver.KernelBase

/-! `accept-bytes LIB USERMODULE USER.olean PROOF.olean FN THM MEANING`: the reader's side, as it would be in the root package.

All steps are those of `Gate.check`, unchanged. Only the step about the statement is new: `THM` must say `C size bytes FN`, with two literals and a constant `C` whose
definition, with everything that it mentions, has the digest `MEANING`. The answer is the bytes. -/

open Lean LeanNative.Replace LeanNative.Driver
open Gate (G User refuse)

/-! ## What a constant means, as text

Names, levels and terms one per line, each once. Left out: names of bound variables and `mdata`; proofs of theorems, whose type is written,
since a proof has no influence on what a definition means. -/

structure Pr where
  out : String := ""
  next : Nat := 0
  seen : Std.HashMap Expr Nat := {}

partial def pr (e : Expr) : StateM Pr Nat := do
  if let .mdata _ e := e then return ← pr e
  if let some i := (← get).seen[e]? then return i
  let line ← match e with
    | .bvar i => pure s!"b {i}"
    | .sort l => pure s!"s {repr l}"
    | .const n ls => pure s!"c {repr n} {repr ls}"
    | .app f a => do pure s!"a {← pr f} {← pr a}"
    | .lam _ t b _ => do pure s!"l {← pr t} {← pr b}"
    | .forallE _ t b _ => do pure s!"p {← pr t} {← pr b}"
    | .letE _ t v b _ => do pure s!"e {← pr t} {← pr v} {← pr b}"
    | .lit (.natVal n) => pure s!"n {n}"
    | .lit (.strVal s) => pure s!"t {repr s}"
    | .proj n i b => do pure s!"j {repr n} {i} {← pr b}"
    | .mdata _ e => do pure s!"m {← pr e}"
    | .fvar _ | .mvar _ => pure "?"
  modifyGet fun s => (s.next, { out := s.out ++ line ++ "\n", next := s.next + 1, seen := s.seen.insert e s.next })

def constText (c : ConstantInfo) : String :=
  let act : StateM Pr String := do
    let t ← pr c.type
    let more ← match c with
      | .defnInfo d => do pure s!"def {← pr d.value}"
      | .thmInfo _ => pure "theorem"
      | .axiomInfo _ => pure "axiom"
      | .opaqueInfo o => do pure s!"opaque {← pr o.value}"
      | .quotInfo _ => pure "quot"
      | .inductInfo i => pure s!"inductive {i.numParams} {i.numIndices} {repr i.all} {repr i.ctors}"
      | .ctorInfo i => pure s!"constructor {repr i.induct} {i.cidx} {i.numParams} {i.numFields}"
      | .recInfo r => do pure s!"recursor {← r.rules.mapM fun x => do return (repr x.ctor, x.nfields, ← pr x.rhs)}"
    return s!"{repr c.name} {repr c.levelParams} {t} {more}"
  let (last, s) := act.run {}
  s.out ++ last ++ "\n"

/-- Everything that the meaning of `start` depends on, without proofs. -/
def meaning (find : Name → Option ConstantInfo) (start : Name) : Array ConstantInfo := Id.run do
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut todo := #[start]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    let some c := find n | continue
    seen := seen.insert n c
    todo := todo ++ (if c matches .thmInfo _ then c.type.getUsedConstants else Gate.mentions c)
  return (seen.toArray.map (·.2)).qsort fun a b => a.name.lt b.name

def meaningDigest (dir : System.FilePath) (find : Name → Option ConstantInfo) (start : Name) : IO (String × Nat) := do
  let cs := meaning find start
  let h ← IO.FS.Handle.mk (dir / "meaning") .write
  for c in cs do h.putStr (constText c)
  h.flush
  return ((← Gate.digests #[dir / "meaning"])[0]!, cs.size)

/-! ## The statement -/

/-- The function of the statement, for the reader: `bytesOf` of `OptionC/Bytes.lean`, whose definition is part of the digest. -/
def bytesOf (n k : Nat) : ByteArray := ⟨((List.range n).map fun i => UInt8.ofNat (k >>> (8 * i))).toArray⟩

def lit? : Expr → Option Nat
  | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Nat [])) (.lit (.natVal n))) (.app (.const ``instOfNatNat []) (.lit (.natVal k))) =>
    if n == k then some n else none
  | .lit (.natVal n) => some n
  | _ => none

structure Answer where
  code : ByteArray
  meaning : String
  constants : Nat
  foreign : Nat

def checkBytes (dir : System.FilePath) (want : String) (base : Kernel.Environment) (u : User) (fn thm : Name) : G Answer := do
  let find n := u.consts[n]? <|> base.find? n
  let some (.thmInfo t) := find thm | refuse "SHAPE" s!"{thm} is no theorem"
  let some (c, size, k) := (match t.type with
    | .app (.app (.app (.const c []) size) k) (.const f []) => if f == fn then return (c, ← lit? size, ← lit? k) else none
    | _ => none) | refuse "SHAPE" s!"{thm} is not of the form C size bytes {fn}, with literals"
  let (got, n) ← meaningDigest dir find c
  unless got == want || want == "?" do refuse "MEANING" s!"{c} has the digest {got}"
  unless size < 2 ^ 20 do refuse "SHAPE" "too many bytes"
  return { code := bytesOf size k, meaning := got, constants := n, foreign := ((meaning find c).filter fun c => (base.find? c.name).isNone).size }

unsafe def main : List String → IO UInt32
  | [lib, user, main, proof, fn, thm, want] => do
    let dir ← IO.FS.createTempDir
    try
      IO.setAccessRights dir { user := { read := true, write := true, execution := true } }
      searchPathRef.set []
      let t ← IO.monoMsNow
      let (toolchain, manifest) := KernelBase.recorded
      IO.FS.writeFile (dir / "manifest") manifest
      let ds ← Gate.digests #[main, proof]
      IO.FS.writeFile (dir / "table") s!"{user}\t{main}\t{ds[0]!}\nProof\t{proof}\t{ds[1]!}\n"
      let a : Gate.Args := { toolchain, lib, manifest := dir / "manifest", table := (dir / "table").toString, fn, thm }
      match ← Gate.answer (Gate.check (checkBytes dir want) a dir) with
      | .ok r =>
        IO.println s!"ACCEPTED {fn}: {r.k.code.size} bytes; meaning {r.k.meaning}, {r.k.constants} constants, {r.k.foreign} outside the base; {(← IO.monoMsNow) - t} ms"
        IO.FS.writeBinFile "code.bin" r.k.code
        return 0
      | .error e => IO.println s!"REFUSED {(e.take 600).copy} ({(← IO.monoMsNow) - t} ms)"; return 1
    finally IO.FS.removeDirAll dir
  | _ => return 2
