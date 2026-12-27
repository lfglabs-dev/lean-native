import Lean.Compiler.LCNF.Basic
import Lean.Compiler.LCNF.PhaseExt
import LeanNative.IR.LNIR0

/-!
# Scalar constants with a known value (`LeanNative.IR.ConstFold`)

Lean folds an unsigned literal to an LCNF literal, but keeps a signed one as a closed constant:
`_closed_0 := Int32.ofNat 32767`, `_closed_1 := Int32.neg _closed_0`. Native code would read it by a call
into `stock.c`. Before ingest, `foldDecls` replaces such a read by the literal.

The value is computed by `evalConst` from the constant's own LCNF body; nothing is assumed about the C
global. `scalarFap` knows the few functions that literals are written with. That it computes Lean's own
functions of these names is `LeanNative.Proofs.Ingest.ConstFoldSound.scalarFap_sound`, and that the
rewritten program does what the original does is `fold_sound` there.
-/

namespace LeanNative.IR.ConstFold

open Lean (FVarId)
open Lean.Compiler.LCNF
open LeanNative.IR

/-- Value of a constant: a word in 64 bits, or a natural number below `2^63`. -/
inductive CVal where
  | word (s : ScalarTy) (b : BitVec 64)
  | imm (n : Nat)
  deriving DecidableEq

def signedTypes : List (Lean.Name × ScalarTy) :=
  [(``Int8, .i8), (``Int16, .i16), (``Int32, .i32), (``Int64, .i64), (``ISize, .usize)]

/-- An operation on the low `s.bits` bits of one word. -/
def unWord (s : ScalarTy) (g : BitVec s.bits → BitVec s.bits) : List CVal → Option CVal
  | [.word s1 a] => if s1 = s then some (.word s ((g (a.setWidth _)).setWidth 64)) else none
  | _ => none

/-- An operation on the low `s.bits` bits of two words. -/
def binWord (s : ScalarTy) (g : BitVec s.bits → BitVec s.bits → BitVec s.bits) : List CVal → Option CVal
  | [.word s1 a, .word s2 b] =>
    if s1 = s ∧ s2 = s then some (.word s ((g (a.setWidth _) (b.setWidth _)).setWidth 64)) else none
  | _ => none

/-- The word of a natural number. -/
def natWord (s : ScalarTy) : List CVal → Option CVal
  | [.imm n] => some (.word s ((BitVec.ofNat s.bits n).setWidth 64))
  | _ => none

/-- How a signed constant is computed from literals: `T.ofNat`, `T.neg`, `T.add`, `T.sub`, `T.mul`. -/
def scalarFap (f : Lean.Name) (vs : List CVal) : Option CVal :=
  match f with
  | .str T op => (signedTypes.lookup T).bind fun s =>
    if op = "ofNat" then natWord s vs
    else if op = "neg" then unWord s (- ·) vs
    else if op = "add" then binWord s (· + ·) vs
    else if op = "sub" then binWord s (· - ·) vs
    else if op = "mul" then binWord s (· * ·) vs
    else none
  | _ => none

/-- The body of the nullary constant `c`. The first declaration of that name counts. -/
def constBody? (decls : List (Decl .impure)) (c : Lean.Name) : Option (Code .impure) :=
  match decls.find? (·.name == c) with
  | some d => if d.params.isEmpty then match d.value with | .code b => some b | .extern _ => none else none
  | none => none

/-- `f` names a local function: `fap f` runs that function. -/
def isLocalFun (decls : List (Decl .impure)) (f : Lean.Name) : Bool :=
  decls.any fun d => d.name == f && !d.params.isEmpty

/-- Value of a literal that a scalar constant can be built from. -/
def litVal? : LitValue → Option CVal
  | .uint8 v  => some (.word .i8 (BitVec.ofNat 64 v.toNat))
  | .uint16 v => some (.word .i16 (BitVec.ofNat 64 v.toNat))
  | .uint32 v => some (.word .i32 (BitVec.ofNat 64 v.toNat))
  | .uint64 v => some (.word .i64 v.toBitVec)
  | .usize v  => some (.word .usize v.toBitVec)
  | .nat n    => if n < 2 ^ 63 then some (.imm n) else none
  | .str _    => none

/-- The literal of a scalar word, when it has exactly that value. -/
def wordLit? (v : CVal) : Option LitValue := do
  let .word s b := v | none
  let l ← match s with
    | .i8 => some (.uint8 (.ofBitVec (b.setWidth 8)))
    | .i16 => some (.uint16 (.ofBitVec (b.setWidth 16)))
    | .i32 => some (.uint32 (.ofBitVec (b.setWidth 32)))
    | .i64 => some (.uint64 (.ofBitVec b))
    | .usize => some (.usize (.ofBitVec b))
    | .i1 => none
  if litVal? l = some v then some l else none

abbrev CEnv := List (FVarId × CVal)

def argVal? (ρ : CEnv) : Arg .impure → Option CVal
  | .fvar x => (ρ.find? (·.1 == x)).map (·.2)
  | _ => none

/-- Value of straight code: literals, `scalarFap`, and constants through `cv`; `loc` names the local functions. From `2^31` on,
    Lean releases the number after `ofNat`; for one below `2^63` that does nothing. -/
def evalBody (loc : Lean.Name → Bool) (cv : Lean.Name → Option CVal) (ρ : CEnv) : Code .impure → Option CVal
  | .let d k =>
    let v? := match d.value with
      | .lit l => litVal? l
      | .fap f args =>
        (args.toList.mapM (argVal? ρ)).bind fun vs =>
          if loc f then none else (scalarFap f vs).or (if vs.isEmpty then cv f else none)
      | _ => none
    v?.bind fun v => evalBody loc cv ((d.fvarId, v) :: ρ.filter (·.1 != d.fvarId)) k
  | .dec y _ _ _ _ k =>
    match (ρ.find? (·.1 == y)).map (·.2) with
    | some (CVal.imm _) => evalBody loc cv ρ k
    | _ => none
  | .return x => (ρ.find? (·.1 == x)).map (·.2)
  | _ => none

/-- Value of the constant `c`, following at most `fuel` constants in a row. -/
def evalConst (decls : List (Decl .impure)) : Nat → Lean.Name → Option CVal
  | 0, _ => none
  | n + 1, c => (constBody? decls c).bind (evalBody (isLocalFun decls) (evalConst decls n) [])

def fuel : Nat := 8

/-- The literal to use for `c`. A local function is never read as a constant. -/
def constLit? (decls : List (Decl .impure)) (c : Lean.Name) : Option LitValue :=
  if isLocalFun decls c then none else (evalConst decls fuel c).bind wordLit?

abbrev Table := List (Lean.Name × LitValue)

/-- Every constant with a literal, in one pass over the declarations. -/
def table (decls : List (Decl .impure)) : Table :=
  decls.filterMap fun d => if d.params.isEmpty then (constLit? decls d.name).map (d.name, ·) else none

def foldValue (t : Table) : LetValue .impure → LetValue .impure
  | .fap f args =>
    if args.isEmpty then match t.lookup f with | some l => .lit l | none => .fap f args else .fap f args
  | v => v

mutual
def foldCode (t : Table) : Code .impure → Code .impure
  | .let d k => .let { d with value := foldValue t d.value } (foldCode t k)
  | .fun d k h => .fun d k h
  | .jp d k => .jp (foldFun t d) (foldCode t k)
  | .jmp x as => .jmp x as
  | .cases c => .cases (foldCases t c)
  | .return x => .return x
  | .unreach ty => .unreach ty
  | .oset x i y k h => .oset x i y (foldCode t k) h
  | .uset x i y k h => .uset x i y (foldCode t k) h
  | .sset x i o y ty k h => .sset x i o y ty (foldCode t k) h
  | .setTag x c k h => .setTag x c (foldCode t k) h
  | .inc x n c p k h => .inc x n c p (foldCode t k) h
  | .dec x n c p o k h => .dec x n c p o (foldCode t k) h
  | .del x k h => .del x (foldCode t k) h
def foldFun (t : Table) : FunDecl .impure → FunDecl .impure
  | .mk x n ps ty b => .mk x n ps ty (foldCode t b)
def foldCases (t : Table) : Cases .impure → Cases .impure
  | .mk n ty x ⟨alts⟩ => .mk n ty x ⟨foldAlts t alts⟩
def foldAlts (t : Table) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: as => foldAlt t a :: foldAlts t as
def foldAlt (t : Table) : Alt .impure → Alt .impure
  | .alt n ps k h => .alt n ps k h
  | .ctorAlt i k h => .ctorAlt i (foldCode t k) h
  | .default k => .default (foldCode t k)
end

def foldDecl (t : Table) (d : Decl .impure) : Decl .impure :=
  match d.value with
  | .code c => { d with value := .code (foldCode t c) }
  | .extern _ => d

/-- Every read of a constant with a known scalar value, replaced by the literal. -/
def foldDecls (decls : List (Decl .impure)) : List (Decl .impure) :=
  decls.map (foldDecl (table decls))

/-- The local declarations as ingest and its validator read them. -/
def localImpureDecls (env : Lean.Environment) : List (Decl .impure) :=
  foldDecls ((impureExt.getState env).toList.map Prod.snd)

end LeanNative.IR.ConstFold
