import LeanNative.Tests.RuntimeLawDriver
import LeanNative.Tests.StockCodegenPrograms
import LeanNative.Analysis.ObjTypes
import LeanNative.Transform.FoldScalarInit
import LeanNative.Transform.RangeSpec

/-! The laws that the theorems assume of C functions, tested against the compiled runtime.

`ExtRenameOn`, `ExtDeadOn`, `ExtNorm`, `ObjExt`, `SetterSpec`, `NatShimSpec` and `RangeShimSpec` are premises of
`PipelineUp.optimizeModule_refinesUp` about functions written in C. **This is testing, not proof**: a law can still
be false for an input that is not among the cases, and a law allows a function to have several results while a run
shows one. The table that this module prints says for each function and law how many cases ran.

The cases follow from the signature of a function. Its parameters come from the Lean declaration that is compiled
to it (what is erased, borrowed or consumed) and must agree with `RuntimeAbi` or `lean.h` as `ObjTypes.outside` reads
them. What a result must be is computed here from the tables that the laws quantify over (`Arith.eval`, `Cmp.eval`,
`ofNat`, `toNat`, `sizes`, `FoldScalarInit.shim`). `driver` (`RuntimeLawDriver`) runs each case in three states of
the memory. `ExtRenameOn` asks for the same outcome, up to addresses, in the first two, `ExtDeadOn` in the first and
the last. The driver links `runtime/lean_native_rt.c`, compiled with the flags of `build-exe`. -/
namespace LeanNative.Tests.RuntimeLaws
open Lean Meta
open LeanNative.IR (ScalarTy)
open LeanNative.Analysis.RangeFacts (Cmp Cmp.eval)
open LeanNative.Transform.RangeSpec (Arith cmpSym)
open LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

/-- The runtime functions that the 37 programs of the benchmark call after inlining, without the prefix
    `lean_native_rt_`, and the others that the laws name. -/
def names : List String := "
  alloc_closure apply_1 apply_2 apply_4 array_fget array_fget_borrowed array_fset array_get array_get_borrowed
  array_get_size array_pop array_propagate_mark array_push array_set array_size array_swap array_to_list
  array_uget_borrowed array_uset byte_array_fget byte_array_get byte_array_push byte_array_size closure_set ctor_set
  ctor_set_uint32 ctor_set_uint64 ctor_set_uint8 float_array_size get_stdout int32_sub int32_to_int64 int64_add
  int64_dec_lt io_mono_nanos_now mk_array mk_empty_array_with_capacity mk_empty_byte_array mk_empty_float_array nat_add
  nat_dec_eq nat_dec_le nat_dec_lt nat_div nat_log2 nat_mod nat_mul nat_shiftr nat_sub sarray_size st_ref_swap
  string_append string_dec_eq string_hash string_length string_mk string_push string_to_utf8 string_utf8_byte_size
  uint32_complement uint32_of_nat uint32_to_nat uint64_of_nat uint64_to_nat uint8_to_nat uint8_to_uint32 usize_of_nat
  box unbox is_scalar uint8_of_nat usize_to_nat uint16_to_nat ctor_set_uint16".split Char.isWhitespace
    |>.filter (!·.isEmpty) |>.map (·.toString) |>.toList

/-- An argument. The character is what the object is to others: `X` exclusive, `S` also held by the harness,
    `P` persistent, `L` an array with the linearity mark. -/
inductive V where
  | nat (mode : Char) (n : Nat)
  | word (n : Nat)
  | ctor (mode : Char) (tag : Nat) (objs : List V) (bytes : List Nat)
  | arr (mode : Char) (spare : Nat) (objs : List V)
  | bytes (mode : Char) (spare : Nat) (data : List Nat)
  | floats (mode : Char) (spare : Nat) (data : List Nat)
  | str (mode : Char) (spare : Nat) (s : String)
  | ref (mode : Char) (v : V)
  | clo (mode : Char) (code arity : Nat) (objs : List V)
  /-- The object of an earlier argument. -/
  | same (i : Nat)
  /-- The address of a function. -/
  | code (i : Nat)
  deriving Inhabited, BEq

def le (width n : Nat) : List Nat := (List.range width).map fun i => n >>> (8 * i) % 256
def hex (l : List Nat) : String :=
  if l.isEmpty then "-" else String.join (l.map fun b => String.ofList [Nat.digitChar (b / 16), Nat.digitChar (b % 16)])

mutual
/-- As the driver reads it. -/
def V.text : V → String
  | .nat m n => s!"{if n < 2 ^ 63 then "i" else "z"}{m} {n}"
  | .word n => s!"w {n}"
  | .ctor m t os bs => s!"c{m} {t} {os.length} {V.texts os}{hex bs}"
  | .arr m c os => (s!"a{m} {os.length + c} {os.length} {V.texts os}").trimAsciiEnd.toString
  | .bytes m c d => s!"b{m} {d.length + c} {hex d}"
  | .floats m c d => s!"f{m} {d.length + c} {hex (d.flatMap (le 8))}"
  | .str m c s =>
    let d := s.toUTF8.toList.map (·.toNat)
    s!"s{m} {d.length + 1 + c} {s.length} {hex d}"
  | .ref m v => s!"r{m} {v.text}"
  | .clo m f a os => (s!"k{m} {f} {a} {os.length} {V.texts os}").trimAsciiEnd.toString
  | .same i => s!"= {i}"
  | .code i => s!"F {i}"
def V.texts : List V → String
  | [] => ""
  | v :: l => v.text ++ " " ++ V.texts l
end

/-! ## Values for each type of parameter -/

inductive Kind where
  | nat | size | word (bytes : Nat) | char | any | array | bytes | floats | string | chars | ref
  /-- A `Nat` or word below the size of the container that is argument `of`. -/
  | below (of : Nat) (word : Bool)
  deriving BEq, Repr, Inhabited

def V.count : V → Option Nat
  | .arr _ _ l => l.length
  | .bytes _ _ l | .floats _ _ l => l.length
  | _ => none

def edges : List Nat :=
  [0, 1, 2, 3, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1,
    2 ^ 127, 2 ^ 200]

/-- Objects of every kind, for a parameter of any type. -/
def objects : List V :=
  let c := V.ctor 'X' 3 [.nat 'X' 5] [1, 2, 3, 4, 5, 6, 7, 8]
  [.nat 'X' 0, .nat 'X' 1, .nat 'X' (2 ^ 63 - 1), .nat 'X' (2 ^ 63), .nat 'S' (2 ^ 64 + 5), .ctor 'X' 0 [] [255, 0, 0, 0, 0, 0, 0, 0], c,
    .ctor 'S' 1 [c, .str 'S' 0 "é"] [], .ctor 'P' 2 [c, .nat 'X' 0] [], .str 'X' 3 "abc", .arr 'X' 1 [c, .nat 'X' 7],
    .bytes 'S' 0 [1, 2], .floats 'X' 0 [2 ^ 62], .clo 'X' 2 2 [c], .ref 'X' c]

def withModes {α : Type} (l : List α) (f : Char → Nat → α → V) (more : List Char := []) : List V :=
  l.flatMap fun a => [f 'X' 0 a, f 'S' 0 a, f 'X' 3 a, f 'P' 1 a] ++ more.map (f · 2 a)

def random (bits : Nat) : IO Nat := IO.rand 0 (2 ^ bits - 1)

/-- The values for a parameter, after the arguments `before`. -/
def Kind.pool (before : Array V) : Kind → IO (List V)
  | .nat => do
    if let some n := before.findSome? V.count then
      return ([0, 1, n - 1, n, 2 ^ 63 - 1, 2 ^ 64].eraseDups).map (.nat 'X')
    let l := edges ++ [← random 20, ← random 62, ← random 64, ← random 150]
    l.mapM fun n => return .nat (if n ≥ 2 ^ 63 && (← IO.rand 0 1) == 0 then 'S' else 'X') n
  | .size => return [0, 1, 2, 3, 100, 1000, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 64].map (.nat 'X')
  | .word b => do
    let l := (edges ++ [2 ^ 7, 2 ^ 8 - 1, 2 ^ 15, 2 ^ 16 - 1, 2 ^ 31 - 1]).map (· % 2 ^ (8 * b))
    return (l ++ [← random (8 * b), ← random (8 * b)]).eraseDups.map .word
  | .char => return [0, 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x10ffff].map .word
  | .any => return objects
  | .array => do
    let os := objects.toArray
    let l ← [0, 1, 2, 3, 5].mapM fun n => (List.range n).mapM fun _ => return os[← IO.rand 0 (os.size - 1)]!
    return withModes l .arr ['L']
  | .bytes => return withModes [[], [0], [255, 1], [1, 2, 3, 4, 5, 6, 7, 8, 9]] .bytes
  | .floats => return withModes [[], [0], [2 ^ 62, 2 ^ 64 - 1]] .floats
  | .string => return withModes ["", "a", "b", "ab", "é\x00z", "日本語 and 𝔸, longer than a word"] .str
  | .chars => return [[], ['a'], ['\x00', 'é'], ['日', '𝔸', 'x', Char.ofNat 0x10ffff]].flatMap fun l =>
      ['X', 'S', 'P'].map fun m => l.foldr (fun c t => .ctor m 1 [.nat 'X' c.toNat, t] []) (.nat 'X' 0)
  | .ref => return objects.take 9 |>.flatMap fun v => [.ref 'X' v, .ref 'S' v]
  | .below i w => do
    let n := (before[i]!.count).get!
    return ([0, n / 2, n - 1].eraseDups.filter (· < n)).map (if w then .word else .nat 'X')

/-- At most `n` elements, chosen at random. -/
def sample {α : Type} [Inhabited α] (l : Array α) (n : Nat) : IO (Array α) := do
  let mut l := l
  for i in [0 : min n l.size] do l := l.swapIfInBounds i (← IO.rand i (l.size - 1))
  return l.take n

/-- No function gets more cases than this. -/
def limit := 400

/-- All combinations of the values, and those where two arguments are one object. -/
def combine (kinds : List Kind) : IO (Array (List V)) := do
  let mut rows : Array (Array V) := #[#[]]
  for k in kinds do rows ← rows.flatMapM fun r => return (← k.pool r).toArray.map r.push
  let mut same := #[]
  if let [a, b] := kinds then if a == b && !(a matches .word _ | .char) then same := (← a.pool #[]).toArray.map fun v => [v, .same 0]
  return same ++ (← sample (rows.map (·.toList)) (limit - same.size))

/-! ## The signatures -/

/-- `b` and `o` are a borrowed and a consumed object, a digit is a word of so many bytes, `F` a code address. -/
structure Fn where
  /-- The C symbol. -/
  symbol : String
  /-- The function whose laws are tested: another one for a planted fault. -/
  law : String
  params : String
  ret : Char
  /-- How the caller reads the result: as `ret`, but for a planted fault. -/
  read : Char := ret
  cases : Array (List V)
  deriving Inhabited

def Fn.takesHeap (f : Fn) : Bool := f.params.any fun c => c == 'b' || c == 'o'

private def irType (e : Expr) (borrow : Bool) : Option Char :=
  match e.constName? with
  | some ``UInt8 => '1' | some ``UInt16 => '2' | some ``UInt32 => '4'
  | some ``UInt64 | some ``USize => '8'
  | some n => if [`obj, `tobj, `tagged].contains n then some (if borrow then 'b' else 'o') else none
  | none => none

private def kindOf (sized : Bool) (t : Expr) : MetaM Kind := do
  let word (n : Nat) := pure (Kind.word n)
  match t.getAppFn with
  | .fvar _ => return .any
  | .const n _ => match n with
    | ``Nat => return if sized then .size else .nat
    | ``UInt8 => word 1 | ``UInt32 | ``Int32 => word 4 | ``UInt64 | ``Int64 | ``USize => word 8 | ``UInt16 => word 2
    | ``Char => return .char | ``Inhabited => return .any | ``Array => return .array | ``ByteArray => return .bytes
    | ``FloatArray => return .floats | ``String => return .string | ``ST.Ref => return .ref
    | ``List => if t.appArg!.isConstOf ``Char then return .chars else throwError "no values of type {t}"
    | _ => throwError "no values of type {t}"
  | _ => throwError "no values of type {t}"

/-- Reads the declaration `n`: parameters and result in C, a kind of value for each parameter. A hypothesis
    `i < a.size` bounds the values of `i`; no other hypothesis is understood. -/
def readDecl (n : Name) : MetaM (String × Char × List Kind) := do
  let some sig ← Compiler.LCNF.getImpureSignature? n | throwError "{n} has no compiled signature"
  let some ret := irType sig.type false | throwError "{n} returns {sig.type}"
  forallTelescope (← getConstInfo n).type fun xs result => do
    let sized := [``Array, ``ByteArray, ``FloatArray].any (result.getAppFn.isConstOf ·)
    let mut kept := #[]
    let mut chars := ""
    let mut kinds : Array Kind := #[]
    for x in xs, p in sig.params do
      let t := (← inferType x).cleanupAnnotations
      if ← isProp t then
        let some (_, _, i, a) := t.app4? ``LT.lt | throwError "{n} assumes {t}"
        let some j := kept.findIdx? (i.containsFVar ·) | throwError "{n} assumes {t}"
        let some k := kept.findIdx? (a.containsFVar ·) | throwError "{n} assumes {t}"
        unless k < j && a.isApp && (a.getAppFn.constName?.map (·.getString!)) == some "size" do throwError "{n} assumes {t}"
        kinds := kinds.modify j fun old => .below k (old != .nat && old != .size)
      else if let some c := irType p.type p.borrow then
        kept := kept.push x.fvarId!
        chars := chars.push c
        kinds := kinds.push (← kindOf sized t)
      else unless p.type.isConstOf `lcErased do throwError "{n} takes {p.type}"
    return (chars, ret, kinds.toList)

/-- For each C symbol the declarations compiled to a call of it, with the number of their hypotheses. -/
def externs : MetaM (Std.HashMap String (Array Name)) := do
  let env ← getEnv
  return env.constants.fold (init := {}) fun m n _ =>
    match (getExternAttrData? env n).bind (getExternEntryFor · `c) with
    | some (.standard _ s) => m.insert s ((m.getD s #[]).push n)
    | _ => m

/-- The C type of a parameter or a result in `RuntimeAbi`. -/
private def abiType : LeanNative.Backend.LLVMAst.LLVMType → Char
  | .int .i8 => '1' | .int .i16 => '2' | .int .i32 => '4' | .int .i64 => '8' | .void => 'v' | .ptr _ => 'o' | _ => '?'

def imm (n : Nat) : V := .nat 'X' n

/-- A field of a constructor, or a word stored in it. -/
def scalars : List (ScalarTy × Nat) := [(.i8, 1), (.i16, 2), (.i32, 4), (.i64, 8)]

/-- Fresh objects with some scalar fields, the offset of one that is aligned, and a word of its type. -/
def setterCases (s : ScalarTy) : IO (Array (List V)) := do
  let mut l := #[]
  while l.size < 200 do
    let objs := [imm 9, .ctor 'X' 3 [] [], imm 0].take (← IO.rand 0 3)
    let field := do return (scalars[← IO.rand 0 3]!).1.byteSize
    let pre ← (List.range (← IO.rand 0 4)).mapM fun _ => field
    let post ← (List.range (← IO.rand 0 3)).mapM fun _ => field
    let off := 8 * objs.length + pre.sum
    if off % s.byteSize == 0 then
      let total := pre.sum + s.byteSize + post.sum
      let old ← (List.range ((total + 7) / 8 * 8)).mapM fun _ => IO.rand 0 255
      let vs ← (Kind.word s.byteSize).pool #[]
      l := l.push [.ctor 'X' (← IO.rand 0 5) objs old, .word off, vs[← IO.rand 0 (vs.length - 1)]!]
  return l

/-- The functions that no Lean declaration names: which objects they borrow, and their cases. -/
def byHand (f : String) : IO (Option (String × Array (List V))) := do
  let some' (a : String) (b : Array (List V)) := return some (a, b)
  let closures (k : Nat) : Array (List V) := Id.run do
    let mut l := #[]
    for m in ['X', 'S', 'P'] do
      -- too few arguments, all of them, and more than the function takes
      for arity in [1, 2, 3, 4, 5] do for fixed in List.range arity do for shift in [0, 5, 9] do
        if arity - fixed ≥ k then
          l := l.push (.clo m arity arity (objects.take fixed) :: ((objects ++ objects).drop shift).take k)
      if k > 1 then
        for v in objects.take 9 do
          l := l.push (.clo m 6 1 [] :: .clo 'X' k k [imm 1] :: (List.replicate (k - 1) v))
    return l
  match f with
  | "is_scalar" | "unbox" => some' "b" (objects.toArray.map ([·]) ++ (← Kind.nat.pool #[]).toArray.map ([·]))
  | "box" => some' "8" ((← (Kind.word 8).pool #[]).toArray.map ([·]))
  | "apply_1" => some' "oo" (closures 1)
  | "apply_2" => some' "ooo" (closures 2)
  | "apply_4" => some' "ooooo" (closures 4)
  | "alloc_closure" => some' "F44" <| Id.run do
    let mut l := #[]
    for a in [1, 2, 3, 4, 5] do for k in List.range a do l := l.push [.code a, .word a, .word k]
    return l
  | "closure_set" => some' "b4o" <| Id.run do
    let mut l := #[]
    for a in [2, 3, 5] do for i in List.range (a - 1) do for v in objects do
      l := l.push [.clo 'X' a a (List.replicate (a - 1) (imm 0)), .word i, v]
    return l
  | "ctor_set" => some' "b4o" <| Id.run do
    let mut l := #[]
    for a in [1, 2, 4] do for i in List.range a do for v in objects do for d in [[], le 8 77] do
      l := l.push [.ctor 'X' a (List.replicate a (imm 0)) d, .word i, v]
    return l
  | _ =>
    for (s, w) in scalars do
      if LeanNative.Transform.FoldScalarInit.shim s == some ("lean_native_rt_" ++ f) then
        return some (s!"b4{w}", ← setterCases s)
    return none

/-- Signature and cases of a function. All tables that know it must agree. -/
def function (decls : Std.HashMap String (Array Name)) (f : String) : MetaM Fn := do
  let symbol := "lean_native_rt_" ++ f
  let abi := LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? symbol
  let some outside := LeanNative.Analysis.ObjTypes.outside [] symbol | throwError "{symbol}: no signature"
  let ofAbi := abi.map fun a => (String.ofList (a.paramTys.map abiType), abiType a.retTy)
  let (params, ret, cases) ← do
    if let some (params, cases) ← byHand f then
      let some (_, r) := ofAbi | throwError "{symbol}: not in RuntimeAbi"
      pure (params, r, cases)
    else
      let compiled ← (decls.getD ("lean_" ++ f) #[]).filterM fun n => return (← Compiler.LCNF.getImpureSignature? n).isSome
      let found ← compiled.mapM fun n => do
        let proofs ← forallTelescope (← getConstInfo n).type fun xs _ => xs.filterM fun x => do isProp (← inferType x)
        return (proofs.size, n)
      let fewest := (found.map (·.1)).foldl min 9
      let sigs ← (found.filter (·.1 == fewest)).mapM (readDecl ·.2)
      let some (params, ret, _) := sigs[0]? | throwError "{symbol}: no Lean declaration is compiled to it"
      unless sigs.all fun s => s.1 == params && s.2.1 == ret do throwError "{symbol}: two signatures"
      let mut cases := #[]
      for kinds in (sigs.map (·.2.2)).toList.eraseDups do cases := cases ++ (← combine kinds)
      pure (params, ret, cases)
  let plain := params.map fun c => if c == 'b' || c == 'F' then 'o' else c
  let objs := params.toList.map fun c => c == 'b' || c == 'o'
  unless ofAbi.all (· == (plain, ret)) && outside == (objs, ret == 'o') do
    throwError "{symbol}: {params}>{ret} is not the signature in the tables, {ofAbi} and {outside}"
  if cases.isEmpty then throwError "{symbol}: no cases"
  return { symbol, law := symbol, params, ret, cases }

/-! ## The laws -/

inductive Law where
  | rename | dead | norm | objExt | setter | natShim | rangeShim
  deriving BEq, Repr, Inhabited

def laws : List (Law × String) := [(.rename, "Rename"), (.dead, "Dead"), (.norm, "Norm"), (.objExt, "ObjExt"),
  (.setter, "Setter"), (.natShim, "NatShim"), (.rangeShim, "RangeShim")]

/-- What a law says of the result: a word of the output, or a size below a bound. -/
inductive Want where
  | word (w : String)
  | size (hi : Nat)

private def small : V → Option Nat
  | .nat _ n => if n < 2 ^ 63 then some n else none
  | _ => none

private def bool (b : Bool) : Want := .word (if b then "w1" else "w0")

/-- `RangeShimSpec`, field by field. `none`: it says nothing of this call. -/
def rangeShim (f : String) (args : List V) : Option Want := do
  let a ← args[0]?
  if f == "lean_native_rt_is_scalar" then return bool (small a).isSome
  if f == "lean_native_rt_unbox" then return .word s!"w{← small a}"
  if f == "lean_native_rt_box" then
    if let .word n := a then if n < 2 ^ 63 then return .word s!"i{n}"
  if let some (_, hi) := LeanNative.Transform.RangeSpec.sizes.find? (·.1 == f) then return .size hi
  if let some (_, s) := LeanNative.Transform.RangeSpec.toNat.find? (·.1 == f) then
    if let .word n := a then
      let n := (s.clamp (BitVec.ofNat 64 n)).toNat
      if n < 2 ^ 63 then return .word s!"i{n}"
  let n ← small a
  if let some (_, s) := LeanNative.Transform.RangeSpec.ofNat.find? (·.1 == f) then
    return .word s!"w{(s.clamp (BitVec.ofNat 64 n)).toNat}"
  let m ← match args[1]? with
    | some (V.same _) => some n
    | some b => small b
    | none => none
  if let some op := LeanNative.Transform.RangeSpec.arith? f then
    if op.eval n m < 2 ^ 63 then return .word s!"i{op.eval n m}"
  return bool ((← LeanNative.Transform.RangeSpec.cmp? f).eval n m)

/-- `NatShimSpec` says of five functions what `RangeShimSpec` says of them. -/
def natShim (f : String) (args : List V) : Option Want :=
  if ["is_scalar", "unbox", "nat_dec_eq", "nat_sub", "uint64_of_nat"].any (f == "lean_native_rt_" ++ ·) then
    rangeShim f args else none

/-- `SetterSpec`: unit, and the object with that field replaced. -/
def setter (f : String) (args : List V) : Option (List String) := do
  let (s, _) ← scalars.find? fun s => LeanNative.Transform.FoldScalarInit.shim s.1 == some f
  let [.ctor _ tag objs old, .word off, .word w] := args | none
  let at' := off - 8 * objs.length
  let new := old.take at' ++ le s.byteSize w ++ old.drop (at' + s.byteSize)
  let show' : V → String
    | .nat _ n => s!"i{n} "
    | .ctor _ t _ _ => s!"(c{t} 1 0 - ) "
    | _ => "?"
  let d := if new.isEmpty then "-" else hex new
  return words s!"v (c{tag} 1 {objs.length} {String.join (objs.map show')}{d} )"
where words (s : String) := (s.splitOn " ").filter (· != "")

/-- The functions that each law on values names. -/
def speaks : Law → String → Bool
  | .setter, f => LeanNative.Transform.FoldScalarInit.shims.contains f
  | .natShim, f => (natShim f [.nat 'X' 0, .nat 'X' 0]).isSome
  | .rangeShim, f => LeanNative.Transform.RangeSpec.shims.contains f
  | _, _ => false

/-- One call in one state of the memory. -/
structure Outcome where
  address : String
  register : Nat
  /-- The result, then the objects that are still referred to. `none`: the call ended the process. -/
  rest : Option (List String)
  deriving Inhabited

def Outcome.read (line : String) : IO Outcome := do
  match (line.splitOn " ").filter (· != "") with
  | ["STOP", code] =>
    -- The runtime ends the process with 1. Anything else is a crash or a time-out.
    unless code == "1" do throw <| IO.userError s!"a call ended with {code}"
    return ⟨"0", 0, none⟩
  | a :: r :: rest => return ⟨a, r.toNat!, some rest⟩
  | _ => throw <| IO.userError s!"the driver printed {line}"

inductive Verdict where
  | silent | holds | fails
  deriving BEq

/-- Does the law hold for this call, as far as the three runs show? -/
def judge (f : Fn) (args : List V) (runs : List Outcome) (law : Law) : Verdict := Id.run do
  let of (b : Bool) : Verdict := if b then .holds else .fails
  let [a, b, c] := runs | return .fails
  let done := runs.filterMap (·.rest)
  let wanted : Option Want → Verdict
    | none => .silent
    | some w => of <| done.all fun r => match w, r[0]? with
      | .word w, some r => r == w
      | .size hi, some r => r.startsWith "i" && (r.drop 1).toNat?.any (· ≤ hi)
      | _, none => false
  if done.isEmpty then return .silent
  return match law with
  | .rename => of (a.rest == b.rest)
  | .dead => of (a.rest == c.rest)
  | .norm => of <| runs.all fun r => r.rest.isNone || r.register < 2 ^ (8 * (f.ret.toNat - '0'.toNat))
  | .objExt => of <| done.all (!·.contains "!")
  | .setter => match setter f.law args with
    | none => .silent
    | some w => of (done.all (· == w))
  | .natShim => wanted (natShim f.law args)
  | .rangeShim => wanted (rangeShim f.law args)

/-- Why no run can test a law for a function; the keys are explained below the table. -/
def untestable (f : Fn) : Law → Option String
  | .rename | .dead =>
    if f.law == "lean_native_rt_io_mono_nanos_now" then some "time"
    else if f.law == "lean_native_rt_get_stdout" then some "global" else none
  | .norm => if f.ret == 'v' || f.ret == 'o' then some "no word"
    else if f.ret == '1' || f.ret == '2' then none else some "full"
  | .objExt => if f.ret == 'o' || f.takesHeap then none else some "no object"
  | _ => none

def notes := "A number: cases that ran, all as the law says. `.`: the law does not speak of the function.
Norm: the word that a compiled caller gets. On x86-64 Linux C functions do leave upper bits of the register set, and
the caller drops them, so only a caller that reads a wider type than the function returns can break it.
ObjExt: tested is a bit more than the law says, that each object is a number or the address of a cell.
Not testable by a run:
  time       the result is the time, so it differs between runs. The laws allow several results.
  global     the result is a handle that the runtime holds, not a cell of the heap of the model.
  no word    `ExtNorm` limits words; the result is an object or nothing.
  full       the C type of the result has as many bits as the caller reads, so no result breaks the law.
  no object  neither a parameter nor the result is an object.
stops: cases where the runtime ended the process in all three runs (a size too large); there the laws say nothing."

/-! ## The test -/

/-- The C text that holds the table of the functions and calls them. To `clang` a call with a narrow result is what
    it is in the emitted LLVM text: `call zeroext i8`. -/
def dispatch (fs : Array Fn) : String :=
  let cty (c : Char) := match c with
    | '1' => "uint8_t" | '2' => "uint16_t" | '4' => "uint32_t" | '8' => "uint64_t" | _ => "void *"
  let one (i : Nat) (f : Fn) :=
    let ps := f.params.toList.map cty
    let args := ps.zipIdx.map fun (t, j) => s!"({t})a[{j}]"
    let r := if f.ret == 'v' then "void" else cty f.read
    let result := if f.read == 'o' then "(size_t)" else ""
    let call := s!"(({r} (*)({", ".intercalate (if ps.isEmpty then ["void"] else ps)})){f.symbol})({", ".intercalate args})"
    if f.ret == 'v' then s!"  case {i}: {call}; return 0;\n" else s!"  case {i}: return {result}{call};\n"
  let ret (f : Fn) := if f.law == "lean_native_rt_alloc_closure" then 'c' else f.ret
  "#include <lean/lean.h>\n#include <stdlib.h>\n" ++ String.join (fs.toList.map fun f => s!"extern void {f.symbol}(void);\n") ++
  "static const struct { const char *params; char ret; } FNS[] = {\n" ++
  String.join (fs.toList.map fun f => s!"  \{\"{f.params}\", '{ret f}'},\n") ++ "};\n" ++
  "static uint64_t call(unsigned f, uint64_t *a) {\n  switch (f) {\n" ++
  String.join (fs.toList.zipIdx.map fun (f, i) => one i f) ++ "  }\n  exit(95);\n}\n"

/-- The functions that `runtime/lean_native_rt.c` does not define: the emitter calls that of `lean.h`. -/
def headerCalls (fs : Array Fn) : String :=
  let cty (c : Char) := match c with
    | '1' => "uint8_t" | '2' => "uint16_t" | '4' => "uint32_t" | '8' => "uint64_t" | _ => "lean_object *"
  "#include <lean/lean.h>\n" ++ String.join (fs.toList.map fun f =>
    let ps := f.params.toList.map cty |>.zipIdx
    s!"{cty f.ret} {f.symbol}({", ".intercalate (ps.map fun (t, i) => s!"{t} a{i}")}) \{ return lean_{f.symbol.drop 15}({", ".intercalate (ps.map fun (_, i) => s!"a{i}")}); }\n")

/-- The planted faults, and the laws that must fail for each. -/
def faults : List (String × List Law) := [("nat_sub", [.natShim, .rangeShim]), ("nat_dec_lt", [.rangeShim]),
  ("ctor_set_uint16", [.setter]), ("ctor_set_uint8", [.setter]), ("string_hash", [.rename, .dead]),
  ("mk_array", [.dead, .objExt]), ("nat_log2", [.objExt]), ("string_dec_eq", [.norm])]

/-- `unbox` of a pointer returns half its address. `ExtRenameOn A` is false for an `A` that holds it, and
    `RangeShimSpec` lets it return any word there. -/
def known : List (String × Law) := [("lean_native_rt_unbox", .rename), ("lean_native_rt_unbox", .dead)]

def pad (n : Nat) (s : String) : String := s.pushn ' ' (n - s.length)

/-- Compiles and links the driver, runs all cases in the three states and returns the outcomes of each. -/
def execute (h : Harness) (fs : Array Fn) : IO (Array (List Outcome)) := do
  let sysroot ← resolveLeanSysroot
  let clang ← resolveClangBin sysroot
  let builtin := sysroot / "include" / "clang"
  let flags := #["-O3", "-DNDEBUG", "-I", (sysroot / "include").toString] ++
    if clang == (sysroot / "bin" / "clang").toString && (← builtin.pathExists) then #["-isystem", builtin.toString] else #[]
  let inHeader := fs.filter fun f => f.symbol == f.law && (LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? f.symbol).isNone
  IO.FS.writeFile (h.path "driver.c") (dispatch fs ++ driver)
  IO.FS.writeFile (h.path "planted.c") planted
  IO.FS.writeFile (h.path "header.c") (headerCalls inHeader)
  let sources := [("driver", h.path "driver.c"), ("planted", h.path "planted.c"), ("header", h.path "header.c"),
    ("runtime", (← resolveRuntimeCPath).toString)]
  for (o, c) in sources do discard <| runCheckedCmd clang (#["-c"] ++ flags ++ #[c, "-o", h.path s!"{o}.o"])
  linkWithLeanRuntime sysroot clang LeanNative.IR.TargetArch.hostDefault true
    ((sources.map fun s => h.path s!"{s.1}.o").toArray ++ #["-o", h.path "laws"])
  let lines := fs.toList.zipIdx.flatMap fun (f, i) =>
    f.cases.toList.map fun c => s!"{i} {" ".intercalate (c.map V.text)}\n"
  IO.FS.writeFile (h.path "cases") (String.join lines)
  let runs ← ["0", "1", "2"].mapM fun variant => do
    discard <| runCheckedCmd (h.path "laws") #[h.path "cases", variant, h.path variant]
    let l ← IO.FS.lines (h.path variant)
    unless l.size == lines.length do throw <| IO.userError s!"{lines.length} cases, {l.size} outcomes"
    l.mapM Outcome.read
  let [a, b, c] := runs | throw <| IO.userError "not three runs"
  return (a.zip (b.zip c)).map fun (a, b, c) => [a, b, c]

run_cmd Elab.Command.liftTermElabM do
  IO.setRandSeed 20261227
  for f in LeanNative.Transform.RangeSpec.shims ++ LeanNative.Transform.FoldScalarInit.shims do
    unless names.any ("lean_native_rt_" ++ · == f) do throwError "{f}: a law names it, and it is not tested"
  let decls ← externs
  let real ← names.toArray.mapM fun f => function decls f
  let bad := faults.toArray.map fun (f, _) =>
    let r := (real.find? (·.symbol == "lean_native_rt_" ++ f)).get!
    { r with symbol := "bad_" ++ f, read := if f == "string_dec_eq" then '8' else r.ret }
  let fs := real ++ bad
  withHarness fun h => do
    let outcomes ← execute h fs
    let mut table := pad 30 "" ++ String.join (laws.map (pad 11 ·.2)) ++ "stops\n"
    let mut failures : List String := []
    let mut at' := 0
    let mut total := 0
    for f in fs do
      let mine := (f.cases.zip (outcomes.extract at' (at' + f.cases.size)))
      at' := at' + f.cases.size
      let isReal := f.symbol == f.law
      if isReal then total := total + f.cases.size
      -- Without other addresses the comparison would say nothing.
      if mine.any fun (_, r) => r.any (·.address != "0") && r[0]!.address == r[1]!.address && r.all (·.rest.isSome) then
        h.fail s!"{f.symbol}: the same address in two runs"
      let stops := (mine.filter fun (_, r) => r.all (·.rest.isNone)).size
      if stops == mine.size then h.fail s!"{f.symbol}: every call ended the process"
      let mut row := ""
      let mut failing : List Law := []
      for (law, title) in laws do
        if let some why := untestable f law then row := row ++ pad 11 why; continue
        let verdicts := mine.map fun (c, r) => (c, r, judge f c r law)
        let wrong := verdicts.filter (·.2.2 == .fails)
        let ran := (verdicts.filter (·.2.2 != .silent)).size
        if ran == 0 && speaks law f.law then h.fail s!"{f.symbol}, {title}: no case is one that the law speaks of"
        let text (c : List V) := " ".intercalate (c.map V.text)
        if let some (c, r, _) := wrong.toList.mergeSort (fun a b => (text a.1).length ≤ (text b.1).length) |>.head? then
          failing := failing ++ [law]
          row := row ++ pad 11 "FAILS"
          let runs := r.map fun o => s!"\n    register {o.register}, {o.rest.elim "stops" (" ".intercalate ·)}"
          failures := failures ++ [s!"{f.symbol}, {title}: {wrong.size} of {ran} cases, the shortest: {text c}{String.join runs}\n"]
        else row := row ++ pad 11 (if ran == 0 then "." else toString ran)
      if isReal then
        table := table ++ pad 30 (f.symbol.drop 15).toString ++ row ++ (if stops == 0 then "" else toString stops) ++ "\n"
        let expected := (known.filter (·.1 == f.symbol)).map (·.2)
        unless failing == expected do h.fail s!"{f.symbol}: laws that fail: {repr failing}, known: {repr expected}"
      else
        let expected := (faults.find? fun x => "bad_" ++ x.1 == f.symbol).get!.2
        unless failing == expected do h.fail s!"{f.symbol}: laws that fail: {repr failing}, planted: {repr expected}"
    IO.println s!"The laws about C functions, tested (no proof): {names.length} functions, {total} cases, seed 20261227\n\n{table}\n{notes}\n\nFailures, those of the planted faults (`bad_`) included:\n{String.join failures}"

end LeanNative.Tests.RuntimeLaws
