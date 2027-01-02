import LeanNative.Tests.RuntimeLawDriver
import LeanNative.Tests.StockCodegenPrograms
import LeanNative.Analysis.ObjTypes
import LeanNative.Transform.FoldScalarInit
import LeanNative.Transform.RangeSpec
import LeanNative.Transform.UnboxScalarArray
import LeanNative.Transform.BitpackArray
import LeanNative.Transform.UnpackLoops

/-! The laws that the theorems assume of C functions, tested against the compiled runtime.

`ExtRenameOn`, `ExtDeadOn`, `ExtNorm`, `ObjExt`, `SetterSpec`, `RangeShimSpec` and `ArrayShimSpec` are premises of
`PipelineUp.optimizeModule_refinesUp` about functions written in C, and with `ObjSetterSpec`, `ObjDeleteSpec` and
`NatWordSpec` of `UnpackLoopsPass.optimizeAll_refinesUp`. The cases for `ShimAgreeOn.del` test `ObjDeleteSpec`, those for
`NatShimSpec.cast` test `NatWordSpec`. `NatShimSpec` is a premise of the theorem about the pass `NatCountdownSpec`, which
the pipeline does not run. `Frame` is what the LNIR0 rules, and the laws `inc`, `dec` and
`exclusive` of `RtLawsOn`, say of persistent objects. **This is testing, not proof**: a law can still
be false for an input that is not among the cases, and a law allows a function to have several results while a run
shows one. The table that this module prints says for each function and law how many cases ran; `notes` says what no
column checks.

The functions are those of `RuntimeAbi` and `ObjTypes.headerFns`, so a new entry there is tested or the build fails;
`excluded` lists the others, each with the reason. The cases follow from the signature of a function. Its parameters
come from the Lean declaration that is compiled to it (what is erased, borrowed or consumed) and must agree with
`RuntimeAbi` or `lean.h` as `ObjTypes.outside` reads them. What a result must be is computed here from the tables that
the laws quantify over (`Arith.eval`, `Cmp.eval`, `ofNat`, `toNat`, `sizes`, `FoldScalarInit.shim`). `driver`
(`RuntimeLawDriver`) runs each case in three states of the memory. `ExtRenameOn` asks for the same outcome, up to
addresses, in the first two, `ExtDeadOn` in the first and the last. The driver links `runtime/lean_native_rt.c`,
compiled with the flags of `build-exe`, and calls each function through its C prototype. -/
namespace LeanNative.Tests.RuntimeLaws
open Lean Meta
open LeanNative.IR (ScalarTy)
open LeanNative.Analysis.RangeFacts (Cmp Cmp.eval)
open LeanNative.Transform.RangeSpec (Arith cmpSym)
open LeanNative.Driver.BuildExe LeanNative.Tests.StockCodegen

/-- What the tables of the compiler know and this test does not call, with the reason. -/
def excluded : List (String × String) :=
  let all (why fs : String) := (fs.splitOn " ").map (·, why)
  all "reads or changes the world outside the process" "io_getenv io_rename" ++
  all "an instruction of the IR, not a call; the fields of its result are unset until the next instructions"
    "alloc_ctor reuse_or_alloc_ctor" ++
  all "has a precondition that the generator of cases does not understand"
    ("nat_div_exact int_div_exact string_from_utf8_unchecked string_utf8_get_fast string_utf8_next_fast " ++
     "string_get_byte_fast string_uget_byte_fast string_memcmp string_memcmp_compare string_memcmp_lt")

/-- Every runtime function that the compiler can emit a call of, without the prefix `lean_native_rt_`. -/
def tables : List String :=
  (LeanNative.Backend.RuntimeAbi.allRuntimeShimAbis.map (·.symbol) ++
    LeanNative.Analysis.ObjTypes.headerFns.flatMap (·.2)).eraseDups.map fun s => (s.drop 15).toString

def names : List String := tables.filter fun f => !excluded.any (·.1 == f)

/-- An argument. The character is what the object is to others: `X` exclusive, `S` also held by the harness,
    `P` persistent, `L` an array with the linearity mark, `E` a persistent reference whose value was taken out. -/
inductive V where
  | nat (mode : Char) (n : Nat)
  | int (mode : Char) (n : Int)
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
  /-- The same without a reference of its own: a pointer that no count knows of. -/
  | raw (i : Nat)
  /-- A pointer to an object that is freed before the call. -/
  | gone (v : V)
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
  | .int m n => s!"j{m} {n}"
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
  | .raw i => s!"@ {i}"
  | .gone v => s!"d {v.text}"
  | .code i => s!"F {i}"
def V.texts : List V → String
  | [] => ""
  | v :: l => v.text ++ " " ++ V.texts l
end

/-! ## Values for each type of parameter -/

inductive Kind where
  | nat | size | word (bytes : Nat) | char | any | array | bytes | floats | string | chars | ref
  | int | bool | float (bytes : Nat) | list
  /-- An array of bytes or of floats, as objects. -/
  | byteItems | floatItems
  /-- A `Nat` below `2 ^ n`. -/
  | bits (n : Nat)
  /-- A `Nat` or word below the size of the container that is argument `of`. -/
  | below (of : Nat) (word : Bool)
  deriving BEq, Repr, Inhabited

def Kind.isObject : Kind → Bool
  | .word _ | .char | .bool | .float _ | .below _ true => false
  | _ => true

def V.count : V → Option Nat
  | .arr _ _ l => l.length
  | .bytes _ _ l | .floats _ _ l => l.length
  | .str _ _ s => s.utf8ByteSize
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

/-- Persistent objects of every kind. `lean_mark_persistent` marks what they hold. -/
def persistents : List V :=
  let c := V.ctor 'X' 3 [.nat 'X' 5] [1, 2, 3, 4, 5, 6, 7, 8]
  [.nat 'P' (2 ^ 64 + 5), .int 'P' (-(2 ^ 70)), .ctor 'P' 0 [] [1, 0, 0, 0, 0, 0, 0, 0], .ctor 'P' 1 [c, .str 'S' 0 "é"] [],
    .str 'P' 3 "abc", .arr 'P' 1 [c, .arr 'X' 0 [c]], .bytes 'P' 0 [1, 2], .floats 'P' 0 [2 ^ 62], .clo 'P' 2 2 [c], .ref 'P' c]

def withModes {α : Type} (l : List α) (f : Char → Nat → α → V) (more : List Char := []) : List V :=
  l.flatMap fun a => [f 'X' 0 a, f 'S' 0 a, f 'X' 3 a, f 'P' 1 a] ++ more.map (f · 2 a)

def imm (n : Nat) : V := .nat 'X' n

def random (bits : Nat) : IO Nat := IO.rand 0 (2 ^ bits - 1)

/-- The values for a parameter, after the arguments `before`. -/
def Kind.pool (before : Array V) : Kind → IO (List V)
  | .nat => do
    if let some n := before.findSome? V.count then
      return ([0, 1, n - 1, n, 2 ^ 63 - 1, 2 ^ 64].eraseDups).map (.nat 'X')
    let l := edges ++ [← random 20, ← random 62, ← random 64, ← random 150]
    l.mapM fun n => return .nat (if n ≥ 2 ^ 63 && (← IO.rand 0 1) == 0 then 'S' else 'X') n
  | .int => do
    let l := (edges.map Int.ofNat ++ [1, 2, 3, 2 ^ 31, 2 ^ 31 + 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64, 2 ^ 127].map fun n : Nat => -(n : Int)) ++
      [(← random 31 : Int), -(← random 31 : Int), (← random 150 : Int), -(← random 150 : Int)]
    l.mapM fun n => return .int (if (← IO.rand 0 1) == 0 then 'S' else 'X') n
  | .bits n => return (edges.filter (· < 2 ^ n)).map (.nat 'X')
  | .bool => return [.word 0, .word 1]
  | .float b =>
    let l : List Float := [0, -0.0, 1, -1.5, 0.1, 3e9, -3e9, 1e19, -1e19, 1e39, 1 / 0, -1 / 0, 0 / 0, 1e-310]
    return l.map fun x => .word (if b == 8 then x.toBits.toNat else x.toFloat32.toBits.toNat)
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
  | .byteItems => return withModes [[], [imm 0], [imm 255, imm 1, imm 7]] .arr ['L']
  | .floatItems => return withModes [[], [.ctor 'X' 0 [] (le 8 0)], [.ctor 'S' 0 [] (le 8 (2 ^ 62)), .ctor 'P' 0 [] (le 8 7)]] .arr ['L']
  | .bytes => return withModes [[], [0], [255, 1], [1, 2, 3, 4, 5, 6, 7, 8, 9]] .bytes
  | .floats => return withModes [[], [0], [2 ^ 62, 2 ^ 64 - 1]] .floats
  | .string => return withModes ["", "a", "b", "ab", "é\x00z", "日本語 and 𝔸, longer than a word"] .str
  | .chars => return [[], ['a'], ['\x00', 'é'], ['日', '𝔸', 'x', Char.ofNat 0x10ffff]].flatMap fun l =>
      ['X', 'S', 'P'].map fun m => l.foldr (fun c t => .ctor m 1 [.nat 'X' c.toNat, t] []) (.nat 'X' 0)
  | .list => return [[], [imm 1], objects.take 5].flatMap fun l =>
      ['X', 'S', 'P'].map fun m => l.foldr (fun c t => .ctor m 1 [c, t] []) (.nat 'X' 0)
  | .ref => return objects.take 9 |>.flatMap fun v => [.ref 'X' v, .ref 'S' v, .ref 'P' v]
  | .below i w => do
    let n := (before[i]!.count).get!
    return ([0, n / 2, n - 1].eraseDups.filter (· < n)).map (if w then .word else .nat 'X')

/-- At most `n` elements, chosen at random. -/
def sample {α : Type} [Inhabited α] (l : Array α) (n : Nat) : IO (Array α) := do
  let mut l := l
  for i in [0 : min n l.size] do l := l.swapIfInBounds i (← IO.rand i (l.size - 1))
  return l.take n

/-- No signature gets more cases than this; one without an object gets a quarter of them. -/
def limit := 400

/-- An unmarked object is written into a persistent reference. C gives such an object a multi-threaded count, and there is no
    model of that and no way for the driver to read it. -/
def shares : List V → Bool
  | .ref 'P' _ :: l | .ref 'E' _ :: l => l.any fun
    | .ctor 'P' .. => false
    | .nat _ n => n ≥ 2 ^ 63
    | _ => true
  | _ => false

/-- All combinations of the values, and those where two arguments are one object. -/
def combine (f : String) (kinds : List Kind) : IO (Array (List V)) := do
  let mut rows : Array (Array V) := #[#[]]
  -- An exponent or a shift of 2 ^ 62 bits says nothing of the function but that memory is finite.
  let huge := f == "nat_pow" || f == "nat_shiftl" || f == "nat_powmod"
  for k in kinds do
    let few := huge && rows[0]!.size == 1
    rows ← rows.flatMapM fun r => do
      let vs ← if few then pure ([0, 1, 2, 3, 64, 100].map imm) else k.pool r
      return vs.toArray.map r.push
    -- Many arguments: a sample at each step.
    rows ← sample rows (10 * limit)
  if kinds.contains .any then rows := rows.filter (!shares ·.toList)
  -- `lean_st_ref_put` asserts that a persistent reference is empty, as `take` leaves it.
  if f == "st_ref_put" then rows := rows.map (·.map fun | .ref 'P' v => .ref 'E' v | v => v)
  let mut same := #[]
  if let [a, b] := kinds then if a == b && a.isObject && !huge then same := (← a.pool #[]).toArray.map fun v => [v, .same 0]
  return same ++ (← sample (rows.map (·.toList)) (if kinds.any (·.isObject) then limit - same.size else limit / 4))

/-! ## The signatures -/

/-- `b` and `o` are a borrowed and a consumed object, a digit is a word of so many bytes, `d` a `double`, `f` a
    `float`, `F` a code address, `v` nothing. -/
structure Fn where
  /-- The C symbol. -/
  symbol : String
  /-- The function whose laws are tested: another one for a planted fault. -/
  law : String
  params : String
  ret : Char
  cases : Array (List V)
  deriving Inhabited

def Fn.takesHeap (f : Fn) : Bool := f.params.any fun c => c == 'b' || c == 'o'

private def irType (e : Expr) (borrow : Bool) : Option Char :=
  match e.constName? with
  | some ``UInt8 => '1' | some ``UInt16 => '2' | some ``UInt32 => '4'
  | some ``UInt64 | some ``USize => '8'
  | some ``Float => 'd' | some ``Float32 => 'f'
  | some n => if [`obj, `tobj, `tagged].contains n then some (if borrow then 'b' else 'o') else none
  | none => none

private def kindOf (sized : Bool) (t : Expr) : MetaM Kind := do
  let word (n : Nat) := pure (Kind.word n)
  match t.getAppFn with
  | .fvar _ => return .any
  | .const n _ => match n with
    | ``Nat => return if sized then .size else .nat
    | ``String.Pos.Raw => return .nat | ``Int => return .int | ``Bool => return .bool
    | ``Float => return .float 8 | ``Float32 => return .float 4
    | ``BitVec => return .bits (t.appArg!.nat?.getD 64)
    | ``UInt8 | ``Int8 => word 1 | ``UInt16 | ``Int16 => word 2 | ``UInt32 | ``Int32 => word 4
    | ``UInt64 | ``Int64 | ``USize | ``ISize => word 8
    | ``Char => return .char | ``Inhabited => return .any | ``ByteArray => return .bytes
    | ``FloatArray => return .floats | ``String => return .string | ``ST.Ref => return .ref
    | ``Array => match t.appArg! with
      | .const ``UInt8 _ => return .byteItems
      | .const ``Float _ => return .floatItems
      | .fvar _ => return .array
      | _ => throwError "no values of type {t}"
    | ``List => match t.appArg! with
      | .const ``Char _ => return .chars
      | .fvar _ => return .list
      | _ => throwError "no values of type {t}"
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
    let arities := if k ≤ 5 then [1, 2, 3, 4, 5] else [k, k + 1, k + 2].filter (· ≤ 16)
    let mut l := #[]
    for m in ['X', 'S', 'P'] do
      -- too few arguments, all of them, and more than the function takes
      for arity in arities do for fixed in List.range arity do for shift in [0, 5, 9] do
        if arity - fixed ≥ k then
          l := l.push (.clo m arity arity (objects.take fixed) :: ((objects ++ objects ++ objects).drop shift).take k)
      if k > 1 then
        for v in objects.take 9 do
          l := l.push (.clo m 17 1 [] :: .clo 'X' k k [imm 1] :: (List.replicate (k - 1) v))
      if k == 2 then for v in objects do l := l.push [.clo m 2 2 [], v, v]
    return l
  let ctors : List V := objects.filter (· matches .ctor ..)
  let heap : List V := objects.filter fun | .nat _ n => n ≥ 2 ^ 63 | _ => true
  if f.startsWith "apply_" then
    let k := (f.drop 6).toNat!
    return ← some' ("".pushn 'o' (k + 1)) (closures k)
  match f with
  | "box_uint32" => some' "4" ((← (Kind.word 4).pool #[]).toArray.map ([·]))
  | "box_uint64" | "box_usize" => some' "8" ((← (Kind.word 8).pool #[]).toArray.map ([·]))
  | "unbox_uint64" | "unbox_usize" => some' "b" <| (← (Kind.word 8).pool #[]).toArray.flatMap fun
    | .word n => #[[.ctor 'X' 0 [] (le 8 n)], [.ctor 'S' 0 [] (le 8 n)]]
    | _ => #[]
  | "inc" | "is_exclusive_obj" | "obj_tag" => some' "b" ((objects ++ persistents).toArray.map ([·]))
  | "dec" => some' "o" ((objects ++ persistents).toArray.map ([·]))
  | "inc_ref" => some' "b" ((heap ++ persistents).toArray.map ([·]))
  | "dec_ref" => some' "o" ((heap ++ persistents).toArray.map ([·]))
  | "del_object" =>
    let childA := V.ctor 'X' 2 [] [42, 0, 0, 0, 0, 0, 0, 0]
    let childB := V.ctor 'X' 4 [] [99, 1, 0, 0, 0, 0, 0, 0]
    let delPool : List V :=
      ((edges.filter (· < 2 ^ 63)).map (V.nat 'X')) ++
        (ctors.filter fun | V.ctor 'X' .. => true | _ => false) ++
        [V.ctor 'X' 1 [childA] [9, 0, 0, 0, 0, 0, 0, 0],
         V.ctor 'X' 5 [childA, childB] []]
    some' "o" (delPool.toArray.map ([·]))
  | "ctor_num_objs" => some' "b" (ctors.toArray.map ([·]))
  | "ctor_set_tag" => some' "b1" (ctors.toArray.flatMap fun c => #[[c, .word 0], [c, .word 9], [c, .word 243]])
  | "ctor_get" => some' "b4" <| Id.run do
    let mut l := #[]
    for m in ['X', 'S', 'P'] do for v in objects do for i in [0, 1] do l := l.push [.ctor m 1 [v, .str 'X' 0 "a"] [7, 0, 0, 0, 0, 0, 0, 0], .word i]
    return l
  | "ptr_eq" => some' "bb" (objects.toArray.flatMap fun v => #[[v, v], [v, .same 0], [v, .nat 'X' 1]])
  | "ctor_set_usize" => some' "b48" <| (← setterCases .i64).map fun
    | [c, .word off, v] => [c, .word (off / 8), v]
    | l => l
  | "is_scalar" | "unbox" | "unbox_uint32" => some' "b" (objects.toArray.map ([·]) ++ (← Kind.nat.pool #[]).toArray.map ([·]))
  | "box" => some' "8" ((← (Kind.word 8).pool #[]).toArray.map ([·]))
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
    -- the limits of `ObjSetterSpec`: the tag, the number of fields, the last index
    let kid := V.ctor 'X' 3 [.str 'X' 0 "a"] []
    for t in [0, 243] do for (a, is) in [(1, [0]), (2, [0, 1]), (255, [0, 1, 127, 128, 254])] do for i in is do
      for d in [[], le 8 77] do for v in [imm 1, kid, .str 'S' 0 "b", .gone (.str 'X' 0 "c"), .gone (.ctor 'X' 0 [] []), .raw 0] do
        l := l.push [.ctor 'X' t (List.replicate a (imm 0)) d, .word i, v]
    -- the field holds an object before
    for i in [0, 1, 2] do for v in objects ++ [.gone kid, .raw 0] do
      l := l.push [.ctor 'X' 1 [kid, .str 'S' 0 "b", .nat 'X' (2 ^ 64)] [], .word i, v]
    return l
  | _ =>
    for (s, w) in scalars do
      if LeanNative.Transform.FoldScalarInit.shim s == some ("lean_native_rt_" ++ f) then
        return some (s!"b4{w}", ← setterCases s)
      if f == s!"ctor_get_uint{8 * w}" then return some ("b4", (← setterCases s).map (·.take 2))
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
      let mut sigs := #[]
      let mut why := m!"no Lean declaration is compiled to it"
      for (n, d) in found do
        if n == fewest then
          -- A declaration on a type that `kindOf` does not know: another one may give the cases.
          try sigs := sigs.push (← readDecl d) catch e => why := e.toMessageData
      let some (params, ret, _) := sigs[0]? | throwError "{symbol}: {why}"
      unless sigs.all fun s => s.1 == params && s.2.1 == ret do throwError "{symbol}: two signatures"
      let mut cases := #[]
      for kinds in (sigs.map (·.2.2)).toList.eraseDups do cases := cases ++ (← combine f kinds)
      pure (params, ret, cases)
  let plain := params.map fun c => if c == 'b' || c == 'F' then 'o' else c
  let objs := params.toList.map fun c => c == 'b' || c == 'o'
  unless ofAbi.all (· == (plain, ret)) && outside == (objs, ret == 'o') do
    throwError "{symbol}: {params}>{ret} is not the signature in the tables, {ofAbi} and {outside}"
  if cases.isEmpty then throwError "{symbol}: no cases"
  return { symbol, law := symbol, params, ret, cases }

/-! ## The laws -/

inductive Law where
  | rename | dead | norm | objExt | setter | objSetter | delShallow | natShim | rangeShim | sum | arrayShim
  /-- `Frame`, for the objects with the persistent mark: they stay as they are. -/
  | frame
  /-- No law: the memory of the test's allocator is as it left it. -/
  | memory
  /-- No law: the runtime said why it ended the process. -/
  | stops
  deriving BEq, Repr, Inhabited

def laws : List (Law × String) := [(.rename, "Rename"), (.dead, "Dead"), (.norm, "Norm"), (.objExt, "ObjExt"),
  (.setter, "Setter"), (.objSetter, "ObjSetter"), (.delShallow, "DelShallow"), (.natShim, "NatShim"),
  (.rangeShim, "RangeShim"), (.sum, "Sum"), (.arrayShim, "ArrayShim"), (.frame, "Frame"), (.memory, "memory"), (.stops, "stops")]

/-- What a law says of a call: the result, and that the heap is as before. -/
inductive Want where
  | word (w : String)
  /-- Some word: `RangeShimSpec` lets `unbox` return any for a pointer. -/
  | any
  /-- Here the law leaves the heap open; that it is as before is asked by the test alone. -/
  | size (hi : Nat)

private def small : V → Option Nat
  | .nat _ n => if n < 2 ^ 63 then some n else none
  | _ => none

private def number : V → Option Nat
  | .nat _ n => some n
  | _ => none

private def bool (b : Bool) : Want := .word (if b then "w1" else "w0")

/-- `RangeShimSpec`, field by field. `none`: it says nothing of this call. -/
def rangeShim (f : String) (args : List V) : Option Want := do
  let a ← args[0]?
  if f == "lean_native_rt_is_scalar" then return bool (small a).isSome
  if f == "lean_native_rt_unbox" then return (small a).elim .any fun n => .word s!"w{n}"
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
    match rangeShim f args with
    | some .any => none
    | w => w
  else none

/-- The laws `Q → the call has a result with Q`: a call that ends the process breaks them. The other fields of
    `RangeShimSpec`, and `SetterSpec`, say something only of a call that has a result. -/
def demands (law : Law) (f : String) : Bool :=
  law == .delShallow || law == .natShim || law == .rangeShim && ["is_scalar", "unbox", "box"].any (f == "lean_native_rt_" ++ ·)

/-- `SetterSpec`: the objects after the call, and the bytes that changed. The object has exactly that field replaced and
    all others are as they were. -/
def setter (f : String) (args : List V) : Option (List String × List String) := do
  let (s, _) ← scalars.find? fun s => LeanNative.Transform.FoldScalarInit.shim s.1 == some f
  let [.ctor _ tag objs old, .word off, .word w] := args | none
  let at' := off - 8 * objs.length
  let new := old.take at' ++ le s.byteSize w ++ old.drop (at' + s.byteSize)
  -- `setterCases` has at most one field that is a heap object, a constructor without fields.
  let show' : V → String
    | .nat _ n => s!"i{n} "
    | _ => "#1 "
  let kids := String.join <| objs.map fun
    | .ctor _ t _ _ => s!" #1 (c{t} 1 0 - )"
    | _ => ""
  let d := if new.isEmpty then "-" else hex new
  -- The header has 8 bytes, and so has each field that is an object.
  let changed := (old.zip new).zipIdx.filterMap fun ((a, b), i) =>
    if a == b then none else some s!"#0+{8 + 8 * objs.length + i}={hex [b]}"
  return (words s!"#0 (c{tag} 1 {objs.length} {String.join (objs.map show')}{d} ){kids}", changed)
where words (s : String) := (s.splitOn " ").filter (· != "")

mutual
/-- How many objects of the input an argument stands for. -/
def V.cells : V → Nat
  | .nat _ n => if n < 2 ^ 63 then 0 else 1
  | .int _ n => if -(2 ^ 31) ≤ n && n < 2 ^ 31 then 0 else 1
  | .word _ | .same _ | .raw _ | .code _ => 0
  | .ctor _ _ l _ | .arr _ _ l | .clo _ _ _ l => 1 + V.cellsOf l
  | .bytes .. | .floats .. | .str .. => 1
  | .ref _ v => 1 + v.cells
  | .gone v => v.cells

/-- The same for a list of arguments. -/
def V.cellsOf : List V → Nat
  | [] => 0
  | v :: l => v.cells + V.cellsOf l
end

/-- `ObjSetterSpec`: the bytes that change in the memory of the input, given the addresses of its objects. No others
    change, so the counts of the old and of the new object stay as they are. The object has one reference, the index is
    in range, the tag is that of a constructor and there are at most 255 fields. -/
def objSetter (f : String) (args : List V) (addresses : List Nat) : Option (List String) := do
  if f != LeanNative.Transform.UnpackLoops.setter then none else
  let [.ctor 'X' tag objs _, .word i, v] := args | none
  unless i < objs.length && tag < 244 && objs.length < 256 do none
  -- the word that stands for `v`, the first object of which is number `k` of the input
  let word (v : V) (k : Nat) : Option Nat := match v with
    | .word _ | .same _ | .code _ => none
    | .raw j => if j == 0 then addresses[0]? else none
    | v => match small v with
      | some n => some (2 * n + 1)
      | none => addresses[k]?
  let old ← word (← objs[i]?) (1 + V.cellsOf (objs.take i))
  let new ← word v (1 + V.cellsOf objs)
  return ((le 8 old).zip (le 8 new)).zipIdx.filterMap fun ((a, b), j) =>
    if a == b then none else some s!"#0+{8 + 8 * i + j}={hex [b]}"

/-- `ShimAgree.del` (`lean_native_rt_del_object`): on an immediate scalar the heap is untouched; on an exclusive
    constructor cell `#0`, `#0` is freed (`#0 freed`, change `#0-`) while every heap-allocated child cell `#1 ..`
    survives live with unchanged RC (`1`) and contents (distinguishing shallow `lean_del_object` from recursive
    `lean_dec`). -/
def delShallow (f : String) (args : List V) : Option (List String × List String) := do
  guard (f == "lean_native_rt_del_object")
  match args with
  | [.nat 'X' n] =>
    guard (n < 2 ^ 63)
    return ([], [])
  | [.ctor 'X' _ objs _] =>
    let heapKids := objs.filterMap fun
      | .ctor 'X' t [] bs => some (t, bs)
      | _ => none
    guard (heapKids.length == (objs.filter fun | .nat _ n => n ≥ 2 ^ 63 | _ => true).length)
    let kidsStr := String.join <| heapKids.zipIdx.map fun ((t, bs), i) =>
      let d := if bs.isEmpty then "-" else hex bs
      s!" #{i + 1} (c{t} 1 0 {d} )"
    return (words s!"#0 freed{kidsStr}", ["#0-"])
  | _ => none
where words (s : String) := (s.splitOn " ").filter (· != "")

/-- The functions that each law on values names. -/
def arrayShimSyms : List String :=
  (LeanNative.Transform.UnboxScalarArray.arraySyms ++
    LeanNative.Transform.BitpackArray.bitpackSyms).eraseDups

def speaks : Law → String → Bool
  | .setter, f => LeanNative.Transform.FoldScalarInit.shims.contains f
  | .objSetter, f => f == LeanNative.Transform.UnpackLoops.setter
  | .delShallow, f => f == "lean_native_rt_del_object"
  | .natShim, f => (natShim f [.nat 'X' 0, .nat 'X' 0]).isSome
  | .rangeShim, f => LeanNative.Transform.RangeSpec.shims.contains f
  | .sum, f => f == "lean_native_rt_nat_add"
  | .arrayShim, f => arrayShimSyms.contains f
  | .frame, f => ["inc", "dec", "inc_ref", "dec_ref", "is_exclusive_obj"].any (f == "lean_native_rt_" ++ ·)
  | _, _ => false

/-- What the driver says of a call that returned. -/
structure Done where
  /-- The addresses of the objects of the input. -/
  addresses : List Nat
  result : List String
  /-- What became of each object of the input, and is that what it was before? -/
  heap : List String
  same : Bool
  /-- The bytes that changed in the cells that were there before the call. -/
  changes : List String
  /-- New objects in use, those of them that nothing refers to, and all cells that the call asked for, those counted
      that are free again. -/
  live : String
  lost : String
  made : String
  /-- Is the memory between the cells, and that of freed ones, as the allocator left it? -/
  intact : Bool
  /-- Is every persistent object of the input in use, with the bytes that it had? `none`: the input has none. -/
  kept : Option Bool
  deriving Inhabited

/-- One call in one state of the memory. -/
inductive Outcome where
  | done (d : Done)
  /-- The call ended the process, with this code and message. -/
  | stop (said : String)
  deriving Inhabited

/-- With one of these the runtime ends a process that asks for too much memory. -/
def tooLarge : List String :=
  ["1 INTERNAL PANIC: out of memory", "1 INTERNAL PANIC: integer overflow in runtime computation"]

def Outcome.read (line : String) : IO Outcome := do
  let words := (line.splitOn " ").map (·.trimAscii.toString) |>.filter (· != "")
  match words with
  | "STOP" :: code :: said =>
    -- A crash or a time-out is a failure of any test, the planted faults included.
    unless code == "1" do throw <| IO.userError s!"ended with {code} {" ".intercalate said}"
    return .stop (" ".intercalate (code :: said))
  | _ =>
    let [a, result, heap, changes, [same, live, lost, made, intact, kept]] := words.splitOn "|"
      | throw <| IO.userError s!"the driver printed {line}"
    return .done { addresses := a.filterMap (·.toNat?), result, heap, changes, live, lost, made,
                   same := same == "same", intact := intact == "intact",
                   kept := if kept == "-" then none else some (kept == "kept") }

def Outcome.done? : Outcome → Option Done
  | .done d => some d
  | .stop _ => none

def Outcome.text : Outcome → String
  | .stop said => s!"stops: {said}"
  | .done d => " ".intercalate (d.result ++ ["|"] ++ d.heap ++ ["|"] ++ d.changes ++
      ["|", s!"new {d.live}, lost {d.lost}, made {d.made}{if d.intact then "" else ", not intact"}{if d.kept == some false then ", persistent object lost" else ""}"])

/-- In what way a call breaks a law. -/
inductive Why where
  /-- It ends the process where the law demands a result, or in one of two compared runs only. -/
  | stop
  /-- It ends the process without one of the messages in `tooLarge`. -/
  | message
  /-- Another result. -/
  | result
  /-- The results of two runs differ, and each is what `unbox` makes of the address of its argument (`ofAddress`). -/
  | address
  /-- Another heap: a byte of an object of the input, or the objects as decoded. -/
  | heap
  /-- A new object where the law allows none, also if it is free again; or two runs that keep different numbers. -/
  | allocation
  /-- A word that stands for an object is neither a small number nor an object in use. -/
  | object
  /-- A write to memory of the allocator, or a cell freed that was not in use. -/
  | memory
  deriving BEq, Repr, Inhabited

/-- Without the namespace. -/
private def plain {α : Type} [Repr α] (a : α) : String := (reprStr a).replace "LeanNative.Tests.RuntimeLaws." ""

/-- `[]`: the law holds. `none`: it says nothing of this call. -/
abbrev Verdict := Option (List Why)

/-- What `unbox` and `unbox_uint32` return for a pointer to the first object of the input. -/
def ofAddress (f : String) (d : Done) : Option (List String) := do
  let half := (← d.addresses.head?) / 2
  if f == "lean_native_rt_unbox" then return [s!"w{half}"]
  if f == "lean_native_rt_unbox_uint32" then return [s!"w{half % 2 ^ 32}"]
  none

/-- `ArrayShimSpec`: checks each of the 11 array shims against its heap/result postcondition on a completed run `d`. -/
def arrayShimCheck (f : String) (args : List V) : Option (Done → List Why) := do
  let isArrHdr (s : String) : Bool := s.startsWith "(a"
  let all (l : List (Bool × Why)) : List Why := l.filterMap fun (ok, w) => if ok then none else some w
  let unchanged (d : Done) :=
    all [(d.same && d.changes.isEmpty, .heap), (d.made == "0", .allocation), (d.intact, .memory)]
  let isArrBody (len : Nat) (wantElems : List String) (toks : List String) : Bool :=
    match toks with
    | hdr :: "1" :: lenS :: capS :: rest =>
      isArrHdr hdr && lenS == s!"{len}" && capS.toNat?.any (· ≥ len) && rest == wantElems ++ [")"]
    | _ => false
  if f == "lean_native_rt_mk_empty_array_with_capacity" then
    let [a] := args | none
    let cap ← small a
    return fun d =>
      let resOk := match d.result with
        | [hdr, "1", "0", capS, ")"] => isArrHdr hdr && capS == s!"{cap}"
        | _ => false
      all [(resOk, .result), (d.heap.isEmpty && d.same && d.changes.isEmpty, .heap),
        (d.live == "1" && d.lost == "0" && d.made == "1", .allocation), (d.intact, .memory)]
  else if f == "lean_native_rt_mk_array" then
    let [a, b] := args | none
    let len ← small a
    let v ← small b
    return fun d =>
      all [(isArrBody len (List.replicate len s!"i{v}") d.result, .result),
        (d.heap.isEmpty && d.same && d.changes.isEmpty, .heap),
        (d.live == "1" && d.lost == "0" && d.made == "1", .allocation), (d.intact, .memory)]
  else if f == "lean_native_rt_array_push" then
    let [.arr 'X' _ elems, b] := args | none
    let ns ← elems.mapM small
    let v ← small b
    let len' := ns.length + 1
    let wantElems := (ns ++ [v]).map (s!"i{·}")
    return fun d =>
      if d.result == ["#0"] then
        let heapOk := match d.heap with
          | "#0" :: body => isArrBody len' wantElems body
          | _ => false
        all [(heapOk, .heap), (d.live == "0" && d.lost == "0" && d.made == "0", .allocation), (d.intact, .memory)]
      else if isArrBody len' wantElems d.result then
        all [(d.heap == ["#0", "freed"] && d.changes == ["#0-"], .heap),
          (d.live == "1" && d.lost == "0" && d.made == "1", .allocation), (d.intact, .memory)]
      else
        all [(false, .result), (d.intact, .memory)]
  else if f == "lean_native_rt_array_fget_borrowed" || f == "lean_native_rt_array_fget" then
    let [.arr _ _ elems, idxV] := args | none
    let idx ← small idxV
    guard (idx < elems.length)
    let v ← small elems[idx]!
    return fun d => all [(d.result == [s!"i{v}"], .result)] ++ unchanged d
  else if f == "lean_native_rt_array_uget_borrowed" || f == "lean_native_rt_array_uget" then
    let [.arr _ _ elems, .word idx] := args | none
    let ns ← elems.mapM small
    guard (idx < ns.length)
    return fun d => all [(d.result == [s!"i{ns[idx]!}"], .result)] ++ unchanged d
  else if f == "lean_native_rt_array_fset" then
    let [.arr mode spare elems, idxV, valV] := args | none
    guard (mode == 'X' || mode == 'S' || mode == 'P')
    let idx ← small idxV
    guard (idx < elems.length)
    let v ← small valV
    let len := elems.length
    let cap := len + spare
    -- Render original `#0` slots, post-`fset` slots, post-call heap kid entries, and freed kid changes (`#k-`).
    let rec renderFset : List V → Nat → Nat →
        Option (List String × List String × List String × List String)
      | [], _, _ => some ([], [], [], [])
      | e :: es, j, nextId =>
        if let some m := small e then do
          let (origSl, resSl, kd, fr) ← renderFset es (j + 1) nextId
          let rTok := if j == idx then s!"i{v}" else s!"i{m}"
          some (s!"i{m}" :: origSl, rTok :: resSl, kd, fr)
        else match e with
          | .ctor 'X' t [] bs => do
            guard (mode == 'X' || mode == 'S')
            let (origSl, resSl, kd, fr) ← renderFset es (j + 1) (nextId + 1)
            let dHex := if bs.isEmpty then "-" else hex bs
            let rTok := if j == idx then s!"i{v}" else s!"#{nextId}"
            if mode == 'X' && j == idx then
              some (s!"#{nextId}" :: origSl, rTok :: resSl,
                [s!"#{nextId}", "freed"] ++ kd, s!"#{nextId}-" :: fr)
            else
              let kRc := if mode == 'S' && j != idx then "2" else "1"
              some (s!"#{nextId}" :: origSl, rTok :: resSl,
                [s!"#{nextId}", s!"(c{t}", kRc, "0", dHex, ")"] ++ kd, fr)
          | _ => none
    let (origSlots, resSlots, kidToks, freedChanges) ← renderFset elems 0 1
    if mode == 'X' then
      return fun d =>
        let heapOk := match d.heap with
          | "#0" :: hdr :: "1" :: lenS :: capS :: rest =>
            isArrHdr hdr && lenS == s!"{len}" && capS == s!"{cap}" &&
              rest == resSlots ++ [")"] ++ kidToks
          | _ => false
        let freedOk := freedChanges.all (d.changes.contains ·)
        all [(d.result == ["#0"], .result), (heapOk && freedOk, .heap),
          (d.live == "0" && d.lost == "0" && d.made == "0", .allocation), (d.intact, .memory)]
    else
      let origRc := if mode == 'S' then "1" else "0"
      return fun d =>
        let heapOk := match d.heap with
          | "#0" :: hdr :: rcS :: lenS :: capS :: rest =>
            isArrHdr hdr && rcS == origRc && lenS == s!"{len}" && capS == s!"{cap}" &&
              rest == origSlots ++ [")"] ++ kidToks
          | _ => false
        all [(isArrBody len resSlots d.result, .result), (heapOk, .heap),
          (d.live == "1" && d.lost == "0" && d.made == "1", .allocation), (d.intact, .memory)]
  else if f == "lean_native_rt_array_uset" then
    let [.arr 'X' spare elems, .word idx, valV] := args | none
    let ns ← elems.mapM small
    guard (idx < ns.length)
    let v ← small valV
    let len := ns.length
    let cap := len + spare
    let wantElems := (ns.set idx v).map (s!"i{·}") ++ [")"]
    return fun d =>
      let heapOk := match d.heap with
        | "#0" :: hdr :: "1" :: lenS :: capS :: rest =>
          isArrHdr hdr && lenS == s!"{len}" && capS == s!"{cap}" && rest == wantElems
        | _ => false
      all [(d.result == ["#0"], .result), (heapOk, .heap),
        (d.live == "0" && d.lost == "0" && d.made == "0", .allocation), (d.intact, .memory)]
  else if f == "lean_native_rt_array_size" then
    let [.arr _ _ elems] := args | none
    return fun d => all [(d.result == [s!"w{elems.length}"], .result)] ++ unchanged d
  else if f == "lean_native_rt_array_get_size" then
    let [.arr _ _ elems] := args | none
    return fun d => all [(d.result == [s!"i{elems.length}"], .result)] ++ unchanged d
  else
    none

/-- Does the law hold for this call, as far as the three runs show? If not, in what way? -/
def judge (f : Fn) (args : List V) (runs : List Outcome) (law : Law) : Verdict := Id.run do
  let [a, b, c] := runs | return some [.stop]
  let done := runs.filterMap (·.done?)
  let all (l : List (Bool × Why)) : List Why := l.filterMap fun (ok, w) => if ok then none else some w
  let each (g : Done → List Why) : Verdict := if done.isEmpty then none else some (done.flatMap g).eraseDups
  -- The heap of the model is the same only if the next free address is, so a temporary object counts.
  let unchanged (d : Done) := all [(d.same && d.changes.isEmpty, .heap), (d.made == "0", .allocation), (d.intact, .memory)]
  -- One of the two has a result: then the other must have it too, and the same.
  let alike (a b : Outcome) : Verdict := match a.done?, b.done? with
    | none, none => none
    | some x, some y =>
      -- What is accepted by `known` is no comparison, so each of the two runs must also leave the heap as it was.
      let known := ofAddress f.law x == some x.result && ofAddress f.law y == some y.result
      let ways := all [(x.result == y.result, if known then .address else .result), (x.heap == y.heap, .heap),
        (x.live == y.live && x.lost == y.lost, .allocation)]
      some (ways ++ if known then unchanged x ++ unchanged y else []).eraseDups
    | _, _ => some [.stop]
  let wanted : Option Want → Verdict
    | none => none
    | some w =>
      if demands law f.law && done.length != runs.length then some [.stop]
      else each fun d => match w, d.result with
        | .word w, r => all [(r == [w], .result)] ++ unchanged d
        | .any, r => all [(r matches [_] && r.all (·.startsWith "w"), .result)] ++ unchanged d
        | .size hi, r => all [(r matches [_] && r.all (fun r => r.startsWith "i" && (r.drop 1).toNat?.any (· ≤ hi)), .result)] ++ unchanged d
  return match law with
  | .rename => alike a b
  | .dead => alike a c
  | .norm => none
  -- The runtime need not look at a pointer that it stores, so an object that is gone may stay in the heap.
  | .objExt => if args.any (· matches .gone _) then none else each fun d => all [(!(d.result ++ d.heap).contains "!", .object)]
  | .setter => (setter f.law args).bind fun (heap, changes) => each fun d =>
      all [(d.result == ["v"], .result), (d.heap == heap && d.changes == changes, .heap), (d.made == "0", .allocation),
        (d.intact, .memory)]
  | .objSetter => if (objSetter f.law args (List.replicate 4096 0)).isNone then none else each fun d =>
      all [(d.result == ["v"], .result), (some d.changes == objSetter f.law args d.addresses, .heap),
        (d.made == "0", .allocation), (d.intact, .memory)]
  | .delShallow =>
    match delShallow f.law args with
    | none => none
    | some (heap, changes) =>
      if done.length != runs.length then some [.stop]
      else each fun d =>
        all [(d.result == ["v"], .result), (d.heap == heap && d.changes == changes, .heap), (d.made == "0", .allocation),
          (d.intact, .memory)]
  | .natShim => wanted (natShim f.law args)
  | .rangeShim => wanted (rangeShim f.law args)
  | .sum => if !speaks .sum f.law then none else each fun d =>
      let above (r : String) := !r.startsWith "i" || (r.drop 1).toNat?.any fun r => (args.filterMap number).all (· ≤ r)
      all [(d.result.all above, .result)]
  | .arrayShim => (arrayShimCheck f.law args).bind each
  | .frame => if done.all (·.kept.isNone) then none else each fun d =>
      -- The law `exclusive` of `RtLawsOn`: LNIR0 calls no marked cell exclusive.
      let shared := f.law != "lean_native_rt_is_exclusive_obj" || d.result == ["w0"]
      all [(d.kept == some true, .heap), (shared, .result)]
  | .memory => each fun d => all [(d.intact, .memory)]
  | .stops => if done.length == runs.length then none else some <| all [(runs.all fun
    | .stop said => tooLarge.contains said
    | _ => true, .message)]

/-- Why no run can test a law for a function; the keys are explained below the table. -/
def untestable (f : Fn) : Law → Option String
  | .rename | .dead =>
    if ["io_mono_nanos_now", "io_mono_ms_now"].any (f.law == "lean_native_rt_" ++ ·) then some "time"
    else if ["get_stdin", "get_stdout", "get_stderr"].any (f.law == "lean_native_rt_" ++ ·) then some "global" else none
  | .norm => some (if f.ret == 'v' || f.ret == 'o' then "no word" else "type")
  | .objExt => if f.ret == 'o' || f.takesHeap then none else some "no object"
  | _ => none

def notes := "A number: cases of which the law says something, all as it says. `.`: it says nothing of the function.
Rename, Dead: the same result and the same heap in two runs. An object of the input has a name, so it counts which of
two equal ones comes back; each one is compared after the call, also if it was dropped or freed.
Norm: no run can break it. The compiler checks that the C type of the result has the width of the table (`type`).
What the law says of words in the heap is not checked.
How many objects the call made and freed again is not compared: these two laws leave it open.
They say nothing of what is right: a function that does the same wrong thing in all runs breaks neither.
ObjExt: each object is a small number or a cell in use. Not asked of a call that gets a pointer to a freed object.
Setter: exactly that word at that place, all other bytes as before, no object made. The result is `void`.
ObjSetter: the word that stands for the object, at that field, no other byte of the input, no count, no object made.
Also when the pointer is one to a freed object or to the object itself. Asked only of an object with one reference, a
tag below 244, at most 255 fields and an index in range.
DelShallow: `lean_native_rt_del_object` leaves the heap unchanged on tagged scalars and frees only cell `#0` on an
exclusive constructor while every heap-allocated child cell survives live with unchanged RC and bytes.
NatShim, RangeShim: the result, and the heap as before (also for the sizes, where the law leaves it open). A call without
a result breaks NatShim, and RangeShim for `is_scalar`, `unbox` and `box`. For the other functions RangeShim says
something only of a call with a result, so there a stop does not count.
Sum: `SumLaw` of `RangeSpecBack`. If the result of `nat_add` is a small number, no summand is above it.
ArrayShim: the 11 array shims of `ArrayShimSpec` (`mk_empty_array_with_capacity`, `mk_array`, `array_push` across both
spare-capacity in-place append and zero-capacity relocation freeing `#0`, `array_fget`, `array_fget_borrowed`,
`array_uget`, `array_uget_borrowed`, `array_fset` across all-immediate and mixed arrays, `array_uset`, `array_size`
returning a `usize` word, and `array_get_size`).
The heap as before: each byte of each cell of the input, header, padding and unused capacity included, no field left
out; and the call asked for no cell, not even one that is free again at its end. The digits of a big number are not in
its cell but in memory that GMP takes with `malloc`. They are compared too, except space behind the last digit in use.
Frame: each object of the input with the persistent mark (`m_rc = 0`) is in use after the call and has the bytes that it
had, and `is_exclusive_obj` answers 0 for it. The number counts the cases with such an object. Before each call everything
below an object that `lean_mark_persistent` marked is marked too. FAILS stands at the functions of `writers`.
memory: no law. For every function, in each run that has a result, the memory of the test's allocator is as it left it:
the size and the mark in front of each cell, the filling behind it, all bytes of freed cells, and up to 4096 bytes of
free memory on each side; and no cell was freed twice. See below for what is not looked at.
stops: no law. Cases in which the runtime ended the process, each time with its message for a size that is too large,
written by that very call. Another end of the process fails the test. One that is not in all runs breaks Rename or Dead.
Not testable by a run:
  time       the result is the time, so it differs between runs. The laws allow several results.
  global     the result is a handle that the runtime holds, not a cell of the heap of the model.
  no word    `ExtNorm` limits words; the result is an object or nothing.
  no object  neither a parameter nor the result is an object.
Not checked at all:
  - inputs that are not among the cases, and other results that a law allows for the same input;
  - a dependence on addresses that the three addresses of each object do not show;
  - the allocator: the test has its own, which never hands out a cell twice. mimalloc is not tested;
  - the contents of a new object that nothing refers to. It is counted;
  - for a law that lets the heap change, or compares two runs: the unused capacity of arrays and strings, and the words
    that hold addresses (the pointer to the digits of a big number, the class and data of an external object, the code
    of a closure other than those of the test). Headers, contents, sizes and capacities are compared;
  - writes outside the memory of the test's allocator (variables of the runtime and the C libraries, constants of
    `Init`, the stack), in it further than 4096 bytes from the cells, and such as leave the same bytes at the end;
  - memory that C or C++ code takes by other ways than the runtime's allocator for objects (`malloc`, `new`);
  - where a pointer out of that memory comes from. What it points to is decoded like any object, and a pointer that
    cannot be read is a failure. The functions for which this happened are listed below;
  - the slots that `alloc_closure` leaves unset: the test fills them, as the compiled code does next;
  - functions outside the tables of the compiler: stock code of `Init` and `Std`, and other externs of a program;
  - closures with more than 16 parameters, threads, and exponents or left shifts above 100."

/-! ## The test -/

private def cType : Char → String
  | '1' => "uint8_t" | '2' => "uint16_t" | '4' => "uint32_t" | '8' => "uint64_t" | 'd' => "double" | 'f' => "float"
  | 'v' => "void" | 'F' => "void *" | _ => "lean_object *"

/-- The planted faults, the function that each stands for, and the laws that must fail for it, no others, each in
    exactly these ways over all cases. -/
def faults : List (String × String × List (Law × List Why)) := [
  ("nat_sub", "nat_sub", [(.natShim, [.result]), (.rangeShim, [.result])]),
  ("nat_sub_exit", "nat_sub", [(.natShim, [.stop]), (.stops, [.message])]),
  ("nat_add", "nat_add", [(.sum, [.result])]),
  ("nat_dec_lt", "nat_dec_lt", [(.rangeShim, [.result])]),
  ("box_exit", "box", [(.rangeShim, [.stop]), (.stops, [.message])]),
  ("box_memory", "box", [(.rangeShim, [.stop])]),
  -- With the tag 0 an array counts as a constructor, and the addresses in it as bytes.
  ("unbox_tag", "unbox",
    [(.rename, [.address, .heap]), (.dead, [.address, .heap]), (.objExt, [.object]), (.rangeShim, [.heap]), (.frame, [.heap])]),
  ("unbox_rc", "unbox",
    [(.rename, [.address, .heap]), (.dead, [.address, .heap]), (.rangeShim, [.heap]), (.frame, [.heap])]),
  ("is_scalar_tag", "is_scalar",
    [(.rename, [.heap]), (.dead, [.heap]), (.objExt, [.object]), (.natShim, [.heap]), (.rangeShim, [.heap]),
      (.frame, [.heap])]),
  ("is_scalar_rc", "is_scalar", [(.natShim, [.heap]), (.rangeShim, [.heap]), (.frame, [.heap])]),
  ("is_scalar_other", "is_scalar", [(.natShim, [.heap]), (.rangeShim, [.heap])]),
  ("obj_tag", "obj_tag", [(.memory, [.memory])]),
  ("array_get_size", "array_get_size", [(.rangeShim, [.heap]), (.arrayShim, [.heap]), (.frame, [.heap])]),
  ("ctor_set_uint16", "ctor_set_uint16", [(.setter, [.heap])]),
  ("ctor_set_uint16_wide", "ctor_set_uint16", [(.setter, [.heap])]),
  ("ctor_set_uint16_temp", "ctor_set_uint16", [(.setter, [.allocation])]),
  ("ctor_set_uint8", "ctor_set_uint8", [(.setter, [.heap])]),
  ("ctor_set_uint32", "ctor_set_uint32", [(.setter, [.heap])]),
  ("ctor_set_uint64", "ctor_set_uint64", [(.setter, [.memory]), (.memory, [.memory])]),
  ("ctor_set_inc", "ctor_set", [(.objSetter, [.heap, .memory]), (.frame, [.heap]), (.memory, [.memory])]),
  ("ctor_set_dec", "ctor_set", [(.objSetter, [.heap])]),
  ("ctor_set_index", "ctor_set", [(.objSetter, [.heap])]),
  ("ctor_set_tag243", "ctor_set", [(.objSetter, [.heap])]),
  ("ctor_set_dead", "ctor_set", [(.objSetter, [.heap])]),
  ("string_hash", "string_hash", [(.rename, [.result]), (.dead, [.result])]),
  ("apply_2", "apply_2", [(.rename, [.result, .heap])]),
  ("array_pop", "array_pop", [(.rename, [.heap]), (.dead, [.heap])]),
  ("mk_array", "mk_array", [(.dead, [.result]), (.objExt, [.object]), (.arrayShim, [.result])]),
  ("string_length", "string_length", [(.dead, [.stop])]),
  ("uint32_complement", "uint32_complement", [(.stops, [.message])]),
  ("uint32_complement_free", "uint32_complement", [(.memory, [.memory])]),
  ("dec_counts", "dec", [(.frame, [.heap])]),
  ("dec_frees", "dec", [(.frame, [.heap])]),
  ("is_exclusive_obj", "is_exclusive_obj", [(.frame, [.result])]),
  ("array_pop_in_place", "array_pop", [(.frame, [.heap])]),
  ("unbox_uint32", "unbox_uint32", [(.rename, [.address]), (.dead, [.stop])]),
  ("unbox_uint32_rc", "unbox_uint32", [(.rename, [.address, .heap]), (.dead, [.address, .heap]), (.frame, [.heap])]),
  ("nat_log2", "nat_log2", [(.objExt, [.object])]),
  ("del_object_dec", "del_object", [(.delShallow, [.heap])]),
  ("array_uset", "array_uset", [(.arrayShim, [.heap])])]

/-- `unbox` and `unbox_uint32` of a pointer return half its address, or the lower half of that. `ExtRenameOn A` and
    `ExtDeadOn A` are false for an `A` that holds one of them. `RangeShimSpec` lets `unbox` return any word there.
    Accepted are exactly so many cases in which nothing but that result differs and each run leaves the heap as it was. -/
def known : List (String × Law × List Why × Nat) :=
  [("lean_native_rt_unbox", 21), ("lean_native_rt_unbox_uint32", 20)].flatMap fun (f, n) =>
    [(f, .rename, [.address], n), (f, .dead, [.address], n)]

/-- The functions that write to a persistent object, with the number of cases. `ctor_set_tag` tests no count: its caller
    must own the object alone, and LNIR0 has no rule for a marked one (`heapTagSet`). A persistent reference, such as one
    that an `initialize` made, is still written by `put`, `swap` and `take`. So the premise of `OmniEval.frame` on declared
    functions is false for these three in a heap with such a reference. No simulation proof has that premise. -/
def writers : List (String × Law × List Why × Nat) :=
  [("ctor_set_tag", 3), ("st_ref_swap", 33), ("st_ref_take", 9), ("st_ref_put", 36)].map fun (f, n) =>
    ("lean_native_rt_" ++ f, .frame, [.heap], n)

/-- Has the runtime a function of its own for this one, or does the emitter call that of `lean.h`? -/
private def cName (symbol : String) : String :=
  if (LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? symbol).isSome then symbol else s!"lean_{symbol.drop 15}"

/-- The prototypes: those that `lean_native_rt.c` writes for its functions, and for each planted fault the type of the
    function that it stands for. `lean.h` has the others. -/
def prototypes (runtime : String) : String :=
  "#include <lean/lean.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
  String.join ((runtime.splitOn "\n").filter (fun l => l.startsWith "LEAN_EXPORT " && l.trimAscii.toString.endsWith ");") |>.map (· ++ "\n")) ++
  String.join (faults.map fun (bad, f, _) => s!"__typeof__({cName ("lean_native_rt_" ++ f)}) bad_{bad};\n")

/-- The C text that holds the table of the functions and calls them, each through its own prototype. The compiler
    checks that the prototype is the type that `RuntimeAbi`, or the Lean declaration, gives. -/
def dispatch (fs : Array Fn) : String :=
  let one (i : Nat) (f : Fn) :=
    let args := f.params.toList.zipIdx.map fun (c, j) => match c with
      | 'd' => s!"to_d(a[{j}])" | 'f' => s!"to_f(a[{j}])" | c => s!"({cType c})a[{j}]"
    let c := if f.symbol == f.law then cName f.symbol else f.symbol
    let call := s!"{c}({", ".intercalate args})"
    s!"  case {i}: " ++ match f.ret with
      | 'v' => s!"{call}; return 0;\n"
      | 'd' => s!"return of_d({call});\n" | 'f' => s!"return of_f({call});\n"
      | _ => s!"return (uint64_t){call};\n"
  let typed (f : Fn) :=
    let ps := f.params.toList.map cType
    let c := if f.symbol == f.law then cName f.symbol else f.symbol
    s!"_Static_assert(__builtin_types_compatible_p(__typeof__({c}), {cType f.ret}({if ps.isEmpty then "void" else ", ".intercalate ps})), \"{c} has another type\");\n"
  let ret (f : Fn) := if f.law == "lean_native_rt_alloc_closure" then 'c' else f.ret
  "#include \"prototypes.h\"
static double to_d(uint64_t w) { double d; memcpy(&d, &w, 8); return d; }
static float to_f(uint64_t w) { float d; memcpy(&d, &w, 4); return d; }
static uint64_t of_d(double d) { uint64_t w; memcpy(&w, &d, 8); return w; }
static uint64_t of_f(float d) { uint32_t w; memcpy(&w, &d, 4); return w; }\n" ++
  String.join (fs.toList.map typed) ++
  "static const struct { const char *params; char ret; } FNS[] = {\n" ++
  String.join (fs.toList.map fun f => s!"  \{\"{f.params}\", '{ret f}'},\n") ++ "};\n" ++
  "static uint64_t call(unsigned f, uint64_t *a) {\n  switch (f) {\n" ++
  String.join (fs.toList.zipIdx.map fun (f, i) => one i f) ++ "  }\n  exit(95);\n}\n"

/-- The functions that the closures of the cases run: `f1` to `f16`, and the table with `id1` as the last. -/
def packers : String :=
  let one (n : Nat) :=
    let xs := (List.range n).map (s!"a{·}")
    s!"static lean_object *f{n}({", ".intercalate (xs.map ("lean_object *" ++ ·))}) \{ return pack({n}, (lean_object *[]) \{{", ".intercalate xs}}); }\n"
  let ns := (List.range 16).map (· + 1)
  String.join (ns.map one) ++
  s!"static void *CODE[] = \{0, {String.join (ns.map (s!"(void *)f{·}, "))}(void *)id1};"

def pad (n : Nat) (s : String) : String := s.pushn ' ' (n - s.length)

/-- Compiles and links the driver, runs all cases in the three states and returns the outcomes of each. -/
def execute (h : Harness) (fs : Array Fn) : IO (Array (List Outcome)) := do
  let sysroot ← resolveLeanSysroot
  let clang ← resolveClangBin sysroot
  let builtin := sysroot / "include" / "clang"
  let flags := #["-O3", "-DNDEBUG", "-I", (sysroot / "include").toString] ++
    if clang == (sysroot / "bin" / "clang").toString && (← builtin.pathExists) then #["-isystem", builtin.toString] else #[]
  let runtime ← resolveRuntimeCPath
  IO.FS.writeFile (h.path "prototypes.h") (prototypes (← IO.FS.readFile runtime))
  IO.FS.writeFile (h.path "driver.c") (dispatch fs ++ driver.replace "PACKERS" packers)
  IO.FS.writeFile (h.path "planted.c") ("#include \"prototypes.h\"\n" ++ planted)
  -- A wrong type is found by the compiler, in the definition of a function and in the tables.
  let string_dec_eq := fs.filter (·.symbol == "lean_native_rt_string_dec_eq")
  let wrong := mistyped.map (fun (f, c) => (s!"conflicting types for 'bad_{f}'",
      s!"#include \"prototypes.h\"\n__typeof__(lean_native_rt_{f}) bad_{f};\n{c}\n")) ++
    [("lean_native_rt_string_dec_eq has another type", dispatch (string_dec_eq.map ({ · with ret := '4' })))]
  for (says, c) in wrong do
    IO.FS.writeFile (h.path "wrong.c") c
    let r ← IO.Process.output { cmd := clang, args := #["-fsyntax-only"] ++ flags ++ #[h.path "wrong.c"] }
    unless r.exitCode != 0 && (r.stderr.splitOn says).length > 1 do h.fail s!"a function with another type compiles: {says}"
  let sources := [("driver", h.path "driver.c"), ("planted", h.path "planted.c"), ("runtime", runtime.toString)]
  for (o, c) in sources do discard <| runCheckedCmd clang (#["-c"] ++ flags ++ #[c, "-o", h.path s!"{o}.o"])
  linkWithLeanRuntime sysroot clang LeanNative.IR.TargetArch.hostDefault true
    ((sources.map fun s => h.path s!"{s.1}.o").toArray ++
      #["mi_malloc", "mi_free", "mi_free_size", "lean_alloc_small_object_core"].map ("-Wl,--wrap=" ++ ·) ++
      #["-o", h.path "laws"])
  let lines := fs.toList.zipIdx.flatMap fun (f, i) =>
    f.cases.toList.map fun c => s!"{i} {" ".intercalate (c.map V.text)}\n"
  IO.FS.writeFile (h.path "cases") (String.join lines)
  let runs ← ["0", "1", "2"].mapM fun variant => do
    discard <| runCheckedCmd (h.path "laws") #[h.path "cases", variant, h.path variant]
    let l ← IO.FS.lines (h.path variant)
    unless l.size == lines.length do throw <| IO.userError s!"{lines.length} cases, {l.size} outcomes"
    let read := (l.zip lines.toArray).mapM fun (o, c) => do
      try Outcome.read o catch e =>
        let i := (c.takeWhile (· != ' ')).toNat?.getD 0
        h.fail s!"{fs[i]!.symbol}, state {variant}, case {c.trimAscii}: {e}"
        return .stop ""
    read
  let [a, b, c] := runs | throw <| IO.userError "not three runs"
  return (a.zip (b.zip c)).map fun (a, b, c) => [a, b, c]

/-- Functions that a law names, or that the compiler can call, and that are neither tested nor excluded. -/
def untested (compiler : List String) : List String :=
  (compiler ++ (LeanNative.Transform.RangeSpec.shims ++ LeanNative.Transform.FoldScalarInit.shims ++
      arrayShimSyms).map (·.drop 15 |>.toString)).filter
    fun f => !names.contains f && !excluded.any (·.1 == f)

/-- Deterministic all-immediate and mixed-array cases appended after PRNG sampling so `ArrayShimSpec`
    exercises non-empty `AllImm` arrays, zero-spare-capacity `array_push` relocation, in-place
    `array_push`, and mixed pointer+immediate `array_fset` without perturbing PRNG draws. -/
def extraArrayCases (symbol : String) : Array (List V) :=
  let a0 := V.arr 'X' 0 [imm 11, imm 42]
  let a2 := V.arr 'X' 2 [imm 11, imm 42]
  let aS := V.arr 'S' 1 [imm 11, imm 42]
  let aP := V.arr 'P' 1 [imm 11, imm 42]
  let aMix := V.arr 'X' 1 [.ctor 'X' 2 [] [7, 0, 0, 0, 0, 0, 0, 0], imm 42]
  let aMixS := V.arr 'S' 1 [.ctor 'X' 2 [] [7, 0, 0, 0, 0, 0, 0, 0], imm 42]
  match symbol with
  | "lean_native_rt_array_push" =>
    #[[.arr 'X' 0 [], imm 7], [a0, imm 99], [a2, imm 99]]
  | "lean_native_rt_array_fget_borrowed" | "lean_native_rt_array_fget" =>
    #[[a0, imm 1], [aS, imm 0], [aP, imm 1]]
  | "lean_native_rt_array_uget_borrowed" | "lean_native_rt_array_uget" =>
    #[[a0, .word 0], [a0, .word 1], [aS, .word 0], [aP, .word 1]]
  | "lean_native_rt_array_fset" =>
    #[[a0, imm 1, imm 99], [aMix, imm 1, imm 99], [aMix, imm 0, imm 99],
      [aS, imm 1, imm 99], [aP, imm 0, imm 99], [aMixS, imm 1, imm 99], [aMixS, imm 0, imm 99]]
  | "lean_native_rt_array_uset" =>
    #[[a0, .word 0, imm 88], [a0, .word 1, imm 99], [a2, .word 0, imm 77], [a2, .word 1, imm 66]]
  | "lean_native_rt_array_size" | "lean_native_rt_array_get_size" =>
    #[[a0], [aS], [aP]]
  | _ => #[]

run_cmd Elab.Command.liftTermElabM do
  if System.Platform.isOSX then
    logWarning "the laws about C functions are not tested on macOS: the test replaces the allocator with an option of GNU linkers"
    return
  IO.setRandSeed 20261227
  unless (untested tables).isEmpty do throwError "not tested: {untested tables}"
  unless untested ("planted_call" :: tables) == ["planted_call"] do throwError "a function that is not tested goes unnoticed"
  for (f, _) in excluded do unless tables.contains f do throwError "{f} is excluded and in no table"
  let decls ← externs
  let mut real := #[]
  let mut unknown := #[]
  for f in names do
    try real := real.push (← function decls f) catch e => unknown := unknown.push e.toMessageData
  unless unknown.isEmpty do throwError "no cases for {unknown.size} functions: {MessageData.joinSep unknown.toList "\n"}"
  real := real.map fun fn => { fn with cases := fn.cases ++ extraArrayCases fn.symbol }
  let bad := faults.toArray.map fun (bad, f, _) =>
    { (real.find? (·.symbol == "lean_native_rt_" ++ f)).get! with symbol := "bad_" ++ bad }
  let fs := real ++ bad
  withHarness fun h => do
    let outcomes ← execute h fs
    let mut table := pad 30 "" ++ String.join (laws.map (pad 11 ·.2)) ++ "\n"
    let mut failures : List String := []
    let mut at' := 0
    let mut total := 0
    let mut outside : List String := []
    for f in fs do
      let mine := (f.cases.zip (outcomes.extract at' (at' + f.cases.size)))
      at' := at' + f.cases.size
      let isReal := f.symbol == f.law
      if isReal then total := total + f.cases.size
      -- Without other addresses the comparison would say nothing.
      for (_, r) in mine do
        if let [a, b, c] := r.map (·.done?.elim [] (·.addresses)) then
          if (a.zip b ++ a.zip c ++ b.zip c).any fun (x, y) => x == y then h.fail s!"{f.symbol}: an object has the same address in two runs"
      if mine.all fun (_, r) => r.all (·.done?.isNone) then h.fail s!"{f.symbol}: every call ended the process"
      let mut row := ""
      -- For each law that fails: the ways in which a case fails, and how many cases fail in just these.
      let mut failing : List (Law × List Why × Nat) := []
      if isReal && mine.any (fun (_, r) => r.any (·.done?.any fun d => (d.result ++ d.heap).contains "^")) then
        outside := outside ++ [(f.symbol.drop 15).toString]
      for (law, title) in laws do
        if let some why := untestable f law then row := row ++ pad 11 why; continue
        let verdicts := mine.map fun (c, r) => (c, r, judge f c r law)
        let wrong := verdicts.filter (·.2.2.any (!·.isEmpty))
        let ran := (verdicts.filter (·.2.2.isSome)).size
        if ran == 0 && speaks law f.law then h.fail s!"{f.symbol}, {title}: no case is one that the law speaks of"
        let text (c : List V) := " ".intercalate (c.map V.text)
        if let some (c, r, whys) := wrong.toList.mergeSort (fun a b => (text a.1).length ≤ (text b.1).length) |>.head? then
          let ways := (wrong.toList.filterMap (·.2.2)).eraseDups.map fun w => (w, (wrong.filter (·.2.2 == some w)).size)
          failing := failing ++ ways.map (law, ·)
          row := row ++ pad 11 "FAILS"
          let runs := r.map fun o => s!"\n    {o.text}"
          failures := failures ++ [s!"{f.symbol}, {title}: {wrong.size} of {ran} cases, {plain ways}\n  the shortest, {plain (whys.getD [])}: {text c}{String.join runs}\n"]
        else row := row ++ pad 11 (if ran == 0 then "." else toString ran)
      if isReal then
        table := table ++ pad 30 (f.symbol.drop 15).toString ++ row ++ "\n"
        let expected := ((known ++ writers).filter (·.1 == f.symbol)).map (·.2)
        -- Nothing but what is known, in no other way and in no other number of cases.
        unless failing == expected do h.fail s!"{f.symbol}: laws that fail: {plain failing}, known: {plain expected}"
      else
        let expected := (faults.find? fun x => "bad_" ++ x.1 == f.symbol).get!.2.2
        let ways := (failing.map (·.1)).eraseDups.map fun l =>
          (l, ((failing.filter (·.1 == l)).flatMap (·.2.1)).eraseDups)
        unless ways == expected do h.fail s!"{f.symbol}: laws that fail: {plain failing}, planted: {plain expected}"
    IO.println s!"The laws about C functions, tested (no proof): {names.length} functions, {total} cases, seed 20261227\n\n{table}\n{notes}\n
A pointer out of the memory of the test's allocator was decoded for {outside.length} functions: {" ".intercalate outside}
Not called: {excluded.length} functions\n{String.join (excluded.map fun (f, why) => s!"  {pad 28 f}{why}\n")}
Failures, those of the planted faults (`bad_`) included:\n{String.join failures}"

end LeanNative.Tests.RuntimeLaws
