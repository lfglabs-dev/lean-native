import LeanNative.Driver.Main

/-!
# Decision records

For each default pass a program it rewrites, and nearly the same program where it must do nothing, with the exact list of
sites and reasons recorded for both. Then the JSON, the flag and the errors of `--opt-facts`.
-/

namespace LeanNative.Tests.Decision
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Transform LeanNative.Transform.Decision

def u64 : LNIRType := .scalar .i64
def word (id : Nat) : Param := { id, ty := .scalar .i64 }
def object (id : Nat) : Param := { id, ty := .obj }
def decl (name : String) (params : List Param) (body : Code) (retTy : LNIRType := .scalar .i64) : Decl :=
  { name, params, retTy, body }
def module (decls : List Decl) : Module := { moduleName := "M", decls }

/-- What the pass says about the sites of declaration `f`, in order: the kind, the site, `applied` or the reason, and
for a place where it stopped the instruction, its variable or join point and the callee. -/
def said (p : RecordedPass) (decls : List Decl) : List String :=
  (p.trace (module decls)).2.filterMap fun r =>
    let place (at_ : Place) := (at_.target?.map toString).toList ++ at_.callee?.toList
    if r.decl == "f" then some <| " ".intercalate <| [r.kind.code, toString r.site] ++
      match r.why? with
      | none => ["applied"]
      | some (code, at?) =>
        (if code == stopped then s!"{code}-at-" ++ (at?.map (·.instruction)).getD "" else code) :: (at?.map place).getD []
    else none

def changes (p : RecordedPass) (decls : List Decl) : Bool :=
  ((p.pass.runModule (module decls)).decls.zip decls).any fun (a, b) => a.body != b.body

/-- A program, whether the pass changes it, and the exact records. -/
structure Program where
  pass : RecordedPass
  decls : List Decl
  changed : Bool
  sites : List String

/-- The pass rewrites this program and records exactly these sites. -/
def rewrites (pass : RecordedPass) (decls : List Decl) (sites : List String) : Program := ⟨pass, decls, true, sites⟩
/-- The pass leaves this program as it is and records exactly these sites. -/
def leaves (pass : RecordedPass) (decls : List Decl) (sites : List String) : Program := ⟨pass, decls, false, sites⟩

/-! ## inline-cases -/

def callee := decl "g" [word 0] (.letOp 1 u64 (.add .i64) [0, 0] (.ret 1))
def caller (args : List Nat) := decl "f" [word 0] (.call 1 u64 "g" args (.ret 1))
def calls (name callee : String) := decl name [word 0] (.call 1 u64 callee [0] (.ret 1))
def chosen (scrut lit : Nat) := [decl "f" [word 0] <| .letLit 1 u64 (.word .i64 7) <|
  .cases scrut [.litAlt (.word .i64 (BitVec.ofNat 64 lit)) (.ret 1)] none]
def opened (binds : List (VarId × ScalarTy)) := [decl "f" [word 0] <| .alloc 1 0 [] [(0, .i64)] <|
  .cases 1 [.ctorAlt 0 [] binds (.ret 0)] none]

def inlinePrograms : List Program := [
  rewrites inlineCases [callee, caller [0]] ["call 1 applied"],
  leaves inlineCases [{ callee with recursive := true }, caller [0]] ["call 1 no-such-candidate 1 g"],
  leaves inlineCases [callee, caller [0, 0]] ["call 1 no-such-candidate 1 g"],
  leaves inlineCases [caller [0]] ["call 1 no-such-candidate 1 g"],
  -- `f` is never a candidate in `f`, wherever the call to it comes from; `g` is one until it is inlined
  rewrites inlineCases [calls "f" "g", calls "g" "f"] ["call 1 applied", "call 4 no-such-candidate 4 f"],
  rewrites inlineCases [calls "f" "g", calls "g" "h", calls "h" "g"]
    ["call 1 applied", "call 4 applied", "call 7 no-such-candidate 7 g"],
  rewrites inlineCases [calls "f" "g", calls "g" "h", calls "h" "i", calls "i" "j", decl "j" [word 0] (.ret 0)]
    ["call 1 applied", "call 4 applied", "call 7 applied", "call 10 depth-limit 10 j"],
  rewrites inlineCases (chosen 1 7) ["cases 1 applied"],
  leaves inlineCases (chosen 0 7) ["cases 0 scrutinee-unknown"],
  leaves inlineCases (chosen 1 8) ["cases 1 no-matching-arm"],
  rewrites inlineCases (opened [(2, .i64)]) ["cases 1 applied"],
  leaves inlineCases (opened [(2, .i32)]) ["cases 1 arm-fields"],
  leaves inlineCases (opened [(0, .i64)]) ["cases 1 arm-names"],
  -- `InlineGuard` refuses the result for the whole module: a name that occurs twice, `reuse` in another declaration, an
  -- argument of another type. A site that would stay anyway keeps its own reason.
  leaves inlineCases [callee, callee, caller [0]] ["call 1 module-check-failed"],
  leaves inlineCases [callee, caller [0], decl "r" [object 0] (.reuse 1 0 0 [] [] (.ret 1)) .obj]
    ["call 1 module-check-failed"],
  leaves inlineCases [{ callee with params := [{ id := 0, ty := .scalar .i32 }] }, caller [0]]
    ["call 1 module-check-failed"],
  leaves inlineCases (chosen 1 7 ++ [callee, callee]) ["cases 1 module-check-failed"],
  leaves inlineCases [calls "f" "g", calls "g" "f", callee] ["call 1 module-check-failed", "call 4 no-such-candidate 4 f"]]

/-! ## copy-forward -/

def copied (k : Code) (ty : LNIRType := u64) (args : List VarId := [0]) := [decl "f" [word 0] (.letOp 1 ty .copy args k)]

def copyPrograms : List Program := [
  rewrites copyForward (copied (.letOp 2 u64 (.add .i64) [1, 1] (.ret 2))) ["copy 1 applied"],
  leaves copyForward (copied (.letLit 0 u64 (.word .i64 7) (.ret 1))) ["copy 1 source-bound-again"],
  leaves copyForward (copied (.letLit 1 u64 (.word .i64 7) (.ret 1))) ["copy 1 name-bound-again"],
  leaves copyForward (copied (.ret 1) (.scalar .i32)) ["copy 1 source-type"],
  leaves copyForward (copied (.ret 1) (args := [0, 0])) ["copy 1 not-one-source"]]

/-! ## fold-scalar-init -/

/-- Object 2 with fields of the given types, all zero, and what follows it. Object 1 and word 0 are parameters. -/
def zeroed (types : List ScalarTy) (k : Code) := [decl "f" [word 0, object 1] <|
  types.foldr (fun t => .letLit (10 + t.bits) (.scalar t) (.word t 0)) <|
  .alloc 2 0 [] (types.map fun t => (10 + t.bits, t)) k]
def set (offset : Nat) (fn : String) (args : List VarId) (k : Code) (at' : VarId := 3) : Code :=
  .letLit at' (.scalar .i32) (.word .i32 (BitVec.ofNat 64 offset)) (.call (at' + 1) .unit fn args k)
def set64 := "lean_native_rt_ctor_set_uint64"
def set32 := "lean_native_rt_ctor_set_uint32"
def drop : Code := .rcDec 2 1 (.ret 0)
def setter := decl set64 [object 0, { id := 1, ty := .scalar .i32 }, word 2] (.ret 0) .unit
def written := set 0 set64 [2, 3, 0] drop
def writes (n : Nat) := (List.range n).foldr (fun _ => set 0 set64 [2, 3, 0]) drop
/-- The pass keeps the object and gives this reason. -/
def keeps (types : List ScalarTy) (k : Code) (why : String) := leaves foldScalarInit (zeroed types k) [s!"record 2 {why}"]

def foldPrograms : List Program := [
  rewrites foldScalarInit (zeroed [.i64] written) ["record 2 applied"],
  leaves foldScalarInit (zeroed [.i64] written ++ [setter]) [s!"record 2 stopped-at-call 4 {set64}"],
  keeps [] (set 0 set64 [2, 3, 0] drop) "no-scalar-field",
  rewrites foldScalarInit (zeroed (.replicate 256 .i64) written) ["record 2 applied"],
  keeps (.replicate 257 .i64) written "too-many-fields",
  -- the pass folds 256 writes; the next one is a call like any other
  rewrites foldScalarInit (zeroed [.i64] (writes 256)) ["record 2 applied"],
  keeps [.i64] (writes 257) s!"stopped-at-call 4 {set64}",
  keeps [.i64] drop "no-write-next",
  keeps [.i64] (set 0 set64 [2, 3, 0] (.ret 0)) "stopped-at-return 0",
  keeps [.i64] (set 0 set64 [2, 3, 0] (.letLit 2 u64 (.word .i64 1) (.ret 0))) "stopped-at-literal 2",
  -- the write fits; the call behind it is the blocker, whether it uses the object or not
  keeps [.i64] (set 0 set64 [2, 3, 0] (.call 7 u64 "h" [0] drop)) "stopped-at-call 7 h",
  keeps [.i64] (set 0 set64 [2, 3, 0] (.call 7 u64 "h" [2] drop)) "stopped-at-call 7 h",
  -- no setter, though its name begins like one
  keeps [.i64] (set 0 "lean_native_rt_ctor_set_unrelated" [2, 3, 0] drop)
    "stopped-at-call 4 lean_native_rt_ctor_set_unrelated",
  -- a write to another object, with and without one to this object behind it
  keeps [.i64] (set 0 set64 [1, 3, 0] drop) s!"stopped-at-call 4 {set64}",
  keeps [.i64] (set 0 set64 [1, 3, 0] (set 0 set64 [2, 5, 0] drop 5)) s!"stopped-at-call 4 {set64}",
  -- a write that does not come next, and writes of another type, at another place and at one not aligned
  keeps [.i64] (.letLit 7 u64 (.word .i64 1) (set 0 set64 [2, 3, 7] drop)) "no-write-next",
  keeps [.i64] (set 0 set32 [2, 3, 0] drop) s!"stopped-at-call 4 {set32}",
  keeps [.i64] (set 8 set64 [2, 3, 0] drop) s!"stopped-at-call 4 {set64}",
  keeps [.i32, .i64] (set 0 set32 [2, 3, 42] (set 4 set64 [2, 5, 0] drop 5)) s!"stopped-at-call 6 {set64}",
  -- the write fits and the object is dropped, but the release of another one comes first
  leaves foldScalarInit [decl "f" [word 0, object 9] <| .letLit 1 u64 (.word .i64 0) <| .alloc 2 0 [] [(1, .i64)] <|
      set 0 set64 [2, 3, 0] <| .letOp 5 u64 (.projScalar 0 .i64) [2] <| .rcDec 9 1 <| .rcDec 2 1 <| .ret 5]
    ["record 2 stopped-at-rc-dec 9"]]

/-! ## scalar-join-args -/

def joined (consumer : Code) (param := object 2) := [decl "f" [word 0] <| .jp 0 [param] consumer <|
  .cases 0 [.litAlt (.word .i64 0) (.alloc 3 0 [] [(0, .i64), (0, .i64)] (.jmp 0 [3])),
    .litAlt (.word .i64 1) (.alloc 4 0 [] [(0, .i64), (0, .i64)] (.jmp 0 [4]))] none]
def reads (ty : LNIRType := u64) : Code := .letOp 5 ty (.projScalar 0 .i64) [2] <| .rcDec 2 1 <| .ret 5
/-- The join stays, for this reason; then so do the two objects that go to it. -/
def joinStays (k : Code) (why : String) (param := object 2) := leaves scalarJoinArgs (joined k param)
  [s!"join 0 {why}", "record 3 no-write-next", "record 4 no-write-next"]

def joinPrograms : List Program := [
  rewrites scalarJoinArgs (joined reads) ["join 0 applied", "record 3 no-write-next", "record 4 no-write-next"],
  joinStays (.ret 2) "stopped-at-return 2",
  joinStays (.call 5 u64 "h" [0] drop) "stopped-at-call 5 h",
  joinStays (set 0 set64 [2, 3, 0] (.call 7 u64 "h" [0] drop)) s!"stopped-at-call 4 {set64}",
  joinStays (reads .unit) "unit-parameter",
  -- the prefix reads word 0, which the rest of the body binds again
  joinStays (.letOp 5 u64 (.add .i64) [0, 0] <| .rcDec 2 1 <| .letLit 0 u64 (.word .i64 0) <| .ret 5) "names-clash",
  joinStays ((List.range 33).foldr (fun i k => .letLit (50 + i) u64 (.word .i64 0) k) reads) "search-limit 82",
  -- the prefix drops the object, but the rest of the body still names it
  joinStays (.rcInc 2 1 <| .rcDec 2 1 <| .ret 2) "still-used",
  -- the pass does not start on a declaration where its steps could add up to more than `maxWork`
  leaves scalarJoinArgs [decl "f" [word 0] <|
      (List.range 1500).foldr (fun j k => .jp j [object (j + 1)] (.ret 0) k) (.ret 0)]
    ((List.range 1500).map fun j => s!"join {j} declaration-too-large"),
  leaves scalarJoinArgs [decl "f" [word 0, object 1] (.jp 0 [object 2] reads (.jmp 0 [1]))] ["join 0 no-new-object"],
  joinStays reads "parameter-not-owned" { object 2 with borrow := true },
  -- the object reaches the join through a copy
  rewrites scalarJoinArgs [decl "f" [word 0] <| .jp 0 [object 2] reads <|
      .alloc 3 0 [] [(0, .i64), (0, .i64)] <| .letOp 4 .obj .copy [3] (.jmp 0 [4])]
    ["join 0 applied", "record 3 no-write-next"],
  -- the jump goes to the inner join of the same number
  leaves scalarJoinArgs [decl "f" [word 0] <| .jp 0 [object 2] reads <| .jp 0 [object 9] (.ret 9) <|
      .alloc 3 0 [] [(0, .i64), (0, .i64)] (.jmp 0 [3])]
    ["join 0 no-new-object", "join 0 stopped-at-return 9", "record 3 no-write-next"]]
  -- the stage folds the writes to new objects after the joins
  ++ foldPrograms.map ({ · with pass := scalarJoinArgs })

/-! ## unbox-scalar-tuple -/

def tuple (k : Code) := [decl "f" [word 0] (.alloc 1 0 [] [(0, .i64)] k)]
def boxed (s : ScalarTy) (k : Code) := [decl "f" [{ id := 0, ty := .scalar s }] (.letOp 1 .obj (.box s) [0] k)]
def unbox (s : ScalarTy) : Code := .letOp 2 (.scalar s) (.unbox s) [1] (.ret 2)
def holding (k : Code) := [decl "f" [object 0] (.alloc 1 0 [0] [] k)]
def field (idx : Nat) : Code := .letOp 2 .obj (.projObj idx) [1] (.rcInc 2 1 (.rcDec 1 1 (.ret 2)))
def counted (between : Code → Code) := [decl "f" [object 0, object 5] <| .rcInc 0 1 <| between <| .rcDec 0 1 <|
  .call 7 u64 "h" [0, 5] (.ret 7)]
def words (n : Nat) (k : Code) : Code := (List.range n).foldr (fun i k => .letLit (50 + i) u64 (.word .i64 0) k) k
/-- A tuple with `n` fields and `m` steps between it and its drop. -/
def wide (n m : Nat) := [decl "f" [object 0] <| .alloc 1 0 (.replicate n 0) [] <| words m <| .rcDec 1 1 (.ret 0)]
def fieldReads (n : Nat) : Code :=
  (List.range n).foldr (fun i k => .letOp (100 + i) u64 (.projScalar 0 .i64) [1] k) (.rcDec 1 1 (.ret 0))
def readsApplied := (List.range 128).map fun i => s!"scalar-field {100 + i} applied"

def unboxPrograms : List Program := [
  rewrites unboxScalarTuple (tuple (.letOp 2 u64 (.projScalar 0 .i64) [1] (.rcDec 1 1 (.ret 2))))
    ["tuple 1 applied", "scalar-field 2 applied"],
  rewrites unboxScalarTuple (tuple (.rcDec 1 1 (.ret 0))) ["tuple 1 applied"],
  leaves unboxScalarTuple (tuple (.ret 1)) ["tuple 1 stopped-at-return 1"],
  leaves unboxScalarTuple (tuple (.call 2 u64 "h" [0] (.rcDec 1 1 (.ret 2)))) ["tuple 1 stopped-at-call 2 h"],
  leaves unboxScalarTuple (tuple (.cases 0 [.litAlt (.word .i64 0) (.rcDec 1 1 (.ret 0))] (some .unreachable)))
    ["tuple 1 stopped-at-cases 0"],
  -- an increment by 0 is what stops the pass, though it retains nothing
  leaves unboxScalarTuple (tuple (.rcInc 1 0 (.rcDec 1 1 (.ret 0))))
    ["tuple 1 stopped-at-rc-inc 1", "rc-inc 1 count-not-one"],
  leaves unboxScalarTuple (tuple (.letOp 2 (.scalar .i32) (.projScalar 0 .i32) [1] (.rcDec 1 1 (.ret 2))))
    ["tuple 1 stopped-at-operation 2", "scalar-field 2 value-unknown"],
  leaves unboxScalarTuple (tuple (.letOp 2 u64 (.projScalar 8 .i64) [1] (.rcDec 1 1 (.ret 2))))
    ["tuple 1 stopped-at-operation 2", "scalar-field 2 value-unknown"],
  leaves unboxScalarTuple (tuple (.letOp 2 (.scalar .i32) (.projScalar 0 .i64) [1] (.rcDec 1 1 (.ret 2))))
    ["tuple 1 stopped-at-operation 2", "scalar-field 2 other-type"],
  -- the tuple is no box, before the call and after it
  leaves unboxScalarTuple (tuple (.call 9 u64 "h" [] (unbox .i16))) ["tuple 1 stopped-at-call 9 h", "unbox 2 value-unknown"],
  rewrites unboxScalarTuple (boxed .i16 (unbox .i16)) ["box 1 applied", "unbox 2 applied"],
  leaves unboxScalarTuple (boxed .i16 (unbox .i32)) ["box 1 still-used", "unbox 2 value-unknown"],
  leaves unboxScalarTuple (boxed .i64 (unbox .i64)) ["box 1 too-wide", "unbox 2 too-wide"],
  leaves unboxScalarTuple (boxed .i16 (.call 3 u64 "h" [1] (unbox .i16))) ["box 1 still-used", "unbox 2 value-unknown"],
  leaves unboxScalarTuple (boxed .i16 (.rcInc 1 0 (.ret 1))) ["box 1 still-used", "rc-inc 1 count-not-one"],
  leaves unboxScalarTuple (boxed .i16 (.rcInc 1 0 (.ret 0))) ["box 1 still-used", "rc-inc 1 count-not-one"],
  leaves unboxScalarTuple (boxed .i16 (.letOp 2 (.scalar .i32) (.unbox .i16) [1] (.ret 2)))
    ["box 1 still-used", "unbox 2 other-type"],
  -- the box is still used, but not by an unbox: by a field read, or by its own counts
  leaves unboxScalarTuple (boxed .i16 (.letLit 0 (.scalar .i16) (.word .i16 5) (.letOp 2 .obj (.projObj 0) [1] (.ret 2))))
    ["box 1 still-used", "obj-field 2 value-unknown"],
  leaves unboxScalarTuple (boxed .i64 (.letOp 2 u64 (.projScalar 0 .i64) [1] (.ret 2)))
    ["box 1 too-wide", "scalar-field 2 value-unknown"],
  leaves unboxScalarTuple (boxed .i16 (.rcInc 1 1 (.rcDec 1 1 (.letLit 9 u64 (.word .i64 0) (.ret 9)))))
    ["box 1 still-used", "rc-inc 1 stopped-at-rc-dec 1"],
  -- for each step the search for the drop counts the fields too
  rewrites unboxScalarTuple (wide 100 40) ["tuple 1 applied"],
  leaves unboxScalarTuple (wide 100 100) ["tuple 1 search-limit 116"],
  -- after 128 field reads on a path the pass knows no tuple any more
  rewrites unboxScalarTuple (tuple (fieldReads 128)) ("tuple 1 applied" :: readsApplied),
  rewrites unboxScalarTuple (tuple (fieldReads 129))
    ("tuple 1 stopped-at-operation 228" :: readsApplied ++ ["scalar-field 228 value-unknown"]),
  -- the source uses the box, the code behind it no longer does, and that is what the pass asks
  rewrites unboxScalarTuple (boxed .i16 (.letOp 3 (.scalar .i16) (.unbox .i16) [1] (unbox .i16)))
    ["box 1 applied", "unbox 3 applied", "unbox 2 applied"],
  rewrites unboxScalarTuple (holding (field 0)) ["tuple 1 applied", "obj-field 2 applied", "rc-inc 2 stopped-at-rc-dec 1"],
  leaves unboxScalarTuple (holding (field 1))
    ["tuple 1 stopped-at-operation 2", "obj-field 2 value-unknown", "rc-inc 2 stopped-at-rc-dec 1"],
  rewrites unboxScalarTuple [decl "f" [object 0] (.rcDec 0 0 (.ret 0))] ["rc-dec 0 applied"],
  leaves unboxScalarTuple [decl "f" [object 0] (.rcDec 0 1 (.ret 0))] [],
  rewrites unboxScalarTuple (counted (words 31)) ["rc-inc 0 applied"],
  leaves unboxScalarTuple (counted (words 32)) ["rc-inc 0 search-limit 0"],
  -- the drop is there, but 32 steps do not show whether `0` is used behind it; the record names the end of the steps
  leaves unboxScalarTuple [decl "f" [object 0] <| .rcInc 0 1 <| .rcDec 0 1 <| words 32 (.ret 0)] ["rc-inc 0 search-limit 0"],
  leaves unboxScalarTuple [decl "f" [object 0] <| .rcInc 0 1 <| .rcDec 0 1 <| words 33 (.ret 0)] ["rc-inc 0 search-limit 82"],
  rewrites unboxScalarTuple [decl "f" [object 0] <| .rcInc 0 1 <| .rcDec 0 1 <| words 31 (.ret 0)] ["rc-inc 0 applied"],
  -- 903 steps and 101 allocations give each search 542 steps: one for the drop, 541 for the code behind it
  leaves unboxScalarTuple [decl "f" [word 0] <| (List.range 100).foldr (fun i k => .alloc (1000 + i) 0 [] [] (.rcDec (1000 + i) 1 k))
      (.alloc 1 0 [] [] <| .rcDec 1 1 <| words 700 (.ret 0))]
    ((List.range 101).map fun i => s!"tuple {if i < 100 then 1000 + i else 1} search-limit {391 + 2 * i}"),
  -- the increment of 5 stops at the decrement of 0 and is asked again when that one is gone
  rewrites unboxScalarTuple [decl "f" [object 0, object 5] <| .rcInc 0 1 <| .rcInc 5 1 <| .rcDec 0 1 <| .rcDec 5 1 <|
    .call 7 u64 "h" [0, 5] (.ret 7)] ["rc-inc 0 applied", "rc-inc 5 applied"]]

/-! ## perceus-reuse -/

def borrowed (k : Code) := [decl "f" [object 0, object 5] (.rcInc 0 1 k)]
/-- `k` after a read that shows a boxed number in 5. -/
def known (k : Code) : Code := .letOp 6 u64 (.projScalar 0 .i64) [5] k
/-- A boxed number in 1, made from the word 6. -/
def newBox (k : Code) : Code := .alloc 1 0 [] [(6, .i64)] k
/-- The drop of 5 stays in front of `k`, for this reason. -/
def dropStays (n : Nat) (k : Code) (why : String) (rest : List String := []) :=
  leaves perceusReuse [decl "f" [object 0, object 5] (known <| .rcDec 5 n k)] (s!"rc-dec 5 {why}" :: rest)
/-- Every instruction, with the record of a walk that stops there. -/
def everyStop : List (Code × List String) := [
  (.letLit 0 u64 (.word .i64 0) (.ret 0), ["rc-inc 0 stopped-at-literal 0"]),
  (.letOp 0 u64 (.add .i64) [5, 5] (.ret 0), ["rc-inc 0 stopped-at-operation 0"]),
  (.alloc 1 0 [] [] (.ret 1), ["rc-inc 0 stopped-at-alloc 1"]),
  (.reuse 1 5 0 [] [] (.ret 1), ["rc-inc 0 stopped-at-reuse 1"]),
  (.rcInc 5 1 (.ret 0), ["rc-inc 0 stopped-at-rc-inc 5", "rc-inc 5 stopped-at-return 0"]),
  (.rcDec 5 1 (.ret 0), ["rc-inc 0 stopped-at-rc-dec 5", "rc-dec 5 not-known-as-boxed-number"]),
  (.call 1 u64 "h" [0] (.ret 1), ["rc-inc 0 stopped-at-call 1 h"]),
  (.cases 5 [] none, ["rc-inc 0 stopped-at-cases 5"]),
  (.jp 3 [] (.ret 0) (.ret 0), ["rc-inc 0 stopped-at-join 3"]),
  (.jmp 3 [], ["rc-inc 0 stopped-at-jump 3"]),
  (.guard (.constBool true) (.ret 0) (.ret 0), ["rc-inc 0 stopped-at-guard"]),
  (.ret 0, ["rc-inc 0 stopped-at-return 0"]),
  (.unreachable, ["rc-inc 0 stopped-at-unreachable"])]
/-- The same for the drop of a boxed number: the drop does not pass the instruction to the allocation behind it. -/
def everyDropStop : List (Code × String × List String) := [
  (.letLit 5 .obj (.imm 0) (newBox (.ret 1)), "stopped-at-literal 5", []),
  (.letOp 5 u64 (.add .i64) [6, 6] (newBox (.ret 1)), "stopped-at-operation 5", []),
  -- it would count the reference that is dropped
  (.letOp 7 (.scalar .i8) .isShared [0] (newBox (.ret 1)), "stopped-at-operation 7", []),
  (.alloc 7 0 [0] [] (newBox (.ret 1)), "stopped-at-alloc 7", []),
  (.alloc 7 0 [] [(6, .i32)] (newBox (.ret 1)), "stopped-at-alloc 7", []),
  (.reuse 7 0 0 [] [(6, .i64)] (newBox (.ret 1)), "stopped-at-reuse 7", []),
  (.rcInc 0 1 (newBox (.ret 1)), "stopped-at-rc-inc 0", ["rc-inc 0 stopped-at-alloc 1"]),
  (.rcDec 0 1 (newBox (.ret 1)), "stopped-at-rc-dec 0", ["rc-dec 0 not-known-as-boxed-number"]),
  (.call 7 u64 "h" [6] (newBox (.ret 1)), "stopped-at-call 7 h", []),
  (.cases 6 [] (some (newBox (.ret 1))), "stopped-at-cases 6", []),
  (.jp 3 [] (.ret 6) (newBox (.ret 1)), "stopped-at-join 3", []),
  (.jmp 3 [], "stopped-at-jump 3", []),
  (.guard (.constBool true) (newBox (.ret 1)) (.ret 6), "stopped-at-guard", []),
  (.ret 6, "stopped-at-return 6", []),
  (.unreachable, "stopped-at-unreachable", [])]

def perceusPrograms : List Program := [
  rewrites perceusReuse (borrowed (.letOp 1 u64 (.projScalar 0 .i64) [0] (.rcDec 0 1 (.ret 1))))
    ["rc-inc 0 applied", "rc-dec 0 applied"],
  leaves perceusReuse (borrowed (.call 1 u64 "h" [0] (.rcDec 0 1 (.ret 1))))
    ["rc-inc 0 stopped-at-call 1 h", "rc-dec 0 not-known-as-boxed-number"],
  leaves perceusReuse (borrowed (.ret 0)) ["rc-inc 0 stopped-at-return 0"],
  -- the decrement of the value stands in the body of a join before the increment
  leaves perceusReuse [decl "f" [object 0] (.jp 0 [] (.rcDec 0 1 (.ret 0)) (.rcInc 0 1 (.jmp 0 [])))]
    ["rc-dec 0 not-known-as-boxed-number", "rc-inc 0 stopped-at-jump 0"],
  -- two increments become one, which is then asked again
  rewrites perceusReuse (borrowed (.rcInc 0 1 (.ret 0))) ["rc-inc 0 applied", "rc-inc 0 stopped-at-return 0"],
  rewrites perceusReuse (borrowed (.rcInc 0 1 (.rcDec 0 2 (.ret 0))))
    ["rc-inc 0 applied", "rc-inc 0 applied", "rc-dec 0 applied"],
  -- a larger decrement gets smaller and stays
  rewrites perceusReuse (borrowed (.rcDec 0 2 (.ret 0))) ["rc-inc 0 applied", "rc-dec 0 count-not-one"],
  -- the decrement has become part of the `reuse`, where the search for the other one ends
  rewrites perceusReuse (borrowed (known <| .rcDec 5 1 (newBox (.ret 1))))
    ["rc-inc 0 stopped-at-reuse 1", "rc-dec 5 applied"],
  -- the drop moves over the computation to the allocation
  rewrites perceusReuse [decl "f" [object 5] (known <| .rcDec 5 1 <| .letOp 7 u64 (.add .i64) [6, 6] <|
      .alloc 1 0 [] [(7, .i64)] (.ret 1))] ["rc-dec 5 applied"],
  -- it moves up to the allocation in the first case and stays in the second
  rewrites perceusReuse [decl "f" [object 5] (known <| .cases 6 [.litAlt (.word .i64 0) (.rcDec 5 1 (newBox (.ret 1)))]
      (some (.rcDec 5 1 (.ret 6))))] ["rc-dec 5 applied", "rc-dec 5 stopped-at-return 6"],
  -- a new boxed number is known without a read
  rewrites perceusReuse [decl "f" [word 6] (newBox <| .rcDec 1 1 <| .alloc 2 0 [] [(6, .i64)] (.ret 2))]
    ["rc-dec 1 applied"],
  -- an allocation takes one drop
  rewrites perceusReuse [decl "f" [object 0, object 5] (.letOp 7 u64 (.projScalar 0 .i64) [0] <| known <|
      .rcDec 0 1 <| .rcDec 5 1 <| newBox (.ret 1))] ["rc-dec 0 stopped-at-rc-dec 5", "rc-dec 5 applied"],
  -- the drop does not move over the borrow, but the borrow goes away and leaves it in front of the allocation
  rewrites perceusReuse [decl "f" [object 0, object 5] (known <| .rcDec 5 1 <| .rcInc 0 1 <| .rcDec 0 1 <| newBox (.ret 1))]
    ["rc-dec 5 applied", "rc-inc 0 applied", "rc-dec 0 applied"],
  -- a drop that stays in front of one that the fusion takes
  rewrites perceusReuse [decl "f" [object 0, object 5] (.letOp 6 u64 (.projScalar 0 .i64) [0] <| .rcDec 5 1 <| .rcDec 0 1 <|
      .letOp 7 u64 (.add .i64) [6, 6] <| .alloc 9 0 [] [(7, .i64)] (.ret 9))]
    ["rc-dec 5 not-known-as-boxed-number", "rc-dec 0 applied"],
  -- the drop moves, but the fusion no longer knows the box after 32 others
  rewrites perceusReuse [decl "f" ((List.range 33).map (object <| 100 + ·)) (.letOp 6 u64 (.projScalar 0 .i64) [132] <|
      .rcDec 132 1 <| (List.range 32).foldr (fun i k => .letOp (200 + i) u64 (.projScalar 0 .i64) [100 + i] k)
        (newBox (.ret 1)))] ["rc-dec 132 applied"],
  dropStays 2 (newBox (.ret 1)) "count-not-one",
  leaves perceusReuse [decl "f" [object 5, word 6] (.rcDec 5 1 (newBox (.ret 1)))] ["rc-dec 5 not-known-as-boxed-number"],
  -- another object has taken the name
  leaves perceusReuse [decl "f" [object 5] (known <| .letLit 5 .obj (.imm 0) <| .rcDec 5 1 (newBox (.ret 1)))]
    ["rc-dec 5 not-known-as-boxed-number"],
  -- the release stands behind the jump, or in a join that nothing jumps to
  leaves perceusReuse [decl "f" [object 0] <| .jp 0 [word 5] (.rcDec 0 1 (.ret 5)) <|
      .rcInc 0 1 <| .letOp 2 u64 (.projScalar 0 .i64) [0] (.jmp 0 [2])]
    ["rc-dec 0 not-known-as-boxed-number", "rc-inc 0 stopped-at-jump 0"],
  leaves perceusReuse [decl "f" [object 0] (.rcInc 0 1 <| .jp 0 [word 5] (.rcDec 0 1 (.ret 5)) (.ret 0))]
    ["rc-inc 0 stopped-at-join 0", "rc-dec 0 not-known-as-boxed-number"]]
  ++ (everyStop.map fun (k, sites) => leaves perceusReuse (borrowed k) sites)
  ++ everyDropStop.map fun (k, why, rest) => dropStays 1 k why rest

/-! ## word-peephole -/

def seven (k : Code) := [decl "f" [word 0, word 1] (.letLit 2 u64 (.word .i64 7) k)]

def peepholePrograms : List Program := [
  rewrites wordPeephole [decl "f" [] (.letLit 1 u64 (.word .i64 7) (.letOp 2 u64 (.not .i64) [1] (.ret 2)))]
    ["word 2 applied"],
  rewrites wordPeephole (seven (.letOp 3 u64 (.select .i64) [2, 0, 1] (.ret 3))) ["word 3 applied"],
  leaves wordPeephole (seven (.letOp 3 u64 (.select .i64) [0, 2, 1] (.ret 3))) ["word 3 unchanged"],
  rewrites wordPeephole (seven <| .letOp 3 u64 (.add .i64) [0, 1] <| .letOp 4 u64 (.mul .i64) [0, 2] <|
      .letOp 5 u64 (.sub .i64) [1, 1] <| .letOp 6 u64 (.bxor .i64) [0, 0] <| .ret 6)
    ["word 3 unchanged", "word 4 unchanged", "word 5 applied", "word 6 applied"]]

/-! ## nat-countdown-spec -/

def countdown (k : Code) := [{ decl "f" [object 0, word 1] (NatCountdownSpec.source k) with recursive := true }]
def recur (fn := "f") : Code := .call 7 u64 fn [5, 6] (.ret 7)

/-- Another function of the module, which returns a word as an object. -/
def mistyped := decl "g" [word 0] (.ret 0) .obj

def countdownPrograms : List Program := [
  rewrites natCountdownSpec (countdown recur) ["declaration 0 applied"],
  leaves natCountdownSpec ((countdown recur).map ({ · with recursive := false })) ["declaration 0 other-shape"],
  leaves natCountdownSpec (countdown (.ret 6)) ["declaration 0 stopped-at-return 6"],
  leaves natCountdownSpec (countdown (recur "h")) ["declaration 0 stopped-at-call 7 h"],
  leaves natCountdownSpec (countdown recur ++ [decl "lean_native_rt_nat_sub" [object 0, object 1] (.ret 0) .obj])
    ["declaration 0 runtime-function-redefined"],
  leaves natCountdownSpec (countdown recur ++ [mistyped]) ["declaration 0 object-types-not-certain"]]

/-! ## range-spec -/

/-- `f i n acc := if i < bound then body else acc`, where 9 is a literal. -/
def looped (body : Code) (bound : VarId := 1) := [{ decl "f" [object 0, object 1, object 2] (retTy := .obj) <|
  .letLit 9 .obj (.imm 1) <| .call 3 (.scalar .i8) "lean_native_rt_nat_dec_lt" [0, bound] <|
  .cases 3 [.litAlt (.word .i8 0) (.ret 2), .litAlt (.word .i8 1) body] none with recursive := true }]
def next (op : String) (k : Code) : Code := .call 5 .obj op [0, 9] k
def again (args : List VarId) : Code := .call 8 .obj "f" args (.ret 8)
def nat (op : String) := "lean_native_rt_nat_" ++ op
/-- The declaration stays, for this reason. -/
def unplanned (decls : List Decl) (why : String) := leaves rangeSpec decls [s!"declaration 0 {why}"]

def rangePrograms : List Program := [
  rewrites rangeSpec (looped (next (nat "add") (again [5, 1, 5]))) ["declaration 0 applied"],
  leaves rangeSpec (looped (next (nat "add") (again [5, 1, 5])) ++ [decl (nat "add") [object 0, object 1] (.ret 0) .obj])
    ["declaration 0 runtime-function-redefined"],
  unplanned (looped (next (nat "add") (again [5, 1, 5])) ++ [mistyped]) "object-types-not-certain",
  unplanned (looped (.call 4 u64 "lean_native_rt_unbox" [0] (next (nat "add") (again [5, 1, 5])))) "tag-already-read",
  -- the test that `UnpackLoops` puts around one operation leaves the others to this pass
  rewrites rangeSpec (looped (.call 3 (.scalar .i8) "lean_native_rt_is_scalar" [0] (.call 4 u64 "lean_native_rt_uint64_of_nat" [0]
    (next (nat "add") (again [5, 1, 5]))))) ["declaration 0 applied"],
  unplanned [decl "f" [word 0] (.ret 0)] "no-nat-operation",
  unplanned (looped ((List.range 257).foldr (fun _ k => .rcInc 2 1 k) (.ret 2))) "too-large",
  unplanned (looped (next (nat "add") (.ret 5))) "no-self-tail-call",
  -- a loop that only counts down gets a plan too
  rewrites rangeSpec (looped (next (nat "sub") (again [5, 1, 5])) 9) ["declaration 0 applied"],
  -- two operations, and a call of another function in each round
  unplanned (looped (next (nat "add") (.call 6 .obj "h" [5] (again [5, 1, 6]))) ++ [decl "h" [object 0] (.ret 0) .obj])
    "too-many-calls",
  rewrites rangeSpec (looped (next (nat "add") (.call 7 .obj (nat "add") [5, 0] (.alloc 6 1 [7, 2] [] (again [5, 1, 6])))))
    ["declaration 0 applied"],
  unplanned (looped (next (nat "add") (.call 6 .obj "lean_native_rt_apply_1" [2, 5] (again [5, 1, 6]))))
    "round-allocates-or-applies",
  -- an internal cyclic `.jp` loop with a parameter bound gets entry tests too
  rewrites rangeSpec [decl "f" [object 0] (retTy := .obj) <|
    .letLit 1 .obj (.imm 0) <| .letLit 9 .obj (.imm 1) <|
    .jp 0 [object 2, object 3]
      (.call 4 (.scalar .i8) (nat "dec_lt") [2, 0] <|
       .cases 4 [.litAlt (.word .i8 0) (.ret 3),
         .litAlt (.word .i8 1) (.call 5 .obj (nat "add") [2, 9] <|
           .call 6 .obj (nat "add") [3, 2] <| .jmp 0 [5, 6])] none)
      (.jmp 0 [1, 1])] ["declaration 0 applied"],
  unplanned (looped (next (nat "add") (again [0, 1, 2]))) "no-plan-pays"]

/-! ## signed-div-branch -/

def i32 : LNIRType := .scalar .i32
/-- `f a b`: 2 is the literal, `op` the division that is bound to 3. -/
def divided (lit : Nat) (op : PrimOp) (args : List VarId) (k : Code := .ret 3) :=
  [decl "f" [{ id := 0, ty := i32 }, { id := 1, ty := i32 }] (retTy := i32) <|
    .letLit 2 i32 (.word .i32 (BitVec.ofNat 64 lit)) <| .letOp 3 i32 op args k]

def signedDivPrograms : List Program := [
  rewrites signedDivBranch (divided 7 (.sdiv .i32) [0, 1]) ["word 3 applied"],
  rewrites signedDivBranch (divided 7 (.srem .i32) [2, 1]) ["word 3 applied"],
  leaves signedDivBranch (divided 7 (.sdiv .i32) [0, 2]) ["word 3 divisor-is-a-nonzero-literal"],
  leaves signedDivBranch (divided 7 (.srem .i32) [0, 2]) ["word 3 divisor-is-a-nonzero-literal"],
  -- a literal that is zero, also when only its upper bits are set
  rewrites signedDivBranch (divided 0 (.sdiv .i32) [0, 2]) ["word 3 applied"],
  rewrites signedDivBranch (divided (2 ^ 32) (.sdiv .i32) [0, 2]) ["word 3 applied"],
  -- unsigned division is no site
  leaves signedDivBranch (divided 7 (.udiv .i32) [0, 1]) [],
  -- `2` is bound again, to something that is not a literal
  rewrites signedDivBranch (divided 7 (.sdiv .i32) [0, 2] <| .letOp 2 i32 (.add .i32) [0, 1] <|
    .letOp 4 i32 (.srem .i32) [3, 2] (.ret 4)) ["word 3 divisor-is-a-nonzero-literal", "word 4 applied"]]

/-! ## kway-loop-reassoc -/

def kWayCountdownGood : List Decl := [decl "f" [word 0] <|
  .letLit 1 u64 (.word .i64 0) <|
  .jp 2 [word 3, word 4]
    (.letLit 5 u64 (.word .i64 1) <|
     .guard (.nonZero .i64 3)
       (.letOp 6 u64 (.mul .i64) [3, 3] <|
        .letOp 7 u64 (.sub .i64) [3, 5] <|
        .letOp 8 u64 (.add .i64) [4, 6] <|
        .jmp 2 [7, 8])
       (.ret 4))
    (.jmp 2 [0, 1])]

def kWayCountdownBad : List Decl := [decl "f" [word 0] <|
  .letLit 1 u64 (.word .i64 0) <|
  .jp 2 [word 3, word 4]
    (.letLit 5 u64 (.word .i64 1) <|
     .guard (.nonZero .i64 3)
       (.letOp 6 u64 (.mul .i64) [3, 3] <|
        .letOp 7 u64 (.sub .i64) [3, 5] <|
        .letOp 8 u64 (.sub .i64) [4, 6] <|
        .jmp 2 [7, 8])
       (.ret 4))
    (.jmp 2 [0, 1])]

def kWayArrayFoldGood : List Decl := [{ decl "f" [object 0, word 1, word 2, word 3, word 4] <|
  .letLit 5 u64 (.word .i64 1) <|
  .letOp 6 (.scalar .i1) (.eq .i64) [1, 2] <|
  .letOp 7 (.scalar .i8) (.zext .i1 .i8) [6] <|
  .cases 7
    [ .litAlt (.word .i8 0)
        (.call 8 .obj "lean_native_rt_array_uget_borrowed" [0, 1] <|
         .letOp 9 u64 (.unbox .i64) [8] <|
         .letOp 10 u64 (.mul .i64) [3, 4] <|
         .letOp 11 u64 (.add .i64) [10, 9] <|
         .letOp 12 u64 (.add .i64) [1, 5] <|
         .call 13 u64 "f" [0, 12, 2, 11, 4] (.ret 13))
    , .litAlt (.word .i8 1) (.ret 3) ] none with recursive := true }]

def kWayArrayFoldBad : List Decl := [{ decl "f" [object 0, word 1, word 2, word 3, word 4] <|
  .call 8 u64 "f" [0, 1, 2, 3, 4] (.ret 8) with recursive := true }]

def kWayNestedJpGood : List Decl := [decl "f" [word 0] <|
  .jp 9 [word 10]
    (.letLit 1 u64 (.word .i64 0) <|
     .jp 2 [word 3, word 4]
       (.letLit 5 u64 (.word .i64 1) <|
        .guard (.nonZero .i64 3)
          (.letOp 6 u64 (.mul .i64) [3, 3] <|
           .letOp 7 u64 (.sub .i64) [3, 5] <|
           .letOp 8 u64 (.add .i64) [4, 6] <|
           .jmp 2 [7, 8])
          (.ret 4))
       (.jmp 2 [10, 1]))
    (.jmp 9 [0])]

def kWayPrograms : List Program := [
  rewrites kWayLoopReassoc [decl "f" [] (LeanNative.Dataflow.squareBody 0 8 0)] ["join 0 applied"],
  leaves kWayLoopReassoc [decl "f" [] (LeanNative.Dataflow.squareBody 0 2 0)] ["join 0 other-shape"],
  rewrites kWayLoopReassoc kWayCountdownGood ["join 2 applied"],
  rewrites kWayLoopReassoc kWayNestedJpGood ["join 9 other-shape", "join 2 applied"],
  leaves kWayLoopReassoc kWayCountdownBad ["join 2 other-shape"],
  rewrites kWayLoopReassoc kWayArrayFoldGood ["declaration 0 applied"],
  leaves kWayLoopReassoc kWayArrayFoldBad ["declaration 0 other-shape"],
  leaves kWayLoopReassoc [decl "f" [word 0] (.ret 0)] []]

/-! ## simd-loop-specialize -/

def simdKernighanGood : List Decl := [{ decl "f" [word 0, word 1] <|
  .letLit 2 u64 (.word .i64 1) <|
  .guard (.nonZero .i64 0)
    (.letOp 3 u64 (.sub .i64) [0, 2] <|
     .letOp 4 u64 (.band .i64) [0, 3] <|
     .letOp 5 u64 (.add .i64) [1, 2] <|
     .call 6 u64 "f" [4, 5] (.ret 6))
    (.ret 1) with recursive := true }]

def simdCtzGood : List Decl := [{ decl "f" [word 0, word 1] <|
  .letLit 2 u64 (.word .i64 1) <|
  .letOp 3 u64 (.band .i64) [0, 2] <|
  .guard (.nonZero .i64 3)
    (.ret 1)
    (.letOp 4 u64 (.lshr .i64) [0, 2] <|
     .letOp 5 u64 (.add .i64) [1, 2] <|
     .call 6 u64 "f" [4, 5] (.ret 6)) with recursive := true }]

def simdSelfRecBad : List Decl := [{ decl "f" [word 0, word 1] <|
  .call 2 u64 "f" [0, 1] (.ret 2) with recursive := true }]

def simdF2Good : List Decl := [decl "f" [word 0, word 1] <|
  .jp 2 [word 3, word 4]
    (.letLit 5 u64 (.word .i64 1) <|
     .letLit 6 u64 (.word .i64 0xD800000000000000) <|
     .guard (.nonZero .i64 4)
       (.letOp 7 u64 (.sub .i64) [4, 5] <|
        .letOp 8 u64 (.band .i64) [3, 5] <|
        .letOp 9 (.scalar .i1) (.eq .i64) [8, 5] <|
        .letOp 10 (.scalar .i8) (.zext .i1 .i8) [9] <|
        .letOp 11 u64 (.lshr .i64) [3, 5] <|
        .cases 10
          [ .litAlt (.word .i8 0) (.jmp 2 [11, 7])
          , .litAlt (.word .i8 1) (.letOp 12 u64 (.bxor .i64) [11, 6] (.jmp 2 [12, 7])) ] none)
       (.ret 3))
    (.jmp 2 [0, 1])]

def simdClosedF2Jp0Good : List Decl := [decl "f" [] <|
  .jp 0 [word 3, word 4]
    (.letLit 5 u64 (.word .i64 1) <|
     .letLit 6 u64 (.word .i64 0xD800000000000000) <|
     .guard (.nonZero .i64 4)
       (.letOp 7 u64 (.sub .i64) [4, 5] <|
        .letOp 8 u64 (.band .i64) [3, 5] <|
        .letOp 9 (.scalar .i1) (.eq .i64) [8, 5] <|
        .letOp 10 (.scalar .i8) (.zext .i1 .i8) [9] <|
        .letOp 11 u64 (.lshr .i64) [3, 5] <|
        .cases 10
          [ .litAlt (.word .i8 0) (.jmp 0 [11, 7])
          , .litAlt (.word .i8 1) (.letOp 12 u64 (.bxor .i64) [11, 6] (.jmp 0 [12, 7])) ] none)
       (.ret 3))
    (.jmp 0 [3, 4])]

def simdClosedTwoParamJp0Bad : List Decl := [decl "f" [] <|
  .jp 0 [word 3, word 4] (.ret 3) (.jmp 0 [3, 4])]

def simdNestedF2Good : List Decl := [decl "f" [word 0, word 1] <|
  .jp 9 [word 20, word 21]
    (.jp 2 [word 3, word 4]
       (.letLit 5 u64 (.word .i64 1) <|
        .letLit 6 u64 (.word .i64 0xD800000000000000) <|
        .guard (.nonZero .i64 4)
          (.letOp 7 u64 (.sub .i64) [4, 5] <|
           .letOp 8 u64 (.band .i64) [3, 5] <|
           .letOp 9 (.scalar .i1) (.eq .i64) [8, 5] <|
           .letOp 10 (.scalar .i8) (.zext .i1 .i8) [9] <|
           .letOp 11 u64 (.lshr .i64) [3, 5] <|
           .cases 10
             [ .litAlt (.word .i8 0) (.jmp 2 [11, 7])
             , .litAlt (.word .i8 1) (.letOp 12 u64 (.bxor .i64) [11, 6] (.jmp 2 [12, 7])) ] none)
          (.ret 3))
       (.jmp 2 [20, 21]))
    (.jmp 9 [0, 1])]

def simdClosedOuterJp0NestedF2 : List Decl := [decl "f" [] <|
  .jp 0 []
    (.letLit 20 u64 (.word .i64 9) <|
     .letLit 21 u64 (.word .i64 5) <|
     .jp 0 [word 3, word 4]
       (.letLit 5 u64 (.word .i64 1) <|
        .letLit 6 u64 (.word .i64 0xD800000000000000) <|
        .guard (.nonZero .i64 4)
          (.letOp 7 u64 (.sub .i64) [4, 5] <|
           .letOp 8 u64 (.band .i64) [3, 5] <|
           .letOp 9 (.scalar .i1) (.eq .i64) [8, 5] <|
           .letOp 10 (.scalar .i8) (.zext .i1 .i8) [9] <|
           .letOp 11 u64 (.lshr .i64) [3, 5] <|
           .cases 10
             [ .litAlt (.word .i8 0) (.jmp 0 [11, 7])
             , .litAlt (.word .i8 1) (.letOp 12 u64 (.bxor .i64) [11, 6] (.jmp 0 [12, 7])) ] none)
          (.ret 3))
       (.jmp 0 [20, 21]))
    (.jmp 0 [])]

def simdSpecializePrograms : List Program := [
  rewrites simdLoopSpecialize [decl "f" [] (LeanNative.Dataflow.swarZeroRefBody 8 0)] ["join 0 applied"],
  rewrites simdLoopSpecialize simdClosedF2Jp0Good ["join 0 applied"],
  leaves simdLoopSpecialize simdClosedTwoParamJp0Bad ["join 0 other-shape"],
  rewrites simdLoopSpecialize simdClosedOuterJp0NestedF2 ["join 0 other-shape", "join 0 applied"],
  rewrites simdLoopSpecialize simdKernighanGood ["declaration 0 applied"],
  rewrites simdLoopSpecialize simdCtzGood ["declaration 0 applied"],
  leaves simdLoopSpecialize simdSelfRecBad ["declaration 0 other-shape"],
  rewrites simdLoopSpecialize simdF2Good ["join 2 applied"],
  rewrites simdLoopSpecialize simdNestedF2Good ["join 9 other-shape", "join 2 applied"],
  leaves simdLoopSpecialize [decl "f" [] (.jp 0 [] (.ret 0) (.jmp 0 []))] ["join 0 other-shape"],
  leaves simdLoopSpecialize [decl "f" [word 0] (.ret 0)] []]

/-! ## select-convert -/

def selectGuardGood := [decl "f" [word 7, word 9] <|
  .letLit 2 u64 (.word .i64 1) <| .letLit 3 u64 (.word .i64 2) <|
  .guard (.wordUlt .i64 7 9) (.ret 2) (.ret 3)]
def selectGuardKept := [decl "f" [word 7, word 9] (.guard (.wordUlt .i64 7 9) (.ret 7) .unreachable)]
def selectMultiGuard := [decl "f" [word 5, word 8, word 9] <|
  .letLit 2 u64 (.word .i64 1) <| .letLit 3 u64 (.word .i64 2) <|
  .guard (.wordUlt .i64 5 8) .unreachable (.guard (.wordUlt .i64 8 9) (.ret 2) (.ret 3))]
def selectConstGuard := [decl "f" [word 4] (.guard (.constBool true) (.ret 4) .unreachable)]
def selectCasesGood := [decl "f" [] <|
  .letLit 10 u64 (.word .i64 5) <| .letLit 11 u64 (.word .i64 1) <| .letLit 12 u64 (.word .i64 2) <|
  .cases 10 [.litAlt (.word .i64 0) (.ret 11)] (some (.ret 12))]
def selectCasesKept := [decl "f" [word 6] (.cases 6 [.litAlt (.word .i64 0) (.ret 6)] (some (.ret 6)))]

def selectConvertPrograms : List Program := [
  rewrites selectConvert selectGuardGood ["word 7 applied"],
  leaves selectConvert selectGuardKept ["word 7 unchanged"],
  rewrites selectConvert selectMultiGuard ["word 8 applied", "word 5 unchanged"],
  leaves selectConvert selectConstGuard ["word 0 unchanged"],
  rewrites selectConvert selectCasesGood ["cases 10 applied"],
  leaves selectConvert selectCasesKept ["cases 6 unchanged"],
  leaves selectConvert [decl "f" [word 0] (.ret 0)] []]

/-! ## unbox-scalar-array & bitpack-array -/

def unboxArrayGood : List Decl := [decl "f" [{ id := 0, ty := .scalar .i32 }] (retTy := .obj) <|
  .letLit 1 .obj (.imm 1) <| .letOp 2 .obj (.box .i32) [0] <|
  .call 3 .obj "lean_native_rt_mk_empty_array_with_capacity" [1] <|
  .call 4 .obj "lean_native_rt_array_push" [3, 2] <|
  .letLit 5 .obj (.imm 0) <|
  .call 6 .obj "lean_native_rt_array_fget_borrowed" [4, 5] <|
  .rcDec 4 1 (.ret 6)]

def unboxArrayPrograms : List Program := [
  rewrites unboxScalarArray unboxArrayGood ["call 3 applied", "call 6 applied"],
  leaves unboxScalarArray [decl "f" [] (retTy := .obj) <|
    .letLit 1 .obj (.imm 1) <| .call 3 .obj "lean_native_rt_mk_empty_array_with_capacity" [1] (.ret 3)]
    ["call 3 array-live"],
  leaves unboxScalarArray [decl "f" [object 0] (retTy := .obj) <|
    .letLit 1 .obj (.imm 0) <| .call 2 .obj "lean_native_rt_array_fget_borrowed" [0, 1] (.ret 2)]
    ["call 2 slot-unknown"],
  leaves unboxScalarArray [decl "f" [object 0, object 1] (retTy := .obj) <|
    .call 2 .obj "lean_native_rt_array_fget_borrowed" [0, 1] (.ret 2)]
    ["call 2 unexpected-signature"],
  leaves unboxScalarArray [decl "f" [object 0] (.call 2 u64 "lean_native_rt_array_size" [0] (.ret 2)),
    decl "lean_native_rt_array_size" [object 0] (.letLit 1 u64 (.word .i64 0) (.ret 1))]
    ["call 2 shim-shadowed"]]

def bitpackGood : List Decl := [decl "f" [word 0] (retTy := .obj) <|
  .letLit 1 .obj (.imm 4) <| .letLit 2 .obj (.imm 0) <| .letLit 9 .obj (.imm 3) <|
  .call 3 .obj "lean_native_rt_mk_array" [1, 2] <|
  .call 4 .obj "lean_native_rt_array_uset" [3, 0, 9] <|
  .call 5 .obj "lean_native_rt_array_uget_borrowed" [4, 0] <|
  .rcDec 4 1 (.ret 5)]

def bitpackPrograms : List Program := [
  rewrites bitpackArray bitpackGood ["call 3 applied"],
  leaves bitpackArray [decl "f" [] (retTy := .obj) <|
    .letLit 1 .obj (.imm 4) <| .letLit 2 .obj (.imm 0) <|
    .call 3 .obj "lean_native_rt_mk_array" [1, 2] (.ret 3)]
    ["call 3 region-unsupported"],
  leaves bitpackArray [decl "f" [] (retTy := .obj) <|
    .letLit 1 .obj (.imm 65) <| .letLit 2 .obj (.imm 0) <|
    .call 3 .obj "lean_native_rt_mk_array" [1, 2] (.rcDec 3 1 (.ret 2))]
    ["call 3 exceeds-64-bits"],
  leaves bitpackArray [decl "f" [object 0] (retTy := .obj) <|
    .letLit 2 .obj (.imm 0) <|
    .call 3 .obj "lean_native_rt_mk_array" [0, 2] (.rcDec 3 1 (.ret 2))]
    ["call 3 non-constant-init"],
  leaves bitpackArray [decl "f" [] (retTy := .obj) <|
    .letLit 1 .obj (.imm 4) <| .letLit 2 .obj (.imm 0) <|
    .call 3 .obj "lean_native_rt_mk_array" [1, 2] (.rcDec 3 1 (.ret 2)),
    decl "lean_native_rt_mk_array" [object 0, object 1] (.ret 0) .obj]
    ["call 3 shim-shadowed"]]

/-! ## All programs, all reasons -/

def programs : List Program := inlinePrograms ++ copyPrograms ++ foldPrograms ++ joinPrograms ++ unboxPrograms ++
  unboxArrayPrograms ++ bitpackPrograms ++ perceusPrograms ++ kWayPrograms ++ simdSpecializePrograms ++
  selectConvertPrograms ++ peepholePrograms ++ countdownPrograms ++ rangePrograms ++ signedDivPrograms

run_cmd
  for p in programs do
    unless changes p.pass p.decls == p.changed && said p.pass p.decls == p.sites do
      throwError "{p.pass.pass.name}: expected {p.sites}, got {said p.pass p.decls}, changed: {changes p.pass p.decls}"

/-- The reasons on the list of a pass that no program above produces. -/
def untested (p : RecordedPass) : List String :=
  let seen := (programs.filter (·.pass.pass.name == p.pass.name)).flatMap fun q =>
    (q.pass.trace (module q.decls)).2.filterMap fun r => r.why?.map (·.1)
  p.reasons.filter (!seen.contains ·)
-- a reason without a program here does not belong on the list
#guard recordedPasses.all fun p => untested p == []

/-! ## Records against what the pass did

Generated programs. A site is applied exactly if its instruction is gone from the finished code or is another one there, and
the reason of a search is worked out again from a plain list of the steps. -/

/-- A literal that no pass moves or removes. It shows in the finished code where an instruction stood. -/
def mark (i : Nat) (k : Code) : Code := .letLit (1000 + i) .unit .unit k

/-- The instructions a generated program is made of. 0 and 5 are parameters. -/
def pieces : Array (Code → Code) := #[
  .letOp 6 u64 (.projScalar 0 .i64) [0], .letOp 6 u64 (.projScalar 0 .i64) [5], .letOp 7 u64 (.add .i64) [6, 6],
  .rcInc 0 1, .rcInc 0 1, .rcInc 5 1, .rcInc 9 1, .rcInc 0 2, .rcInc 0 0, .rcDec 0 1, .rcDec 0 1, .rcDec 5 1, .rcDec 9 1, .rcDec 0 2,
  .rcDec 0 0, .alloc 9 0 [] [(7, .i64)], .alloc 5 0 [] [(6, .i64)], .alloc 9 0 [5] [], .alloc 0 0 [5] [],
  .reuse 5 0 0 [] [(6, .i64)], .call 6 u64 "h" [5], .letOp 6 u64 .isShared [0], .letOp 9 .obj (.projObj 0) [9],
  .letOp 8 .obj (.box .i16) [4], .letOp 4 (.scalar .i16) (.unbox .i16) [8]]

/-- A program of up to `size` instructions on a path, with branches, and the next free number. With `marks` a literal stands
before each instruction. -/
def generate (marks : Bool) : (size next : Nat) → StateM StdGen (Code × Nat)
  | 0, i => return (if marks then mark i (.ret 6) else .ret 6, i + 1)
  | size + 1, i => do
    let marked (k : Code) := if marks then mark i k else k
    let n ← modifyGet (randNat · 0 (pieces.size + 2))
    if h : n < pieces.size then
      let (k, j) ← generate marks size (i + 1)
      return (marked (pieces[n] k), j)
    let (a, j) ← generate marks (size / 2) (i + 1)
    let (b, j) ← generate marks (size / 2) j
    return (marked (if n == pieces.size then .jp i [] a b else if n == pieces.size + 1 then .guard (.constBool true) a b
      else .cases 6 [.litAlt (.word .i64 0) a] (some b)), j)

/-- The last mark before each increment and decrement, and what stands there. -/
def countsOf (at_ : Nat) : Code → List (Nat × SiteKind × Nat)
  | .letLit d _ _ k => countsOf (if d ≥ 1000 then d else at_) k
  | .rcInc x _ k => (at_, .rcInc, x) :: countsOf at_ k
  | .rcDec x _ k => (at_, .rcDec, x) :: countsOf at_ k
  | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .call _ _ _ _ k => countsOf at_ k
  | .jp _ _ a b | .guard _ a b | .cases _ [.litAlt _ a] (some b) => countsOf at_ a ++ countsOf at_ b
  | _ => []

/-- The same for the instructions that `unboxScalarTuple` removes or turns into copies. -/
def valuesOf (at_ : Nat) : Code → List (Nat × SiteKind × Nat)
  | .letLit d _ _ k => valuesOf (if d ≥ 1000 then d else at_) k
  | .letOp d _ (.projScalar ..) _ k => (at_, .scalarField, d) :: valuesOf at_ k
  | .letOp d _ (.projObj _) _ k => (at_, .objField, d) :: valuesOf at_ k
  | .letOp d _ (.box _) _ k => (at_, .box, d) :: valuesOf at_ k
  | .letOp d _ (.unbox _) _ k => (at_, .unbox, d) :: valuesOf at_ k
  | .alloc d _ _ _ k => (at_, .tuple, d) :: valuesOf at_ k
  | .rcInc x _ k => (at_, .rcInc, x) :: valuesOf at_ k
  | .rcDec x n k => if n == 0 then (at_, .rcDec, x) :: valuesOf at_ k else valuesOf at_ k
  | .letOp _ _ _ _ k | .reuse _ _ _ _ _ k | .call _ _ _ _ k => valuesOf at_ k
  | .jp _ _ a b | .guard _ a b | .cases _ [.litAlt _ a] (some b) => valuesOf at_ a ++ valuesOf at_ b
  | _ => []

/-- Do the records of `p` for the body `k` say what the pass did? With marks each site is compared by its place. Without them
the instructions that are left have to be the sites that are not applied, in order. -/
def truthful (p : RecordedPass) (sitesOf : Nat → Code → List (Nat × SiteKind × Nat)) (marks : Bool) (k : Code) : Bool :=
  let m := module [decl "f" [object 0, object 5, { id := 4, ty := .scalar .i16 }] k]
  let before := sitesOf 0 k
  let after := (p.pass.runModule m).decls.flatMap fun d => sitesOf 0 d.body
  let log := (p.trace m).2
  log.map (fun r => (r.kind, r.site)) == before.map (·.2) &&
    if marks then (before.zip log).all fun (s, r) => r.why?.isSome == after.contains s
    else (log.filter (·.why?.isSome)).map (fun r => (r.kind, r.site)) == after.map (·.2)

/-- `n` programs of up to 14 instructions on a path. -/
def sample (marks : Bool) (n : Nat) : List Code :=
  ((List.range n).mapM fun i => Prod.fst <$> generate marks (2 + i % 13) 0).run' (mkStdGen 16)

run_cmd
  for (p, sitesOf) in [(perceusReuse, countsOf), (unboxScalarTuple, valuesOf)], marks in [true, false] do
    let programs := sample marks 2000
    for k in programs do
      unless truthful p sitesOf marks k do throwError "{p.pass.name}: wrong records for {repr k}"
    -- the sample has sites of both outcomes
    let log := (p.trace (module (programs.map (decl "f" [] ·)))).2
    unless [true, false].all fun kept => 500 < log.countP (·.why?.isSome == kept) do throwError "{p.pass.name}: too few sites"

/-- The instructions in the order of the search, a branch before its cases: the variables each one names, its further steps,
whether the search stops at it if no steps are left behind it (otherwise at the next one), and the code from there. -/
def stepsOf : Code → List (List VarId × Nat × Bool × Code)
  | here@(.letLit _ _ _ k) => ([], 0, false, here) :: stepsOf k
  | here@(.letOp _ _ _ args k) | here@(.call _ _ _ args k) => (args, args.length, false, here) :: stepsOf k
  | here@(.rcInc x _ k) | here@(.rcDec x _ k) => ([x], 0, false, here) :: stepsOf k
  | here@(.guard (.constBool _) a b) => ([], 1, true, here) :: (stepsOf a ++ stepsOf b)
  | here@(.ret x) => ([x], 0, true, here) :: []
  | here => [([], 0, true, here)]

/-- What a search for `x` in `steps` steps has to say: used, not used, or the place where the steps ended. -/
def answer (x : VarId) : Nat → List (List VarId × Nat × Bool × Code) → Except Place Bool
  | _, [] => .ok false
  | 0, (_, _, _, here) :: _ => .error (place here)
  | w + 1, (names, more, last, here) :: rest =>
    if (names.take (w + 1)).contains x then .ok true
    else if last && w ≤ more then .error (place here) else answer x (w - more) rest

/-- Code in which each step uses `x` with chance 2 in `rare`, and the end with 1 in 3. No instruction binds a name again. -/
def tailOf (rare : Nat) (x : VarId) : (size : Nat) → StateM StdGen Code
  | 0 => return #[.ret x, .ret 5, .unreachable][← modifyGet (randNat · 0 2)]!
  | size + 1 => do
    let n ← modifyGet (randNat · 0 rare)
    if n == 0 then return .guard (.constBool true) (← tailOf rare x (size / 2)) (← tailOf rare x (size / 2))
    let k ← tailOf rare x size
    return if n == 1 then .rcInc x 2 k else if n == 2 then .call 3 u64 "h" [5, x] k else if n % 3 == 0 then .letOp 7 u64 (.add .i64) [5, 5] k
      else if n % 3 == 1 then .rcDec 5 1 k else .letLit (100 + size) u64 (.word .i64 0) k

/-- An increment of 0, `between` words, its drop, and `k`. -/
def pairedWith (between : Nat) (k : Code) : Code × Except Place Bool :=
  let behind := words between (.rcDec 0 1 k)
  (.rcInc 0 1 behind, if between < UnboxScalarTuple.reach then answer 0 UnboxScalarTuple.reach (stepsOf k)
    else answer 9 UnboxScalarTuple.reach (stepsOf behind))

/-- The first record of `unboxScalarTuple` for `k`, and whether the pass changed `k`. -/
def firstRecord (k : Code) : Option (Option (String × Option Place)) × Bool :=
  let ds := [decl "f" [object 0, object 5] k]
  ((unboxScalarTuple.trace (module ds)).2.head?.map (·.why?), changes unboxScalarTuple ds)

run_cmd do
  let mut gen := mkStdGen 29
  let mut seen : Array Nat := #[0, 0, 0, 0, 0, 0]
  for i in [0:1500] do
    -- the drop of an increment: the use has to be in the next 32 steps
    let (k, gen') := (tailOf 60 0 (i % 60)).run gen
    let (code, want) := pairedWith (if i % 5 == 0 then i % 40 else i % 3) k
    let want := match want with
      | .ok true => none | .ok false => some (stopped, some (place (.rcDec 0 1 k))) | .error p => some ("search-limit", some p)
    let (got, _) := firstRecord code
    unless got == some want do throwError "increment: {repr want} expected, {repr got} recorded for {repr code}"
    let kind := match want with | none => 0 | some ("search-limit", _) => 1 | _ => 2
    seen := seen.modify kind (· + 1)
    gen := gen'
  for i in [0:150] do
    -- the drop of a tuple that is new: all steps of the search have to pass without a use
    let (k, gen') := (tailOf 2000 1 (5 * i)).run gen
    let others := i % 7 * 20
    let code := (List.range others).foldr (fun j k => .alloc (2000 + j) 0 [] [] (.rcDec (2000 + j) 1 k)) (.alloc 1 0 [] [] (.rcDec 1 1 k))
    let want := match answer 1 (UnboxScalarTuple.dropFuel code - 1) (stepsOf k) with
      | .ok false => none | .ok true => some (stopped, some (place (.rcDec 1 1 k))) | .error p => some ("search-limit", some p)
    let log := (unboxScalarTuple.trace (module [decl "f" [object 0, object 5] code])).2
    let got := (log.find? fun r => r.kind == .tuple && r.site == 1).map (·.why?)
    unless got == some want do throwError "tuple: {repr want} expected, {repr got} recorded for {repr code}"
    let kind := match want with | none => 3 | some ("search-limit", _) => 4 | _ => 5
    seen := seen.modify kind (· + 1)
    gen := gen'
  unless seen.all (10 < ·) do throwError "an outcome is missing: {seen}"

/-! ## The JSON -/

open LeanNative.Driver

def everything : Module := module <| [callee, caller [0]] ++ borrowed (.rcInc 0 1 (.rcDec 0 2 (.ret 0))) ++ tuple (.ret 1) ++ zeroed [.i64] written

#guard ((optimizeWith true everything).1.decls.map (·.body)) == (optimizeModuleCore everything).decls.map (·.body)
#guard (optimizeWith true everything).2.length == defaultPasses.length
#guard (optimizeWith false everything).2.isEmpty

/-- In every stage the two outcomes add up to the sites, and the reasons to the sites without a rewrite. -/
def balanced (facts : Lean.Json) : Except String Bool := do
  let stages ← (← facts.getObjVal? "stages").getArr?
  stages.allM fun s => do
    let n (o : Lean.Json) (key : String) := do (← o.getObjVal? key).getNat?
    let byReason ← (← (← s.getObjVal? "reasons").getArr?).mapM (n · "sites")
    let sites ← (← s.getObjVal? "decisions").getArr?
    return (← n s "applied") + (← n s "not_applied") == (← n s "considered") &&
      sites.size == (← n s "considered") && byReason.sum == (← n s "not_applied")

#guard (balanced (OptFacts.render "M" (module []) (optimizeWith true everything).2 [] [])).toOption == some true

#guard OptFacts.recordJson ⟨"f", .rcInc, 3, none⟩ ==
  json% { decl: "f", kind: "rc-inc", site: 3, outcome: "applied" }
#guard OptFacts.recordJson ⟨"f", .join, 0, some ("names-clash", none)⟩ ==
  json% { decl: "f", kind: "join", site: 0, outcome: "not-applied", reason: "names-clash" }
#guard OptFacts.recordJson ⟨"f", .tuple, 1, some (stopped, place (.call 2 u64 "h" [0] (.ret 2)))⟩ ==
  json% { decl: "f", kind: "tuple", site: 1, outcome: "not-applied", reason: "stopped",
    "at": { instruction: "call", var: 2, callee: "h" } }
#guard OptFacts.placeJson (place (.jmp 4 [])) == json% { instruction: "jump", join: 4 }

/-- `f` calls a name that nothing provides, and `g`, which has to be native. -/
def blocked := module [callee, decl "f" [word 0] (.call 1 u64 "nowhere" [0] (.call 2 u64 "g" [1] (.ret 2)))]
#guard OptFacts.unresolved blocked ["g"] "f" == ["nowhere"]
#guard OptFacts.unresolved { blocked with externSigs := [("nowhere", [u64], u64)] } ["g"] "f" == []
#guard OptFacts.unresolved blocked [] "f" == ["nowhere", "g"]

/-- Calls below the third level stay; the pass takes them when it runs again. -/
def chain := (List.range 5).map fun i => decl s!"f{i}" [word 0] (.call 1 u64 s!"f{i + 1}" [0] (.ret 1))
#guard onceMore (optimizeModuleCore (module (chain ++ [decl "f5" [word 0] (.ret 0)]))) |>.any fun (p, ds) =>
  p == "inline-cases" && ds.contains "f0"
#guard onceMore (optimizeModuleCore everything) |>.all (·.2.isEmpty)
/-- Loops of `range-spec` and `nat-countdown-spec`: the pass does not take its own copy again. -/
def loops := [looped (next (nat "add") (again [5, 1, 5])), countdown recur]
#guard loops.all fun ds => onceMore (optimizeModuleCore (module ds)) |>.all (·.2.isEmpty)
#guard (onceMore everything).map (·.1) == (recordedPasses.map (·.pass.name)).eraseDups.filter (· != "signed-div-branch")
-- why that one is left out: a second run changes every division that the first one changed
#guard changes signedDivBranch (optimizeModuleCore (module (divided 7 (.sdiv .i32) [0, 1]))).decls

/-! ## The flag -/

#guard (OptFacts.outputOf ["a.lean", "-o", "a"]).toOption == some ""
#guard (OptFacts.outputOf ["a.lean", "--opt-facts", "f.json"]).toOption == some "f.json"
#guard (OptFacts.outputOf ["--opt-facts=f.json", "a.lean"]).toOption == some "f.json"
#guard (OptFacts.outputOf ["a.lean", "--opt-facts"]).toOption == none
#guard (OptFacts.outputOf ["a.lean", "--opt-facts="]).toOption == none
#guard (OptFacts.outputOf ["--opt-facts", "-o", "a", "a.lean"]).toOption == none
#guard (OptFacts.outputOf ["--opt-facts", "f", "--opt-facts=g"]).toOption == none
#guard positionalInput? ["--opt-facts", "f.json", "a.lean"] == some "a.lean"
#guard findFlagVal ["--opt-facts", "f.json"] "--opt" "-O3" == "-O3"

run_cmd do
  let dir ← IO.FS.createTempDir
  try
    let path (name : String) := (dir / name).toString
    let sink (name : String) : IO (Option OptFacts.Sink) := OptFacts.Sink.ofArgs [OptFacts.flag, path name]
    let run (facts : Option OptFacts.Sink) (mode := BackendMode.hybrid) : IO (Module × BackendReceipt) :=
      BuildExe.classifyFromIngested "M" everything [("k", "why")] mode (facts := facts)
    let (plain, plainReceipt) ← run none
    let facts ← sink "facts.json"
    let (recorded, receipt) ← run facts
    unless reprStr recorded == reprStr plain && receipt == plainReceipt do throwError "records changed the build"
    if ← (dir / "facts.json").pathExists then throwError "written before the build was over"
    OptFacts.publish facts
    let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "facts.json")))
    unless (← IO.ofExcept (balanced json)) do throwError "the counts do not add up"
    let unreached ← IO.ofExcept (json.getObjVal? "never_reached_a_pass")
    unless unreached == .arr #[OptFacts.fallbackJson "k" "why"] do throwError "{unreached.compress}"
    -- a build that is refused leaves no file; `lnir` does not take this module
    if let .ok _ ← ((run (← sink "refused.json") .lnir).toBaseIO : IO _) then throwError "lnir took the module"
    if ← (dir / "refused.json").pathExists then throwError "a refused build left a file"
    -- a path below a file cannot be created
    let below ← (OptFacts.Sink.ofArgs [OptFacts.flag, path "facts.json/below"] >>= OptFacts.publish).toBaseIO
    if let .ok _ := below then throwError "a write error was dropped"
    -- a name that exists is refused before anything starts, whatever stands there: also earlier records and a dangling link
    IO.FS.createDir (dir / "sub")
    IO.FS.writeFile (dir / "input") "def x := 0"
    IO.FS.writeFile (dir / "empty") ""
    for (target, name) in [("input", "link"), ("nowhere", "dangling")] do
      let _ ← IO.Process.run { cmd := "ln", args := #["-s", path target, path name] }
    let taken := ["facts.json", "input", "sub/../input", "empty", "sub", "link", "dangling"]
    let contents := return (← ["facts.json", "input", "empty"].mapM fun (name : String) => IO.FS.readFile (dir / name), (← dir.readDir).size)
    let before : List String × Nat ← contents
    for name in taken do
      if let .ok _ ← ((sink name).toBaseIO : IO _) then throwError "{name} was accepted"
      -- and again at the end, when the early check has found the name free
      let late : OptFacts.Sink := { file := path name, text := ← IO.mkRef "records" }
      if let .ok _ ← ((OptFacts.publish (some late)).toBaseIO : IO _) then throwError "{name} was replaced"
    for command in ["emit-llvm", "build-exe"], name in ["facts.json", "dangling"] do
      let (said, code) ← IO.FS.withIsolatedStreams (runMain [command, path "input", "-o", path "o", OptFacts.flag, path name])
      unless code == 1 && (said.splitOn "exists; it stays as it is").length == 2 do throwError "{command}: {code} {said}"
    unless (← contents) == before && !(← (dir / "nowhere").pathExists) do throwError "a file changed"
  finally IO.FS.removeDirAll dir

/-- A process that may write files of 1,024 bytes only creates all of its records, or fails and leaves nothing. 2,000 bytes fail
at the close, whose error Lean drops, and 9,000 at a write. -/
def writeLimit : IO Unit := IO.FS.withTempDir fun dir => do
  IO.FS.writeFile (dir / "Publish.lean") "import LeanNative.Driver.OptFacts
def main (args : List String) : IO Unit := do
  let text := String.ofList (List.replicate args[1]!.toNat! 'x')
  LeanNative.Driver.OptFacts.publish (some { file := args[0]!, text := ← IO.mkRef text })
  IO.println \"created\"\n"
  IO.FS.createDir (dir / "out")
  let lean := ((← resolveLeanSysroot) / "bin" / "lean").toString
  for (size, fits) in [(1000, true), (2000, false), (9000, false)] do
    let out := dir / "out" / s!"{size}.json"
    let r ← IO.Process.output {
      cmd := "sh", env := #[("LEAN_PATH", some (← Lean.searchPathRef.get).toString)]
      args := #["-c", "trap '' XFSZ; ulimit -f 2; exec \"$@\"", "sh", lean, "--run", (dir / "Publish.lean").toString, out.toString, s!"{size}"] }
    let said := if fits then r.exitCode == 0 && r.stdout == "created\n"
      else r.exitCode == 1 && r.stdout == "" && (r.stderr.splitOn s!"{OptFacts.flag}: cannot create {out}").length == 2
    unless said do throw <| IO.userError s!"{size} bytes: exit code {r.exitCode}: {r.stdout}{r.stderr}"
    if fits then
      unless (← IO.FS.readFile out).length == size do throw <| IO.userError s!"{size} bytes: the file is not complete"
  let left := (← (dir / "out").readDir).map (·.fileName)
  unless left == #["1000.json"] do throw <| IO.userError s!"left behind: {left}"

run_cmd writeLimit

end LeanNative.Tests.Decision
