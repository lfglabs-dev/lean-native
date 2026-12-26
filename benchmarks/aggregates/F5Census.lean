import LeanNative.Driver.BuildExe

/-! F5 measurement tool, not part of the compiler.
`f5census <src.lean> <out prefix>` compiles a program exactly like `build-exe --backend=hybrid` (flat loops on),
and writes `<out>.sites.tsv` (one line per constructor that is still allocated after all passes, and where it goes),
`<out>.lnir.txt` (the code), `<out>.fallback.txt`, the binary and its LLVM text. -/

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Driver.BuildExe LeanNative.Backend.LLVMLower

def tyStr : LNIRType → String
  | .scalar s => (reprStr s).replace "LeanNative.IR.ScalarTy." ""
  | .obj => "obj"
  | .unit => "unit"

def opStr (o : PrimOp) : String := (reprStr o).replace "LeanNative.IR.LNIR0.PrimOp." "" |>.replace "LeanNative.IR.ScalarTy." "" |>.replace "\n" " "

def vs (xs : List VarId) : String := " ".intercalate (xs.map (s!"v{·}"))
def ss (xs : List (VarId × ScalarTy)) : String := " ".intercalate (xs.map fun (v, s) => s!"v{v}:{tyStr (.scalar s)}")

partial def pp (ind : String) (c : Code) : String :=
  match c with
  | .letLit d t l k => s!"{ind}v{d}:{tyStr t} := {match l with | .word _ b => toString b.toNat | .imm n => s!"box({n})" | .unit => "()"}\n" ++ pp ind k
  | .letOp d t o a k => s!"{ind}v{d}:{tyStr t} := {opStr o} {vs a}\n" ++ pp ind k
  | .alloc d t o s k => s!"{ind}v{d} := ALLOC tag{t} [{vs o}] [{ss s}]\n" ++ pp ind k
  | .reuse d x t o s k => s!"{ind}v{d} := REUSE v{x} tag{t} [{vs o}] [{ss s}]\n" ++ pp ind k
  | .rcInc x n k => s!"{ind}inc v{x} {n}\n" ++ pp ind k
  | .rcDec x n k => s!"{ind}dec v{x} {n}\n" ++ pp ind k
  | .call d t f a k => s!"{ind}v{d}:{tyStr t} := {f}({vs a})\n" ++ pp ind k
  | .cases x as df => s!"{ind}case v{x}\n" ++ String.join (as.map fun
      | .ctorAlt t o s b => s!"{ind}| ctor{t} [{vs o}] [{ss s}] =>\n" ++ pp (ind ++ "  ") b
      | .litAlt l b => s!"{ind}| {match l with | .word _ b => toString b.toNat | .imm n => s!"box({n})" | .unit => "()"} =>\n" ++ pp (ind ++ "  ") b)
      ++ (match df with | some b => s!"{ind}| _ =>\n" ++ pp (ind ++ "  ") b | none => "")
  | .jp j ps b k => s!"{ind}join j{j}({" ".intercalate (ps.map fun p => s!"v{p.id}:{tyStr p.ty}{if p.borrow then "@" else ""}")}) :=\n" ++ pp (ind ++ "  ") b ++ pp ind k
  | .jmp j a => s!"{ind}jmp j{j}({vs a})\n"
  | .guard _ f r => s!"{ind}guard\n" ++ pp (ind ++ "  ") f ++ s!"{ind}else\n" ++ pp (ind ++ "  ") r
  | .ret x => s!"{ind}ret v{x}\n"
  | .unreachable => s!"{ind}unreachable\n"

structure Ctx where
  joins : List (JoinPointId × List Param × Code) := []
  locals : List String := []

/-- Every way in which the value of `x` is used in `c`, joins included. -/
partial def uses (ctx : Ctx) (seen : List (JoinPointId × Nat)) (x : VarId) (c : Code) : List String :=
  match c with
  | .letLit _ _ _ k => uses ctx seen x k
  | .letOp d _ o a k =>
    let here := if a.contains x then
        match o with
        | .copy => uses ctx seen d k
        | .projObj _ | .projScalar .. | .ctorTag | .unbox _ => ["read"]
        | .isShared => ["isShared"]
        | _ => ["op"]
      else []
    here ++ uses ctx seen x k
  | .alloc d _ o _ k => (if o.contains x then [s!"object:v{d}"] else []) ++ uses ctx seen x k
  | .reuse d s _ o _ k =>
    (if s == x then ["reused"] else []) ++ (if o.contains x then [s!"object:v{d}"] else []) ++ uses ctx seen x k
  | .rcInc y _ k => (if y == x then ["inc"] else []) ++ uses ctx seen x k
  | .rcDec y _ k => (if y == x then ["dec"] else []) ++ uses ctx seen x k
  | .call _ _ f a k =>
    let here := if !a.contains x then [] else
      let f' := f.replace "lean_native_rt_" ""
      if f.startsWith "lean_native_rt_ctor_set" then (if a.head? == some x then ["init"] else [s!"object:v{a.head?.getD 0}"])
      else if ["array_push", "array_set", "array_fset", "array_uset", "mk_array"].contains f' then (if a.head? == some x then [s!"rt:{f'}"] else ["array"])
      else if f'.startsWith "apply_" then ["closureCall"]
      else if f' == "closure_set" then ["captured"]
      else if f.startsWith "lean_native_rt_" then [s!"rt:{f'}"]
      else a.zipIdx.filterMap fun (y, i) => if y == x then some s!"{if ctx.locals.contains f then "call" else "library"}:{f}#{i}" else none
    here ++ uses ctx seen x k
  | .cases y as df =>
    (if y == x then ["case"] else []) ++ (as.flatMap fun
      | .ctorAlt _ _ _ b => uses ctx seen x b
      | .litAlt _ b => uses ctx seen x b) ++ (match df with | some b => uses ctx seen x b | none => [])
  | .jp j ps b k =>
    let ctx' := { ctx with joins := (j, ps, b) :: ctx.joins }
    uses ctx' seen x b ++ uses ctx' seen x k
  | .jmp j a => a.zipIdx.flatMap fun (y, i) =>
    if y != x then [] else
    if seen.contains (j, i) then ["join"] else
    match ctx.joins.find? (·.1 == j) with
    | some (_, ps, b) => match ps[i]? with
      | some p => "join" :: uses ctx ((j, i) :: seen) p.id b
      | none => ["join"]
    | none => ["join"]
  | .guard _ f r => uses ctx seen x f ++ uses ctx seen x r
  | .ret y => if y == x then ["ret"] else []
  | .unreachable => []

structure Site where
  var : VarId
  kind : String
  tag : Nat
  objs : List VarId
  scalars : List (VarId × ScalarTy)
  uses : List String

partial def sites (ctx : Ctx) (c : Code) : List Site :=
  match c with
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k => sites ctx k
  | .call d _ f _ k =>
    if f == "lean_native_rt_alloc_closure" || f.startsWith "lean_native_rt_box_" then
      { var := d, kind := f.replace "lean_native_rt_" "", tag := 0, objs := [], scalars := [], uses := uses ctx [] d k } :: sites ctx k
    else sites ctx k
  | .alloc d t o s k => { var := d, kind := "alloc", tag := t, objs := o, scalars := s, uses := uses ctx [] d k } :: sites ctx k
  | .reuse d _ t o s k => { var := d, kind := "reuse", tag := t, objs := o, scalars := s, uses := uses ctx [] d k } :: sites ctx k
  | .cases _ as df => (as.flatMap fun
      | .ctorAlt _ _ _ b => sites ctx b
      | .litAlt _ b => sites ctx b) ++ (match df with | some b => sites ctx b | none => [])
  | .jp j ps b k =>
    let ctx' := { ctx with joins := (j, ps, b) :: ctx.joins }
    sites ctx' b ++ sites ctx' k
  | .guard _ f r => sites ctx f ++ sites ctx r
  | .jmp .. | .ret _ | .unreachable => []

/-- For every cell that is written in place: what happens to it. -/
partial def written (ctx : Ctx) (c : Code) : List (VarId × List String) :=
  match c with
  | .letLit _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k => written ctx k
  | .letOp d _ o a k => match o, a with
    | .copy, [x] => (x, []) :: (d, uses ctx [] d k) :: written ctx k
    | _, _ => written ctx k
  | .call _ _ f a k => (if f.startsWith "lean_native_rt_ctor_set" then [(a.headD 0, uses ctx [] (a.headD 0) k)] else []) ++ written ctx k
  | .cases _ as df => (as.flatMap fun
      | .ctorAlt _ _ _ b => written ctx b
      | .litAlt _ b => written ctx b) ++ (match df with | some b => written ctx b | none => [])
  | .jp j ps b k =>
    let ctx' := { ctx with joins := (j, ps, b) :: ctx.joins }
    written ctx' b ++ written ctx' k
  | .guard _ f r => written ctx f ++ written ctx r
  | .jmp .. | .ret _ | .unreachable => []

/-- For every call: the callee and what happens to its result. -/
partial def results (ctx : Ctx) (c : Code) : List (String × List String) :=
  match c with
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k => results ctx k
  | .call d t f _ k => (if t matches .obj && !f.startsWith "lean_native_rt_" then [(f, uses ctx [] d k)] else []) ++ results ctx k
  | .cases _ as df => (as.flatMap fun
      | .ctorAlt _ _ _ b => results ctx b
      | .litAlt _ b => results ctx b) ++ (match df with | some b => results ctx b | none => [])
  | .jp j ps b k =>
    let ctx' := { ctx with joins := (j, ps, b) :: ctx.joins }
    results ctx' b ++ results ctx' k
  | .guard _ f r => results ctx f ++ results ctx r
  | .jmp .. | .ret _ | .unreachable => []

def dedup (xs : List String) : List String := xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def main (args : List String) : IO UInt32 := do
  let [src, out] := args | IO.eprintln "usage: f5census <src.lean> <out prefix>"; return 2
  let (mod, recp, stockC) ← classifyAndEmitSource src .hybrid TargetArch.hostDefault "off"
    (flat := some fun r => match r with
      | .ok r => IO.eprintln s!"flat loops: {r.flat} kept {r.kept.size}"
      | .error e => IO.eprintln s!"flat loops: {e}")
  let ctx : Ctx := { locals := mod.decls.map (·.name) }
  let mut tsv := "decl\tvar\tkind\ttag\tobjs\tscalars\tuses\n"
  let mut flow := ""
  let mut txt := ""
  for d in mod.decls do
    txt := txt ++ s!"def {d.name}({" ".intercalate (d.params.map fun p => s!"v{p.id}:{tyStr p.ty}{if p.borrow then "@" else ""}")}) : {tyStr d.retTy} :=\n{pp "  " d.body}\n"
    for (p, i) in d.params.zipIdx do
      if p.ty matches .obj then flow := flow ++ s!"P\t{d.name}\t{i}\t{" ".intercalate (dedup (uses ctx [] p.id d.body))}\n"
    for (x, u) in written ctx d.body do if !u.isEmpty then flow := flow ++ s!"V\t{d.name}\t{x}\t{" ".intercalate (dedup u)}\n"
    for (f, u) in results ctx d.body do flow := flow ++ s!"R\t{d.name}\t{f}\t{" ".intercalate (dedup u)}\n"
    for s in sites ctx d.body do
      tsv := tsv ++ s!"{d.name}\t{s.var}\t{s.kind}\t{s.tag}\t{s.objs.length}\t{" ".intercalate (s.scalars.map fun p => tyStr (.scalar p.2))}\t{" ".intercalate (dedup s.uses)}\n"
  IO.FS.writeFile (out ++ ".sites.tsv") tsv
  IO.FS.writeFile (out ++ ".flow.tsv") flow
  IO.FS.writeFile (out ++ ".why.txt") s!"{recp.policyExcludedFallbacks.map fun (n, c) => (n, c.asString)}\n{recp.unexplainedFallbacks}\n"
  IO.FS.writeFile (out ++ ".lnir.txt") txt
  IO.FS.writeFile (out ++ ".fallback.txt") ("\n".intercalate recp.fallbackDecls)
  let _ ← buildExecutableFromClassified mod recp stockC out
  return 0
