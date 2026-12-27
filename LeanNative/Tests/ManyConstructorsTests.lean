import LeanNative.Tests.StockCodegenPrograms

/-! Lean's runtime gives heap constructors the tags 0 to 243. Stock Lean refuses a constructor that has fields and a
larger index, and stores one without fields as a tagged number, for which any index is right. So a legal type with
250 constructors has its fields at or below index 243. This module builds such a program with the hybrid backend
and with stock Lean's own C code, and compares what they print. -/
namespace LeanNative.Tests.StockCodegen

/-- The constructors of `Op` that have fields, up to the last index that stock allows. -/
private def withFields : List Nat := [0, 3, 100, 200, 242, 243]

private def opType (fields : List Nat) : String :=
  "inductive Op where\n" ++ String.join ((List.range 250).map fun i =>
    s!"  | c{i}" ++ (if fields.contains i then " (n : Nat) (w : UInt64)" else "") ++ "\n")

/-- `mk` builds every constructor, `code` tells all of them apart, `near` matches on both sides of the limit and
`next` moves the fields from one heap constructor to another. -/
private def manyConstructors : String :=
  let args := fun i => if withFields.contains i then " n w" else ""
  opType withFields ++ "
@[noinline] def mk (i : Nat) (n : Nat) (w : UInt64) : Op :=
  match i with
" ++ String.join ((List.range 249).map fun i => s!"  | {i} => .c{i}{args i}\n") ++ "  | _ => .c249

@[noinline] def code : Op → Nat
" ++ String.join ((List.range 250).map fun i =>
    s!"  | .c{i}{args i} => {i}" ++ (if withFields.contains i then " + n + w.toNat" else "") ++ "\n") ++ "
@[noinline] def near : Op → Nat
  | .c0 n w => n + w.toNat
  | .c241 => 1
  | .c242 n w => 2 * n + w.toNat
  | .c243 n w => 3 * n + w.toNat
  | .c244 => 4
  | _ => 5

@[noinline] def next : Op → Op
  | .c0 n w => .c242 (n + 1) w
  | .c242 n w => .c243 n (w + 1)
  | .c243 n w => .c0 (n + 2) w
  | .c244 => .c243 7 8
  | o => o

def main : IO Unit := do
  for i in [0:250] do
    let n := 1000 * i
    let w := UInt64.ofNat (7 * i)
    IO.println s!\"{i} {code (mk i n w)} {near (mk i n w)} {code (next (mk i n w))} {near (next (next (mk i n w)))}\"
"

run_cmd withHarness fun h => do
  let source := h.path "Many.lean"
  IO.FS.writeFile source manyConstructors
  let bin := (System.FilePath.mk h.lean).parent.getD "."
  for (cmd, args) in [(h.lean, #["-c", h.path "Many.c", source]),
      ((bin / "leanc").toString, #["-o", h.path "ManyStock", h.path "Many.c"])] do
    let r ← IO.Process.output { cmd, args, env := h.env, cwd := some h.dir }
    unless r.exitCode == 0 do throw <| IO.userError s!"stock build: {r.stdout}{r.stderr}"
  let stock ← IO.Process.output { cmd := h.path "ManyStock" }
  unless stock.exitCode == 0 && (stock.stdout.splitOn "\n").length == 251 do
    h.fail s!"stock: exit {stock.exitCode}, printed {stock.stdout.take 300}"
  let r ← h.build [source] "ManyOurs" (dataflow := false)
  if r.exitCode != 0 then h.fail s!"Many: build failed: {r.stderr.take 600}"
  else
    h.printsAs "Many" "ManyOurs" stock.stdout
    -- The comparison says nothing about code that the backend left to stock.
    let left := (((r.stdout ++ r.stderr).splitOn "\"fallback_decls\":[").getD 1 "\"l_mk\"").splitOn "]" |>.headD ""
    for name in ["mk", "near", "next"] do
      if left.contains s!"\"l_{name}\"" then h.fail s!"Many: {name} was left to stock"
  -- One index further stock has no code, and the hybrid build must not have any either.
  IO.FS.writeFile (h.path "Over.lean") (opType [244] ++ "def main : IO Unit := pure ()\n")
  let over ← h.build [h.path "Over.lean"] "Over" (dataflow := false)
  unless over.exitCode != 0 && (over.stdout ++ over.stderr).contains "tag for constructor 'Op.c244' is too big" do
    h.fail s!"Over: want stock's refusal, got {over.exitCode}: {(over.stdout ++ over.stderr).take 600}"
  if ← System.FilePath.pathExists (h.path "Over") then h.fail "Over: the refused build wrote an executable"

end LeanNative.Tests.StockCodegen
