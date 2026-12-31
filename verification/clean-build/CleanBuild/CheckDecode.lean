import CleanBuild.Decode

/-! `check-decode <file.olean>…`: Lean's own reader and `Decode` give the same imports and constants, except for the remarks that `remarks`
leaves out; those are listed by name. -/

open Lean CleanBuild.Decode

/-- The remarks with a value that `remarks` leaves out. -/
def dropped (c : ConstantInfo) : List Name := Id.run do
  let mut out := []
  for e in [c.type] ++ (c.value? (allowOpaque := true)).toList do
    out := ((e.find? fun | .mdata d _ => d.entries.any (fun kv => kv.2 matches .ofInt _ | .ofSyntax _) | _ => false).toList.flatMap fun
      | .mdata d _ => d.entries.map (·.1) | _ => []) ++ out
  return out

unsafe def main (args : List String) : IO UInt32 := do
  let mut bad := 0
  let mut constants := 0
  for a in args do
    let (d, _) ← readModuleData a
    match module (← IO.FS.readBinFile a) with
    | .error e => IO.println s!"{a}: {e}"; bad := bad + 1
    | .ok (_, m, _) =>
      constants := constants + m.constants.size
      let same := d.isModule == m.isModule && d.imports == m.imports && d.constants.size == m.constants.size &&
        d.entries.map (fun (n, es) => (n, es.size)) == m.entries.map (fun (n, es) => (n, es.size)) &&
        (d.constants.zip m.constants).all fun (x, y) => x == y || !(dropped x).isEmpty
      for x in d.constants, y in m.constants do unless x == y do IO.println s!"{x.name}: left out {dropped x}"
      unless same do IO.println s!"{a}: differs"; bad := bad + 1
  IO.println s!"{args.length} files, {constants} constants, {bad} not the same"
  return if bad == 0 then 0 else 1
