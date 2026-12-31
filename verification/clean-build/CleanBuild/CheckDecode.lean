import CleanBuild.Decode
import LeanNative.Driver.ReplaceGate

/-! `check-decode <file.olean>…`: Lean's own reader and `Decode` give the same imports and constants, to the last binder name and
remark. The remarks that `remarks` leaves out are taken out of Lean's constants first, and their names are printed. Of the extension
entries only the names and the numbers are compared. -/

open Lean CleanBuild.Decode LeanNative.Replace.Gate

/-- The values of a remark that `remarks` leaves out. -/
def isDropped : DataValue → Bool | .ofInt _ | .ofSyntax _ => true | _ => false

def terms (c : ConstantInfo) : List Expr :=
  c.type :: (c.value? (allowOpaque := true)).toList ++ match c with | .recInfo r => r.rules.map (·.rhs) | _ => []

def dropped (c : ConstantInfo) : List Name := (terms c).flatMap fun e =>
  match e.find? fun | .mdata d _ => d.entries.any (isDropped ·.2) | _ => false with
  | some (.mdata d _) => d.entries.filter (isDropped ·.2) |>.map (·.1)
  | _ => []

partial def strip (e : Expr) : Expr := e.replace fun
  | .mdata d b => some (.mdata ⟨d.entries.filter fun kv => !isDropped kv.2⟩ (strip b))
  | _ => none

def stripped (c : ConstantInfo) : ConstantInfo :=
  let val (v : ConstantVal) := { v with type := strip v.type }
  match c with
  | .axiomInfo v => .axiomInfo { v with toConstantVal := val v.toConstantVal }
  | .defnInfo v => .defnInfo { v with toConstantVal := val v.toConstantVal, value := strip v.value }
  | .thmInfo v => .thmInfo { v with toConstantVal := val v.toConstantVal, value := strip v.value }
  | .opaqueInfo v => .opaqueInfo { v with toConstantVal := val v.toConstantVal, value := strip v.value }
  | .quotInfo v => .quotInfo { v with toConstantVal := val v.toConstantVal }
  | .inductInfo v => .inductInfo { v with toConstantVal := val v.toConstantVal }
  | .ctorInfo v => .ctorInfo { v with toConstantVal := val v.toConstantVal }
  | .recInfo v => .recInfo { v with toConstantVal := val v.toConstantVal, rules := v.rules.map fun r => { r with rhs := strip r.rhs } }

unsafe def main (args : List String) : IO UInt32 := do
  let mut bad := 0
  let mut constants := 0
  for a in args do
    let (d, _) ← readModuleData a
    match module (← IO.FS.readBinFile a) with
    | .error e => IO.println s!"{a}: {e}"; bad := bad + 1
    | .ok (_, m, _) =>
      constants := constants + m.constants.size
      let mut same := d.isModule == m.isModule && d.imports == m.imports && d.constants.size == m.constants.size &&
        d.entries.map (fun (n, es) => (n, es.size)) == m.entries.map (fun (n, es) => (n, es.size))
      for x in d.constants, y in m.constants do
        let out := dropped x
        unless out.isEmpty do IO.println s!"{x.name}: left out {out}"
        unless sameConst (if out.isEmpty then x else stripped x) y do
          IO.println s!"{a}: {x.name} is not the same"
          same := false
      unless same do IO.println s!"{a}: differs"; bad := bad + 1
  IO.println s!"{args.length} files, {constants} constants, {bad} not the same"
  return if bad == 0 then 0 else 1
