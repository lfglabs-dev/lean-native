import Lean.Data.Json
import LeanNative.Transform.Decision.Pipeline
import LeanNative.Driver.BackendMode
import LeanNative.Driver.ArtifactCache

/-!
# `build-exe --opt-facts FILE` (`LeanNative.Driver.OptFacts`)

Writes the decision records of the default passes as JSON, and which declarations fell back to stock.
-/

namespace LeanNative.Driver.OptFacts
open Lean (Json toJson)
open LeanNative.Transform.Decision

def flag := "--opt-facts"

/-- The file named by the flag, `""` without the flag. A flag without a file is an error. -/
def outputOf (args : List String) (flag : String := flag) : Except String String :=
  let rec values : List String → List String
    | [] => []
    | tok :: rest =>
      if tok.startsWith (flag ++ "=") then (tok.drop (flag.length + 1)).toString :: values rest
      else if tok == flag then
        match rest with
        | file :: rest => (if file.startsWith "-" then "" else file) :: values rest
        | [] => [""]
      else values rest
  match values args with
  | [] => .ok ""
  | [""] => .error s!"[lean-native] {flag} needs a file"
  | [file] => .ok file
  | _ => .error s!"[lean-native] {flag} given more than once"

/-- How a site ended. The three cases exclude each other, so they add up to the sites considered. -/
def outcome (r : Record) : String :=
  match r.why? with
  | none => "applied"
  | some (_, true, _) => "refused"
  | some (_, false, _) => "not-eligible"

def recordJson (r : Record) : Json :=
  .mkObj <| [("decl", .str r.decl), ("kind", .str r.kind.code), ("site", toJson r.site), ("outcome", .str (outcome r))] ++
    match r.why? with
    | none => []
    | some (code, _, numbers) => ("reason", .str code) ::
        if numbers.isEmpty then [] else [("numbers", .mkObj (numbers.map fun (k, n) => (k, toJson n)))]

/-- Considered is applied, refused and not eligible together: no site is lost and none counts twice. -/
theorem considered_eq (rs : List Record) :
    rs.length = rs.countP (outcome · == "applied") + rs.countP (outcome · == "refused") +
      rs.countP (outcome · == "not-eligible") := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have : outcome r = "applied" ∨ outcome r = "refused" ∨ outcome r = "not-eligible" := by
      unfold outcome; split <;> simp
    rcases this with h | h | h <;> simp [h, ih] <;> omega

/-- One stage. `reasons` lists all there are, also those without a site. -/
def stageJson (i : Nat) (s : Stage) : Json :=
  let count (o : String) := s.sites.countP (outcome · == o)
  .mkObj [("stage", toJson i), ("pass", .str s.pass), ("considered", toJson s.sites.length),
    ("applied", toJson (count "applied")), ("refused", toJson (count "refused")),
    ("not_eligible", toJson (count "not-eligible")),
    ("reasons", .arr <| s.reasons.toArray.map fun (code, refusal) =>
      .mkObj [("reason", .str code), ("outcome", .str (if refusal then "refused" else "not-eligible")),
        ("sites", toJson (s.sites.countP fun r => r.why?.any (·.1 == code)))]),
    ("decisions", .arr (s.sites.toArray.map recordJson))]

def fallbackJson (name reason : String) : Json := .mkObj [("decl", .str name), ("reason", .str reason)]

/-- The callees of `d` that nothing provides: no runtime shim, no signature, no native declaration. They are the cause
when `d` is dropped after the passes; without one it is an entry point or a constant. -/
def unresolved (final : IR.LNIR0.Module) (native : List String) (d : String) : List String :=
  match final.findDecl? d with
  | none => []
  | some d => (d.body.callees.filter fun c =>
      !(c.startsWith "lean_native_rt_" && (Backend.RuntimeAbi.lookupRuntimeShim? c).isSome) &&
      !native.contains c && !final.externSigs.any (·.1 == c)).eraseDups

/-- `final` is the module after the passes. `unreached` never got to a pass; the other fallbacks of the receipt were
optimized first. -/
def render (source : String) (final : IR.LNIR0.Module) (stages : List Stage) (unreached : List (String × String))
    (backend : List BackendDeclSummary) : Json :=
  let native := backend.filterMap fun d => if d.fallbackReason?.isNone then some d.name else none
  let later := backend.filterMap fun d => do
    let why ← d.fallbackReason?
    if unreached.any (·.1 == d.name) then none
    else some ((fallbackJson d.name why).setObjVal! "unresolved" (toJson (unresolved final native d.name)))
  .mkObj [("schema", .str "lean-native-opt-facts/1"), ("source", .str source),
    ("stages", .arr (stages.zipIdx.map fun (s, i) => stageJson i s).toArray),
    ("once_more", .arr ((onceMore final).map fun (pass, decls) =>
      .mkObj [("pass", .str pass), ("declarations", toJson decls)]).toArray),
    ("never_reached_a_pass", .arr (unreached.map fun (n, why) => fallbackJson n why).toArray),
    ("fell_back_after_the_passes", .arr later.toArray)]

/-- Writes the file. An error of the file system ends the build. -/
def write (file source : String) (final : IR.LNIR0.Module) (stages : List Stage) (unreached : List (String × String))
    (backend : List BackendDeclSummary) : IO Unit := do
  try ArtifactCache.writeFileAtomic file ((render source final stages unreached backend).compress ++ "\n")
  catch e => throw <| IO.userError s!"[lean-native] {flag}: cannot write {file}: {e}"

end LeanNative.Driver.OptFacts
