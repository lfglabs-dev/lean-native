module
public import LeanNative.Rewrite.OrderedOffers
public section
open Lean Meta LeanNative.Rewrite.OrderedOffers

namespace FusionTrial

def isFold (e : Expr) := e.isAppOfArity ``Array.foldl 7 || e.isAppOfArity ``List.foldl 5

/-- Reuse int-16 RuleEngine's congruence-only visitor. Take the longest ordinary
producer chain at each outermost site as a proof experiment, not a cost decision.
Keep lets; do not follow a let-bound producer into multiple consumers. -/
def proposeWithRanks (d : DefinitionVal) (model : Option Estimate) :
    MetaM (Option (Simp.Result × Array (List Name) × Array Decision)) := do
  let paths ← IO.mkRef (#[] : Array (List Name))
  let ranks ← IO.mkRef (#[] : Array Decision)
  let pre : Simp.Simproc := fun e => do
    unless isFold e do return .continue
    let offers ← withConfig (fun c => { c with zetaDelta := false }) (enumerate e)
    let some hit := (offers.filter fun o => !o.rules.contains ``lowerFold).back? | return .continue
    -- Rank all prefixes (including optional lowering) in the actual local context.
    -- Never use a diagnostic cost model to choose the proof experiment.
    if let some estimate := model then ranks.modify (·.push (rank estimate offers).2)
    paths.modify (·.push hit.rules)
    return .done { expr := hit.result, proof? := some hit.proof }
  let ctx ← Simp.mkContext {
    zeta := false, zetaUnused := false, zetaHave := false,
    beta := false, eta := false, proj := false, iota := false, dsimp := false,
    implicitDefEqProofs := false, letToHave := false }
  let (r, _) ← Simp.main d.value ctx (methods := { pre })
  let rules ← paths.get
  if rules.isEmpty || r.expr == d.value then return none
  return some (r, rules, ← ranks.get)

def propose (d : DefinitionVal) : MetaM (Option (Simp.Result × Array (List Name))) := do
  let some (result, rules, _) ← proposeWithRanks d none | return none
  return some (result, rules)

end FusionTrial
