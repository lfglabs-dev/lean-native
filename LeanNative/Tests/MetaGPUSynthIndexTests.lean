import LeanNative.GPU.Meta.SynthIndex

open LeanNative.GPU.Meta.SynthIndex

#check headConstId_strips_wrappers
#check matchesSigMask_and_wildcard_no_false_negative
#check collectCandidates_no_false_negative
#check collectCandidates_nodup_declIds

#print axioms headConstId_strips_wrappers
#print axioms matchesSigMask_and_wildcard_no_false_negative
#print axioms collectCandidates_no_false_negative
#print axioms collectCandidates_nodup_declIds

def smokeTestSynthIndex : Bool :=
  let specs : List InstanceSpec := [
    { declId := 10, classNameId := 42, priority := 100, sig := 0xAA00, mask := 0xFF00 },
    { declId := 11, classNameId := 42, priority := 500, sig := 0xBB00, mask := 0xFF00 },
    { declId := 12, classNameId := 42, priority := 200, sig := 0x0000, mask := 0x0000 },
    { declId := 13, classNameId := 99, priority := 900, sig := 0xAA11, mask := 0xFF00 }
  ]
  let idx := buildClassIndex specs
  let goal : KeyExpr := .mdata (.app (.const 42) .other)
  let cands := collectCandidates idx 0xAA55 (headConstId? goal)
  isClassGoal idx goal &&
  !(isClassGoal idx (.const 77)) &&
  cands.map (fun s => s.declId) == [13, 11, 12, 10]

#guard smokeTestSynthIndex = true
