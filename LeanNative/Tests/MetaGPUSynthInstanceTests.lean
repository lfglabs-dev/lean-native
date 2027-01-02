import LeanNative.GPU.Meta.SynthInstance

open LeanNative.GPU.Meta.SynthInstance

#check synthCore_zero_fuel_fails_closed
#check synthCore_local_overrides_memo_and_rules
#check synthCore_memo_short_circuits
#check synthCore_self_cycle_terminates_without_poison

#print axioms synthCore_zero_fuel_fails_closed
#print axioms synthCore_local_overrides_memo_and_rules
#print axioms synthCore_memo_short_circuits
#print axioms synthCore_self_cycle_terminates_without_poison

def smokeTestSynthInstance : Bool :=
  let gBase : GoalTerm := { key := 100, classId := 1, isGround := true }
  let gWrap : GoalTerm := { key := 200, classId := 2, isGround := true }
  let rules : List InstanceRule := [
    { declId := 50, classId := 2, premises := [gBase] },
    { declId := 51, classId := 1, premises := [] }
  ]
  let (tbl1, out1) := synthCore [] rules 4 {} gWrap
  let solvedOk :=
    out1 == .solved (.ruleApp 50 1) &&
    tbl1.lookup 200 == some (.solved 50) &&
    tbl1.lookup 100 == some (.solved 51)
  let cycRules : List InstanceRule := [{ declId := 77, classId := 9, premises := [{ key := 900, classId := 9, isGround := true }] }]
  let (tbl2, out2) := synthCore [] cycRules 5 {} { key := 900, classId := 9, isGround := true }
  let cycOk := out2 == .failed true && tbl2.lookup 900 == none
  let (_, locOut) := synthCore [{ fvarId := 888, classId := 9 }] cycRules 2 (SynthTable.insert {} 900 .inProgress)
    { key := 900, classId := 9, isGround := true }
  solvedOk && cycOk && (locOut == .solved (.localFVar 888))

#guard smokeTestSynthInstance = true
