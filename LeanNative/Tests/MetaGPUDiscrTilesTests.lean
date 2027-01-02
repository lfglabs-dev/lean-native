import LeanNative.GPU.Meta.DiscrTiles

open LeanNative.GPU.Meta.DiscrTiles

#check @probeTile32Cpu_lane_iff
#check @queryCandidatesCpu_sound_and_complete
#check @chunkIntoTiles32_exact_32_lanes
#check @computeTermSig64_deadSentinel_disjoint
#print axioms probeTile32Cpu_lane_iff
#print axioms queryCandidatesCpu_sound_and_complete
#print axioms chunkIntoTiles32_exact_32_lanes
#print axioms computeTermSig64_deadSentinel_disjoint

def smokeTestDiscrTiles : Bool :=
  let store : ExprStore := {
    persistent := #[
      PackedExpr.pack .const 0 0 0 42 0 0, PackedExpr.pack .lit 0 0 0 7 0 0, PackedExpr.pack .mvar 0 0 0 1 0 0,
      PackedExpr.pack .app 0 0 0 (ArenaRef.mkPersistent 0).raw (ArenaRef.mkPersistent 1).raw 0,
      PackedExpr.pack .app 0 0 0 (ArenaRef.mkPersistent 0).raw (ArenaRef.mkPersistent 2).raw 0 ] }
  let termRef := ArenaRef.mkPersistent 3
  let idx := buildDiscrIndex store #[
    { declId := 10, lhsRef := ArenaRef.mkPersistent 4, rhsRef := termRef },
    { declId := 20, lhsRef := ArenaRef.mkPersistent 2, rhsRef := termRef } ]
  let tSig := computeTermSig64 store termRef
  let cands := queryCandidatesCpu idx tSig (some 42)
  cands.map (·.declId) == #[10, 20] && idx.tiles.size == 2 &&
  (idx.tiles.all fun t => t.entries.size == 32) && !laneMatches tSig DiscrSig64.deadSentinel

#guard smokeTestDiscrTiles = true
