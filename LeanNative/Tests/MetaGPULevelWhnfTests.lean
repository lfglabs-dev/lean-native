import LeanNative.GPU.Meta.LevelWhnf

open LeanNative.GPU.Meta.LevelWhnf

#check isNeverZero_sound
#check evalLevel_normLevel
#check levelDepth_normLevel_le
#check levelDepth_normMax_zero_strict
#check isLevelDefEq_refl
#check isLevelDefEq_symm
#check isLevelDefEq_sound

#print axioms isNeverZero_sound
#print axioms evalLevel_normLevel
#print axioms levelDepth_normLevel_le
#print axioms levelDepth_normMax_zero_strict
#print axioms isLevelDefEq_refl
#print axioms isLevelDefEq_symm
#print axioms isLevelDefEq_sound

def smokeTestLevelWhnf : Bool :=
  let u : Level := .param 0
  let v : Level := .param 1
  let lhs := normLevel (.max (.succ .zero) (.succ u))
  let rhs := Level.succ (.max (.zero) u)
  isLevelDefEq (.imax u (.succ .zero)) (.max u (.succ .zero)) &&
  isLevelDefEq (.max u v) (.max v u) &&
  isLevelDefEq lhs rhs &&
  normLevel (.imax u .zero) == .zero &&
  normLevel (.imax u u) == u &&
  splitOffset (.succ (.succ u)) == (u, 2)

#guard smokeTestLevelWhnf = true
