import CleanBuild.Clean
/-! Small tests of functions of `Clean.lean` that no file reaches in every case. `lake env lean scripts/units.lean` -/
open Lean CleanBuild

/-! Names of the compiler. -/
def own := [`f, `T.ctorElim]
#guard [`f, `f._redArg, `f._redArg._boxed, `f._closed_12, `f._lam_0._boxed, `f._boxed_const_1, `T.ctorElim._redArg, `List.map._at_.f.spec_0,
  `IO.print._at_.IO.println._at_.f.spec_0.spec_0._boxed, `g._at_.f._lam_1.spec_3].all (ofOwn own)
#guard [`g, `f.g, `f._redArg.g, `f._closed_, `f._closed_x, `f._closed, `f._override, `f._impl, `f._unsafe_rec, `T.casesOn, `T.ctorElim.x, `T,
  `f._at_.g.spec_0, `List.map._at_.g.spec_0, `List.map._at_.f.spec_, `List.map._at_.f, `spec_0, `_redArg, .num `f 1, .anonymous].all (!ofOwn own ·)
