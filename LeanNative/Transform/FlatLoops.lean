import LeanNative.Transform.FlatShapes

/-! The loops of `Transform/FlatShapes.lean`, 2 to 8 variables, elaborated when the compiler is built. -/

-- one after the other: at once they need hundreds of threads
set_option Elab.async false
flat_loops
