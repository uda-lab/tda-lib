import TDA.Persistence.CenteredImageSmoothing
import TDA.Persistence.QTame

set_option autoImplicit false

universe u w

namespace TDA.Persistence.CenteredImageSmoothing

open scoped NNReal

variable {k : Type u} [Field k]
variable {M : PModule.{u,0,w} k ℝ}

/-- A positive centered image fiber of a q-tame module is finite-dimensional. -/
theorem finiteDimensional_of_qTame (η : ℝ≥0) (hη : 0 < η)
    (hM : M.QTame) (t : ℝ) :
    FiniteDimensional k ((module η M).obj t) := by
  have hstrict : t - (η : ℝ) < t + (η : ℝ) := by
    linarith [hη]
  change FiniteDimensional k (LinearMap.range (structureMapLinear M
    (show t - (η : ℝ) ≤ t + (η : ℝ) by linarith [hη])))
  exact hM (t - (η : ℝ)) (t + (η : ℝ)) hstrict

/-- Positive centered smoothing of a q-tame module is q-tame. -/
theorem qTame_of_qTame (η : ℝ≥0) (hη : 0 < η) (hM : M.QTame) :
    (module η M).QTame := by
  apply PModule.qTame_of_finiteDimensional
  intro t
  exact finiteDimensional_of_qTame η hη hM t

end TDA.Persistence.CenteredImageSmoothing
