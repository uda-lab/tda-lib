import ComparatorChallenge.ReferencePersistenceRankErosion
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option autoImplicit false

universe u

namespace TDA.Persistence

open CategoryTheory CoordinateShift
open scoped TDA.Persistence NNReal ENNReal

variable {k : Type u} [Field k] {n : ℕ}

theorem rankErosionDistance_le_coordinateInterleavingDistance
    (M N : PModule.{u,0,u} k (Fin n → ℝ))
    [∀ p, FiniteDimensional k (M.obj p)]
    [∀ p, FiniteDimensional k (N.obj p)] :
    rankErosionDistance M N ≤ coordinateInterleavingDistance M N := by
  sorry

end TDA.Persistence
