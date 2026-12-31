import ComparatorChallenge.ReferencePersistenceCoordinateInterleaving
import Mathlib.Basic.ENNReal.Operations

set_option autoImplicit false

universe u w

namespace TDA.Persistence

open CategoryTheory
open scoped TDA.Persistence NNReal ENNReal

variable {R : Type u} [Ring R] {n : ℕ}

noncomputable def coordinateInterleavingDistance (M N : PModule.{u,0,w} R (Fin n → ℝ)) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : Nonempty (CoordinateInterleaving ε M N)), (ε : ℝ≥0∞)

end TDA.Persistence
