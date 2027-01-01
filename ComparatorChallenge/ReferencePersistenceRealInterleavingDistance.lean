import ComparatorChallenge.ReferencePersistenceRealInterleaving
import Mathlib.Basic.ENNReal.Operations

set_option autoImplicit false

universe u w

namespace TDA.Persistence

open CategoryTheory
open scoped NNReal ENNReal

variable {R : Type u} [Ring R]
variable {M N P M' N' : PModule.{u,0,w} R ℝ}

noncomputable def realInterleavingDistance (M N : PModule.{u,0,w} R ℝ) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : Nonempty (RealInterleaving ε M N)), (ε : ℝ≥0∞)

end TDA.Persistence
