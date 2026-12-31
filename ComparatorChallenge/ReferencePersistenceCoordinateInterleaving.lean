import ComparatorChallenge.ReferencePersistenceCoordinateShift

set_option autoImplicit false

universe u w

namespace TDA.Persistence

open CategoryTheory CoordinateShift
open scoped TDA.Persistence NNReal

variable {R : Type u} [Ring R] {n : ℕ}

structure CoordinateInterleaving (ε : ℝ≥0)
    (M N : PModule.{u,0,w} R (Fin n → ℝ)) where
  φ : M ⟶ (shift ε).obj N
  ψ : N ⟶ (shift ε).obj M
  φ_ψ : φ ≫ (shift ε).map ψ ≫ (compIso ε ε M).hom = transition (ε + ε) M
  ψ_φ : ψ ≫ (shift ε).map φ ≫ (compIso ε ε N).hom = transition (ε + ε) N

end TDA.Persistence
