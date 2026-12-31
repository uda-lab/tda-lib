import ComparatorChallenge.ReferencePersistenceAlgebraicFamily
import ComparatorChallenge.ReferencePersistenceSupportInterval
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Pi

set_option autoImplicit false

universe u

namespace TDA.Persistence.RealIntervalDecomposition

open CategoryTheory

variable {k : Type u} [Field k]
  (M : PModule.{u,0,u} k ℝ) [∀ t, FiniteDimensional k (M.obj t)]

theorem exists_interval_decomposition :
    ∃ (J : Type) (I : J → Set ℝ) (hI : ∀ j, (I j).OrdConnected),
      (∀ j, (I j).Nonempty) ∧
      Nonempty (M ≅ AlgebraicFamily.familyModule
        (fun j => SupportInterval.module (k := k) (I j) (hI j))) ∧
      ∀ t, Set.Finite {j | t ∈ I j} := by
  sorry

end TDA.Persistence.RealIntervalDecomposition
