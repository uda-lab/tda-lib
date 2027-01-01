import ComparatorChallenge.ReferencePersistenceConstructibleBarcode
import ComparatorChallenge.ReferencePersistenceDiagramBottleneck
import ComparatorChallenge.ReferencePersistenceRealInterleavingDistance

set_option autoImplicit false

universe u

namespace TDA.Persistence

open CategoryTheory
open scoped Classical NNReal ENNReal

namespace FiniteConstructible

variable {k : Type u} [Field k] {n m : ℕ}
variable {c : Fin n ↪o ℝ} {d : Fin m ↪o ℝ} {M N : PModule.{u,0,u} k ℝ}
variable (hM : IsConstructible c M) (hN : IsConstructible d N)
variable (hfdM : ∀ j, FiniteDimensional k (M.obj (c j)))
variable (hfdN : ∀ j, FiniteDimensional k (N.obj (d j)))

include hM hN

/-- The distance equality for independently gridded modules in
`docs/math/constructible-isometry.md`. -/
theorem bottleneck_eq_distance :
    bottleneck (moduleDiagram c M hfdM) (moduleDiagram d N hfdN) =
      realInterleavingDistance M N := by sorry

end FiniteConstructible
end TDA.Persistence
