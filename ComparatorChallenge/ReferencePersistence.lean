import Mathlib
import ComparatorChallenge.ReferencePersistenceInterval

universe u v w

namespace TDA.Persistence

open CategoryTheory

variable {N : ℕ} {k : Type u} [Field k]
variable (M L : PModule.{u,0,u} k (Fin N))
variable [∀ i : Fin N, FiniteDimensional k (M.obj i)]
variable [∀ i : Fin N, FiniteDimensional k (L.obj i)]

-- finite-interval-decomposition.md, the sentence equating isomorphism existence with rank equality.
theorem nonempty_iso_iff_structureMapRank_eq :
    Nonempty (M ≅ L) ↔ ∀ (i j : Fin N) (hij : i ≤ j),
      structureMapRank M i j hij = structureMapRank L i j hij := by sorry

end TDA.Persistence
