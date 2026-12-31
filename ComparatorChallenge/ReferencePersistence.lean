import Mathlib
import ComparatorChallenge.ReferencePersistenceBasic

universe u v w

namespace TDA.Persistence

open CategoryTheory

-- finite-rank-nonnegativity.md, the sentence defining r(i,j) as the image dimension of M(i → j).
noncomputable def structureMapRank {N : ℕ} {k : Type u} [Field k]
    (M : PModule.{u,0,u} k (Fin N)) (i j : Fin N) (hij : i ≤ j)
    [FiniteDimensional k (M.obj i)] : ℕ :=
  Module.finrank k (LinearMap.range (structureMapLinear M hij))

variable {N : ℕ} {k : Type u} [Field k]
variable (M L : PModule.{u,0,u} k (Fin N))
variable [∀ i : Fin N, FiniteDimensional k (M.obj i)]
variable [∀ i : Fin N, FiniteDimensional k (L.obj i)]

-- finite-interval-decomposition.md, the sentence equating isomorphism existence with rank equality.
theorem nonempty_iso_iff_structureMapRank_eq :
    Nonempty (M ≅ L) ↔ ∀ (i j : Fin N) (hij : i ≤ j),
      structureMapRank M i j hij = structureMapRank L i j hij := by sorry

end TDA.Persistence
