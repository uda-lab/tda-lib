import ComparatorChallenge.ReferenceTopologyRealization
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false

namespace TDA.Topology

open CategoryTheory Limits AlgebraicTopology

universe u

variable {V : Type u} [Finite V]

theorem sum_finrank_singularHomology_realization (k : Type u) [DivisionRing k]
    (K : PreAbstractSimplicialComplex V) (N : ℕ) (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) :
    ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n *
        (Module.finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj
          (ModuleCat.of k k)).obj (TopCat.of (Realization K))) : ℤ) =
      ∑ᶠ s ∈ K.faces, (-1 : ℤ) ^ (s.card - 1) := by
  sorry

end TDA.Topology
