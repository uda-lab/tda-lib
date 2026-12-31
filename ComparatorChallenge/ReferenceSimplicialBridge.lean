import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Finsupp.Defs

set_option autoImplicit false

universe u

namespace TDA.Simplicial

variable {V : Type u}

abbrev Face (K : PreAbstractSimplicialComplex V) (n : ℕ) :=
  {s : Finset V // s ∈ K ∧ s.card = n + 1}

abbrev Chain (K : PreAbstractSimplicialComplex V) (R : Type*) [Ring R] (n : ℕ) :=
  Face K n →₀ R

end TDA.Simplicial
