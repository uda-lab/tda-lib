import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.Defs

set_option autoImplicit false

universe u

namespace TDA.Simplicial

variable {V : Type u}

abbrev Face (K : PreAbstractSimplicialComplex V) (n : ℕ) :=
  {s : Finset V // s ∈ K ∧ s.card = n + 1}

abbrev Chain (K : PreAbstractSimplicialComplex V) (R : Type*) [Ring R] (n : ℕ) :=
  Face K n →₀ R

def faceIncl {K L : PreAbstractSimplicialComplex V} (h : K ≤ L) (n : ℕ) :
    Face K n → Face L n := fun s => ⟨s.1, h s.2.1, s.2.2⟩

noncomputable def chainIncl {K L : PreAbstractSimplicialComplex V} (R : Type*) [Ring R]
    (h : K ≤ L) (n : ℕ) : Chain K R n →ₗ[R] Chain L R n :=
  Finsupp.lmapDomain R R (faceIncl h n)

end TDA.Simplicial
