import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin

universe u

namespace TDA.Simplicial

open CategoryTheory Module

variable {V : Type u} [LinearOrder V]

abbrev Face (K : PreAbstractSimplicialComplex V) (n : ℕ) :=
  {s : Finset V // s ∈ K ∧ s.card = n + 1}

abbrev Chain (K : PreAbstractSimplicialComplex V) (R : Type*) [Ring R] (n : ℕ) :=
  Face K n →₀ R

end TDA.Simplicial
