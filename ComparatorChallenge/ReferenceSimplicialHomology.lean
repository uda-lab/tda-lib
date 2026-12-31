import ComparatorChallenge.ReferenceSimplicialChainComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.Quotient.Basic

universe u v
set_option backward.defeqAttrib.useBackward true

namespace TDA.Simplicial

open CategoryTheory Module

variable {V : Type u} [LinearOrder V]
variable (R : Type v) [Ring R]
variable {K L M : PreAbstractSimplicialComplex V}

noncomputable def simplicialHomology
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R] (n : ℕ) :
    ModuleCat.{max u v} R :=
  (simplicialChainComplex K R).homology n

end TDA.Simplicial
