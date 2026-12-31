import ComparatorChallenge.ReferenceSimplicialChainComplex

set_option autoImplicit false

universe u v

namespace TDA.Simplicial

variable {V : Type u}

open CategoryTheory Module

variable [LinearOrder V]

set_option backward.defeqAttrib.useBackward true in
noncomputable def simplicialHomology
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R] (n : ℕ) :
    ModuleCat.{max u v} R :=
  (simplicialChainComplex K R).homology n

end TDA.Simplicial
