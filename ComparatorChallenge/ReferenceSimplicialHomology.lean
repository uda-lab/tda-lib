import ComparatorChallenge.ReferenceSimplicialInclusion
import Mathlib.Algebra.Category.ModuleCat.Abelian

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

variable (R : Type v) [Ring R]
variable {K L : PreAbstractSimplicialComplex V}

set_option backward.defeqAttrib.useBackward true in
noncomputable def simplicialHomologyIncl (h : K ≤ L) (n : ℕ) :
    simplicialHomology K R n ⟶ simplicialHomology L R n :=
  HomologicalComplex.homologyMap (simplicialChainIncl R h) n

end TDA.Simplicial
