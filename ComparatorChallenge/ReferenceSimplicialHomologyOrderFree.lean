import ComparatorChallenge.ReferenceSimplicialHomology
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.SetTheory.Cardinal.Order

set_option autoImplicit false

namespace TDA.Simplicial

open CategoryTheory

noncomputable section

universe u v

section OrderFree

variable {V : Type u} (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R] (n : ℕ)

def simplicialHomologyOrderFree : ModuleCat.{max u v} R :=
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  simplicialHomology K R n

end OrderFree

section Dimension

variable {V : Type u} (K : PreAbstractSimplicialComplex V) (k : Type v) [Field k] (n : ℕ)

theorem finrank_simplicialHomologyOrderFree_eq [LinearOrder V] :
    Module.finrank k (simplicialHomologyOrderFree K k n) =
      Module.finrank k (simplicialHomology K k n) := by
  sorry

end Dimension

end

end TDA.Simplicial
