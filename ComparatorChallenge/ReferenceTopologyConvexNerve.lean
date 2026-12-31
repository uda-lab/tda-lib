import ComparatorChallenge.ReferenceTopologyNerve
import ComparatorChallenge.ReferenceSimplicialHomology
import Mathlib.Analysis.Normed.Module.Convex

set_option autoImplicit false

universe u

namespace TDA.Topology.ConvexNerve

open CategoryTheory TDA.Simplicial

theorem isIso_simplicialHomologyIncl
    {I : Type u} [Fintype I] [LinearOrder I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C D : I → Set E}
    (hOpen : ∀ i, IsOpen (C i))
    (hConvexC : ∀ i, Convex ℝ (C i)) (hConvexD : ∀ i, Convex ℝ (D i))
    (hIncl : ∀ i, C i ⊆ D i) (hUnion : (⋃ i, C i) = ⋃ i, D i)
    (R : Type*) [Ring R] (k : ℕ) :
    IsIso (simplicialHomologyIncl R (nerve_mono hIncl) k) := by
  sorry

end TDA.Topology.ConvexNerve
