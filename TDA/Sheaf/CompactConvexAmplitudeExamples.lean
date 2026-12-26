import TDA.Sheaf.CompactConvexAmplitude
import TDA.Sheaf.NormedBandGeometry

/-! Degree bounds for derived sections on lenses and closed balls. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Metric
open TDA.Sheaf TDA.Sheaf.NormedBand

namespace TDA.Sheaf.CompactConvexAmplitudeExamples

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Ring k]

/-- Derived sections on a lens of the plane raise degrees by at most two, for every pair of
centres and radii; the lens may be empty or a point. -/
example (x z : Fin 2 → ℝ) (a b : ℝ)
    (G : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (lens x z a b)))) (n : ℤ)
    [G.IsLE n] : ((pushforwardPlus k (toPt (TopCat.of (lens x z a b)))).obj G).IsLE (n + 2) := by
  have := isLE_pushforwardPlus_toPt_of_isCompact_convex_finrank k (isCompact_lens x z a b)
    (convex_lens x z a b) G n
  simpa using this

/-- Derived sections on a closed ball of `Fin 3 → ℝ` have amplitude `[0, 3]`. -/
example (x : Fin 3 → ℝ) (a : ℝ)
    (G : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (closedBall x a)))) (m n : ℤ)
    [G.IsGE m] [G.IsLE n] :
    ((pushforwardPlus k (toPt (TopCat.of (closedBall x a)))).obj G).IsGE m ∧
      ((pushforwardPlus k (toPt (TopCat.of (closedBall x a)))).obj G).IsLE (n + 3) := by
  have := isGE_isLE_pushforwardPlus_toPt_of_isCompact_convex_finrank k (isCompact_closedBall x a)
    (convex_closedBall x a) G m n
  simpa using this

/-- On a compact interval the bound is the bound `n + 1` of `isLE_pushforwardPlus_toPt_Icc`. -/
example (u v : ℝ)
    (G : DerivedCategory.Plus (TopologicalSheaf (ModuleCat.{0} k) (TopCat.of (Set.Icc u v)))) (n : ℤ)
    [G.IsLE n] : ((pushforwardPlus k (toPt (TopCat.of (Set.Icc u v)))).obj G).IsLE (n + 1) := by
  have := isLE_pushforwardPlus_toPt_of_isCompact_convex_finrank k (isCompact_Icc (a := u) (b := v))
    (convex_Icc u v) G n
  simpa using this

end TDA.Sheaf.CompactConvexAmplitudeExamples
