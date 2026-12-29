import TDA.Stability.FlowBandOppositeDistance
import TDA.Stability.FlowContraction
import TDA.Sheaf.BandSkyscraperDistance

/-!
# Opposite band-flow fixtures

The band witness equivalence and distance identification apply to the opposite derived
category. The rational skyscrapers at heights `0` and `1` have distance one and a radius-one witness.
-/

open CategoryTheory Opposite
open scoped NNReal ENNReal

namespace TDA.Sheaf.BandConvolution

variable (k : Type) [Ring k]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat k) realLine)]
  [∀ a : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (D a))]
  [∀ a b : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (Z a b))]
  [HasDerivedCategory (TopologicalSheaf (ModuleCat k) pt)]
  [∀ u v : ℝ, HasDerivedCategory (TopologicalSheaf (ModuleCat k) (TopCat.of (Set.Icc u v)))]

local notation "D⁺[" k "]" => DerivedCategory.Plus (TopologicalSheaf (ModuleCat k) realLine)

example {ε : ℝ} (hε : 0 ≤ ε) (F G : D⁺[k]) (w : Witness k hε F G) :
    (bandOpFlow k).interleavingDist (op F) (op G) ≤ ENNReal.ofReal ε := by
  rw [ENNReal.ofReal_eq_coe_nnreal hε]
  exact (bandWitnessEquiv k hε F G w).interleavingDist_le

example (F G : D⁺[k]) :
    distance (k := k) F G = (bandOpFlow k).interleavingDist (op F) (op G) :=
  distance_eq_bandOpFlow k F G

attribute [local instance] HasDerivedCategory.standard

/-- The opposite band flow separates the rational skyscrapers at zero and one by distance one. -/
example :
    (bandOpFlow ℚ).interleavingDist (op (skyscraper ℚ 0)) (op (skyscraper ℚ 1)) = 1 := by
  rw [← distance_eq_bandOpFlow, distance_skyscraper]
  norm_num

/-- The identity comparison transports the radius-one witness of the two rational
skyscrapers. -/
example : Nonempty ((bandOpFlow ℚ).Interleaving 1
    (op (skyscraper ℚ 0)) (op (skyscraper ℚ 1))) := by
  have h₁ : (0 : ℝ) ≤ 1 := by norm_num
  obtain ⟨w⟩ := (nonempty_witness_skyscraper_iff ℚ 0 1 h₁).mpr (by norm_num)
  exact ⟨(TDA.Stability.Flow.Compatible.id (bandOpFlow ℚ)).mapInterleaving
    (bandWitnessEquiv ℚ h₁ _ _ w)⟩

end TDA.Sheaf.BandConvolution
