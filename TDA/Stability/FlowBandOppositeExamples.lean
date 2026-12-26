import TDA.Stability.FlowBandOppositeDistance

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

end TDA.Sheaf.BandConvolution
