import Init.Prelude
import TDA.Sheaf.BandDistance
import TDA.Stability.FlowBandOpposite
import TDA.Stability.FlowBandOppositeDistance

open CategoryTheory Opposite
open scoped NNReal ENNReal

namespace TDA.Sheaf.BandConvolution

variable (k : Type) [Ring k]
  [HasDerivedCategory (realLine.Sheaf (ModuleCat k))]
  [∀ a : ℝ, HasDerivedCategory ((D a).Sheaf (ModuleCat k))]
  [∀ a b : ℝ, HasDerivedCategory ((Z a b).Sheaf (ModuleCat k))]
  [HasDerivedCategory (pt.Sheaf (ModuleCat k))]
  [∀ u v : ℝ, HasDerivedCategory ((TopCat.of (Set.Icc u v)).Sheaf (ModuleCat k))]

local notation "D⁺[" k "]" => DerivedCategory.Plus (realLine.Sheaf (ModuleCat k))

example {ε : ℝ} (hε : 0 ≤ ε) (F G : D⁺[k]) (w : Witness k hε F G) :
    (bandOpFlow k).interleavingDist (op F) (op G) ≤ ENNReal.ofReal ε := by
  rw [ENNReal.ofReal_eq_coe_nnreal hε]
  exact (bandWitnessEquiv k hε F G w).interleavingDist_le

example (F G : D⁺[k]) :
    distance (k := k) F G = (bandOpFlow k).interleavingDist (op F) (op G) :=
  distance_eq_bandOpFlow k F G

end TDA.Sheaf.BandConvolution
