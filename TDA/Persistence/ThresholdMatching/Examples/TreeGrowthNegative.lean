import TDA.Persistence.ThresholdMatching.TreeGrowth

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching.Examples

private def negativeCost : CostTable 1 1 ℤ where
  pairCost _ _ := -5
  leftDeletionCost _ := 7
  rightDeletionCost _ := 7

example :
    (let out := treeGrowthCounted negativeCost none
     out.1.value = -5 ∧
       out.2 ≤ 64 * (1 + 1 + 1)^3 ∧
       treeGrowthMatchingCheck negativeCost (-5) out.1 = true) := by
  decide +kernel

end TDA.Persistence.ThresholdMatching.Examples
