import TDA.Persistence.ThresholdMatching.TreeGrowth

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching.Examples

private def emptyCost : CostTable 0 0 ℕ where
  pairCost i := nomatch i
  leftDeletionCost i := nomatch i
  rightDeletionCost i := nomatch i

example :
    (let out := treeGrowthCounted emptyCost none
     out.1.value = 0 ∧ out.2 ≤ 4096) := by
  decide

end TDA.Persistence.ThresholdMatching.Examples
