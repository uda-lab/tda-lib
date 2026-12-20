import TDA.Persistence.ThresholdMatching.TreeGrowth

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching.Examples

private def fuelRegressionCost : CostTable 2 2 ℕ where
  pairCost i j :=
    if i.val = 0 then
      if j.val = 0 then 1 else 5
    else if j.val = 0 then 1 else 2
  leftDeletionCost i := if i.val = 0 then 0 else 3
  rightDeletionCost j := if j.val = 0 then 1 else 9

example :
    (let out := treeGrowthCounted fuelRegressionCost none
     out.1.value = 2 ∧
       out.2 ≤ 64 * (2 + 2 + 1)^3 ∧
       treeGrowthMatchingCheck fuelRegressionCost 2 out.1 = true) := by
  decide +kernel

end TDA.Persistence.ThresholdMatching.Examples
