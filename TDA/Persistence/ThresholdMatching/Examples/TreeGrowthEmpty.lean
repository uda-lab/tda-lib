import TDA.Persistence.ThresholdMatching.TreeGrowth

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching.Examples

private def emptyCost : CostTable 0 0 ℤ where
  pairCost i := nomatch i
  leftDeletionCost i := nomatch i
  rightDeletionCost i := nomatch i

private def emptyDecisionAccepted : Bool :=
  match treeGrowthDecision emptyCost (-1 : ℤ) with
  | .perfect M => treeGrowthMatchingCheck emptyCost (-1) M
  | .hall _ => false

example :
    (let out := treeGrowthCounted emptyCost none
     out.1.value = 0 ∧ out.2 ≤ 64 ∧
       emptyDecisionAccepted = true) := by
  decide +kernel

end TDA.Persistence.ThresholdMatching.Examples
