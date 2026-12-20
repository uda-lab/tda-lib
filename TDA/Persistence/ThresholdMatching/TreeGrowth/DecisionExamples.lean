import TDA.Persistence.ThresholdMatching.TreeGrowth.Decision

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching.Examples

private def greedyCost : CostTable 2 2 ℕ where
  pairCost i j :=
    if i.val = 0 then
      if j.val = 0 then 2 else 5
    else if j.val = 0 then 1 else 2
  leftDeletionCost _ := 10
  rightDeletionCost _ := 10

private def belowCertificateAccepted : Bool :=
  match treeGrowthDecision greedyCost 1 with
  | .perfect _ => false
  | .hall H => hallCertificateCheck greedyCost 1 H

private def atValueCertificateAccepted : Bool :=
  match treeGrowthDecision greedyCost 2 with
  | .perfect M => treeGrowthMatchingCheck greedyCost 2 M
  | .hall _ => false

example :
    belowCertificateAccepted = true ∧ atValueCertificateAccepted = true := by
  decide +kernel

end TDA.Persistence.ThresholdMatching.Examples
