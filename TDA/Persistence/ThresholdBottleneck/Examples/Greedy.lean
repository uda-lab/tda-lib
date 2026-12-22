import TDA.Persistence.ThresholdBottleneck.Algorithm
import TDA.Persistence.RationalBottleneck

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching.Examples

open TDA.Persistence.RationalBottleneck

private def greedyLeft : RationalDiagram := ⟨[(0, 20), (3, 23)], []⟩
private def greedyRight : RationalDiagram := ⟨[(2, 22), (5, 25)], []⟩

example :
    let result := thresholdBottleneckCounted greedyLeft greedyRight
    result.1.value = (2 : WithTop ℚ) ∧
    result.1.value = RationalBottleneck.exactBottleneck greedyLeft greedyRight ∧
    result.2 ≤ 8192 * (2 + 2 + 1) ^ 3 := by
  decide +kernel

end TDA.Persistence.ThresholdMatching.Examples
