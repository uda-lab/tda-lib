import TDA.Persistence.ThresholdBottleneck.Algorithm
import TDA.Persistence.RationalBottleneck

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching.Examples

open TDA.Persistence.RationalBottleneck

private def repeatedLeft : RationalDiagram := ⟨[(0, 2), (0, 2)], []⟩
private def repeatedRight : RationalDiagram := ⟨[(0, 2), (0, 2)], []⟩

example :
    let result := thresholdBottleneckCounted repeatedLeft repeatedRight
    result.1.value = (0 : WithTop ℚ) ∧
    result.1.value = RationalBottleneck.exactBottleneck repeatedLeft repeatedRight ∧
    result.2 ≤ 8192 * (2 + 2 + 1) ^ 3 := by
  decide +kernel

end TDA.Persistence.ThresholdMatching.Examples
