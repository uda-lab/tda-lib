import TDA.Persistence.ThresholdBottleneck.Algorithm
import TDA.Persistence.RationalBottleneck

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching.Examples

open TDA.Persistence.RationalBottleneck

private def tiedLeft : RationalDiagram := ⟨[], [0, 0]⟩
private def tiedRight : RationalDiagram := ⟨[], [1, 1]⟩

example :
    let result := thresholdBottleneckCounted tiedLeft tiedRight
    result.1.value = (1 : WithTop ℚ) ∧
    result.1.value = RationalBottleneck.exactBottleneck tiedLeft tiedRight ∧
    result.2 ≤ 8192 * (2 + 2 + 1) ^ 3 := by
  decide +kernel

end TDA.Persistence.ThresholdMatching.Examples
