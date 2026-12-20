import TDA.Persistence.ThresholdBottleneck.Algorithm
import TDA.Persistence.RationalBottleneck

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching.Examples

open TDA.Persistence.RationalBottleneck

private def deletionLeft : RationalDiagram := ⟨[(0, 2), (5, 6)], []⟩
private def deletionRight : RationalDiagram := ⟨[(0, 2), (9, 10)], []⟩

example :
    let result := thresholdBottleneckCounted deletionLeft deletionRight
    result.1.value = ((1 / 2 : ℚ) : WithTop ℚ) ∧
    result.1.value = RationalBottleneck.exactBottleneck deletionLeft deletionRight ∧
    result.2 ≤ 8192 * (2 + 2 + 1) ^ 3 := by
  decide +kernel

end TDA.Persistence.ThresholdMatching.Examples
