import TDA.Persistence.ThresholdBottleneck.Algorithm
import TDA.Persistence.RationalBottleneck

set_option autoImplicit false

namespace TDA.Persistence.ThresholdMatching.Examples

open TDA.Persistence.RationalBottleneck

private def mismatchLeft : RationalDiagram := ⟨[], [0]⟩
private def mismatchRight : RationalDiagram := ⟨[], [0, 1]⟩

example :
    let result := thresholdBottleneckCounted mismatchLeft mismatchRight
    result.1.value = ⊤ ∧
    result.1.value = RationalBottleneck.exactBottleneck mismatchLeft mismatchRight ∧
    result.2 ≤ 8192 * (1 + 1 + 1) ^ 3 := by
  decide +kernel

end TDA.Persistence.ThresholdMatching.Examples
