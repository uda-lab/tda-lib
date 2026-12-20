import TDA.Persistence.RationalHeightIntersection
import Mathlib.Tactic.NormNum

namespace TDA.Persistence.RationalHeightIntersectionExamples

open TDA.Persistence.RationalSliceMatching

example : candidateIntersection ⟨1, 1, 1⟩ ⟨1, -1, 0⟩ = (-1 / 2, -1 / 2) := by
  change ((1 * 0 - -1 * 1) / (1 * -1 - 1 * 1),
      (1 * 1 - 1 * 0) / (1 * -1 - 1 * 1)) = _
  norm_num

example : candidateIntersection ⟨1, 1, 0⟩ ⟨2, 2, 1⟩ = (0, 0) := by
  change ((1 * 1 - 2 * 0) / (1 * 2 - 1 * 2),
      (2 * 0 - 1 * 1) / (1 * 2 - 1 * 2)) = _
  norm_num

example :
    rationalHeight (candidateIntersection ⟨1, 1, 1⟩ ⟨1, -1, 0⟩).1 ≤ 4 * 2 ^ 8 ∧
    rationalHeight (candidateIntersection ⟨1, 1, 1⟩ ⟨1, -1, 0⟩).2 ≤ 4 * 2 ^ 8 := by
  apply candidateIntersection_height_le 2
  all_goals norm_num [rationalHeight]

example :
    rationalHeight (candidateIntersection ⟨1, 1, 0⟩ ⟨2, 2, 1⟩).1 ≤ 4 * 2 ^ 8 ∧
    rationalHeight (candidateIntersection ⟨1, 1, 0⟩ ⟨2, 2, 1⟩).2 ≤ 4 * 2 ^ 8 := by
  apply candidateIntersection_height_le 2
  all_goals norm_num [rationalHeight]

end TDA.Persistence.RationalHeightIntersectionExamples
