import TDA.Persistence.CompactSliceChartBoundaryApproaches
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open Filter
open scoped Topology

namespace TDA.Persistence

open scoped ENNReal

example : compactSliceChartValue boundaryZeroPresentation boundaryDeletionPresentation
    ⟨(0 : ℝ), by norm_num⟩ 0 = 1 := boundaryDeletion_leftAxisValue

example : compactSliceChartValue boundaryZeroPresentation boundaryDeletionSwappedPresentation
    ⟨(1 : ℝ), by norm_num⟩ 0 = 1 := boundaryDeletion_rightAxisValue

example : Tendsto (fun n : ℕ => compactSliceChartValue boundaryZeroPresentation
    boundaryDeletionPresentation (compactSliceParameterOfOpen
      ⟨1 / ((n : ℝ) + 2), by
        constructor
        · positivity
        · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have hden : 1 < (n : ℝ) + 2 := by linarith
          simpa [one_div] using
            (inv_lt_one₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2 hden⟩) 0)
    atTop (𝓝 1) := boundaryDeletion_leftBoundaryApproach

example : Tendsto (fun n : ℕ => compactSliceChartValue boundaryZeroPresentation
    boundaryDeletionSwappedPresentation (compactSliceParameterOfOpen
      ⟨1 - 1 / ((n : ℝ) + 2), by
        constructor
        · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have hden : 1 < (n : ℝ) + 2 := by linarith
          have hfrac : 1 / ((n : ℝ) + 2) < 1 := by
            simpa [one_div] using
              (inv_lt_one₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2 hden
          linarith
        · have hfrac : 0 < 1 / ((n : ℝ) + 2) := by positivity
          linarith⟩) 0)
    atTop (𝓝 1) := boundaryDeletion_rightBoundaryApproach

end TDA.Persistence
