import TDA.Persistence.CompactSliceChartF2CenterValue
import TDA.Persistence.CompactSliceChartF2AxisValue
import TDA.Persistence.CompactSliceChartF2Approaches
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open Filter
open scoped Topology

namespace TDA.Persistence

open scoped ENNReal

example : compactSliceHeight (f2SharedRelationPresentation.relationGrade 0) (1 / 2) 0 =
    compactSliceHeight (f2SharedRelationPresentation.relationGrade 1) (1 / 2) 0 :=
  f2SharedRelation_tiedAtCenter

example : compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
    f2CenterParameter 0 = (1 / 2 : ℝ≥0∞) := f2SharedRelation_centerValue

example : compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
    ⟨(0 : ℝ), by norm_num⟩ 0 = 0 := f2SharedRelation_leftAxisValue

example : compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
    ⟨(1 : ℝ), by norm_num⟩ 0 = 0 := f2SharedRelation_rightAxisValue

example : Tendsto (fun n : ℕ => compactSliceChartValue f2ZeroPresentation
    f2SharedRelationPresentation (compactSliceParameterOfOpen
      ⟨1 / ((n : ℝ) + 2), by
        constructor
        · positivity
        · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have hden : 1 < (n : ℝ) + 2 := by linarith
          simpa [one_div] using
            (inv_lt_one₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2 hden⟩) 0)
    atTop (𝓝 0) := f2SharedRelation_leftBoundaryApproach

example : Tendsto (fun n : ℕ => compactSliceChartValue f2ZeroPresentation
    f2SharedRelationPresentation (compactSliceParameterOfOpen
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
    atTop (𝓝 0) := f2SharedRelation_rightBoundaryApproach

end TDA.Persistence
