import TDA.Persistence.CompactSliceChartDegenerateValue

set_option autoImplicit false

namespace TDA.Persistence

open scoped ENNReal

example (p : CompactSliceParameter) (q : ℝ) :
    compactSliceChartValue compactSliceNoGradePresentation
      compactSliceNoGradePresentation p q = 0 :=
  compactSliceNoGradeValue p q

example : compactSliceShearBound compactSliceNoGradePresentation
    compactSliceNoGradePresentation = 1 := compactSliceNoGradeShearBound

example (p : Set.Ioo (0 : ℝ) 1) (q : ℝ) :
    compactSliceChartValue compactSliceNoGradePresentation
      compactSliceUnequalTailPresentation (compactSliceParameterOfOpen p) q = ⊤ :=
  compactSliceUnequalTailValue p q

example : compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
    ⟨(1 / 2 : ℝ), by norm_num⟩ 3 =
  compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
    ⟨(1 / 2 : ℝ), by norm_num⟩ 2 := compactSliceF2UpperTailShear

example : compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
    ⟨(1 / 2 : ℝ), by norm_num⟩ (-3) =
  compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
    ⟨(1 / 2 : ℝ), by norm_num⟩ (-2) := compactSliceF2LowerTailShear

end TDA.Persistence
