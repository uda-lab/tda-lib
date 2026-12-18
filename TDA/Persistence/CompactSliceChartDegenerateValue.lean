import TDA.Persistence.CompactSliceChartDegenerateData
import TDA.Persistence.CompactSliceChartLimits
import TDA.Persistence.CompactSliceChartContinuity
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence

open scoped ENNReal

/-- A no-grade presentation has zero chart distance from itself everywhere. -/
theorem compactSliceNoGradeValue (p : CompactSliceParameter) (q : ℝ) :
    compactSliceChartValue compactSliceNoGradePresentation
      compactSliceNoGradePresentation p q = 0 := by
  unfold compactSliceChartValue
  rw [bottleneck_self]
  simp

/-- The no-grade cutoff is one, as prescribed for an empty grade set. -/
theorem compactSliceNoGradeShearBound :
    compactSliceShearBound compactSliceNoGradePresentation
      compactSliceNoGradePresentation = 1 :=
  compactSliceShearBound_eq_one_of_no_grades
    compactSliceNoGradePresentation compactSliceNoGradePresentation

/-- Unequal essential counts give infinite chart value for every interior slope. -/
theorem compactSliceUnequalTailValue (p : Set.Ioo (0 : ℝ) 1) (q : ℝ) :
    compactSliceChartValue compactSliceNoGradePresentation
      compactSliceUnequalTailPresentation (compactSliceParameterOfOpen p) q = ⊤ := by
  apply compactSliceChartValue_eq_top_of_cokernel_finrank_ne
  rw [compactSliceUnequalTail_coefficientCokernel_finrank,
    compactSliceNoGrade_coefficientCokernel_finrank]
  norm_num

private theorem f2FixtureShearBound :
    compactSliceShearBound f2ZeroPresentation f2SharedRelationPresentation = 2 := by
  have hzero : compactSlicePresentationGradeRadius f2ZeroPresentation = 0 := by
    simp [compactSlicePresentationGradeRadius, f2ZeroPresentation]
  have hgen :
      Finset.univ.fold max 0 (fun j : Fin 1 =>
        max |f2SharedRelationPresentation.generatorGrade j 0|
          |f2SharedRelationPresentation.generatorGrade j 1|) = 0 := by
    apply le_antisymm
    · rw [Finset.fold_max_le]
      constructor
      · norm_num
      · intro j _
        fin_cases j
        norm_num [f2SharedRelationPresentation]
    · exact (Finset.le_fold_max _).2 (Or.inl le_rfl)
  have hrel :
      Finset.univ.fold max 0 (fun i : Fin 2 =>
        max |f2SharedRelationPresentation.relationGrade i 0|
          |f2SharedRelationPresentation.relationGrade i 1|) = 1 := by
    apply le_antisymm
    · rw [Finset.fold_max_le]
      constructor
      · norm_num
      · intro i _
        fin_cases i <;> norm_num [f2SharedRelationPresentation]
    · apply (Finset.le_fold_max _).2
      right
      refine ⟨0, Finset.mem_univ _, ?_⟩
      norm_num [f2SharedRelationPresentation]
  have hshared : compactSlicePresentationGradeRadius f2SharedRelationPresentation = 1 := by
    unfold compactSlicePresentationGradeRadius
    rw [hgen, hrel]
    norm_num
  unfold compactSliceShearBound compactSliceGradeRadius
  rw [hzero, hshared]
  norm_num

/-- Clipping the upper F₂ shear tail to the cutoff preserves the chart value. -/
theorem compactSliceF2UpperTailShear :
    compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
      ⟨(1 / 2 : ℝ), by norm_num⟩ 3 =
    compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
      ⟨(1 / 2 : ℝ), by norm_num⟩ 2 := by
  rw [compactSliceChartValue_shear_clamp]
  have hclamp : compactSliceClamp f2ZeroPresentation f2SharedRelationPresentation 3 = 2 := by
    norm_num [compactSliceClamp, f2FixtureShearBound]
  rw [hclamp]

/-- Clipping the lower F₂ shear tail to the cutoff preserves the chart value. -/
theorem compactSliceF2LowerTailShear :
    compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
      ⟨(1 / 2 : ℝ), by norm_num⟩ (-3) =
    compactSliceChartValue f2ZeroPresentation f2SharedRelationPresentation
      ⟨(1 / 2 : ℝ), by norm_num⟩ (-2) := by
  rw [compactSliceChartValue_shear_clamp]
  have hclamp : compactSliceClamp f2ZeroPresentation f2SharedRelationPresentation (-3) = -2 := by
    norm_num [compactSliceClamp, f2FixtureShearBound]
  rw [hclamp]

end TDA.Persistence
