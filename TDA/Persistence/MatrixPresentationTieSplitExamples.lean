import TDA.Persistence.MatrixPresentationContinuity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence.MatrixPresentationTieSplitExamples

open scoped NNReal ENNReal

/-- A two-generator matrix with both source grades tied and no relations. -/
abbrev tiedSourceMatrix : MatrixPresentation ℚ ℝ 2 0 where
  generatorGrade _ := 0
  relationGrade i := Fin.elim0 i
  coefficients i _ := Fin.elim0 i
  support := by
    intro i
    exact Fin.elim0 i

/-- The first real height assignment keeps both generators at zero. -/
abbrev zeroGeneratorHeights : Fin 2 → ℝ := fun _ => 0

/-- The second assignment separates the generators that shared a source grade. -/
abbrev splitGeneratorHeights : Fin 2 → ℝ := fun j => (j.val : ℝ)

/-- The two actual one-dimensional matrix regradings with empty relation carriers. -/
abbrev zeroRegradedMatrix : MatrixPresentation ℚ ℝ 2 0 :=
  tiedSourceMatrix.regradeLabels zeroGeneratorHeights Fin.elim0 (by
    intro i
    exact Fin.elim0 i)

abbrev splitRegradedMatrix : MatrixPresentation ℚ ℝ 2 0 :=
  tiedSourceMatrix.regradeLabels splitGeneratorHeights Fin.elim0 (by
    intro i
    exact Fin.elim0 i)

example : tiedSourceMatrix.generatorGrade (0 : Fin 2) =
    tiedSourceMatrix.generatorGrade (1 : Fin 2) := rfl

example : splitGeneratorHeights (0 : Fin 2) = 0 := by
  norm_num [splitGeneratorHeights]

example : splitGeneratorHeights (1 : Fin 2) = 1 := by
  norm_num [splitGeneratorHeights]

/-- Splitting tied source grades by at most one gives actual barcodes at
bottleneck distance at most one. -/
theorem tiedSourceSplit_bottleneck_le_one :
    bottleneck zeroRegradedMatrix.ordinaryBarcode
      splitRegradedMatrix.ordinaryBarcode ≤ (1 : ℝ≥0∞) := by
  have h := tiedSourceMatrix.regrade_continuity
    zeroGeneratorHeights splitGeneratorHeights Fin.elim0 Fin.elim0
    (by intro i; exact Fin.elim0 i)
    (by intro i; exact Fin.elim0 i)
    1
    (by
      intro j
      fin_cases j <;> norm_num [zeroGeneratorHeights, splitGeneratorHeights])
    (by intro i; exact Fin.elim0 i)
  simpa [zeroRegradedMatrix, splitRegradedMatrix,
    MatrixPresentation.regradeLabels] using h.property

end TDA.Persistence.MatrixPresentationTieSplitExamples
