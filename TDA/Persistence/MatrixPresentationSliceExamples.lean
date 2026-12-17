import TDA.Persistence.MatrixPresentationReindex
import TDA.Persistence.AffineLineSlopeInterceptEntrance
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence.MatrixPresentationSliceExamples

open scoped Classical

private def zeroGrade : Fin 2 → ℝ := fun _ => 0
private def oneGrade : Fin 2 → ℝ := fun _ => 1

/-- A two-parameter matrix presentation with one nonzero relation row. -/
def concreteSliceMatrix : MatrixPresentation ℚ (Fin 2 → ℝ) 1 1 where
  generatorGrade _ := zeroGrade
  relationGrade _ := oneGrade
  coefficients _ _ := 1
  support _ _ _ := by
    intro i
    norm_num [zeroGrade, oneGrade]

/-- The normalized positive line of slope one and intercept zero. -/
noncomputable def concreteLine : PositiveAffineLine 2 :=
  (PositiveAffineLine.slopeIntercept 1 0 (by norm_num)).val

/-- The concrete line sends the matrix generator grade to height zero. -/
theorem concreteLine_generator_height :
    concreteLine.entrance (concreteSliceMatrix.generatorGrade 0) = 0 := by
  have h := PositiveAffineLine.slopeIntercept_entrance 1 0 (by norm_num) zeroGrade
  simpa [concreteLine, concreteSliceMatrix, zeroGrade,
    PositiveAffineLine.slopeInterceptConstant] using h

/-- The concrete line sends the matrix relation grade to height one. -/
theorem concreteLine_relation_height :
    concreteLine.entrance (concreteSliceMatrix.relationGrade 0) = 1 := by
  have h := PositiveAffineLine.slopeIntercept_entrance 1 0 (by norm_num) oneGrade
  simpa [concreteLine, concreteSliceMatrix, oneGrade,
    PositiveAffineLine.slopeInterceptConstant] using h

/-- The actual slice barcode equals that of the same matrix regraded by entrance time. -/
theorem concrete_slice_barcode_eq_regraded :
    concreteLine.ordinarySliceBarcode concreteSliceMatrix.toPresentation.presented
        concreteSliceMatrix.finitelyPresented =
      (concreteSliceMatrix.regrade concreteLine.entranceOrderHom
        concreteLine.entranceOrderHom.monotone).ordinaryBarcode :=
  concreteLine.ordinarySliceBarcode_eq_matrixRegradeBarcode concreteSliceMatrix

end TDA.Persistence.MatrixPresentationSliceExamples
