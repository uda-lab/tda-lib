import TDA.Persistence.MatrixPresentationIntervalExamples
import TDA.Persistence.MatrixPresentationContinuity
import TDA.Persistence.RealBarcodeRankUniqueness
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence.MatrixPresentationRegradingExamples

open CategoryTheory CategoryTheory.Limits
open scoped Classical NNReal ENNReal

private def zeroHeight : ℝ →o ℝ where
  toFun := fun _ => 0
  monotone' := by intro a b hab; rfl

private def identityHeight : ℝ →o ℝ where
  toFun := id
  monotone' := monotone_id

/-- `oneBarMatrix` regraded by the constant-zero monotone height function. -/
abbrev tiedMatrix : MatrixPresentation ℚ ℝ 1 1 :=
  MatrixPresentationIntervalExamples.oneBarMatrix.regrade zeroHeight zeroHeight.monotone

private abbrev zeroIndex : Fin 1 := 0

private theorem tied_generator_grade : tiedMatrix.generatorGrade 0 = (0 : ℝ) := rfl

private theorem tied_relation_grade : tiedMatrix.relationGrade 0 = (0 : ℝ) := rfl

private theorem tied_relation_vector :
    tiedMatrix.relationVector zeroIndex =
      GradedFree.birth (R := ℚ) tiedMatrix.generators zeroIndex := by
  apply Subtype.ext
  apply Finsupp.ext
  intro j
  have hj : j = zeroIndex := by
    change (j : Fin 1) = (0 : Fin 1)
    exact Fin.ext (by have := j.isLt; omega)
  subst j
  change tiedMatrix.coefficients zeroIndex zeroIndex =
    Finsupp.single zeroIndex (1 : ℚ) zeroIndex
  simp [tiedMatrix, zeroHeight, MatrixPresentationIntervalExamples.oneBarMatrix]

private noncomputable def sectionToRelations :
    GradedFree.module (R := ℚ) tiedMatrix.generators ⟶
      GradedFree.module (R := ℚ) tiedMatrix.relations :=
  GradedFree.lift (R := ℚ) tiedMatrix.generators
    (GradedFree.module (R := ℚ) tiedMatrix.relations)
    (fun j => GradedFree.birth (R := ℚ) tiedMatrix.relations j)

private theorem section_relationMap :
    sectionToRelations ≫ tiedMatrix.toPresentation.relationMap =
      𝟙 (GradedFree.module (R := ℚ) tiedMatrix.generators) := by
  let basis : ∀ j : tiedMatrix.generators.Carrier,
      (GradedFree.module (R := ℚ) tiedMatrix.generators).obj
        (tiedMatrix.generators.grade j) :=
    fun j => GradedFree.birth (R := ℚ) tiedMatrix.generators j
  have hcomp : sectionToRelations ≫ tiedMatrix.toPresentation.relationMap =
      GradedFree.lift (R := ℚ) tiedMatrix.generators
        (GradedFree.module (R := ℚ) tiedMatrix.generators) basis :=
    GradedFree.lift_unique (R := ℚ) tiedMatrix.generators
      (GradedFree.module (R := ℚ) tiedMatrix.generators) basis
      (sectionToRelations ≫ tiedMatrix.toPresentation.relationMap) (by
        intro j
        have hj : j = zeroIndex := by
          change (j : Fin 1) = (0 : Fin 1)
          exact Fin.ext (by have := j.isLt; omega)
        subst j
        have hsection := GradedFree.lift_birth (R := ℚ) tiedMatrix.generators
          (GradedFree.module (R := ℚ) tiedMatrix.relations)
          (fun i => GradedFree.birth (R := ℚ) tiedMatrix.relations i) zeroIndex
        change (tiedMatrix.toPresentation.relationMap.app
            (tiedMatrix.relationGrade zeroIndex)).hom
          ((GradedFree.lift (R := ℚ) tiedMatrix.generators
            (GradedFree.module (R := ℚ) tiedMatrix.relations)
            (fun i => GradedFree.birth (R := ℚ) tiedMatrix.relations i)).app
            (tiedMatrix.generators.grade zeroIndex)
            (GradedFree.birth (R := ℚ) tiedMatrix.generators zeroIndex)) = _
        rw [hsection]
        rw [MatrixPresentation.toPresentation_relation_at_birth, tied_relation_vector]
        )
  have hid : (𝟙 (GradedFree.module (R := ℚ) tiedMatrix.generators)) =
      GradedFree.lift (R := ℚ) tiedMatrix.generators
        (GradedFree.module (R := ℚ) tiedMatrix.generators) basis :=
    GradedFree.lift_unique (R := ℚ) tiedMatrix.generators
      (GradedFree.module (R := ℚ) tiedMatrix.generators) basis (𝟙 _) (by intro j; rfl)
  exact hcomp.trans hid.symm

private theorem tied_relationMap_epi : Epi tiedMatrix.toPresentation.relationMap := by
  exact (SplitEpi.epi ⟨sectionToRelations, section_relationMap⟩)

private theorem tied_presented_isZero : IsZero tiedMatrix.toPresentation.presented := by
  change IsZero (cokernel tiedMatrix.toPresentation.relationMap)
  haveI : Epi tiedMatrix.toPresentation.relationMap := tied_relationMap_epi
  exact isZero_cokernel_of_epi _

/-- Tying the generator and relation grades makes the actual ordinary barcode empty. -/
theorem tied_actual_barcode_eq_empty : tiedMatrix.ordinaryBarcode = Diagram.empty := by
  have hpoints : Diagram.empty.points = 0 := by simp [Diagram.empty, orderedQ]
  have hemptyPositive : Diagram.empty.IsPositive := by
    intro p hp
    rw [hpoints] at hp
    simp at hp
  have hemptyZero := RealBarcode.realize_isZero_of_points_eq_zero
    (k := ℚ) Diagram.empty hpoints
  have e : tiedMatrix.toPresentation.presented ≅
      RealBarcode.realize (k := ℚ) Diagram.empty := by
    exact IsZero.iso tied_presented_isZero hemptyZero
  exact RealBarcode.realization_unique (k := ℚ)
    tiedMatrix.ordinaryBarcode Diagram.empty
    (finitelyPresentedOneDimensionalBarcodeDiagram_isPositive
      tiedMatrix.toPresentation.presented tiedMatrix.finitelyPresented_fromReal)
    hemptyPositive tiedMatrix.ordinaryBarcode_realizationIso e

/-- The identity and constant-zero regradings of `oneBarMatrix` have distance at most one. -/
theorem tied_regrading_bottleneck_le_one :
    bottleneck MatrixPresentationIntervalExamples.oneBarMatrix.ordinaryBarcode
      tiedMatrix.ordinaryBarcode ≤ (1 : ℝ≥0∞) := by
  have h := MatrixPresentationIntervalExamples.oneBarMatrix.monotone_regrade_continuity
    identityHeight zeroHeight 1
    (by
      intro j
      fin_cases j
      change |(id : ℝ → ℝ) 0 - (fun _ : ℝ => 0) 0| ≤ 1
      norm_num)
    (by
      intro i
      fin_cases i
      change |(id : ℝ → ℝ) 1 - (fun _ : ℝ => 0) 1| ≤ 1
      norm_num)
  simpa [MatrixPresentation.regrade, identityHeight, zeroHeight, tiedMatrix] using h.property

/-- The radius-one regrading removes the actual interval barcode and obeys the bottleneck bound. -/
theorem tied_regrading_actual_barcode_fixture :
    MatrixPresentationIntervalExamples.oneBarMatrix.ordinaryBarcode =
        MatrixPresentationIntervalExamples.finiteIntervalDiagram ∧
      tiedMatrix.ordinaryBarcode = Diagram.empty ∧
      bottleneck MatrixPresentationIntervalExamples.oneBarMatrix.ordinaryBarcode
        tiedMatrix.ordinaryBarcode ≤ (1 : ℝ≥0∞) := by
  exact ⟨MatrixPresentationIntervalExamples.actual_interval_matrix_barcode,
    tied_actual_barcode_eq_empty, tied_regrading_bottleneck_le_one⟩

end TDA.Persistence.MatrixPresentationRegradingExamples
