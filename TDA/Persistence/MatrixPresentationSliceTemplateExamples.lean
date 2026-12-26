import TDA.Persistence.MatrixPresentationSliceTemplate
import TDA.Persistence.MatrixPresentationIntervalExamples
import TDA.Persistence.MatrixPresentationRegradingExamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence.MatrixPresentationSliceTemplateExamples

open TDA.Persistence
open CategoryTheory
open scoped ENNReal

universe u v

private def boundaryGeneratorGrade : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0

private def boundaryRelationGrade : Fin 2 → ℝ := fun _ => 1

/-- A one-generator, one-relation presentation whose interval disappears when
the positive line ties the generator and relation heights. -/
abbrev boundaryMatrix : MatrixPresentation ℚ (Fin 2 → ℝ) 1 1 where
  generatorGrade _ := boundaryGeneratorGrade
  relationGrade _ := boundaryRelationGrade
  coefficients _ _ := 1
  support := by
    intro i j hij
    fin_cases i
    fin_cases j
    intro a
    fin_cases a <;> norm_num [boundaryGeneratorGrade, boundaryRelationGrade]

/-- The strict-cell sample line for `boundaryMatrix`. -/
noncomputable def strictLine : PositiveAffineLine 2 :=
  (PositiveAffineLine.slopeIntercept (1 / 2) 0 (by norm_num)).val

/-- The tie-wall sample line for `boundaryMatrix`. -/
noncomputable def wallLine : PositiveAffineLine 2 :=
  (PositiveAffineLine.slopeIntercept 1 0 (by norm_num)).val

/-- The sample line in the cell on the other side of the tie wall. -/
noncomputable def rightLine : PositiveAffineLine 2 :=
  (PositiveAffineLine.slopeIntercept 2 0 (by norm_num)).val

private def shiftOne : ℝ ≃o ℝ := OrderIso.addRight 1
private def shiftTwo : ℝ ≃o ℝ := OrderIso.addRight 2

private theorem strict_generator_height :
    strictLine.entrance (boundaryMatrix.generatorGrade 0) = 1 := by
  change (PositiveAffineLine.slopeIntercept (1 / 2) 0 (by norm_num)).val.entrance
    boundaryGeneratorGrade = 1
  rw [PositiveAffineLine.slopeIntercept_entrance]
  norm_num [boundaryGeneratorGrade, PositiveAffineLine.slopeInterceptConstant]

private theorem strict_relation_height :
    strictLine.entrance (boundaryMatrix.relationGrade 0) = 2 := by
  change (PositiveAffineLine.slopeIntercept (1 / 2) 0 (by norm_num)).val.entrance
    boundaryRelationGrade = 2
  rw [PositiveAffineLine.slopeIntercept_entrance]
  norm_num [boundaryRelationGrade, PositiveAffineLine.slopeInterceptConstant]

private theorem wall_generator_height :
    wallLine.entrance (boundaryMatrix.generatorGrade 0) = 1 := by
  change (PositiveAffineLine.slopeIntercept 1 0 (by norm_num)).val.entrance
    boundaryGeneratorGrade = 1
  rw [PositiveAffineLine.slopeIntercept_entrance]
  norm_num [boundaryGeneratorGrade, PositiveAffineLine.slopeInterceptConstant]

private theorem wall_relation_height :
    wallLine.entrance (boundaryMatrix.relationGrade 0) = 1 := by
  change (PositiveAffineLine.slopeIntercept 1 0 (by norm_num)).val.entrance
    boundaryRelationGrade = 1
  rw [PositiveAffineLine.slopeIntercept_entrance]
  norm_num [boundaryRelationGrade, PositiveAffineLine.slopeInterceptConstant]

private theorem right_generator_height :
    rightLine.entrance (boundaryMatrix.generatorGrade 0) = 2 := by
  change (PositiveAffineLine.slopeIntercept 2 0 (by norm_num)).val.entrance
    boundaryGeneratorGrade = 2
  rw [PositiveAffineLine.slopeIntercept_entrance]
  norm_num [boundaryGeneratorGrade, PositiveAffineLine.slopeInterceptConstant]

private theorem right_relation_height :
    rightLine.entrance (boundaryMatrix.relationGrade 0) = 2 := by
  change (PositiveAffineLine.slopeIntercept 2 0 (by norm_num)).val.entrance
    boundaryRelationGrade = 2
  rw [PositiveAffineLine.slopeIntercept_entrance]
  norm_num [boundaryRelationGrade, PositiveAffineLine.slopeInterceptConstant]

/-- The strict and empty sample points lie in different sign cells. -/
theorem strict_and_right_samples_in_distinct_cells :
    ¬ AffineSwitch.SameCell boundaryMatrix.affineGradeSet
      ((1 / 2 : ℝ), 0) (2, 0) := by
  intro hcell
  have hu : (1, 0) ∈ boundaryMatrix.affineGradeSet := by
    simp [MatrixPresentation.affineGradeSet, boundaryGeneratorGrade]
  have hv : (1, 1) ∈ boundaryMatrix.affineGradeSet := by
    simp [MatrixPresentation.affineGradeSet, boundaryRelationGrade]
  let u : boundaryMatrix.affineGradeSet := ⟨(1, 0), hu⟩
  let v : boundaryMatrix.affineGradeSet := ⟨(1, 1), hv⟩
  have hs := AffineSwitch.SameCell.sign_push_sub_eq hcell u v
  have hs' :
      SignType.sign
          (AffineSwitch.push (1, 0) ((1 / 2 : ℝ), 0) -
            AffineSwitch.push (1, 1) ((1 / 2 : ℝ), 0)) =
        SignType.sign (AffineSwitch.push (1, 0) (2, 0) -
          AffineSwitch.push (1, 1) (2, 0)) := by
    simpa [u, v] using hs
  norm_num [AffineSwitch.push] at hs'

private theorem matrixPresentation_ext {k : Type u} [Field k]
    {P : Type v} [Preorder P] {g r : ℕ}
    {X Y : MatrixPresentation k P g r}
    (hg : X.generatorGrade = Y.generatorGrade)
    (hr : X.relationGrade = Y.relationGrade)
    (hc : X.coefficients = Y.coefficients) : X = Y := by
  cases X with
  | mk xg xr xc xs =>
    cases Y with
    | mk yg yr yc ys =>
      dsimp at hg hr hc
      subst yg
      subst yr
      subst yc
      rfl

private theorem ordinaryBarcode_regrade_orderIso
    {g r : ℕ} (X : MatrixPresentation ℚ ℝ g r) (φ : ℝ ≃o ℝ) :
    (X.regrade φ.toOrderEmbedding.toOrderHom φ.monotone).ordinaryBarcode =
      X.ordinaryBarcode.map φ.toOrderEmbedding := by
  let X' := X.regrade φ.toOrderEmbedding.toOrderHom φ.monotone
  have hgc : GaloisConnection (φ : ℝ → ℝ) (φ.symm : ℝ → ℝ) :=
    fun a b => (φ.le_symm_apply).symm
  have ePresent : X'.toPresentation.presented ≅
      reindex φ.symm.toOrderEmbedding.toOrderHom X.toPresentation.presented := by
    exact X.presented_regrade_iso φ.toOrderEmbedding.toOrderHom
      φ.symm.toOrderEmbedding.toOrderHom hgc
  have eReal : reindex φ.symm.toOrderEmbedding.toOrderHom
      (RealBarcode.realize (k := ℚ) X.ordinaryBarcode) ≅
        RealBarcode.realize (k := ℚ) X'.ordinaryBarcode := by
    exact Functor.isoWhiskerLeft φ.symm.toOrderEmbedding.toOrderHom.toFunctor
        X.ordinaryBarcode_realizationIso.symm ≪≫
      ePresent.symm ≪≫ X'.ordinaryBarcode_realizationIso
  exact MatrixPresentation.Internal.diagram_eq_map_of_realize_reindex_orderIso
    φ X.ordinaryBarcode X'.ordinaryBarcode
    (finitelyPresentedOneDimensionalBarcodeDiagram_isPositive
      X.toPresentation.presented X.finitelyPresented_fromReal)
    (finitelyPresentedOneDimensionalBarcodeDiagram_isPositive
      X'.toPresentation.presented X'.finitelyPresented_fromReal) eReal

private noncomputable def strictRegraded : MatrixPresentation ℚ ℝ 1 1 :=
  boundaryMatrix.regrade strictLine.entranceOrderHom strictLine.entranceOrderHom.monotone

private noncomputable def wallRegraded : MatrixPresentation ℚ ℝ 1 1 :=
  boundaryMatrix.regrade wallLine.entranceOrderHom wallLine.entranceOrderHom.monotone

private noncomputable def rightRegraded : MatrixPresentation ℚ ℝ 1 1 :=
  boundaryMatrix.regrade rightLine.entranceOrderHom rightLine.entranceOrderHom.monotone

private theorem strictRegraded_eq_shiftedInterval :
    strictRegraded = MatrixPresentationIntervalExamples.oneBarMatrix.regrade
      shiftOne.toOrderEmbedding.toOrderHom shiftOne.monotone := by
  apply matrixPresentation_ext
  · funext j
    fin_cases j
    change strictLine.entrance boundaryGeneratorGrade = shiftOne 0
    rw [strict_generator_height]
    simp [shiftOne, OrderIso.addRight_apply]
  · funext i
    fin_cases i
    change strictLine.entrance boundaryRelationGrade = shiftOne 1
    rw [strict_relation_height]
    simp [shiftOne, OrderIso.addRight_apply]
    norm_num
  · rfl

private theorem wallRegraded_eq_shiftedTied :
    wallRegraded = MatrixPresentationRegradingExamples.tiedMatrix.regrade
      shiftOne.toOrderEmbedding.toOrderHom shiftOne.monotone := by
  apply matrixPresentation_ext
  · funext j
    fin_cases j
    change wallLine.entrance boundaryGeneratorGrade = shiftOne 0
    rw [wall_generator_height]
    simp [shiftOne, OrderIso.addRight_apply]
  · funext i
    fin_cases i
    change wallLine.entrance boundaryRelationGrade = shiftOne 0
    rw [wall_relation_height]
    simp [shiftOne, OrderIso.addRight_apply]
  · rfl

private theorem rightRegraded_eq_shiftedTied :
    rightRegraded = MatrixPresentationRegradingExamples.tiedMatrix.regrade
      shiftTwo.toOrderEmbedding.toOrderHom shiftTwo.monotone := by
  apply matrixPresentation_ext
  · funext j
    fin_cases j
    change rightLine.entrance boundaryGeneratorGrade = shiftTwo 0
    rw [right_generator_height]
    simp [shiftTwo, OrderIso.addRight_apply]
  · funext i
    fin_cases i
    change rightLine.entrance boundaryRelationGrade = shiftTwo 0
    rw [right_relation_height]
    simp [shiftTwo, OrderIso.addRight_apply]
  · rfl

/-- The interval diagram with birth `1` and finite death `2`. -/
def intervalOneTwo : Diagram ℝ where
  points := {(1, (2 : WithTop ℝ))}
  offDiagonal := by
    intro p hp
    simp only [Multiset.mem_singleton] at hp
    subst p
    exact ne_of_lt (by norm_num : (1 : WithTop ℝ) < 2)

/-- The actual ordinary slice diagram in the strict cell is the translated
one-generator interval fixture. -/
theorem strictCell_actual_ordinaryDiagram :
    strictLine.ordinarySliceBarcode boundaryMatrix.toPresentation.presented
      boundaryMatrix.finitelyPresented = intervalOneTwo := by
  rw [strictLine.ordinarySliceBarcode_eq_matrixRegradeBarcode boundaryMatrix]
  change strictRegraded.ordinaryBarcode = intervalOneTwo
  rw [strictRegraded_eq_shiftedInterval]
  rw [ordinaryBarcode_regrade_orderIso,
    MatrixPresentationIntervalExamples.actual_interval_matrix_barcode]
  apply Diagram.ext
  simp [intervalOneTwo, Diagram.map_points,
    MatrixPresentationIntervalExamples.finiteIntervalDiagram, shiftOne,
    OrderIso.addRight_apply]
  norm_num

/-- The actual ordinary slice diagram on the tie wall is empty. -/
theorem tieWall_actual_ordinaryDiagram :
    wallLine.ordinarySliceBarcode boundaryMatrix.toPresentation.presented
      boundaryMatrix.finitelyPresented = Diagram.empty := by
  rw [wallLine.ordinarySliceBarcode_eq_matrixRegradeBarcode boundaryMatrix]
  change wallRegraded.ordinaryBarcode = Diagram.empty
  rw [wallRegraded_eq_shiftedTied]
  rw [ordinaryBarcode_regrade_orderIso,
    MatrixPresentationRegradingExamples.tied_actual_barcode_eq_empty]
  apply Diagram.ext
  simp [Diagram.map_points, Diagram.empty, orderedQ]

/-- The actual ordinary slice diagram in the cell beyond the tie wall is empty. -/
theorem rightCell_actual_ordinaryDiagram :
    rightLine.ordinarySliceBarcode boundaryMatrix.toPresentation.presented
      boundaryMatrix.finitelyPresented = Diagram.empty := by
  rw [rightLine.ordinarySliceBarcode_eq_matrixRegradeBarcode boundaryMatrix]
  change rightRegraded.ordinaryBarcode = Diagram.empty
  rw [rightRegraded_eq_shiftedTied]
  rw [ordinaryBarcode_regrade_orderIso,
    MatrixPresentationRegradingExamples.tied_actual_barcode_eq_empty]
  apply Diagram.ext
  simp [Diagram.map_points, Diagram.empty, orderedQ]

/-- A fixed label-pair template describes every positive line in the strict cell.
At the sample line the actual diagram is `intervalOneTwo`. -/
theorem strictCell_has_fixed_template :
    ∃ T : MatrixPresentation.SliceBarcodeTemplate 1 1,
      ∀ q : ℝ × ℝ, (hq : 0 < q.1) →
        AffineSwitch.SameCell boundaryMatrix.affineGradeSet
          ((1 / 2 : ℝ), 0) q →
        let L := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
        (∀ e ∈ T.finiteTokens,
          L.entrance (boundaryMatrix.generatorGrade e.1) <
            L.entrance (boundaryMatrix.relationGrade e.2)) ∧
        L.ordinarySliceBarcode boundaryMatrix.toPresentation.presented
          boundaryMatrix.finitelyPresented = T.toDiagram boundaryMatrix L := by
  exact MatrixPresentation.exists_sliceBarcodeTemplate_on_cell boundaryMatrix
    ((1 / 2 : ℝ), 0) (by norm_num)

/-- A fixed label-pair template describes every positive line in the cell meeting
the tie wall; at the wall sample the actual diagram is empty. -/
theorem tieWallCell_has_fixed_template :
    ∃ T : MatrixPresentation.SliceBarcodeTemplate 1 1,
      ∀ q : ℝ × ℝ, (hq : 0 < q.1) →
        AffineSwitch.SameCell boundaryMatrix.affineGradeSet (1, 0) q →
        let L := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
        (∀ e ∈ T.finiteTokens,
          L.entrance (boundaryMatrix.generatorGrade e.1) <
            L.entrance (boundaryMatrix.relationGrade e.2)) ∧
        L.ordinarySliceBarcode boundaryMatrix.toPresentation.presented
          boundaryMatrix.finitelyPresented = T.toDiagram boundaryMatrix L := by
  exact MatrixPresentation.exists_sliceBarcodeTemplate_on_cell boundaryMatrix
    (1, 0) (by norm_num)

/-- A fixed label-pair template describes every positive line in the cell past
the tie wall. -/
theorem rightCell_has_fixed_template :
    ∃ T : MatrixPresentation.SliceBarcodeTemplate 1 1,
      ∀ q : ℝ × ℝ, (hq : 0 < q.1) →
        AffineSwitch.SameCell boundaryMatrix.affineGradeSet (2, 0) q →
        let L := (PositiveAffineLine.slopeIntercept q.1 q.2 hq).val
        (∀ e ∈ T.finiteTokens,
          L.entrance (boundaryMatrix.generatorGrade e.1) <
            L.entrance (boundaryMatrix.relationGrade e.2)) ∧
        L.ordinarySliceBarcode boundaryMatrix.toPresentation.presented
          boundaryMatrix.finitelyPresented = T.toDiagram boundaryMatrix L := by
  exact MatrixPresentation.exists_sliceBarcodeTemplate_on_cell boundaryMatrix
    (2, 0) (by norm_num)

end TDA.Persistence.MatrixPresentationSliceTemplateExamples
