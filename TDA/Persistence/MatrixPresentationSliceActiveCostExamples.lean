import TDA.Persistence.MatrixPresentationSliceActiveCost
import TDA.Persistence.MatrixPresentationOrdinaryBarcodeTransport
import TDA.Persistence.MatrixPresentationSliceTemplateExamples
import TDA.Persistence.MatrixPresentationSliceEssentialExamples
import TDA.Persistence.MatrixPresentationIntervalExamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace TDA.Persistence.MatrixPresentationSliceActiveCostExamples

open TDA.Persistence
open scoped ENNReal

private abbrev X := MatrixPresentationSliceTemplateExamples.boundaryMatrix
private abbrev Y := MatrixPresentationSliceEssentialExamples.emptyMatrixPresentation
private noncomputable abbrev L := MatrixPresentationSliceTemplateExamples.strictLine

private theorem coefficientMap_surjective : Function.Surjective X.coefficientMap := by
  intro x
  refine ⟨fun _ => x 0, ?_⟩
  ext i
  fin_cases i
  simp [MatrixPresentation.coefficientMap, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose]

private theorem coefficientCokernel_finrank :
    Module.finrank ℚ X.coefficientCokernel = 0 := by
  change Module.finrank ℚ
    ((Fin 1 → ℚ) ⧸ LinearMap.range X.coefficientMap) = 0
  rw [LinearMap.range_eq_top.mpr coefficientMap_surjective]
  have h := Submodule.finrank_quotient_add_finrank
    (⊤ : Submodule ℚ (Fin 1 → ℚ))
  have hdim : Module.finrank ℚ (Fin 1 → ℚ) = 1 := by
    simp
  rw [finrank_top, hdim] at h
  omega

private theorem empty_slice_is_empty :
    L.ordinarySliceBarcode Y.toPresentation.presented Y.finitelyPresented = Diagram.empty := by
  apply Diagram.ext
  rw [MatrixPresentationSliceEssentialExamples.emptyMatrix_sliceBarcode_points_empty]
  simp [Diagram.empty, orderedQ]

private theorem strict_slice_empty_bottleneck :
    bottleneck
        (L.ordinarySliceBarcode X.toPresentation.presented X.finitelyPresented)
        (L.ordinarySliceBarcode Y.toPresentation.presented Y.finitelyPresented) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [MatrixPresentationSliceTemplateExamples.strictCell_actual_ordinaryDiagram,
    empty_slice_is_empty]
  have hfinite : (Finset.univ : Finset (Fin 1)).val.map
      (fun _ => (1, (2 : ℝ))) =
        finitePart MatrixPresentationSliceTemplateExamples.intervalOneTwo.points := by
    norm_num [MatrixPresentationSliceTemplateExamples.intervalOneTwo, finitePart]
    let f : ℝ × WithTop ℝ → Option (ℝ × ℝ) := fun p => match p.2 with
        | none => none
        | some d => some (p.1, d)
    have hf : f (1, (2 : WithTop ℝ)) = some (1, (2 : ℝ)) := rfl
    change {((1 : ℝ), (2 : ℝ))} = Multiset.filterMap f
      {(1, (2 : WithTop ℝ))}
    rw [← Multiset.cons_zero (a := (1, (2 : WithTop ℝ))),
      Multiset.filterMap_cons_some f (1, (2 : WithTop ℝ))
        (0 : Multiset (ℝ × WithTop ℝ)) hf, Multiset.filterMap_zero]
    simp
  have hempty : (Finset.univ : Finset (Fin 0)).val.map
      (Fin.elim0 : Fin 0 → ℝ × ℝ) = finitePart Diagram.empty.points := by
    simp [Diagram.empty, orderedQ, finitePart]
  have hessLeft : (Finset.univ : Finset (Fin 0)).val.map
      (Fin.elim0 : Fin 0 → ℝ) =
        essentialPart MatrixPresentationSliceTemplateExamples.intervalOneTwo.points := by
    norm_num [MatrixPresentationSliceTemplateExamples.intervalOneTwo, essentialPart]
    let f : ℝ × WithTop ℝ → Option ℝ := fun p => match p.2 with
        | none => some p.1
        | some _ => none
    have hf : f (1, (2 : WithTop ℝ)) = none := rfl
    change (0 : Multiset ℝ) = Multiset.filterMap f
      {(1, (2 : WithTop ℝ))}
    rw [← Multiset.cons_zero (a := (1, (2 : WithTop ℝ))),
      Multiset.filterMap_cons_none _ _ hf, Multiset.filterMap_zero]
  have hessRight : (Finset.univ : Finset (Fin 0)).val.map
      (Fin.elim0 : Fin 0 → ℝ) = essentialPart Diagram.empty.points := by
    simp [Diagram.empty, orderedQ, essentialPart]
  rw [bottleneck_eq_presentation _ _ (fun _ : Fin 1 => (1, (2 : ℝ)))
    (Fin.elim0 : Fin 0 → ℝ × ℝ) (Fin.elim0 : Fin 0 → ℝ)
    (Fin.elim0 : Fin 0 → ℝ) hfinite hempty hessLeft hessRight]
  rw [presentationBottleneck_constant_empty]
  norm_num [diagonalCost]

private theorem weighted_strict_slice_empty :
    L.weightedSliceBottleneck X.toPresentation.presented Y.toPresentation.presented
      X.finitelyPresented Y.finitelyPresented = ENNReal.ofReal (1 / 4 : ℝ) := by
  have hmin : (L.minSlope : ℝ) = 1 / 2 := by
    change ((PositiveAffineLine.slopeIntercept (1 / 2) 0 (by norm_num)).val.minSlope : ℝ) = _
    rw [PositiveAffineLine.slopeIntercept_minSlope]
    norm_num
  have hminEN : (L.minSlope : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal, hmin]
  rw [PositiveAffineLine.weightedSliceBottleneck, strict_slice_empty_bottleneck,
    hminEN]
  rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  norm_num

/-- The public active-cost theorem selects the diagonal term with denominator `2`
for a single finite interval against the empty presentation. The exact weighted
value is `1/4`; omitting the half-length factor would produce `1/2`. -/
theorem activeDeletion_keeps_half_length :
    ∃ u v : {z : ℝ × ℝ //
      z ∈ (MatrixPresentationSliceTemplateExamples.boundaryMatrix.affineGradeSet ∪
        MatrixPresentationSliceEssentialExamples.emptyMatrixPresentation.affineGradeSet)},
      ∃ δ : ℝ, δ = 2 ∧
        MatrixPresentationSliceTemplateExamples.strictLine.weightedSliceBottleneck
          MatrixPresentationSliceTemplateExamples.boundaryMatrix.toPresentation.presented
          MatrixPresentationSliceEssentialExamples.emptyMatrixPresentation.toPresentation.presented
          MatrixPresentationSliceTemplateExamples.boundaryMatrix.finitelyPresented
          MatrixPresentationSliceEssentialExamples.emptyMatrixPresentation.finitelyPresented =
          ENNReal.ofReal (AffineSwitch.cost u v (1 / 2, 0) δ) := by
  have hEss : Module.finrank ℚ X.coefficientCokernel =
      Module.finrank ℚ Y.coefficientCokernel := by
    rw [coefficientCokernel_finrank,
      MatrixPresentationSliceEssentialExamples.emptyMatrix_coefficientCokernel_finrank]
  obtain ⟨TX, TY, M, htemplates, hmatching, hzeroOrActive⟩ :=
    MatrixPresentation.weightedSliceBottleneck_active_cost_on_cell
      X Y (1 / 2, 0) (by norm_num) hEss
  have hcell : AffineSwitch.SameCell (X.affineGradeSet ∪ Y.affineGradeSet)
      (1 / 2, 0) (1 / 2, 0) := AffineSwitch.SameCell.refl _ _
  have hvalue := weighted_strict_slice_empty
  rcases hzeroOrActive with hzero | hactive
  · have hz := hzero (1 / 2, 0) (by norm_num) hcell
    change L.weightedSliceBottleneck X.toPresentation.presented Y.toPresentation.presented
      X.finitelyPresented Y.finitelyPresented = 0 at hz
    rw [hvalue] at hz
    norm_num at hz
  · rcases hactive with ⟨u, v, δ, hδ, hcost, hbranch⟩
    have hcostValue := hcost (1 / 2, 0) (by norm_num) hcell
    change L.weightedSliceBottleneck X.toPresentation.presented Y.toPresentation.presented
        X.finitelyPresented Y.finitelyPresented =
      ENNReal.ofReal (AffineSwitch.cost u v (1 / 2, 0) δ) at hcostValue
    have hcostNonneg : 0 ≤ AffineSwitch.cost u v (1 / 2, 0) δ := by
      unfold AffineSwitch.cost
      apply div_nonneg (abs_nonneg _)
      exact le_of_lt (mul_pos (by rcases hδ with h | h <;> rw [h] <;> norm_num)
        (AffineSwitch.normalization_pos _))
    have hcostReal : AffineSwitch.cost u v (1 / 2, 0) δ = 1 / 4 := by
      apply (ENNReal.ofReal_eq_ofReal_iff hcostNonneg (by norm_num)).mp
      exact (hvalue.symm.trans hcostValue).symm
    have hgrade (z : {z : ℝ × ℝ // z ∈ (X.affineGradeSet ∪ Y.affineGradeSet)}) :
        z.1 = (1, 0) ∨ z.1 = (1, 1) := by
      have hz := z.2
      simp [MatrixPresentation.affineGradeSet, X, Y] at hz ⊢
      exact hz
    have hδtwo : δ = 2 := by
      rcases hδ with hδone | hδtwo
      · rcases hgrade u with hu | hu <;> rcases hgrade v with hv | hv
        all_goals norm_num [AffineSwitch.cost, AffineSwitch.push, hδone, hu, hv] at hcostReal
      · exact hδtwo
    exact ⟨u, v, δ, hδtwo, hcostValue⟩

theorem ordinaryBarcode_transport_addRight_one :
    (MatrixPresentationIntervalExamples.oneBarMatrix.regrade
        (OrderIso.addRight 1 : ℝ ≃o ℝ) (OrderIso.addRight 1).monotone).ordinaryBarcode =
      MatrixPresentationIntervalExamples.oneBarMatrix.ordinaryBarcode.map
        (OrderIso.addRight 1 : ℝ ≃o ℝ).toOrderEmbedding :=
  MatrixPresentation.ordinaryBarcode_regrade_orderIso
    MatrixPresentationIntervalExamples.oneBarMatrix (OrderIso.addRight 1)

end TDA.Persistence.MatrixPresentationSliceActiveCostExamples
